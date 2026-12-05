module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Hamilton, Nicholas Tawn (Nick Tawn),
   and David Firth, "The many routes to the ubiquitous Bradley-Terry model", arXiv:2312.13619v2
   (2025-08-07 revision), https://arxiv.org/abs/2312.13619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13619.Basic
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Quasi-Symmetry and Consistent Estimators for the Bradley–Terry Model

This module formalizes Section 7 (§§7.0–7.5, excluding the numerical benchmark tables in Tables 1
and 2) of Ian Hamilton, Nicholas Tawn, and David Firth, *The many routes to the ubiquitous
Bradley-Terry model* (`arXiv:2312.13619v2`, 2025-08-07), under standard Lean axioms.

## Main declarations

- **§7.0 Quasi-symmetry**:
  - `Papers.arxiv_2312_13619.IsQuasiSymmetric`, `isQuasiSymmetric_iff_caussinus` (Caussinus 1965
    three-factor decomposition `c_{ij} = α_i β_j γ_{ij}`), `expectedBTMatrix_eq_diagonal_mul`,
    `isQuasiSymmetric_expectedBTMatrix`.
- **§7.1 PageRank & Scroogefactor**:
  - `Papers.arxiv_2312_13619.lossDiagMatrix`, `pageRankColMatrix`, `scroogeMatrix`,
    `isStochasticMatrix_pageRankColMatrix_transpose`,
    `isIrreducible_pageRankColMatrix_transpose`, `scrooge_pageRank_equiv`,
    `scrooge_consistent_of_quasiSymmetric`, `scrooge_pageRank_unique_of_quasiSymmetric`.
- **§7.2 Fair bets**:
  - `Papers.arxiv_2312_13619.IsFairBetsRating`,
    `isFairBetsRating_iff_scroogeMatrix_mulVec`, `isFairBetsRating_of_quasiSymmetric`,
    `isFairBetsRating_unique_of_quasiSymmetric`, plus the Slutzki–Volij (2006) axioms:
    Uniformity (`isFairBetsRating_const_of_balanced`), Inverse proportionality to losses
    (`fairBets_invProp_losses`), Neutrality (`fairBets_neutrality`), two-player reciprocity
    (`fairBets_two_player_reciprocity`), and consistency under reduced tournaments
    (`reducedTournament`, `fairBets_reducedTournament_consistent`).
- **§7.3 Wei–Kendall & §7.4 RPI**:
  - `Papers.arxiv_2312_13619.weiKendallIter`, `tendsto_weiKendall_of_isPrimitive`,
    `isPrimitive_scroogeMatrix`, `perronRoot_scroogeMatrix_eq_one`,
    `tendsto_weiKendall_scroogeMatrix_of_isPrimitive`, `matchPropMatrix`, `winPctVec`, `rpiVec`,
    `cesaroScroogeAvg`, `cesaroScroogeAvg_one`, `cesaroScroogeAvg_three`,
    `tendsto_cesaroScroogeAvg_of_isIrreducible`, and the `Fin 2` periodic irreducible
    counterexample `periodicIrrCounterexample`.
- **§7.5 "Winner stays on" — Barker's algorithm**:
  - `Papers.arxiv_2312_13619.barkerWinProb`, `barkerChampionMatrix`,
    `isStochasticMatrix_barkerChampionMatrix`, `isReversibleMeasure_barkerChampionMatrix`,
    `isStationaryMeasure_barkerChampionMatrix`, `barkerWinProb_of_symm`,
    `tendsto_cesaro_barkerChampionMatrix`, and the `Fin 2` index-orientation witness
    `barkerLiteralSwapMatrix`.

## Formalization notes

1. In §§7.3–7.4, the non-averaged power limits
   `(C / ρ)^k e` and `Ĉ^k e` require primitivity rather than mere irreducibility, whereas the
   Cesàro average converges for every irreducible competition matrix (`periodicIrrCounterexample`).
2. In §7.5, switching champion from `i` to `j` uses `φ_{ij} p_{ji}`
   rather than `φ_{ij} p_{ij}` (`barkerLiteralSwapMatrix`).
-/

public section

namespace Papers.arxiv_2312_13619

open scoped Matrix NNReal ENNReal Topology
open Filter ProbabilityTheory

/-! ### §7.0 Quasi-symmetry and Bradley–Terry expectation -/

section QuasiSymmetry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix `C` is quasi-symmetric if `C = Matrix.diagonal a * S` for a strictly
positive rating vector `a` and a symmetric matrix `S` (`Sᵀ = S`). -/
def IsQuasiSymmetric (C : Matrix ι ι ℝ) : Prop :=
  ∃ (a : ι → ℝ) (S : Matrix ι ι ℝ), (∀ i, 0 < a i) ∧ Sᵀ = S ∧ C = Matrix.diagonal a * S

/-- Definitional equality for `IsQuasiSymmetric`. -/
theorem isQuasiSymmetric_def (C : Matrix ι ι ℝ) :
    IsQuasiSymmetric C =
      (∃ (a : ι → ℝ) (S : Matrix ι ι ℝ),
        (∀ i, 0 < a i) ∧ Sᵀ = S ∧ C = Matrix.diagonal a * S) := by
  rfl

/-- Unfolding equivalence for `IsQuasiSymmetric`. -/
@[simp, grind =]
theorem isQuasiSymmetric_iff (C : Matrix ι ι ℝ) :
    IsQuasiSymmetric C ↔
      ∃ (a : ι → ℝ) (S : Matrix ι ι ℝ),
        (∀ i, 0 < a i) ∧ Sᵀ = S ∧ C = Matrix.diagonal a * S := by
  exact Iff.rfl

/-- Entrywise characterization of quasi-symmetry: `C i j = a i * s i j` with `a i > 0` and
symmetric `s`. -/
theorem isQuasiSymmetric_iff_entrywise (C : Matrix ι ι ℝ) :
    IsQuasiSymmetric C ↔
      ∃ (a : ι → ℝ) (s : ι → ι → ℝ),
        (∀ i, 0 < a i) ∧ (∀ i j, s i j = s j i) ∧ ∀ i j, C i j = a i * s i j := by
  constructor
  · rintro ⟨a, S, ha, hS, hC⟩
    refine ⟨a, fun i j ↦ S i j, ha, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hij := congrFun (congrFun hS j) i
      simpa [Matrix.transpose_apply] using hij
    · rw [hC, Matrix.diagonal_mul]
  · rintro ⟨a, s, ha, hs, hC⟩
    refine ⟨a, Matrix.of s, ha, ?_, ?_⟩
    · ext i j
      simp [hs j i]
    · ext i j
      simp [Matrix.diagonal_mul, hC i j]

/-- **Caussinus (1965) three-factor equivalence**: `C` is quasi-symmetric if and only if
`C i j = α i * β j * γ i j` with strictly positive `α`, `β` and symmetric `γ`. -/
theorem isQuasiSymmetric_iff_caussinus (C : Matrix ι ι ℝ) :
    IsQuasiSymmetric C ↔
      ∃ (α β : ι → ℝ) (γ : Matrix ι ι ℝ),
        (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧ γᵀ = γ ∧
          ∀ i j, C i j = α i * β j * γ i j := by
  constructor
  · rintro ⟨a, S, ha, hS, hC⟩
    refine ⟨a, fun _ ↦ 1, S, ha, fun _ ↦ zero_lt_one, hS, fun i j ↦ ?_⟩
    rw [hC, Matrix.diagonal_mul, mul_one]
  · rintro ⟨α, β, γ, hα, hβ, hγ, hC⟩
    refine ⟨fun i ↦ α i / β i, Matrix.of fun i j ↦ β i * β j * γ i j,
      fun i ↦ div_pos (hα i) (hβ i), ?_, ?_⟩
    · ext i j
      have hsym : γ j i = γ i j := by
        have hij := congrFun (congrFun hγ i) j
        simpa [Matrix.transpose_apply] using hij
      simp only [Matrix.transpose_apply, Matrix.of_apply, hsym]
      ring
    · ext i j
      simp only [Matrix.diagonal_mul, Matrix.of_apply, hC i j]
      have hβi : β i ≠ 0 := (hβ i).ne'
      field_simp [hβi]

/-- Matrix factorization `expectedBTMatrix M π = Matrix.diagonal π * S` where
`S i j = M i j / (π i + π j)`. -/
theorem expectedBTMatrix_eq_diagonal_mul (M : Matrix ι ι ℝ) (π : ι → ℝ) :
    expectedBTMatrix M π = Matrix.diagonal π * Matrix.of fun i j ↦ M i j / (π i + π j) := by
  ext i j
  simp only [expectedBTMatrix_apply, btProb_def, Matrix.diagonal_mul, Matrix.of_apply]
  ring

/-- For any symmetric match matrix `M` and strictly positive strengths `π`, the expected
Bradley–Terry win matrix `expectedBTMatrix M π` is quasi-symmetric. -/
theorem isQuasiSymmetric_expectedBTMatrix {M : Matrix ι ι ℝ} {π : ι → ℝ}
    (hM : Mᵀ = M) (hπ : ∀ i, 0 < π i) :
    IsQuasiSymmetric (expectedBTMatrix M π) := by
  refine ⟨π, Matrix.of fun i j ↦ M i j / (π i + π j), hπ, ?_,
    expectedBTMatrix_eq_diagonal_mul M π⟩
  ext i j
  have hsym : M j i = M i j := by
    have hij := congrFun (congrFun hM i) j
    simpa [Matrix.transpose_apply] using hij
  simp only [Matrix.transpose_apply, Matrix.of_apply, hsym, add_comm (π j) (π i)]

end QuasiSymmetry

/-! ### §7.1 Undamped PageRank and Scroogefactor -/

section PageRankAndScrooge

variable {ι : Type*} [Fintype ι]

/-- Diagonal matrix `D = Matrix.diagonal (colLosses C)` of column loss totals. -/
noncomputable def lossDiagMatrix [DecidableEq ι] (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (colLosses C)

/-- Definitional equality for `lossDiagMatrix`. -/
theorem lossDiagMatrix_def [DecidableEq ι] (C : Matrix ι ι ℝ) :
    lossDiagMatrix C = Matrix.diagonal (colLosses C) := by
  rfl

/-- Entrywise evaluation of `lossDiagMatrix`. -/
@[simp, grind =]
theorem lossDiagMatrix_apply [DecidableEq ι] (C : Matrix ι ι ℝ) (i j : ι) :
    lossDiagMatrix C i j = if i = j then colLosses C i else 0 := by
  simp [lossDiagMatrix_def, Matrix.diagonal_apply]

/-- Column-normalized competition matrix `C D⁻¹` with `(i, j)`-entry `C i j / colLosses C j`. -/
noncomputable def pageRankColMatrix (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ C i j / colLosses C j

/-- Definitional equality for `pageRankColMatrix`. -/
theorem pageRankColMatrix_def (C : Matrix ι ι ℝ) :
    pageRankColMatrix C = Matrix.of fun i j ↦ C i j / colLosses C j := by
  rfl

/-- Entrywise evaluation of `pageRankColMatrix`. -/
@[simp, grind =]
theorem pageRankColMatrix_apply (C : Matrix ι ι ℝ) (i j : ι) :
    pageRankColMatrix C i j = C i j / colLosses C j := by
  rfl

/-- Row-normalized Scroogefactor matrix `Ĉ = D⁻¹ C` with `(i, j)`-entry `C i j / colLosses C i`. -/
noncomputable def scroogeMatrix (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ C i j / colLosses C i

/-- Definitional equality for `scroogeMatrix`. -/
theorem scroogeMatrix_def (C : Matrix ι ι ℝ) :
    scroogeMatrix C = Matrix.of fun i j ↦ C i j / colLosses C i := by
  rfl

/-- Entrywise evaluation of `scroogeMatrix`. -/
@[simp, grind =]
theorem scroogeMatrix_apply (C : Matrix ι ι ℝ) (i j : ι) :
    scroogeMatrix C i j = C i j / colLosses C i := by
  rfl

/-- Matrix product factorization `pageRankColMatrix C = C * D⁻¹`. -/
theorem pageRankColMatrix_eq_mul_inv [DecidableEq ι] (C : Matrix ι ι ℝ) :
    pageRankColMatrix C = C * Matrix.diagonal (fun i ↦ (colLosses C i)⁻¹) := by
  ext i j
  simp [pageRankColMatrix_apply, Matrix.mul_diagonal, div_eq_mul_inv]

/-- Matrix product factorization `scroogeMatrix C = D⁻¹ * C`. -/
theorem scroogeMatrix_eq_inv_mul [DecidableEq ι] (C : Matrix ι ι ℝ) :
    scroogeMatrix C = Matrix.diagonal (fun i ↦ (colLosses C i)⁻¹) * C := by
  ext i j
  simp [scroogeMatrix_apply, Matrix.diagonal_mul, div_eq_mul_inv, mul_comm]

/-- Intertwining identity
`lossDiagMatrix C * scroogeMatrix C = pageRankColMatrix C * lossDiagMatrix C`
when all column loss totals are nonzero. -/
theorem lossDiagMatrix_mul_scroogeMatrix [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hd : ∀ i, colLosses C i ≠ 0) :
    lossDiagMatrix C * scroogeMatrix C = pageRankColMatrix C * lossDiagMatrix C := by
  ext i j
  simp only [lossDiagMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    scroogeMatrix_apply, pageRankColMatrix_apply]
  rw [mul_div_cancel₀ _ (hd i), div_mul_cancel₀ _ (hd j)]

/-- Inductive intertwining identity for powers:
`lossDiagMatrix C * (scroogeMatrix C ^ k) = (pageRankColMatrix C ^ k) * lossDiagMatrix C`. -/
theorem lossDiagMatrix_mul_scroogeMatrix_pow [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hd : ∀ i, colLosses C i ≠ 0) (k : ℕ) :
    lossDiagMatrix C * (scroogeMatrix C ^ k) = (pageRankColMatrix C ^ k) * lossDiagMatrix C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      lossDiagMatrix_mul_scroogeMatrix hd, ← Matrix.mul_assoc, ← pow_succ]

/-- For any entrywise nonnegative matrix `C` with strictly positive column losses, the transpose
`(pageRankColMatrix C)ᵀ` is row-stochastic. -/
theorem isStochasticMatrix_pageRankColMatrix_transpose {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hd : ∀ i, 0 < colLosses C i) :
    IsStochasticMatrix (pageRankColMatrix C)ᵀ := by
  refine ⟨fun i j ↦ div_nonneg (hC j i) (hd i).le, fun i ↦ ?_⟩
  simp only [Matrix.transpose_apply, pageRankColMatrix_apply, ← Finset.sum_div, ← colLosses_def]
  exact div_self (hd i).ne'

/-- Scaling rows of an irreducible nonnegative matrix by strictly positive weights preserves
irreducibility. -/
private theorem isIrreducible_of_pos_row_scale {κ : Type*} [Finite κ] {A B : Matrix κ κ ℝ}
    (hA : A.IsIrreducible) {w : κ → ℝ} (hw : ∀ i, 0 < w i)
    (hB : ∀ i j, B i j = w i * A i j) :
    B.IsIrreducible := by
  let := Fintype.ofFinite κ
  classical
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
    rw [hB i j]
    exact mul_nonneg (hw i).le (hA.nonneg i j)
  have hpow : ∀ m : ℕ, ∀ i j, 0 < (B ^ m) i j ↔ 0 < (A ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp
    | succ m ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply, pow_succ', Matrix.mul_apply]
      rw [Finset.sum_pos_iff_of_nonneg fun k _ ↦
            mul_nonneg (hBnn i k) (Matrix.pow_apply_nonneg hBnn m k j),
          Finset.sum_pos_iff_of_nonneg fun k _ ↦
            mul_nonneg (hA.nonneg i k) (Matrix.pow_apply_nonneg hA.nonneg m k j)]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [hB i k, mul_assoc, mul_pos_iff_of_pos_left (hw i)]
      constructor
      · intro h
        have hk : 0 < (B ^ m) k j :=
          lt_of_le_of_ne (Matrix.pow_apply_nonneg hBnn m k j) fun h0 ↦ by
            rw [← h0, mul_zero] at h
            exact lt_irrefl _ h
        have ha : 0 < A i k :=
          lt_of_le_of_ne (hA.nonneg i k) fun h0 ↦ by
            rw [← h0, zero_mul] at h
            exact lt_irrefl _ h
        exact mul_pos ha ((ih k j).mp hk)
      · intro h
        have hk : 0 < (A ^ m) k j :=
          lt_of_le_of_ne (Matrix.pow_apply_nonneg hA.nonneg m k j) fun h0 ↦ by
            rw [← h0, mul_zero] at h
            exact lt_irrefl _ h
        have ha : 0 < A i k :=
          lt_of_le_of_ne (hA.nonneg i k) fun h0 ↦ by
            rw [← h0, zero_mul] at h
            exact lt_irrefl _ h
        exact mul_pos ha ((ih k j).mpr hk)
  rw [Matrix.isIrreducible_iff_forall_hasAccess hBnn]
  intro i j
  obtain ⟨m, hm1, hm⟩ := hA.hasAccess i j
  exact ⟨m, hm1, (hpow m i j).mpr hm⟩

/-- Every irreducible matrix on a finite nontrivial index type has strictly positive
column losses. -/
theorem colLosses_pos_of_isIrreducible [Nontrivial ι] {C : Matrix ι ι ℝ} (hC : C.IsIrreducible)
    (i : ι) :
    0 < colLosses C i := by
  obtain ⟨j, hj⟩ := hC.transpose.exists_pos i
  have hj' : 0 < C j i := by simpa [Matrix.transpose_apply] using hj
  rw [colLosses_def]
  exact lt_of_lt_of_le hj'
    (Finset.single_le_sum (fun k _ ↦ hC.nonneg k i) (Finset.mem_univ j))

/-- For an irreducible matrix `C`, `scroogeMatrix C` is irreducible. -/
theorem isIrreducible_scroogeMatrix [Nontrivial ι] {C : Matrix ι ι ℝ}
    (hC : C.IsIrreducible) :
    (scroogeMatrix C).IsIrreducible :=
  isIrreducible_of_pos_row_scale hC (fun i ↦ inv_pos.mpr (colLosses_pos_of_isIrreducible hC i))
    fun i j ↦ by simp [scroogeMatrix_apply, div_eq_mul_inv, mul_comm]

/-- For an irreducible matrix `C`, `(pageRankColMatrix C)ᵀ` is irreducible. -/
theorem isIrreducible_pageRankColMatrix_transpose [Nontrivial ι]
    {C : Matrix ι ι ℝ} (hC : C.IsIrreducible) :
    (pageRankColMatrix C)ᵀ.IsIrreducible :=
  isIrreducible_of_pos_row_scale hC.transpose
    (fun i ↦ inv_pos.mpr (colLosses_pos_of_isIrreducible hC i))
    fun i j ↦ by simp [Matrix.transpose_apply, pageRankColMatrix_apply, div_eq_mul_inv, mul_comm]

/-- A vector `π` is a fixed point of `scroogeMatrix C` if and only if
`∑ j, C i j * π j = colLosses C i * π i` for every `i`. -/
theorem scroogeMatrix_mulVec_eq_self_iff {C : Matrix ι ι ℝ}
    (hd : ∀ i, 0 < colLosses C i) (π : ι → ℝ) :
    scroogeMatrix C *ᵥ π = π ↔ ∀ i, ∑ j, C i j * π j = colLosses C i * π i := by
  constructor
  · intro h i
    have hi := congrFun h i
    simp only [Matrix.mulVec, dotProduct, scroogeMatrix_apply, div_mul_eq_mul_div,
      ← Finset.sum_div] at hi
    rw [mul_comm (colLosses C i) (π i)]
    exact (div_eq_iff (hd i).ne').mp hi
  · intro h
    ext i
    simp only [Matrix.mulVec, dotProduct, scroogeMatrix_apply, div_mul_eq_mul_div,
      ← Finset.sum_div]
    refine (div_eq_iff (hd i).ne').mpr ?_
    rw [mul_comm (π i) (colLosses C i)]
    exact h i

/-- **PageRank–Scroogefactor eigenvector equivalence**: `α` is a fixed point of
`pageRankColMatrix C` (`C D⁻¹ α = α`) if and only if `fun i ↦ α i / colLosses C i` (`D⁻¹ α`)
is a fixed point of `scroogeMatrix C` (`D⁻¹ C (D⁻¹ α) = D⁻¹ α`). -/
theorem scrooge_pageRank_equiv {C : Matrix ι ι ℝ}
    (hd : ∀ i, 0 < colLosses C i) (α : ι → ℝ) :
    pageRankColMatrix C *ᵥ α = α ↔
      scroogeMatrix C *ᵥ (fun i ↦ α i / colLosses C i) = fun i ↦ α i / colLosses C i := by
  rw [scroogeMatrix_mulVec_eq_self_iff hd]
  constructor
  · intro h i
    have hi := congrFun h i
    simp only [Matrix.mulVec, dotProduct, pageRankColMatrix_apply] at hi
    rw [mul_div_cancel₀ _ (hd i).ne', ← hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · intro h
    ext i
    have hi := h i
    rw [mul_div_cancel₀ _ (hd i).ne'] at hi
    simp only [Matrix.mulVec, dotProduct, pageRankColMatrix_apply, ← hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- **Consistency of Scroogefactor under quasi-symmetry**: if `C = Matrix.diagonal a * S` with
`Sᵀ = S` and strictly positive column losses, then `a` is an eigenvector of `scroogeMatrix C`
with eigenvalue `1`. -/
theorem scrooge_consistent_of_quasiSymmetric [DecidableEq ι] {C : Matrix ι ι ℝ}
    {a : ι → ℝ} {S : Matrix ι ι ℝ} (hS : Sᵀ = S) (hC : C = Matrix.diagonal a * S)
    (hd : ∀ i, 0 < colLosses C i) :
    scroogeMatrix C *ᵥ a = a := by
  rw [scroogeMatrix_mulVec_eq_self_iff hd]
  intro i
  rw [colLosses_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : S j i = S i j := by
    have hij := congrFun (congrFun hS i) j
    simpa [Matrix.transpose_apply] using hij
  simp only [hC, Matrix.diagonal_mul, hsym]
  ring

/-- **Uniqueness up to positive scalar for irreducible quasi-symmetric matrices**: if `C` is
irreducible and `C = Matrix.diagonal a * S` (`a > 0`, `Sᵀ = S`), then for every nonzero
nonnegative undamped PageRank vector `α` (`pageRankColMatrix C *ᵥ α = α`), the Scroogefactor
rating `fun i ↦ α i / colLosses C i` is a positive scalar multiple of `a`. -/
theorem scrooge_pageRank_unique_of_quasiSymmetric [Nontrivial ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hIrr : C.IsIrreducible) {a : ι → ℝ} {S : Matrix ι ι ℝ}
    (ha : ∀ i, 0 < a i) (hS : Sᵀ = S) (hC : C = Matrix.diagonal a * S)
    {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_ne : α ≠ 0)
    (hα : pageRankColMatrix C *ᵥ α = α) :
    ∃ c : ℝ, 0 < c ∧ (fun i ↦ α i / colLosses C i) = c • a := by
  have hd : ∀ i, 0 < colLosses C i := colLosses_pos_of_isIrreducible hIrr
  have ha_eig : scroogeMatrix C *ᵥ a = (1 : ℝ) • a := by
    rw [one_smul]
    exact scrooge_consistent_of_quasiSymmetric hS hC hd
  let w : ι → ℝ := fun i ↦ α i / colLosses C i
  have hw_eig : scroogeMatrix C *ᵥ w = (1 : ℝ) • w := by
    rw [one_smul]
    exact (scrooge_pageRank_equiv hd α).mp hα
  have hw_nonneg : 0 ≤ w := fun i ↦ div_nonneg (hα_nonneg i) (hd i).le
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hα_ne
    ext i
    have hi := congrFun hw0 i
    exact (div_eq_zero_iff.mp hi).resolve_right (hd i).ne'
  exact (isIrreducible_scroogeMatrix hIrr).exists_pos_eq_smul_of_mulVec_eq_smul
    ha ha_eig hw_nonneg hw_ne hw_eig

end PageRankAndScrooge

/-! ### §7.2 Fair bets and the Slutzki–Volij axioms -/

section FairBets

variable {ι : Type*} [Fintype ι]

/-- Daniels's Fair Bets condition (`Bradley-Terry.tex:846`): betting on any competitor `i` yields
zero net gain (`∑ j, C i j * α j = ∑ j, C j i * α i`). -/
def IsFairBetsRating (C : Matrix ι ι ℝ) (α : ι → ℝ) : Prop :=
  ∀ i, ∑ j, C i j * α j = ∑ j, C j i * α i

/-- Definitional equality for `IsFairBetsRating`. -/
theorem isFairBetsRating_def (C : Matrix ι ι ℝ) (α : ι → ℝ) :
    IsFairBetsRating C α = (∀ i, ∑ j, C i j * α j = ∑ j, C j i * α i) := by
  rfl

/-- Unfolding equivalence for `IsFairBetsRating`. -/
@[simp, grind =]
theorem isFairBetsRating_iff (C : Matrix ι ι ℝ) (α : ι → ℝ) :
    IsFairBetsRating C α ↔ ∀ i, ∑ j, C i j * α j = ∑ j, C j i * α i := by
  exact Iff.rfl

/-- Scalar multiples of a Fair Bets rating vector remain Fair Bets rating vectors. -/
theorem isFairBetsRating_smul {C : Matrix ι ι ℝ} {α : ι → ℝ}
    (hα : IsFairBetsRating C α) (c : ℝ) :
    IsFairBetsRating C (c • α) := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ j, C i j * (c * α j) = c * (C i j * α j) := fun j ↦ by ring
  have h2 : ∀ j, C j i * (c * α i) = c * (C j i * α i) := fun j ↦ by ring
  simp_rw [h1, h2, ← Finset.mul_sum]
  rw [hα i]

/-- When all column loss totals are strictly positive, `IsFairBetsRating C α` is equivalent to
`scroogeMatrix C *ᵥ α = α`. -/
theorem isFairBetsRating_iff_scroogeMatrix_mulVec {C : Matrix ι ι ℝ}
    (hd : ∀ i, 0 < colLosses C i) (α : ι → ℝ) :
    IsFairBetsRating C α ↔ scroogeMatrix C *ᵥ α = α := by
  rw [scroogeMatrix_mulVec_eq_self_iff hd, isFairBetsRating_iff]
  refine forall_congr' fun i ↦ ?_
  rw [colLosses_def, Finset.sum_mul]

/-- **Consistency of Fair Bets under quasi-symmetry**: if `C = Matrix.diagonal a * S` with
`Sᵀ = S`, then `a` is a Fair Bets rating vector for `C`. -/
theorem isFairBetsRating_of_quasiSymmetric [DecidableEq ι] {C : Matrix ι ι ℝ}
    {a : ι → ℝ} {S : Matrix ι ι ℝ} (hS : Sᵀ = S) (hC : C = Matrix.diagonal a * S) :
    IsFairBetsRating C a := by
  intro i
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : S j i = S i j := by
    have hij := congrFun (congrFun hS i) j
    simpa [Matrix.transpose_apply] using hij
  simp only [hC, Matrix.diagonal_mul, hsym]
  ring

/-- For an irreducible quasi-symmetric matrix `C = Matrix.diagonal a * S` (`a > 0`, `Sᵀ = S`),
every nonzero nonnegative Fair Bets rating vector `α` is a positive scalar multiple of `a`. -/
theorem isFairBetsRating_unique_of_quasiSymmetric [Nontrivial ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hIrr : C.IsIrreducible) {a : ι → ℝ} {S : Matrix ι ι ℝ}
    (ha : ∀ i, 0 < a i) (hS : Sᵀ = S) (hC : C = Matrix.diagonal a * S)
    {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_ne : α ≠ 0)
    (hα : IsFairBetsRating C α) :
    ∃ c : ℝ, 0 < c ∧ α = c • a := by
  have hd : ∀ i, 0 < colLosses C i := colLosses_pos_of_isIrreducible hIrr
  have ha_eig : scroogeMatrix C *ᵥ a = (1 : ℝ) • a := by
    rw [one_smul]
    exact (isFairBetsRating_iff_scroogeMatrix_mulVec hd a).mp
      (isFairBetsRating_of_quasiSymmetric hS hC)
  have hα_eig : scroogeMatrix C *ᵥ α = (1 : ℝ) • α := by
    rw [one_smul]
    exact (isFairBetsRating_iff_scroogeMatrix_mulVec hd α).mp hα
  exact (isIrreducible_scroogeMatrix hIrr).exists_pos_eq_smul_of_mulVec_eq_smul
    ha ha_eig hα_nonneg hα_ne hα_eig

/-- A tournament matrix `C` is balanced if every competitor has equal total wins and losses. -/
def IsBalancedTournament (C : Matrix ι ι ℝ) : Prop :=
  ∀ i, rowWins C i = colLosses C i

/-- Definitional equality for `IsBalancedTournament`. -/
theorem isBalancedTournament_def (C : Matrix ι ι ℝ) :
    IsBalancedTournament C = (∀ i, rowWins C i = colLosses C i) := by
  rfl

/-- Unfolding equivalence for `IsBalancedTournament`. -/
@[simp, grind =]
theorem isBalancedTournament_iff (C : Matrix ι ι ℝ) :
    IsBalancedTournament C ↔ ∀ i, rowWins C i = colLosses C i := by
  exact Iff.rfl

/-- **Slutzki–Volij Uniformity axiom**: on any balanced tournament, constant rating vectors
rank all competitors equally and satisfy the Fair Bets equations. -/
theorem isFairBetsRating_const_of_balanced {C : Matrix ι ι ℝ}
    (hC : IsBalancedTournament C) (r : ℝ) :
    IsFairBetsRating C (fun _ ↦ r) := by
  intro i
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← rowWins_def, ← colLosses_def, hC i]

/-- **Slutzki–Volij Inverse Proportionality to Losses axiom**: starting from a balanced
tournament `C`, multiplying all losses of competitor `k` (column `k`) by `c > 0` divides `k`'s
Fair Bets rating by `c` relative to all other competitors. -/
theorem fairBets_invProp_losses [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : IsBalancedTournament C) (k : ι) {c : ℝ} (hc : 0 < c) :
    IsFairBetsRating
      (Matrix.of fun i j ↦ if j = k then c * C i j else C i j)
      (fun i ↦ if i = k then c⁻¹ else 1) := by
  intro i
  have hterm : ∀ a b : ι,
      (Matrix.of fun x y ↦ if y = k then c * C x y else C x y) a b *
        (if b = k then c⁻¹ else 1) = C a b := by
    intro a b
    by_cases hbk : b = k
    · simp only [Matrix.of_apply, hbk, ↓reduceIte]
      field_simp [hc.ne']
    · simp [hbk]
  simp_rw [hterm]
  rw [← rowWins_def, ← colLosses_def, hC i]

/-- Adding any symmetric matrix preserves balance of a tournament. -/
theorem isBalancedTournament_add_symm {C Δ : Matrix ι ι ℝ}
    (hC : IsBalancedTournament C) (hΔ : Δᵀ = Δ) :
    IsBalancedTournament (C + Δ) := by
  intro i
  rw [rowWins_add, colLosses_add, hC i]
  congr 1
  simp only [rowWins_def, colLosses_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrFun (congrFun hΔ j) i
  simpa [Matrix.transpose_apply] using hij

/-- **Slutzki–Volij Neutrality axiom**: adding an equal number `d` of wins and losses between two
competitors `u` and `v` in a balanced tournament preserves balancedness and equal Fair Bets
ratings. -/
theorem fairBets_neutrality [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : IsBalancedTournament C) (u v : ι) (d r : ℝ) :
    IsFairBetsRating
      (C + Matrix.of fun i j ↦ if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then d else 0)
      (fun _ ↦ r) := by
  refine isFairBetsRating_const_of_balanced (isBalancedTournament_add_symm hC ?_) r
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : i = u ∧ j = v
  · simp [h1]
  · by_cases h2 : i = v ∧ j = u
    · simp [h2]
    · have h3 : ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by tauto
      simp [h1, h2, h3]

/-- **Slutzki–Volij Two-Player Reciprocity axiom**: in a two-player tournament with zero
diagonal, the ratio of Fair Bets ratings `α 0 / α 1` equals the head-to-head win ratio
`C 0 1 / C 1 0`. -/
theorem fairBets_two_player_reciprocity {C : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : C 0 0 = 0) (h10 : C 1 0 ≠ 0) {α : Fin 2 → ℝ} (hα1 : α 1 ≠ 0)
    (hFB : IsFairBetsRating C α) :
    α 0 / α 1 = C 0 1 / C 1 0 := by
  have h0 := hFB 0
  simp only [Fin.sum_univ_two, h00, zero_mul, zero_add] at h0
  exact (div_eq_div_iff hα1 h10).mpr (by linarith)

/-- Reduced tournament matrix on `{x : ι // x ≠ k}` obtained by eliminating competitor `k` and
reallocating matches through `k` via `c_{ij} + c_{ik} c_{kj} / ∑_t c_{tk}`
(`Bradley-Terry.tex:834–840`). -/
noncomputable def reducedTournament [DecidableEq ι] (C : Matrix ι ι ℝ) (k : ι) :
    Matrix {x : ι // x ≠ k} {x : ι // x ≠ k} ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else C i.1 j.1 + (C i.1 k * C k j.1) / colLosses C k

/-- Definitional equality for `reducedTournament`. -/
theorem reducedTournament_def [DecidableEq ι] (C : Matrix ι ι ℝ) (k : ι) :
    reducedTournament C k =
      Matrix.of fun i j ↦
        if i = j then 0 else C i.1 j.1 + (C i.1 k * C k j.1) / colLosses C k := by
  rfl

/-- Entrywise evaluation of `reducedTournament`. -/
@[simp, grind =]
theorem reducedTournament_apply [DecidableEq ι] (C : Matrix ι ι ℝ) (k : ι)
    (i j : {x : ι // x ≠ k}) :
    reducedTournament C k i j =
      if i = j then 0 else C i.1 j.1 + (C i.1 k * C k j.1) / colLosses C k := by
  rfl

/-- Helper splitting a sum over `ι` into `x = k`, `x = i.1`, and `j ∈ Finset.univ.erase i` for
`i : {x : ι // x ≠ k}`. -/
private lemma sum_univ_eq_add_erase_subtype [DecidableEq ι] (f : ι → ℝ) (k : ι)
    (i : {x : ι // x ≠ k}) :
    ∑ x : ι, f x = f k + f i.1 + ∑ j ∈ Finset.univ.erase i, f j.1 := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
  rw [← h1]
  have hi_mem : i.1 ∈ Finset.univ.erase k :=
    Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase k) f hi_mem
  rw [← h2, add_assoc]
  refine congrArg (fun x ↦ f k + (f i.1 + x)) ?_
  symm
  refine Finset.sum_nbij (f := fun j : {x : ι // x ≠ k} ↦ f j.1) (g := f)
    (fun j : {x : ι // x ≠ k} ↦ j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact Finset.mem_erase.mpr ⟨fun h ↦ hji (Subtype.ext h),
      Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro x hx
    obtain ⟨hxi, hxk⟩ := Finset.mem_erase.mp hx
    have hxk' : x ≠ k := (Finset.mem_erase.mp hxk).1
    exact ⟨⟨x, hxk'⟩, Finset.mem_erase.mpr ⟨fun h ↦ hxi (congrArg Subtype.val h),
      Finset.mem_univ _⟩, rfl⟩

/-- **Slutzki–Volij Consistency axiom**: restricting a Fair Bets rating vector `α` of `C` to
`{x : ι // x ≠ k}` yields a Fair Bets rating vector for `reducedTournament C k`. -/
theorem fairBets_reducedTournament_consistent [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hdiag : ∀ i, C i i = 0) {k : ι} (hdk : colLosses C k ≠ 0)
    {α : ι → ℝ} (hFB : IsFairBetsRating C α) :
    IsFairBetsRating (reducedTournament C k) (fun i ↦ α i.1) := by
  intro i
  set s := Finset.univ.erase i
  have hlhs :
      (∑ j : {x : ι // x ≠ k}, reducedTournament C k i j * α j.1) =
        (∑ j ∈ s, C i.1 j.1 * α j.1) +
          (C i.1 k / colLosses C k) * ∑ j ∈ s, C k j.1 * α j.1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [reducedTournament_apply, ↓reduceIte, zero_mul, zero_add]
    have hterm : ∀ j ∈ s,
        (if i = j then 0 else C i.1 j.1 + (C i.1 k * C k j.1) / colLosses C k) * α j.1 =
          C i.1 j.1 * α j.1 + (C i.1 k / colLosses C k) * (C k j.1 * α j.1) := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [hij, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs :
      (∑ j : {x : ι // x ≠ k}, reducedTournament C k j i * α i.1) =
        (∑ j ∈ s, C j.1 i.1 * α i.1) +
          (C k i.1 / colLosses C k) * (∑ j ∈ s, C j.1 k) * α i.1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [reducedTournament_apply, ↓reduceIte, zero_mul, zero_add]
    have hterm : ∀ j ∈ s,
        (if j = i then 0 else C j.1 i.1 + (C j.1 k * C k i.1) / colLosses C k) * α i.1 =
          C j.1 i.1 * α i.1 + (C k i.1 / colLosses C k) * (C j.1 k * α i.1) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [hji, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hFB_i := hFB i.1
  rw [sum_univ_eq_add_erase_subtype (fun x ↦ C i.1 x * α x) k i,
    sum_univ_eq_add_erase_subtype (fun x ↦ C x i.1 * α i.1) k i,
    hdiag i.1, zero_mul, add_zero] at hFB_i
  have hFB_k := hFB k
  rw [sum_univ_eq_add_erase_subtype (fun x ↦ C k x * α x) k i,
    hdiag k, zero_mul, zero_add, ← Finset.sum_mul, ← colLosses_def] at hFB_k
  have hloss_k : colLosses C k = C i.1 k + ∑ j ∈ s, C j.1 k := by
    rw [colLosses_def, sum_univ_eq_add_erase_subtype (fun x ↦ C x k) k i, hdiag k, zero_add]
  rw [hlhs, hrhs]
  have hsum_kj : ∑ j ∈ s, C k j.1 * α j.1 = colLosses C k * α k - C k i.1 * α i.1 := by linarith
  have hsum_jk : ∑ j ∈ s, C j.1 k = colLosses C k - C i.1 k := by linarith
  have hsum_diff :
      (∑ j ∈ s, C i.1 j.1 * α j.1) - (∑ j ∈ s, C j.1 i.1 * α i.1) =
        C k i.1 * α i.1 - C i.1 k * α k := by linarith
  rw [hsum_kj, hsum_jk]
  have hcross :
      (C i.1 k / colLosses C k) * (colLosses C k * α k - C k i.1 * α i.1) -
        (C k i.1 / colLosses C k) * (colLosses C k - C i.1 k) * α i.1 =
          C i.1 k * α k - C k i.1 * α i.1 := by
    field_simp [hdk]
    ring
  linarith

end FairBets

/-! ### §7.3 Wei–Kendall and §7.4 Ratings Percentage Index (RPI) -/

section WeiKendallAndRPI

variable {ι : Type*} [Fintype ι]

/-- `k`-th Wei–Kendall iterate `C ^ k *ᵥ 1` (`Bradley-Terry.tex:887`). -/
noncomputable def weiKendallIter [DecidableEq ι] (C : Matrix ι ι ℝ) (k : ℕ) : ι → ℝ :=
  (C ^ k) *ᵥ (fun _ ↦ 1)

/-- Definitional equality for `weiKendallIter`. -/
theorem weiKendallIter_def [DecidableEq ι] (C : Matrix ι ι ℝ) (k : ℕ) :
    weiKendallIter C k = (C ^ k) *ᵥ (fun _ ↦ 1) := by
  rfl

/-- Base iterate `weiKendallIter C 0 = 1`. -/
@[simp, grind =]
theorem weiKendallIter_zero [DecidableEq ι] (C : Matrix ι ι ℝ) :
    weiKendallIter C 0 = fun _ ↦ 1 := by
  simp [weiKendallIter_def]

/-- Recurrence `weiKendallIter C (k + 1) = C *ᵥ weiKendallIter C k`. -/
@[simp, grind =]
theorem weiKendallIter_succ [DecidableEq ι] (C : Matrix ι ι ℝ) (k : ℕ) :
    weiKendallIter C (k + 1) = C *ᵥ weiKendallIter C k := by
  rw [weiKendallIter_def, pow_succ', ← Matrix.mulVec_mulVec, weiKendallIter_def]

/-- First iterate `weiKendallIter C 1 = rowWins C`. -/
theorem weiKendallIter_one [DecidableEq ι] (C : Matrix ι ι ℝ) :
    weiKendallIter C 1 = rowWins C := by
  rw [weiKendallIter_def, pow_one]
  ext i
  simp [rowWins_def, Matrix.mulVec, dotProduct]

/-- **Wei–Kendall Perron–Frobenius limit theorem**: for any primitive matrix `C` on a nonempty
finite index type, the normalized iterates `(perronRoot C)⁻¹ ^ k • weiKendallIter C k` converge
to the strictly positive right Perron eigenvector `hC.isIrreducible.perronProjection *ᵥ 1`. -/
theorem tendsto_weiKendall_of_isPrimitive [Nonempty ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsPrimitive) :
    Tendsto (fun k ↦ (Matrix.perronRoot C)⁻¹ ^ k • weiKendallIter C k) atTop
      (𝓝 (hC.isIrreducible.perronProjection *ᵥ (fun _ ↦ 1))) := by
  have hcont : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ (fun _ ↦ 1) := by
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct, mul_one]
    have hsum_cont : ∀ s : Finset ι, Continuous fun M : Matrix ι ι ℝ ↦ ∑ j ∈ s, M i j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have ha_cont : Continuous fun M : Matrix ι ι ℝ ↦ M i a :=
          (continuous_apply a).comp (continuous_apply i)
        exact ha_cont.add ih
    exact hsum_cont Finset.univ
  have hlim := (hcont.tendsto _).comp hC.tendsto_pow_perronRoot_inv_smul
  refine hlim.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [weiKendallIter_def, smul_pow, Matrix.smul_mulVec]

/-- For an irreducible matrix `C` on a nonempty finite index type,
`hC.perronProjection *ᵥ 1` is strictly positive. -/
theorem perronProjection_mulVec_one_pos [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : C.IsIrreducible) (i : ι) :
    0 < (hC.perronProjection *ᵥ (fun _ ↦ 1)) i := by
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact Finset.sum_pos (fun j _ ↦ hC.perronProjection_pos i j) Finset.univ_nonempty

/-- `hC.perronProjection *ᵥ 1` is a right eigenvector of `C` with eigenvalue `perronRoot C`. -/
theorem mulVec_perronProjection_mulVec_one [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : C.IsIrreducible) :
    C *ᵥ (hC.perronProjection *ᵥ (fun _ ↦ 1)) =
      Matrix.perronRoot C • (hC.perronProjection *ᵥ (fun _ ↦ 1)) := by
  classical
  rw [Matrix.mulVec_mulVec, hC.mul_perronProjection, Matrix.smul_mulVec]

/-- For a primitive matrix `C`, `scroogeMatrix C` is primitive. -/
theorem isPrimitive_scroogeMatrix [Nontrivial ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : C.IsPrimitive) :
    (scroogeMatrix C).IsPrimitive := by
  have hd : ∀ i, 0 < colLosses C i := colLosses_pos_of_isIrreducible hC.isIrreducible
  have hCnn : ∀ i j, 0 ≤ C i j := hC.nonneg
  have hnn : ∀ i j, 0 ≤ scroogeMatrix C i j := fun i j ↦
    div_nonneg (hCnn i j) (hd i).le
  obtain ⟨_, k, hk0, hpos⟩ := hC
  have hpow : ∀ m : ℕ, ∀ i j, 0 < (C ^ m) i j → 0 < (scroogeMatrix C ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j hij
      simpa using hij
    | succ m ih =>
      intro i j hij
      rw [pow_succ', Matrix.mul_apply] at hij
      obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦
        mul_nonneg (hCnn i l) (Matrix.pow_apply_nonneg hCnn m l j)).mp hij
      have hil : 0 < C i l := lt_of_le_of_ne (hCnn i l) fun h0 ↦ by
        rw [← h0, zero_mul] at hl
        exact lt_irrefl _ hl
      have hlj : 0 < (C ^ m) l j := lt_of_le_of_ne (Matrix.pow_apply_nonneg hCnn m l j)
        fun h0 ↦ by
          rw [← h0, mul_zero] at hl
          exact lt_irrefl _ hl
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_pos' (fun r _ ↦
        mul_nonneg (hnn i r) (Matrix.pow_apply_nonneg hnn m r j)) ⟨l, Finset.mem_univ l, ?_⟩
      exact mul_pos (div_pos hil (hd i)) (ih l j hlj)
  exact ⟨hnn, k, hk0, fun i j ↦ hpow k i j (hpos i j)⟩

/-- For any irreducible matrix `C` on a nonempty finite index type, `scroogeMatrix C` has
Perron root `1`. -/
theorem perronRoot_scroogeMatrix_eq_one [Nonempty ι] [Nontrivial ι]
    {C : Matrix ι ι ℝ} (hC : C.IsIrreducible) :
    Matrix.perronRoot (scroogeMatrix C) = 1 := by
  classical
  have hd : ∀ i, 0 < colLosses C i := colLosses_pos_of_isIrreducible hC
  have hPStoch : IsStochasticMatrix (pageRankColMatrix C)ᵀ :=
    isStochasticMatrix_pageRankColMatrix_transpose hC.nonneg hd
  have hPIrr : (pageRankColMatrix C)ᵀ.IsIrreducible :=
    isIrreducible_pageRankColMatrix_transpose hC
  have hP1 : (pageRankColMatrix C)ᵀ *ᵥ (fun _ ↦ 1) = (1 : ℝ) • (fun _ ↦ 1) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    exact hPStoch.row_sum i
  have hrootP : Matrix.perronRoot (pageRankColMatrix C)ᵀ = 1 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hPIrr zero_le_one (fun _ ↦ zero_lt_one) hP1
  obtain ⟨r, _, hr_eq, _, w, _, hw, _, hAw, _⟩ := hPIrr.exists_normalized_perron_eigenvectors
  rw [Matrix.transpose_transpose] at hAw
  have hAw1 : pageRankColMatrix C *ᵥ w = w := by
    simpa [hr_eq, hrootP] using hAw
  have hSu : scroogeMatrix C *ᵥ (fun i ↦ w i / colLosses C i) =
      (1 : ℝ) • (fun i ↦ w i / colLosses C i) := by
    rw [one_smul]
    exact (scrooge_pageRank_equiv hd w).mp hAw1
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_scroogeMatrix hC) zero_le_one
    (fun i ↦ div_pos (hw i) (hd i)) hSu

/-- **Wei–Kendall Scroogefactor limit theorem**: for a primitive competition matrix `C`,
`weiKendallIter (scroogeMatrix C) k` converges without rescaling to a strictly positive fixed
point of `scroogeMatrix C`, which is a positive scalar multiple of `a` whenever
`C = Matrix.diagonal a * S` is quasi-symmetric. -/
theorem tendsto_weiKendall_scroogeMatrix_of_isPrimitive [Nonempty ι] [Nontrivial ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsPrimitive) :
    let v := (isPrimitive_scroogeMatrix hC).isIrreducible.perronProjection *ᵥ (fun _ ↦ 1)
    Tendsto (fun k ↦ weiKendallIter (scroogeMatrix C) k) atTop (𝓝 v) ∧
      (∀ i, 0 < v i) ∧ scroogeMatrix C *ᵥ v = v ∧
      (∀ {a : ι → ℝ} {S : Matrix ι ι ℝ},
        (∀ i, 0 < a i) → Sᵀ = S → C = Matrix.diagonal a * S → ∃ c : ℝ, 0 < c ∧ v = c • a) := by
  intro v
  have hSPrim := isPrimitive_scroogeMatrix hC
  have hSIrr := hSPrim.isIrreducible
  have hroot : Matrix.perronRoot (scroogeMatrix C) = 1 :=
    perronRoot_scroogeMatrix_eq_one hC.isIrreducible
  have hlim : Tendsto (fun k ↦ weiKendallIter (scroogeMatrix C) k) atTop (𝓝 v) := by
    have h0 := tendsto_weiKendall_of_isPrimitive hSPrim
    simpa [hroot] using h0
  have hv_pos : ∀ i, 0 < v i := perronProjection_mulVec_one_pos hSIrr
  have hv_eig : scroogeMatrix C *ᵥ v = v := by
    have h0 := mulVec_perronProjection_mulVec_one hSIrr
    rwa [hroot, one_smul] at h0
  refine ⟨hlim, hv_pos, hv_eig, fun {a S} ha hS hCa ↦ ?_⟩
  have hd : ∀ i, 0 < colLosses C i := colLosses_pos_of_isIrreducible hC.isIrreducible
  have ha_eig : scroogeMatrix C *ᵥ a = (1 : ℝ) • a := by
    rw [one_smul]
    exact scrooge_consistent_of_quasiSymmetric hS hCa hd
  have hv_eig1 : scroogeMatrix C *ᵥ v = (1 : ℝ) • v := by
    rw [one_smul]
    exact hv_eig
  have hv_ne : v ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact fun h0 ↦ (hv_pos i₀).ne' (congrFun h0 i₀)
  exact hSIrr.exists_pos_eq_smul_of_mulVec_eq_smul ha ha_eig
    (fun i ↦ (hv_pos i).le) hv_ne hv_eig1

/-- Match proportion matrix `M̂` with `(i, j)`-entry `matchMatrix C i j / totalMatches C i`
(`Bradley-Terry.tex:915`). -/
noncomputable def matchPropMatrix (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ matchMatrix C i j / totalMatches C i

/-- Definitional equality for `matchPropMatrix`. -/
theorem matchPropMatrix_def (C : Matrix ι ι ℝ) :
    matchPropMatrix C = Matrix.of fun i j ↦ matchMatrix C i j / totalMatches C i := by
  rfl

/-- Entrywise evaluation of `matchPropMatrix`. -/
@[simp, grind =]
theorem matchPropMatrix_apply (C : Matrix ι ι ℝ) (i j : ι) :
    matchPropMatrix C i j = matchMatrix C i j / totalMatches C i := by
  rfl

/-- Win percentage vector `x` with `i`-th entry `rowWins C i / totalMatches C i`
(`Bradley-Terry.tex:915`). -/
noncomputable def winPctVec (C : Matrix ι ι ℝ) (i : ι) : ℝ :=
  rowWins C i / totalMatches C i

/-- Definitional equality for `winPctVec`. -/
theorem winPctVec_def (C : Matrix ι ι ℝ) (i : ι) :
    winPctVec C i = rowWins C i / totalMatches C i := by
  rfl

/-- Entrywise evaluation of `winPctVec`. -/
@[simp, grind =]
theorem winPctVec_apply (C : Matrix ι ι ℝ) (i : ι) :
    winPctVec C i = rowWins C i / totalMatches C i := by
  rfl

/-- Ratings Percentage Index (RPI) vector `0.25 * x + 0.5 * M̂ x + 0.25 * M̂^2 x`
(`Bradley-Terry.tex:916`). -/
noncomputable def rpiVec [DecidableEq ι] (C : Matrix ι ι ℝ) : ι → ℝ :=
  (0.25 : ℝ) • winPctVec C + (0.5 : ℝ) • (matchPropMatrix C *ᵥ winPctVec C) +
    (0.25 : ℝ) • ((matchPropMatrix C ^ 2) *ᵥ winPctVec C)

/-- Definitional equality for `rpiVec`. -/
theorem rpiVec_def [DecidableEq ι] (C : Matrix ι ι ℝ) :
    rpiVec C = (0.25 : ℝ) • winPctVec C + (0.5 : ℝ) • (matchPropMatrix C *ᵥ winPctVec C) +
      (0.25 : ℝ) • ((matchPropMatrix C ^ 2) *ᵥ winPctVec C) := by
  rfl

/-- `r`-step Cesàro average of Scroogefactor iterates `(1 / r) ∑_{k=1}^r Ĉ^k 1`
(`Bradley-Terry.tex:931`). -/
noncomputable def cesaroScroogeAvg [DecidableEq ι] (C : Matrix ι ι ℝ) (r : ℕ) : ι → ℝ :=
  (r : ℝ)⁻¹ • ∑ k ∈ Finset.range r, (scroogeMatrix C ^ (k + 1)) *ᵥ (fun _ ↦ 1)

/-- Definitional equality for `cesaroScroogeAvg`. -/
theorem cesaroScroogeAvg_def [DecidableEq ι] (C : Matrix ι ι ℝ) (r : ℕ) :
    cesaroScroogeAvg C r =
      (r : ℝ)⁻¹ • ∑ k ∈ Finset.range r, (scroogeMatrix C ^ (k + 1)) *ᵥ (fun _ ↦ 1) := by
  rfl

/-- For `r = 1`, `cesaroScroogeAvg C 1 = scroogeMatrix C *ᵥ 1` (`α_1 = Ĉ e`). -/
theorem cesaroScroogeAvg_one [DecidableEq ι] (C : Matrix ι ι ℝ) :
    cesaroScroogeAvg C 1 = scroogeMatrix C *ᵥ (fun _ ↦ 1) := by
  simp [cesaroScroogeAvg_def]

/-- For `r = 3`, `cesaroScroogeAvg C 3 = (3⁻¹ : ℝ) • ((Ĉ^3 + Ĉ^2 + Ĉ) *ᵥ 1)`
(`Bradley-Terry.tex:927`). -/
theorem cesaroScroogeAvg_three [DecidableEq ι] (C : Matrix ι ι ℝ) :
    cesaroScroogeAvg C 3 =
      (3⁻¹ : ℝ) • ((scroogeMatrix C ^ 3 + scroogeMatrix C ^ 2 + scroogeMatrix C) *ᵥ
        (fun _ ↦ 1)) := by
  rw [cesaroScroogeAvg_def]
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one]
  rw [Matrix.add_mulVec, Matrix.add_mulVec]
  abel

/-- **General irreducible Cesàro convergence for Scroogefactor**: for ANY irreducible
competition matrix `C` (even periodic ones), `cesaroScroogeAvg C r` converges as `r → ∞` to a
strictly positive right eigenvector `v` of `scroogeMatrix C` with eigenvalue `1`, which is a
positive scalar multiple of `a` whenever `C = Matrix.diagonal a * S` is quasi-symmetric. -/
theorem tendsto_cesaroScroogeAvg_of_isIrreducible [Nonempty ι] [Nontrivial ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsIrreducible) :
    ∃ v : ι → ℝ,
      Tendsto (fun r ↦ cesaroScroogeAvg C r) atTop (𝓝 v) ∧
      (∀ i, 0 < v i) ∧ scroogeMatrix C *ᵥ v = v ∧
      (∀ {a : ι → ℝ} {S : Matrix ι ι ℝ},
        (∀ i, 0 < a i) → Sᵀ = S → C = Matrix.diagonal a * S → ∃ c : ℝ, 0 < c ∧ v = c • a) := by
  have hd : ∀ i, 0 < colLosses C i := colLosses_pos_of_isIrreducible hC
  let P : Matrix ι ι ℝ := (pageRankColMatrix C)ᵀ
  have hPStoch : IsStochasticMatrix P :=
    isStochasticMatrix_pageRankColMatrix_transpose hC.nonneg hd
  have hPIrr : P.IsIrreducible := isIrreducible_pageRankColMatrix_transpose hC
  have hPUni : P.IsUnichain := hPIrr.isUnichain hPStoch
  let totLoss : ℝ := ∑ j, colLosses C j
  have htotLoss_pos : 0 < totLoss :=
    Finset.sum_pos (fun j _ ↦ hd j) Finset.univ_nonempty
  let v : ι → ℝ := fun i ↦ (totLoss * (colLosses C i)⁻¹) * hPUni.stationary i
  have hv_pos : ∀ i, 0 < v i := by
    intro i
    have hmem : i ∈ hPUni.uniqueClosedClass := by
      rw [hPIrr.uniqueClosedClass_eq_univ hPUni]
      exact Set.mem_univ i
    have hst : 0 < hPUni.stationary i :=
      (hPUni.stationary_pos_iff_mem_uniqueClosedClass i).mpr hmem
    exact mul_pos (mul_pos htotLoss_pos (inv_pos.mpr (hd i))) hst
  have hPR_stat : pageRankColMatrix C *ᵥ hPUni.stationary = hPUni.stationary := by
    have hst := hPUni.isStationaryMeasure_stationary
    rw [isStationaryMeasure_iff] at hst
    ext i
    have hi := congrFun hst i
    simp only [P, Matrix.transpose_apply, pageRankColMatrix_apply, Matrix.vecMul,
      Matrix.mulVec, dotProduct] at hi ⊢
    simpa only [mul_comm] using hi
  have hsc_stat : scroogeMatrix C *ᵥ (fun i ↦ hPUni.stationary i / colLosses C i) =
      fun i ↦ hPUni.stationary i / colLosses C i :=
    (scrooge_pageRank_equiv hd hPUni.stationary).mp hPR_stat
  have hv_eig : scroogeMatrix C *ᵥ v = v := by
    have hv_eq : v = totLoss • fun i ↦ hPUni.stationary i / colLosses C i := by
      ext i
      simp only [v, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hv_eq, Matrix.mulVec_smul, hsc_stat]
  have hpow_rel (m : ℕ) (i : ι) :
      ((scroogeMatrix C ^ m) *ᵥ (fun _ ↦ 1)) i =
        (colLosses C i)⁻¹ * ∑ j, colLosses C j * (P ^ m) j i := by
    have hinter := congrFun₂ (lossDiagMatrix_mul_scroogeMatrix_pow (fun x ↦ (hd x).ne') m)
    have hsum : colLosses C i * ((scroogeMatrix C ^ m) *ᵥ (fun _ ↦ 1)) i =
        ∑ j, colLosses C j * (P ^ m) j i := by
      simp only [Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := hinter i j
      simp only [lossDiagMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hPpow : (pageRankColMatrix C ^ m) i j = (P ^ m) j i := by
        simp only [P, ← Matrix.transpose_pow, Matrix.transpose_apply]
      rw [hij, hPpow, mul_comm]
    rw [← hsum, inv_mul_cancel_left₀ (hd i).ne']
  have hshift (j i : ι) :
      Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹ * ∑ k ∈ Finset.range r, (P ^ (k + 1)) j i)
        atTop (𝓝 (hPUni.stationary i)) := by
    have hces := hPUni.tendsto_cesaro_pow j i
    have hdiff : Tendsto (fun r : ℕ ↦
        (r : ℝ)⁻¹ * ∑ k ∈ Finset.range r, (P ^ (k + 1)) j i -
          (1 / (r : ℝ)) * ∑ k ∈ Finset.range r, (P ^ k) j i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun r ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      by_cases hr : r = 0
      · simp [hr]
      · have hsum : ∑ k ∈ Finset.range r, (P ^ (k + 1)) j i -
            ∑ k ∈ Finset.range r, (P ^ k) j i =
            (P ^ r) j i - (1 : Matrix ι ι ℝ) j i := by
          have h1 := Finset.sum_range_succ (fun k ↦ (P ^ k) j i) r
          have h2 := Finset.sum_range_succ' (fun k ↦ (P ^ k) j i) r
          rw [pow_zero] at h2
          linarith
        rw [one_div, ← mul_sub, hsum, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity), inv_eq_one_div, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg r)
        have hPpow := hPStoch.pow r
        have h1 : 0 ≤ (P ^ r) j i := hPpow.nonneg j i
        have h2 : (P ^ r) j i ≤ 1 := by
          calc (P ^ r) j i ≤ ∑ l, (P ^ r) j l :=
                Finset.single_le_sum (fun l _ ↦ hPpow.nonneg j l) (Finset.mem_univ i)
            _ = 1 := hPpow.row_sum j
        have h3 : 0 ≤ (1 : Matrix ι ι ℝ) j i := by
          by_cases hji : j = i <;> simp [hji, Matrix.one_apply]
        have h4 : (1 : Matrix ι ι ℝ) j i ≤ 1 := by
          by_cases hji : j = i <;> simp [hji, Matrix.one_apply]
        rw [abs_sub_le_iff]
        constructor <;> linarith
    simpa using hdiff.add hces
  have hlim : Tendsto (fun r ↦ cesaroScroogeAvg C r) atTop (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro i
    have hid (r : ℕ) : cesaroScroogeAvg C r i =
        (colLosses C i)⁻¹ * ∑ j, colLosses C j *
          ((r : ℝ)⁻¹ * ∑ k ∈ Finset.range r, (P ^ (k + 1)) j i) := by
      simp only [cesaroScroogeAvg_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        hpow_rel, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [← mul_assoc]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hid]
    have hsum_lim := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
      (tendsto_const_nhds (x := colLosses C j)).mul (hshift j i)
    have hmul_lim := (tendsto_const_nhds (x := (colLosses C i)⁻¹)).mul hsum_lim
    refine hmul_lim.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq ?_
    simp only [v, totLoss, ← Finset.sum_mul]
    exact congrArg 𝓝 (by ring)
  refine ⟨v, hlim, hv_pos, hv_eig, fun {a S} ha hS hCa ↦ ?_⟩
  have ha_eig : scroogeMatrix C *ᵥ a = (1 : ℝ) • a := by
    rw [one_smul]
    exact scrooge_consistent_of_quasiSymmetric hS hCa hd
  have hv_eig1 : scroogeMatrix C *ᵥ v = (1 : ℝ) • v := by
    rw [one_smul]
    exact hv_eig
  have hv_ne : v ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact fun h0 ↦ (hv_pos i₀).ne' (congrFun h0 i₀)
  exact (isIrreducible_scroogeMatrix hC).exists_pos_eq_smul_of_mulVec_eq_smul
    ha ha_eig (fun i ↦ (hv_pos i).le) hv_ne hv_eig1

/-- Periodic irreducible quasi-symmetric competition matrix `[[0, 1], [2, 0]]` on `Fin 2`
demonstrating that non-averaged Wei–Kendall Scroogefactor iterates oscillate while their
Cesàro averages converge to `![3 / 4, 3 / 2]`. -/
noncomputable def periodicIrrCounterexample : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![2, 0]]

/-- Definitional equality for `periodicIrrCounterexample`. -/
theorem periodicIrrCounterexample_def :
    periodicIrrCounterexample = Matrix.of ![![0, 1], ![2, 0]] := by
  rfl

/-- `periodicIrrCounterexample` is a competition matrix. -/
theorem isCompetitionMatrix_periodicIrrCounterexample :
    IsCompetitionMatrix periodicIrrCounterexample := by
  rw [isCompetitionMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> first | (fin_cases j <;> norm_num [periodicIrrCounterexample_def]) |
      norm_num [periodicIrrCounterexample_def]

/-- `periodicIrrCounterexample` is irreducible. -/
theorem isIrreducible_periodicIrrCounterexample :
    periodicIrrCounterexample.IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ periodicIrrCounterexample i j :=
    isCompetitionMatrix_periodicIrrCounterexample.nonneg
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by omega, by norm_num [periodicIrrCounterexample_def, sq, Matrix.mul_apply,
      Fin.sum_univ_two]⟩
  · exact ⟨1, le_rfl, by norm_num [periodicIrrCounterexample_def]⟩
  · exact ⟨1, le_rfl, by norm_num [periodicIrrCounterexample_def]⟩
  · exact ⟨2, by omega, by norm_num [periodicIrrCounterexample_def, sq, Matrix.mul_apply,
      Fin.sum_univ_two]⟩

/-- `periodicIrrCounterexample` is quasi-symmetric with Bradley–Terry strengths `![1, 2]`. -/
theorem isQuasiSymmetric_periodicIrrCounterexample :
    IsQuasiSymmetric periodicIrrCounterexample := by
  refine ⟨![1, 2], Matrix.of ![![0, 1], ![1, 0]], fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [periodicIrrCounterexample_def, Matrix.diagonal_mul]

/-- `periodicIrrCounterexample` is NOT primitive (`C ^ (2 * m)` has zero off-diagonal entries and
`C ^ (2 * m + 1)` has zero diagonal entries). -/
theorem not_isPrimitive_periodicIrrCounterexample :
    ¬ periodicIrrCounterexample.IsPrimitive := by
  have hpow : ∀ m : ℕ,
      (periodicIrrCounterexample ^ (2 * m)) 0 1 = 0 ∧
      (periodicIrrCounterexample ^ (2 * m + 1)) 0 0 = 0 := by
    intro m
    induction m with
    | zero => simp [periodicIrrCounterexample_def]
    | succ m ih =>
      have hsq : periodicIrrCounterexample * periodicIrrCounterexample =
          Matrix.of ![![2, 0], ![0, 2]] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [periodicIrrCounterexample_def, Matrix.mul_apply, Fin.sum_univ_two]
      have heven : (periodicIrrCounterexample ^ (2 * (m + 1))) 0 1 = 0 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, Matrix.mul_apply,
          Fin.sum_univ_two, ih.2]
        norm_num [periodicIrrCounterexample_def]
      refine ⟨heven, ?_⟩
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, sq, hsq, Matrix.mul_apply,
        Fin.sum_univ_two, ih.2]
      norm_num
  rintro ⟨_, k, _, hk⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · linarith [hk 0 1, (hpow m).1]
  · linarith [hk 0 0, (hpow m).2]

private lemma scrooge_periodicIrrCounterexample_eq :
    scroogeMatrix periodicIrrCounterexample = Matrix.of ![![0, 1 / 2], ![2, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scroogeMatrix_apply, colLosses_def, periodicIrrCounterexample_def,
      Fin.sum_univ_two]

private lemma weiKendall_scrooge_periodic_even_odd (m : ℕ) :
    weiKendallIter (scroogeMatrix periodicIrrCounterexample) (2 * m) = ![1, 1] ∧
    weiKendallIter (scroogeMatrix periodicIrrCounterexample) (2 * m + 1) = ![1 / 2, 2] := by
  have h0 : weiKendallIter (scroogeMatrix periodicIrrCounterexample) 0 = ![1, 1] := by
    ext i
    fin_cases i <;> simp
  have h1 : weiKendallIter (scroogeMatrix periodicIrrCounterexample) 1 = ![1 / 2, 2] := by
    ext i
    rw [weiKendallIter_succ, weiKendallIter_zero, scrooge_periodicIrrCounterexample_eq]
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  induction m with
  | zero => exact ⟨h0, h1⟩
  | succ m ih =>
    have heven :
        weiKendallIter (scroogeMatrix periodicIrrCounterexample) (2 * (m + 1)) = ![1, 1] := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, weiKendallIter_succ, ih.2,
        scrooge_periodicIrrCounterexample_eq]
      ext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨heven, ?_⟩
    rw [weiKendallIter_succ, heven, scrooge_periodicIrrCounterexample_eq]
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Erratum 1 witness (non-convergence of non-averaged iterates)**: for
`periodicIrrCounterexample`, `weiKendallIter (scroogeMatrix C) k` oscillates between `![1, 1]`
and `![1 / 2, 2]` and does not converge. -/
theorem not_tendsto_weiKendall_scrooge_periodicIrrCounterexample :
    ¬ ∃ L : Fin 2 → ℝ,
      Tendsto (fun k ↦ weiKendallIter (scroogeMatrix periodicIrrCounterexample) k) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h0 : Tendsto (fun k ↦ weiKendallIter (scroogeMatrix periodicIrrCounterexample) k 0)
      atTop (𝓝 (L 0)) :=
    ((continuous_apply 0).tendsto L).comp hL
  have heven_atTop : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m (by omega)) tendsto_id
  have hodd_atTop : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp only [id]; omega) tendsto_id
  have heven : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (L 0)) := by
    refine (h0.comp heven_atTop).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [(weiKendall_scrooge_periodic_even_odd m).1]
    simp
  have hodd : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (L 0)) := by
    refine (h0.comp hodd_atTop).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [(weiKendall_scrooge_periodic_even_odd m).2]
    simp
  have h1 := tendsto_nhds_unique tendsto_const_nhds heven
  have h2 := tendsto_nhds_unique tendsto_const_nhds hodd
  linarith

/-- **Erratum 1 witness (Cesàro convergence to `![3 / 4, 3 / 2]`)**: the Cesàro average
`cesaroScroogeAvg periodicIrrCounterexample r` converges to `![3 / 4, 3 / 2]`. -/
theorem tendsto_cesaroScroogeAvg_periodicIrrCounterexample :
    Tendsto (fun r ↦ cesaroScroogeAvg periodicIrrCounterexample r) atTop (𝓝 ![3 / 4, 3 / 2]) := by
  have hsum : ∀ r : ℕ,
      (∑ k ∈ Finset.range r, weiKendallIter (scroogeMatrix periodicIrrCounterexample) (k + 1)) 0 =
        (3 / 4 : ℝ) * r + (if Odd r then -1 / 4 else 0) ∧
      (∑ k ∈ Finset.range r, weiKendallIter (scroogeMatrix periodicIrrCounterexample) (k + 1)) 1 =
        (3 / 2 : ℝ) * r + (if Odd r then 1 / 2 else 0) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      by_cases hr : Odd r
      · have hnot : ¬ Odd (r + 1) := Nat.not_odd_iff_even.mpr hr.add_one
        obtain ⟨m, hm⟩ := hr.add_one
        have hterm : weiKendallIter (scroogeMatrix periodicIrrCounterexample) (r + 1) =
            ![1, 1] := by
          rw [hm, ← two_mul]
          exact (weiKendall_scrooge_periodic_even_odd m).1
        simp only [Pi.add_apply, hr, hnot, ↓reduceIte, hterm, Matrix.cons_val_zero,
          Matrix.cons_val_one] at ih ⊢
        rw [Nat.cast_add, Nat.cast_one]
        constructor <;> linarith
      · have hodd : Odd (r + 1) := (Nat.not_odd_iff_even.mp hr).add_one
        obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hr
        have hterm : weiKendallIter (scroogeMatrix periodicIrrCounterexample) (r + 1) =
            ![1 / 2, 2] := by
          rw [hm, ← two_mul]
          exact (weiKendall_scrooge_periodic_even_odd m).2
        simp only [Pi.add_apply, hr, hodd, ↓reduceIte, hterm, Matrix.cons_val_zero,
          Matrix.cons_val_one] at ih ⊢
        rw [Nat.cast_add, Nat.cast_one]
        constructor <;> linarith
  rw [tendsto_pi_nhds]
  intro i
  have hcoord : ∀ᶠ r : ℕ in atTop, cesaroScroogeAvg periodicIrrCounterexample r i =
      (![3 / 4, 3 / 2] : Fin 2 → ℝ) i +
        (r : ℝ)⁻¹ * (if i = 0 then (if Odd r then -1 / 4 else 0)
          else (if Odd r then 1 / 2 else 0)) := by
    filter_upwards [eventually_ne_atTop 0] with r hr
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    simp only [cesaroScroogeAvg_def, Pi.smul_apply, smul_eq_mul, ← weiKendallIter_def]
    fin_cases i
    · have h0 := (hsum r).1
      change (r : ℝ)⁻¹ *
          (∑ k ∈ Finset.range r,
            weiKendallIter (scroogeMatrix periodicIrrCounterexample) (k + 1)) 0 =
        (3 / 4 : ℝ) + (r : ℝ)⁻¹ * (if Odd r then -1 / 4 else 0)
      rw [h0]
      field_simp [hr']
    · have h1 := (hsum r).2
      change (r : ℝ)⁻¹ *
          (∑ k ∈ Finset.range r,
            weiKendallIter (scroogeMatrix periodicIrrCounterexample) (k + 1)) 1 =
        (3 / 2 : ℝ) + (r : ℝ)⁻¹ * (if Odd r then 1 / 2 else 0)
      rw [h1]
      field_simp [hr']
  have hrem : Tendsto (fun r : ℕ ↦
      (r : ℝ)⁻¹ * (if i = 0 then (if Odd r then -1 / 4 else 0)
        else (if Odd r then 1 / 2 else 0))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun r ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), inv_eq_one_div,
      one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg r)
    fin_cases i <;> split_ifs <;> norm_num
  have h0 : Tendsto (fun _ : ℕ ↦ (![3 / 4, 3 / 2] : Fin 2 → ℝ) i) atTop
      (𝓝 ((![3 / 4, 3 / 2] : Fin 2 → ℝ) i)) := tendsto_const_nhds
  simpa only [add_zero] using (h0.add hrem).congr' (hcoord.mono fun _ h ↦ h.symm)

end WeiKendallAndRPI

/-! ### §7.5 "Winner stays on" — Barker's algorithm -/

section BarkerWinnerStaysOn

variable {ι : Type*}

/-- Barker-biased pairwise win probability `p_{ij} = (π_i φ_{ij}) / (π_i φ_{ij} + π_j φ_{ji})`
(`Bradley-Terry.tex:979`). -/
noncomputable def barkerWinProb (π : ι → ℝ) (φ : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  (π i * φ i j) / (π i * φ i j + π j * φ j i)

/-- Definitional equality for `barkerWinProb`. -/
theorem barkerWinProb_def (π : ι → ℝ) (φ : Matrix ι ι ℝ) (i j : ι) :
    barkerWinProb π φ i j = (π i * φ i j) / (π i * φ i j + π j * φ j i) := by
  rfl

/-- Nonnegativity of `barkerWinProb`. -/
theorem barkerWinProb_nonneg {π : ι → ℝ} {φ : Matrix ι ι ℝ} {i j : ι}
    (hπi : 0 ≤ π i) (hπj : 0 ≤ π j) (hφij : 0 ≤ φ i j) (hφji : 0 ≤ φ j i) :
    0 ≤ barkerWinProb π φ i j :=
  div_nonneg (mul_nonneg hπi hφij) (add_nonneg (mul_nonneg hπi hφij) (mul_nonneg hπj hφji))

/-- Upper bound `barkerWinProb π φ i j ≤ 1`. -/
theorem barkerWinProb_le_one {π : ι → ℝ} {φ : Matrix ι ι ℝ} {i j : ι}
    (hπi : 0 ≤ π i) (hπj : 0 ≤ π j) (hφij : 0 ≤ φ i j) (hφji : 0 ≤ φ j i) :
    barkerWinProb π φ i j ≤ 1 := by
  rw [barkerWinProb_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (mul_nonneg hπj hφji))
    (add_nonneg (mul_nonneg hπi hφij) (mul_nonneg hπj hφji))

/-- When the opponent proposal matrix `φ` is symmetric with `φ i j ≠ 0`, `barkerWinProb π φ i j`
reduces to the standard Bradley–Terry probability `btProb π i j` (`Bradley-Terry.tex:986`). -/
theorem barkerWinProb_of_symm {π : ι → ℝ} {φ : Matrix ι ι ℝ} {i j : ι}
    (hφ : φᵀ = φ) (hij : φ i j ≠ 0) :
    barkerWinProb π φ i j = btProb π i j := by
  have hsym : φ j i = φ i j := by
    have h := congrFun (congrFun hφ i) j
    simpa [Matrix.transpose_apply] using h
  rw [barkerWinProb_def, btProb_def, hsym, ← add_mul, mul_div_mul_right _ _ hij]

/-- Reversibility algebra for Barker's transition weight `π i * (φ i j * barkerWinProb π φ j i)`. -/
private lemma barker_detailed_balance_offDiag {π : ι → ℝ} {φ : Matrix ι ι ℝ} {i j : ι}
    (hπi : 0 < π i) (hπj : 0 < π j) (hφij : 0 ≤ φ i j) (hφji : 0 ≤ φ j i) :
    π i * (φ i j * barkerWinProb π φ j i) = π j * (φ j i * barkerWinProb π φ i j) := by
  rw [barkerWinProb_def, barkerWinProb_def]
  by_cases hsum : π i * φ i j + π j * φ j i = 0
  · have h1 : π i * φ i j = 0 := by
      linarith [mul_nonneg hπi.le hφij, mul_nonneg hπj.le hφji]
    have h2 : π j * φ j i = 0 := by linarith
    have hφ1 : φ i j = 0 := (mul_eq_zero.mp h1).resolve_left hπi.ne'
    have hφ2 : φ j i = 0 := (mul_eq_zero.mp h2).resolve_left hπj.ne'
    simp [hφ1, hφ2]
  · have hsum' : π j * φ j i + π i * φ i j ≠ 0 := by rwa [add_comm]
    rw [add_comm (π j * φ j i) (π i * φ i j)]
    field_simp [hsum]

section ChampionChain

variable [Fintype ι] [DecidableEq ι]

/-- Markov transition matrix of the "winner stays on" champion chain under opponent proposal
matrix `φ` and Barker win probabilities `barkerWinProb π φ`: for `i ≠ j`, transition `i → j`
occurs when `j` is proposed (`φ i j`) and `j` beats `i` (`barkerWinProb π φ j i`). -/
noncomputable def barkerChampionMatrix (π : ι → ℝ) (φ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ Finset.univ.erase i, φ i k * barkerWinProb π φ k i
    else φ i j * barkerWinProb π φ j i

/-- Definitional equality for `barkerChampionMatrix`. -/
theorem barkerChampionMatrix_def (π : ι → ℝ) (φ : Matrix ι ι ℝ) :
    barkerChampionMatrix π φ =
      Matrix.of fun i j ↦
        if i = j then 1 - ∑ k ∈ Finset.univ.erase i, φ i k * barkerWinProb π φ k i
        else φ i j * barkerWinProb π φ j i := by
  rfl

/-- Off-diagonal entry of `barkerChampionMatrix`. -/
@[simp, grind =]
theorem barkerChampionMatrix_apply_of_ne (π : ι → ℝ) (φ : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    barkerChampionMatrix π φ i j = φ i j * barkerWinProb π φ j i := by
  simp [barkerChampionMatrix_def, hij]

/-- Diagonal entry of `barkerChampionMatrix`. -/
@[simp, grind =]
theorem barkerChampionMatrix_apply_self (π : ι → ℝ) (φ : Matrix ι ι ℝ) (i : ι) :
    barkerChampionMatrix π φ i i =
      1 - ∑ k ∈ Finset.univ.erase i, φ i k * barkerWinProb π φ k i := by
  simp [barkerChampionMatrix_def]

/-- `barkerChampionMatrix π φ` is row-stochastic whenever `π > 0` and `φ` is row-stochastic. -/
theorem isStochasticMatrix_barkerChampionMatrix {π : ι → ℝ} {φ : Matrix ι ι ℝ}
    (hπ : ∀ i, 0 < π i) (hφ : IsStochasticMatrix φ) :
    IsStochasticMatrix (barkerChampionMatrix π φ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [barkerChampionMatrix_apply_self, sub_nonneg]
      calc ∑ k ∈ Finset.univ.erase i, φ i k * barkerWinProb π φ k i
          ≤ ∑ k ∈ Finset.univ.erase i, φ i k * 1 := by
            refine Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left
                (barkerWinProb_le_one (hπ k).le (hπ i).le (hφ.nonneg k i) (hφ.nonneg i k))
                (hφ.nonneg i k)
        _ ≤ ∑ k, φ i k := by
            simp only [mul_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
              fun k _ _ ↦ hφ.nonneg i k
        _ = 1 := hφ.row_sum i
    · rw [barkerChampionMatrix_apply_of_ne _ _ hij]
      exact mul_nonneg (hφ.nonneg i j)
        (barkerWinProb_nonneg (hπ j).le (hπ i).le (hφ.nonneg j i) (hφ.nonneg i j))
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      barkerChampionMatrix_apply_self]
    have hrest : ∑ j ∈ Finset.univ.erase i, barkerChampionMatrix π φ i j =
        ∑ k ∈ Finset.univ.erase i, φ i k * barkerWinProb π φ k i := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact barkerChampionMatrix_apply_of_ne _ _ (Finset.ne_of_mem_erase hj).symm
    rw [hrest, sub_add_cancel]

/-- **Detailed balance (reversibility) of Barker's champion chain**: the normalized strength
distribution `fun i ↦ π i / ∑ k, π k` is reversible for `barkerChampionMatrix π φ`. -/
theorem isReversibleMeasure_barkerChampionMatrix {π : ι → ℝ} {φ : Matrix ι ι ℝ}
    (hπ : ∀ i, 0 < π i) (hφ : IsStochasticMatrix φ) :
    IsReversibleMeasure (barkerChampionMatrix π φ) (fun i ↦ π i / ∑ k, π k) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · rw [barkerChampionMatrix_apply_of_ne _ _ hij,
      barkerChampionMatrix_apply_of_ne _ _ (Ne.symm hij), div_mul_eq_mul_div,
      div_mul_eq_mul_div,
      barker_detailed_balance_offDiag (hπ i) (hπ j) (hφ.nonneg i j) (hφ.nonneg j i)]

/-- **Stationarity of normalized strengths**: `fun i ↦ π i / ∑ k, π k` is a stationary
distribution for `barkerChampionMatrix π φ`. -/
theorem isStationaryMeasure_barkerChampionMatrix {π : ι → ℝ} {φ : Matrix ι ι ℝ}
    (hπ : ∀ i, 0 < π i) (hφ : IsStochasticMatrix φ) :
    IsStationaryMeasure (barkerChampionMatrix π φ) (fun i ↦ π i / ∑ k, π k) :=
  (isReversibleMeasure_barkerChampionMatrix hπ hφ).isStationaryMeasure
    (isStochasticMatrix_barkerChampionMatrix hπ hφ)

/-- **Ergodic Cesàro occupation convergence (`Bradley-Terry.tex:970`)**: when
`barkerChampionMatrix π φ` is irreducible, the long-run proportion of games spent as reigning
champion converges to `π j / ∑ k, π k`. -/
theorem tendsto_cesaro_barkerChampionMatrix [Nonempty ι] {π : ι → ℝ} {φ : Matrix ι ι ℝ}
    (hπ : ∀ i, 0 < π i) (hφ : IsStochasticMatrix φ)
    (hIrr : (barkerChampionMatrix π φ).IsIrreducible) (i₀ j : ι) :
    Tendsto
      (fun K : ℕ ↦
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((barkerChampionMatrix π φ) ^ k) i₀ j)
      atTop (𝓝 (π j / ∑ k, π k)) := by
  have hStoch := isStochasticMatrix_barkerChampionMatrix hπ hφ
  have hUni : (barkerChampionMatrix π φ).IsUnichain := hIrr.isUnichain hStoch
  have htot : 0 < ∑ k, π k := Finset.sum_pos (fun k _ ↦ hπ k) Finset.univ_nonempty
  have hProb : IsProbDist (fun i ↦ π i / ∑ k, π k) := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ div_nonneg (hπ i).le htot.le, ?_⟩
    rw [← Finset.sum_div, div_self htot.ne']
  have hStatEq : hUni.stationary = fun i ↦ π i / ∑ k, π k :=
    (hUni.eq_stationary hProb (isStationaryMeasure_barkerChampionMatrix hπ hφ)).symm
  have hlim := hUni.tendsto_cesaro_pow i₀ j
  rw [hStatEq] at hlim
  simpa only [one_div] using hlim

/-- Literal `φ_{ij} p_{ij}` transition matrix (`Bradley-Terry.tex:973`) where off-diagonal
entries orient `barkerWinProb π φ i j` instead of `barkerWinProb π φ j i`. -/
noncomputable def barkerLiteralSwapMatrix (π : ι → ℝ) (φ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ Finset.univ.erase i, φ i k * barkerWinProb π φ i k
    else φ i j * barkerWinProb π φ i j

/-- Definitional equality for `barkerLiteralSwapMatrix`. -/
theorem barkerLiteralSwapMatrix_def (π : ι → ℝ) (φ : Matrix ι ι ℝ) :
    barkerLiteralSwapMatrix π φ =
      Matrix.of fun i j ↦
        if i = j then 1 - ∑ k ∈ Finset.univ.erase i, φ i k * barkerWinProb π φ i k
        else φ i j * barkerWinProb π φ i j := by
  rfl

/-- **Erratum 2 witness**: on `Fin 2` with strengths `π = ![2, 1]` and uniform proposal `φ`,
the literal `φ_{ij} p_{ij}` matrix `barkerLiteralSwapMatrix` does NOT leave `![2 / 3, 1 / 3]`
stationary; instead its stationary distribution is the inverted vector `![1 / 3, 2 / 3]`. -/
theorem not_isStationaryMeasure_barkerLiteralSwapMatrix :
    let π : Fin 2 → ℝ := ![2, 1]
    let φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
    ¬ IsStationaryMeasure (barkerLiteralSwapMatrix π φ) ![2 / 3, 1 / 3] ∧
      IsStationaryMeasure (barkerLiteralSwapMatrix π φ) ![1 / 3, 2 / 3] := by
  intro π φ
  have hmat : barkerLiteralSwapMatrix π φ = Matrix.of ![![2 / 3, 1 / 3], ![1 / 6, 5 / 6]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [barkerLiteralSwapMatrix_def, barkerWinProb_def, π, φ, Finset.univ_unique]
  rw [hmat, isStationaryMeasure_iff, isStationaryMeasure_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0
  · ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end ChampionChain

end BarkerWinnerStaysOn

end Papers.arxiv_2312_13619
