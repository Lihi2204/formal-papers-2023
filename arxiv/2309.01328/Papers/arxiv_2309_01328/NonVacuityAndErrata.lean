module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jingyang Li,
   Guojian Yin, "Restoration Guarantee of Image Inpainting via Low Rank Patch Matrix
   Completion", arXiv:2309.01328 (v1), https://arxiv.org/abs/2309.01328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01328.BasisAndIncoherence

/-!
# Non-Vacuity Witness and Errata Counterexamples

Concrete intended-domain instantiations of the standing assumptions for patch-based low-rank
image inpainting (`arXiv:2309.01328v1`):

1. **Periodic-Boundary Intended-Domain Witness (`periodicPatchMap_nonvacuous`)**: constructs the
   periodic two-fold Hankel patch map `periodicPatchMap N n` (`K = 1`, `N_p = N^2`) and verifies on
   the non-degenerate instance `(N, K, n, N_p) = (4, 1, 2, 16)` with constant unit image `z* = 1`
   that every pixel appears `4 = n^2` times, every row and column of the single-pixel patch matrix
   has at most `1 ≤ 4` nonzero entries, an explicit rank-`1` `BlockCompactSVD` exists, and
   `PatchInpaintingAssumptions` holds with `M = 1`, `ν = 1`, `r = 1 < min 4 16`, and sample-ratio
   constants `c_s = 1 / 4`, `C_s = 1`.
2. **Compiling Errata Counterexample 1 (`max_pixelOccurrence_gt_avg_counterexample`)**: exhibits a
   concrete patch map `errataPatchMap : PatchMap 2 1 1 5` and rank-`0` image `z_zero = 0`
   satisfying `PatchInpaintingAssumptions` with `M = 2`, `ν = 1`, where pixel `(0, 0)` occurs
   `2` times, exceeding the average occurrence `(1 * 5 * 1^2) / 2^2 = 5 / 4` claimed as an upper
   bound in the proof of the noisy recovery theorem (`template.tex:885`), while respecting the
   sharp upper bound `M * (K * N_p * n^2) / N^2 = 5 / 2`.
3. **Compiling Errata Counterexample 2
   (`sampleOpB_add_projBCompl_norm_gt_two_sqrt_counterexample`)**:
   uses the non-vacuous `(4, 1, 2, 16)` witness with `m = 3 ≤ 4^2` repeated samples at `(0, 0)` to
   refute the operator-norm bound `‖√(N^2 / m) B_Λ + B^⊥‖ ≤ 2 √(N^2 / m)` claimed at
   `template.tex:926`, showing `2 √(N^2 / m) ‖M₀‖_F < ‖(√(N^2 / m) B_Λ + B^⊥)(M₀)‖_F` for
   `M₀ = B_{(0, 0)}`.
4. **Compiling Errata Counterexample 3 (`golfing_residual_bound_counterexample`)**:
   constructs `periodicGroupPatchMap K` (`K` copies of `periodicPatchMap 4 2`, `N = 4, r = K`)
   and shows at `K = 10000` that `PatchInpaintingAssumptions` holds with `M = 1, ν = 1, c_s = 1/4,
   C_s = 1`, `‖P_T(U Vᵀ)‖_F = √r`, yet `(2 e)^{-⌈4 log 4⌉} √r > 1 / (2 · 4^4)`, refuting the
   proof step at `template.tex:860` when `r ≤ N^2` is omitted from Theorem 2.3.
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix
open scoped BigOperators

public section

noncomputable section

/-! ### 1. Periodic-Boundary Intended-Domain Witness -/

/-- Periodic-boundary two-fold Hankel patch map for `K = 1` group and `N_p = N^2` patches:
for patch coordinate `i = (i₁, i₂) : Fin n × Fin n` and patch index `j : Fin (N ^ 2)`
corresponding to offset `(j / N, j % N)`, `periodicPatchMap N n 0 i j` is
`((i₁ + j / N) mod N, (i₂ + j % N) mod N)`. -/
def periodicPatchMap (N n : ℕ) [NeZero N] : PatchMap N 1 n (N ^ 2) :=
  fun _ i j ↦
    (⟨(i.1.1 + j.1 / N) % N, Nat.mod_lt _ (NeZero.pos N)⟩,
     ⟨(i.2.1 + j.1 % N) % N, Nat.mod_lt _ (NeZero.pos N)⟩)

lemma periodicPatchMap_apply (N n : ℕ) [NeZero N] (k : Fin 1) (i : PatchCoord n)
    (j : Fin (N ^ 2)) :
    periodicPatchMap N n k i j =
      (⟨(i.1.1 + j.1 / N) % N, Nat.mod_lt _ (NeZero.pos N)⟩,
       ⟨(i.2.1 + j.1 % N) % N, Nat.mod_lt _ (NeZero.pos N)⟩) := by
  unfold periodicPatchMap; rfl

/-- Constant unit ground-truth image `z*(ω) = 1` on `[4]^2`. -/
def periodicConstImage : Image 4 := fun _ ↦ 1

@[simp]
lemma periodicConstImage_apply (ω : Pixel 4) : periodicConstImage ω = 1 := by
  unfold periodicConstImage; rfl

/-- Every pixel `ω : Pixel 4` appears `4 = 2^2` times in `periodicPatchMap 4 2`. -/
lemma periodicPatchMap_pixelOccurrence (ω : Pixel 4) :
    pixelOccurrence (periodicPatchMap 4 2) ω = 4 := by
  rw [pixelOccurrence_def]
  rcases ω with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

/-- Each row of `periodicPatchMap 4 2 0` visits any pixel `ω` at most once. -/
lemma periodicPatchMap_row_card_le_one (ω : Pixel 4) (i : PatchCoord 2) :
    (Finset.univ.filter fun j : Fin 16 ↦ periodicPatchMap 4 2 0 i j = ω).card ≤ 1 := by
  rcases ω with ⟨x, y⟩
  rcases i with ⟨i₁, i₂⟩
  fin_cases x <;> fin_cases y <;> fin_cases i₁ <;> fin_cases i₂ <;> decide

/-- Each column of `periodicPatchMap 4 2 0` visits any pixel `ω` at most once. -/
lemma periodicPatchMap_col_card_le_one (ω : Pixel 4) (j : Fin 16) :
    (Finset.univ.filter fun i : PatchCoord 2 ↦ periodicPatchMap 4 2 0 i j = ω).card ≤ 1 := by
  rcases ω with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> fin_cases j <;> decide

/-- Each row of `patchGroupMatrix (periodicPatchMap 4 2) (Pi.single ω 1) 0` has at most `1`
nonzero entry. -/
lemma periodicPatchMap_row_nnz_le_one (ω : Pixel 4) (i : PatchCoord 2) :
    (Finset.univ.filter fun j : Fin 16 ↦
      patchGroupMatrix (periodicPatchMap 4 2) (Pi.single ω 1) 0 i j ≠ 0).card ≤ 1 := by
  classical
  have hfilter :
      (Finset.univ.filter fun j : Fin 16 ↦
        patchGroupMatrix (periodicPatchMap 4 2) (Pi.single ω 1) 0 i j ≠ 0) =
      (Finset.univ.filter fun j : Fin 16 ↦ periodicPatchMap 4 2 0 i j = ω) := by
    ext j
    simp [patchGroupMatrix_apply, Pi.single_apply]
  rw [hfilter]
  exact periodicPatchMap_row_card_le_one ω i

/-- Each column of `patchGroupMatrix (periodicPatchMap 4 2) (Pi.single ω 1) 0` has at most `1`
nonzero entry. -/
lemma periodicPatchMap_col_nnz_le_one (ω : Pixel 4) (j : Fin 16) :
    (Finset.univ.filter fun i : PatchCoord 2 ↦
      patchGroupMatrix (periodicPatchMap 4 2) (Pi.single ω 1) 0 i j ≠ 0).card ≤ 1 := by
  classical
  have hfilter :
      (Finset.univ.filter fun i : PatchCoord 2 ↦
        patchGroupMatrix (periodicPatchMap 4 2) (Pi.single ω 1) 0 i j ≠ 0) =
      (Finset.univ.filter fun i : PatchCoord 2 ↦ periodicPatchMap 4 2 0 i j = ω) := by
    ext i
    simp [patchGroupMatrix_apply, Pi.single_apply]
  rw [hfilter]
  exact periodicPatchMap_col_card_le_one ω j

/-- Explicit rank-`1` compact SVD of `patchGroupMatrix (periodicPatchMap 4 2) periodicConstImage`
with `U_k 0 = (1 / 2)`, `V_k 0 = (1 / 4)`, and `σ_k 0 = 8`. -/
def periodicRankOneSVD : BlockCompactSVD (periodicPatchMap 4 2) periodicConstImage (fun _ ↦ 1) where
  U_k := fun _ ↦ Matrix.of fun _ _ ↦ 1 / 2
  V_k := fun _ ↦ Matrix.of fun _ _ ↦ 1 / 4
  σ_k := fun _ _ ↦ 8
  U_orthonormal := by
    intro k
    ext a b
    fin_cases a
    fin_cases b
    simp [Matrix.mul_apply, Function.swap, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  V_orthonormal := by
    intro k
    ext a b
    fin_cases a
    fin_cases b
    simp [Matrix.mul_apply, Function.swap, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  σ_pos := fun _ _ ↦ by norm_num
  svd_eq := by
    intro k
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.univ_unique, Function.swap]
    norm_num

/-- The group-`0` patch matrix of `periodicConstImage` under `periodicPatchMap 4 2` has rank `1`. -/
lemma periodicPatchMap_rank_eq_one (k : Fin 1) :
    (patchGroupMatrix (periodicPatchMap 4 2) periodicConstImage k).rank = 1 := by
  apply le_antisymm
  · rw [periodicRankOneSVD.svd_eq k]
    calc
      (periodicRankOneSVD.U_k k * Matrix.diagonal (periodicRankOneSVD.σ_k k) *
          (periodicRankOneSVD.V_k k)ᵀ).rank
        ≤ (periodicRankOneSVD.U_k k * Matrix.diagonal (periodicRankOneSVD.σ_k k)).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (periodicRankOneSVD.U_k k).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width (periodicRankOneSVD.U_k k)
      _ = 1 := by simp
  · let e₀ : Matrix (Fin 1) (PatchCoord 2) ℝ :=
      Matrix.of fun _ i ↦ if i = (0, 0) then 1 else 0
    let f₀ : Matrix (Fin 16) (Fin 1) ℝ :=
      Matrix.of fun j _ ↦ if j = 0 then 1 else 0
    have hprod :
        e₀ * patchGroupMatrix (periodicPatchMap 4 2) periodicConstImage k * f₀ =
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b
      fin_cases a
      fin_cases b
      simp [Matrix.mul_apply, e₀, f₀]
    calc
      1 = Fintype.card (Fin 1) := by simp
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := Matrix.rank_one.symm
      _ = (e₀ * patchGroupMatrix (periodicPatchMap 4 2) periodicConstImage k * f₀).rank := by
          rw [hprod]
      _ ≤ (e₀ * patchGroupMatrix (periodicPatchMap 4 2) periodicConstImage k).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (patchGroupMatrix (periodicPatchMap 4 2) periodicConstImage k).rank :=
          Matrix.rank_mul_le_right _ _

/-- Concrete non-vacuity witness on `(N, K, n, N_p) = (4, 1, 2, 16)` with periodic boundary
conditions, rank-`1` constant image `z* = 1`, `M = 1`, `ν = 1`, and sample-ratio constants
`c_s = 1 / 4`, `C_s = 1`. -/
theorem periodicPatchMap_nonvacuous :
    (∀ ω : Pixel 4, pixelOccurrence (periodicPatchMap 4 2) ω = 4) ∧
    (∀ (ω : Pixel 4) (i : PatchCoord 2),
      (Finset.univ.filter fun j : Fin 16 ↦
        patchGroupMatrix (periodicPatchMap 4 2) (Pi.single ω 1) 0 i j ≠ 0).card ≤ 1 ∧ 1 ≤ 4) ∧
    (∀ (ω : Pixel 4) (j : Fin 16),
      (Finset.univ.filter fun i : PatchCoord 2 ↦
        patchGroupMatrix (periodicPatchMap 4 2) (Pi.single ω 1) 0 i j ≠ 0).card ≤ 1 ∧ 1 ≤ 4) ∧
    PatchInpaintingAssumptions (periodicPatchMap 4 2) periodicConstImage periodicRankOneSVD 1 1 ∧
    totalRank (fun _ : Fin 1 ↦ 1) < min (2 ^ 2) 16 ∧
    ((1 / 4 : ℝ) ≤ (2 ^ 2 : ℝ) / (4 ^ 2 : ℝ) ∧ (2 ^ 2 : ℝ) / (4 ^ 2 : ℝ) ≤ 1) ∧
    ((1 / 4 : ℝ) ≤ (16 : ℝ) / (4 ^ 2 : ℝ) ∧ (16 : ℝ) / (4 ^ 2 : ℝ) ≤ 1) := by
  refine ⟨periodicPatchMap_pixelOccurrence, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω i
    exact ⟨periodicPatchMap_row_nnz_le_one ω i, by norm_num⟩
  · intro ω j
    exact ⟨periodicPatchMap_col_nnz_le_one ω j, by norm_num⟩
  · refine
      { rank_eq := periodicPatchMap_rank_eq_one
        rank_lt := fun _ ↦ by norm_num
        row_sparsity := fun ω k i ↦ by
          fin_cases k
          exact le_trans (periodicPatchMap_row_card_le_one ω i) (by norm_num)
        col_sparsity := fun ω k j ↦ by
          fin_cases k
          exact le_trans (periodicPatchMap_col_card_le_one ω j) (by norm_num)
        M_pos := by norm_num
        occurrence_pos := fun ω ↦ by
          rw [periodicPatchMap_pixelOccurrence ω]
          norm_num
        occurrence_ratio := fun ω₁ ω₂ ↦ by
          rw [periodicPatchMap_pixelOccurrence ω₁, periodicPatchMap_pixelOccurrence ω₂]
          norm_num
        ν_pos := by norm_num
        incoh_U := fun p ↦ by
          have hr : (totalRank (fun _ : Fin 1 ↦ 1) : ℝ) = 1 := by
            rw [totalRank_def]
            simp
          have hp1 : p.1 = 0 := Subsingleton.elim _ _
          have hsum :
              (∑ q : Σ k : Fin 1, Fin (1 : ℕ), (periodicRankOneSVD.U p q) ^ 2) = 1 / 4 := by
            rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one]
            simp [periodicRankOneSVD, hp1]
            norm_num
          rw [hr, hsum]
          norm_num
        incoh_V := fun p ↦ by
          have hr : (totalRank (fun _ : Fin 1 ↦ 1) : ℝ) = 1 := by
            rw [totalRank_def]
            simp
          have hp1 : p.1 = 0 := Subsingleton.elim _ _
          have hsum :
              (∑ q : Σ k : Fin 1, Fin (1 : ℕ), (periodicRankOneSVD.V p q) ^ 2) = 1 / 16 := by
            rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one]
            simp [periodicRankOneSVD, hp1]
            norm_num
          rw [hr, hsum]
          norm_num }
  · rw [totalRank_def]
    simp
  · constructor <;> norm_num
  · constructor <;> norm_num

/-! ### 2. Compiling Errata Counterexample (`template.tex:885`) -/

/-- Concrete patch map on `(N, K, n, N_p) = (2, 1, 1, 5)` mapping `j ∈ {0, 1}` to `(0, 0)` and
`j ∈ {2, 3, 4}` bijectively to `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
def errataPatchMap : PatchMap 2 1 1 5 :=
  fun _ _ j ↦
    match j.1 with
    | 0 => (0, 0)
    | 1 => (0, 0)
    | 2 => (0, 1)
    | 3 => (1, 0)
    | _ => (1, 1)

/-- Zero ground-truth image `z*(ω) = 0` on `[2]^2`. -/
def errataZeroImage : Image 2 := 0

/-- Rank-`0` compact SVD for `errataZeroImage`. -/
def errataZeroSVD : BlockCompactSVD errataPatchMap errataZeroImage (fun _ ↦ 0) where
  U_k := fun _ _ s ↦ Fin.elim0 s
  V_k := fun _ _ s ↦ Fin.elim0 s
  σ_k := fun _ s ↦ Fin.elim0 s
  U_orthonormal := fun _ ↦ by ext a b; exact Fin.elim0 a
  V_orthonormal := fun _ ↦ by ext a b; exact Fin.elim0 a
  σ_pos := fun _ s ↦ Fin.elim0 s
  svd_eq := fun k ↦ by
    ext i j
    simp [errataZeroImage, Matrix.mul_apply]

/-- Pixel `(0, 0)` appears twice under `errataPatchMap`, while every other pixel appears once. -/
lemma errataPatchMap_pixelOccurrence (ω : Pixel 2) :
    pixelOccurrence errataPatchMap ω = if ω = (0, 0) then 2 else 1 := by
  rw [pixelOccurrence_def]
  rcases ω with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

/-- Counterexample to the proof step at `template.tex:885`, which claims every pixel occurs at
most `(K * N_p * n^2) / N^2` times: on `(N, K, n, N_p) = (2, 1, 1, 5)` with `M = 2`, `ν = 1`, all
standing assumptions hold, yet `pixelOccurrence errataPatchMap (0, 0) = 2 > 5 / 4`. -/
theorem max_pixelOccurrence_gt_avg_counterexample :
    PatchInpaintingAssumptions errataPatchMap errataZeroImage errataZeroSVD 2 1 ∧
    pixelOccurrence errataPatchMap (0, 0) = 2 ∧
    ((1 * 5 * 1 ^ 2 : ℝ) / (2 ^ 2 : ℝ)) < (pixelOccurrence errataPatchMap (0, 0) : ℝ) ∧
    (pixelOccurrence errataPatchMap (0, 0) : ℝ) ≤ 2 * ((1 * 5 * 1 ^ 2 : ℝ) / (2 ^ 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      { rank_eq := fun k ↦ by
          have hz : patchGroupMatrix errataPatchMap errataZeroImage k = 0 := by
            ext i j
            simp [errataZeroImage]
          rw [hz, Matrix.rank_zero]
        rank_lt := fun _ ↦ by norm_num
        row_sparsity := fun ω k i ↦ by
          rcases ω with ⟨x, y⟩
          rcases i with ⟨i₁, i₂⟩
          fin_cases k
          fin_cases x <;> fin_cases y <;> fin_cases i₁ <;> fin_cases i₂ <;> decide
        col_sparsity := fun ω k j ↦ by
          rcases ω with ⟨x, y⟩
          fin_cases k
          fin_cases x <;> fin_cases y <;> fin_cases j <;> decide
        M_pos := by norm_num
        occurrence_pos := fun ω ↦ by
          rw [errataPatchMap_pixelOccurrence ω]
          split_ifs <;> norm_num
        occurrence_ratio := fun ω₁ ω₂ ↦ by
          rw [errataPatchMap_pixelOccurrence ω₁, errataPatchMap_pixelOccurrence ω₂]
          split_ifs <;> norm_num
        ν_pos := by norm_num
        incoh_U := fun p ↦ by simp
        incoh_V := fun p ↦ by simp }
  · rw [errataPatchMap_pixelOccurrence]
    simp
  · rw [errataPatchMap_pixelOccurrence]
    norm_num
  · rw [errataPatchMap_pixelOccurrence]
    norm_num

/-! ### 3. Compiling Errata Counterexample 2 (`template.tex:926`) -/

/-- Counterexample to the operator-norm bound `‖√(N^2 / m) B_Λ + B^⊥‖ ≤ 2 √(N^2 / m)` claimed
at `template.tex:926` for i.i.d. sampling with replacement: on the valid witness
`periodicPatchMap 4 2` (`N = 4, K = 1, n = 2, N_p = 16`) with `m = 3 ≤ 4^2` repeated samples
`Λ _ = (0, 0)` and unit-Frobenius matrix `M₀ = samplingBasis (periodicPatchMap 4 2) (0, 0)`,
`(√(16 / 3) B_Λ + B^⊥)(M₀) = 3 √(16 / 3) • M₀`, strictly exceeding `2 √(16 / 3) ‖M₀‖_F`. -/
theorem sampleOpB_add_projBCompl_norm_gt_two_sqrt_counterexample :
    let φ := periodicPatchMap 4 2
    let Λ : Fin 3 → Pixel 4 := fun _ ↦ (0, 0)
    let M₀ := samplingBasis φ (0, 0)
    PatchInpaintingAssumptions φ periodicConstImage periodicRankOneSVD 1 1 ∧
      (1 ≤ (3 : ℕ) ∧ (3 : ℕ) ≤ 4 ^ 2) ∧
      frobNorm M₀ = 1 ∧
      2 * Real.sqrt ((4 ^ 2 : ℝ) / (3 : ℝ)) * frobNorm M₀ <
        frobNorm (Real.sqrt ((4 ^ 2 : ℝ) / (3 : ℝ)) • sampleOpB φ Λ M₀ +
          projBCompl φ M₀) := by
  intro φ Λ M₀
  have hA : PatchInpaintingAssumptions φ periodicConstImage periodicRankOneSVD 1 1 :=
    periodicPatchMap_nonvacuous.2.2.2.1
  have hpos : 0 < pixelOccurrence φ (0, 0) := hA.occurrence_pos (0, 0)
  have hnorm : frobNorm M₀ = 1 := frobNorm_samplingBasis hpos
  have hprojB : projB φ M₀ = M₀ := by
    rw [projB_def, Finset.sum_eq_single (0, 0)]
    · rw [singleSampleOpB_def, frobInner_samplingBasis_self hpos, one_smul]
    · intro ω _ hne
      rw [singleSampleOpB_def, frobInner_samplingBasis_eq_zero φ hne.symm, zero_smul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hBperp : projBCompl φ M₀ = 0 := by rw [projBCompl_def, hprojB, sub_self]
  have hsamp : sampleOpB φ Λ M₀ = (3 : ℝ) • M₀ := by
    rw [sampleOpB_def]
    simp only [Λ, singleSampleOpB_def]
    change ∑ _x : Fin 3, frobInner (samplingBasis φ (0, 0)) (samplingBasis φ (0, 0)) •
        samplingBasis φ (0, 0) = (3 : ℝ) • M₀
    rw [frobInner_samplingBasis_self hpos, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    simp [M₀]
  have hsqrt_pos : 0 < Real.sqrt ((4 ^ 2 : ℝ) / (3 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hval :
      frobNorm (Real.sqrt ((4 ^ 2 : ℝ) / (3 : ℝ)) • sampleOpB φ Λ M₀ + projBCompl φ M₀) =
        3 * Real.sqrt ((4 ^ 2 : ℝ) / (3 : ℝ)) := by
    rw [hsamp, hBperp, add_zero, smul_smul, frobNorm_smul, hnorm, mul_one,
      abs_of_nonneg (mul_nonneg hsqrt_pos.le (by norm_num)), mul_comm]
  refine ⟨hA, ⟨by norm_num, by norm_num⟩, hnorm, ?_⟩
  rw [hnorm, mul_one, hval]
  linarith

/-! ### 4. Compiling Errata Counterexample 3 (`template.tex:860`) -/

/-- `K`-fold replicated periodic two-fold Hankel patch map on `(N, n, N_p) = (4, 2, 16)`. -/
def periodicGroupPatchMap (K : ℕ) : PatchMap 4 K 2 16 :=
  fun _ i j ↦ periodicPatchMap 4 2 0 i j

/-- Block-diagonal rank-`1` compact SVD of `patchGroupMatrix (periodicGroupPatchMap K) 1`. -/
def periodicGroupSVD (K : ℕ) :
    BlockCompactSVD (periodicGroupPatchMap K) periodicConstImage (fun _ ↦ 1) where
  U_k := fun _ ↦ periodicRankOneSVD.U_k 0
  V_k := fun _ ↦ periodicRankOneSVD.V_k 0
  σ_k := fun _ ↦ periodicRankOneSVD.σ_k 0
  U_orthonormal := fun _ ↦ periodicRankOneSVD.U_orthonormal 0
  V_orthonormal := fun _ ↦ periodicRankOneSVD.V_orthonormal 0
  σ_pos := fun _ s ↦ periodicRankOneSVD.σ_pos 0 s
  svd_eq := fun _ ↦ by
    ext i j
    simpa [periodicGroupPatchMap, patchGroupMatrix_apply] using
      congrFun (congrFun (periodicRankOneSVD.svd_eq 0) i) j

private lemma periodicGroupPatchMap_pixelOccurrence (K : ℕ) (ω : Pixel 4) :
    pixelOccurrence (periodicGroupPatchMap K) ω = K * 4 := by
  classical
  let S₀ : Finset (PatchCoord 2 × Fin 16) :=
    Finset.univ.filter fun u : PatchCoord 2 × Fin 16 ↦ periodicPatchMap 4 2 0 u.1 u.2 = ω
  have hS₀_card : S₀.card = 4 := by
    have hbij : S₀.card = pixelOccurrence (periodicPatchMap 4 2) ω := by
      rw [pixelOccurrence_def]
      refine Finset.card_bij (fun u _ ↦ ((0 : Fin 1), u.1, u.2)) ?_ ?_ ?_
      · intro u hu
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ heq
        rcases Prod.mk.inj heq with ⟨_, h⟩
        exact h
      · intro ⟨k, i, j⟩ hk
        fin_cases k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    rw [hbij, periodicPatchMap_pixelOccurrence]
  rw [pixelOccurrence_def]
  have hprod :
      (Finset.univ.filter fun t : Fin K × PatchCoord 2 × Fin 16 ↦
        periodicGroupPatchMap K t.1 t.2.1 t.2.2 = ω).card =
      ((Finset.univ : Finset (Fin K)) ×ˢ S₀).card := by
    refine Finset.card_bij (fun t _ ↦ (t.1, t.2)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    · intro t₁ _ t₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · intro ⟨k, u⟩ hku
      rw [Finset.mem_product] at hku
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hku
      exact ⟨(k, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩, rfl⟩
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, hS₀_card]

private lemma periodicGroupPatchMap_assumptions {K : ℕ} (hK : 1 ≤ K) :
    PatchInpaintingAssumptions (periodicGroupPatchMap K) periodicConstImage
      (periodicGroupSVD K) 1 1 where
  rank_eq := fun k ↦ by
    have heq : patchGroupMatrix (periodicGroupPatchMap K) periodicConstImage k =
        patchGroupMatrix (periodicPatchMap 4 2) periodicConstImage 0 := by
      ext i j; simp [periodicGroupPatchMap]
    rw [heq]
    exact periodicPatchMap_rank_eq_one 0
  rank_lt := fun _ ↦ by norm_num
  row_sparsity := fun ω _ i ↦ le_trans (periodicPatchMap_row_card_le_one ω i) (by norm_num)
  col_sparsity := fun ω _ j ↦ le_trans (periodicPatchMap_col_card_le_one ω j) (by norm_num)
  M_pos := by norm_num
  occurrence_pos := fun ω ↦ by rw [periodicGroupPatchMap_pixelOccurrence]; omega
  occurrence_ratio := fun ω₁ ω₂ ↦ by
    rw [periodicGroupPatchMap_pixelOccurrence, periodicGroupPatchMap_pixelOccurrence]
    norm_num
  ν_pos := by norm_num
  incoh_U := fun p ↦ by
    have hr : (totalRank (fun _ : Fin K ↦ 1) : ℝ) = (K : ℝ) := by
      rw [totalRank_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    have hsum : (∑ q : Σ _ : Fin K, Fin 1, ((periodicGroupSVD K).U p q) ^ 2) = 1 / 4 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single p.1]
      · rw [Fin.sum_univ_one]
        simp [periodicGroupSVD, periodicRankOneSVD]
        norm_num
      · intro k _ hne
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [BlockCompactSVD.U_apply, hne.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hr, hsum]
    have heq : ((K * 2 ^ 2 : ℝ) / (K : ℝ)) * (1 / 4) = 1 := by
      field_simp [hK_ne]
      norm_num
    exact heq.le
  incoh_V := fun p ↦ by
    have hr : (totalRank (fun _ : Fin K ↦ 1) : ℝ) = (K : ℝ) := by
      rw [totalRank_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    have hsum : (∑ q : Σ _ : Fin K, Fin 1, ((periodicGroupSVD K).V p q) ^ 2) = 1 / 16 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single p.1]
      · rw [Fin.sum_univ_one]
        simp [periodicGroupSVD, periodicRankOneSVD]
        norm_num
      · intro k _ hne
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [BlockCompactSVD.V_apply, hne.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hr, hsum]
    have heq : ((K * 16 : ℝ) / (K : ℝ)) * (1 / 16) = 1 := by
      field_simp [hK_ne]
    exact heq.le

/-- Counterexample to `template.tex:860`, which claims `(2 e)^{-⌈4 log N⌉} √r < 1 / (2 N^4)`:
taking `K = 10000` replicated groups of `periodicPatchMap 4 2` (`N = 4, r = 10000 > 16 = N^2`)
satisfies `PatchInpaintingAssumptions` with `M = 1`, `ν = 1`, `c_s = 1 / 4`, `C_s = 1` and gives
`‖P_T(U Vᵀ)‖_F = √r = 100`, yet `1 / (2 · 4^4) < (2 e)^{-⌈4 log 4⌉} √r`. -/
theorem golfing_residual_bound_counterexample :
    let φ := periodicGroupPatchMap 10000
    let S := periodicGroupSVD 10000
    let r := totalRank (fun _ : Fin 10000 ↦ 1)
    let L := Nat.ceil (4 * Real.log (4 : ℝ))
    PatchInpaintingAssumptions φ periodicConstImage S 1 1 ∧
      ((1 / 4 : ℝ) ≤ (2 ^ 2 : ℝ) / (4 ^ 2 : ℝ) ∧ (2 ^ 2 : ℝ) / (4 ^ 2 : ℝ) ≤ 1) ∧
      ((1 / 4 : ℝ) ≤ (16 : ℝ) / (4 ^ 2 : ℝ) ∧ (16 : ℝ) / (4 ^ 2 : ℝ) ≤ 1) ∧
      frobNorm (tangentProj S (S.U * S.Vᵀ)) = Real.sqrt (r : ℝ) ∧
      1 / (2 * (4 : ℝ) ^ 4) < (1 / (2 * Real.exp 1)) ^ L * Real.sqrt (r : ℝ) := by
  intro φ S r L
  have hA := periodicGroupPatchMap_assumptions (K := 10000) (by norm_num)
  have hfrob : frobNorm (tangentProj S (S.U * S.Vᵀ)) = Real.sqrt (r : ℝ) := by
    rw [tangentProj_U_mul_V_transpose S, ← Real.sqrt_sq (frobNorm_nonneg _),
      frobNorm_U_mul_V_transpose_sq S]
  have hr_eq : (r : ℝ) = 10000 := by
    dsimp only [r]
    rw [totalRank_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    norm_num
  have hsqrt_r : Real.sqrt (r : ℝ) = 100 := by
    rw [hr_eq, show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp_lt : Real.exp 1 < 3 := by
    have hneg : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have hpos : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      rw [show (1 / 6 : ℝ) = -(-(1 / 6 : ℝ)) by ring, Real.exp_neg]
      exact (inv_anti₀ (by norm_num) hneg).trans_eq (by norm_num)
    have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow_le : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hpos 6
    linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
    have hval : (∑ i ∈ Finset.range 4, (7 / 10 : ℝ) ^ i / (i.factorial : ℝ)) =
        1 + 7 / 10 + (7 / 10) ^ 2 / 2 + (7 / 10) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hexp : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
      linarith [show (2 : ℝ) < 1 + 7 / 10 + (7 / 10 : ℝ) ^ 2 / 2 + (7 / 10) ^ 3 / 6 by norm_num]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hlog4 : 4 * Real.log (4 : ℝ) ≤ 6 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hL_le : L ≤ 6 := Nat.ceil_le.mpr hlog4
  have hbase_pos : 0 < 1 / (2 * Real.exp 1) := div_pos one_pos (mul_pos two_pos (Real.exp_pos 1))
  have hbase_le : 1 / (2 * Real.exp 1) ≤ 1 := by
    rw [div_le_one (mul_pos two_pos (Real.exp_pos 1))]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow_ge : (1 / (2 * Real.exp 1)) ^ 6 ≤ (1 / (2 * Real.exp 1)) ^ L :=
    pow_le_pow_of_le_one hbase_pos.le hbase_le hL_le
  have hpow6 : (1 / (2 * 3 : ℝ)) ^ 6 < (1 / (2 * Real.exp 1)) ^ 6 := by
    refine pow_lt_pow_left₀ ?_ (by positivity) (by norm_num)
    exact one_div_lt_one_div_of_lt (mul_pos two_pos (Real.exp_pos 1)) (by linarith)
  refine ⟨hA, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hfrob, ?_⟩
  rw [hsqrt_r]
  have hnum : 1 / (2 * (4 : ℝ) ^ 4) < (1 / (2 * 3 : ℝ)) ^ 6 * 100 := by norm_num
  have hmul : (1 / (2 * 3 : ℝ)) ^ 6 * 100 < (1 / (2 * Real.exp 1)) ^ L * 100 :=
    mul_lt_mul_of_pos_right (hpow6.trans_le hpow_ge) (by norm_num)
  exact hnum.trans hmul

end

end

end Papers.arxiv_2309_01328
