module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis,
   "Relationships between the Phase Retrieval Problem and Permutation Invariant Embeddings",
   arXiv:2306.13111 (v1), https://arxiv.org/abs/2306.13111. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13111.Defs
public import Papers.arxiv_2306_13111.TwoRowCoupling
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Analysis.EquiangularTightFrame.Spark

/-!
# Phase Retrieval Equivalence, Minimum Measurements, and Full-Spark Threshold

Equivalence between real phase retrieval on $\mathbb{R}^d / O(1)$ and $S_2$-invariant
column-sorting embeddings on $\mathbb{R}^{2 \times d} / S_2$, the minimum measurement bound
$D \ge 2d - 1$, full-spark characterizations at $D = 2d - 1$, target embedding dimension
$m = 4d - 2 = 2 \dim(\mathbb{R}^{2 \times d}) - 2$, and non-degenerate $2 \times 3$ and $1 \times 1$
full-spark frame witnesses for `main.tex` (`arXiv:2306.13111v1`,
§2 Theorem 3, Remark 4, Corollaries 5–6, and Remark 7, lines 200–354) under
standard Lean axioms.

## Main declarations

- Theorem 3 and Remark 4:
  `isUniversalKey_two_iff_forall`, `isPhaseRetrievableFrame_iff_isUniversalKey_two`,
  `injective_alphaMap_iff_injective_betaMap_two`, `IsUniversalKey.injective_analysisOp_of_two`,
  `IsUniversalKey.isSpanningFrame_of_two`.
- Corollary 5 (minimum measurement bound $D \ge 2d - 1$):
  `two_mul_le_add_one_of_isPhaseRetrievableFrame`, `two_mul_le_add_one_of_isUniversalKey_two`,
  `two_mul_sub_one_le_of_isUniversalKey_two`, `two_mul_sub_one_int_le_of_isUniversalKey_two`.
- Corollary 6 (full-spark characterization at $D = 2d - 1$):
  `IsFullSparkFrame`, `isFullSparkFrame_def`, `isFullSparkFrame_iff`,
  `isFullSparkFrame_iff_inGeneralLinearPosition`, `isFullSparkFrame_iff_isFullSpark`,
  `isPhaseRetrievableFrame_iff_isFullSparkFrame`,
  `isPhaseRetrievableFrame_iff_isFullSparkFrame_int`,
  `isUniversalKey_two_iff_isFullSparkFrame`, `isUniversalKey_two_iff_isFullSparkFrame_int`,
  `isUniversalKey_two_iff_inGeneralLinearPosition`,
  `isUniversalKey_two_iff_inGeneralLinearPosition_int`,
  `isUniversalKey_two_iff_isFullSpark`, `isUniversalKey_two_iff_isFullSpark_int`.
- Remark 7 (ambient embedding dimension $m = 2(2d - 1) = 4d - 2 = 2 \dim(V) - 2$):
  `finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two`,
  `finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two_int`,
  `finrank_codomain_betaRaw_lt_two_mul_finrank`,
  `finrank_codomain_betaRaw_lt_two_mul_finrank_int`.
- Non-degenerate full-spark witnesses ($2 \times 3$ and $1 \times 1$):
  `stdFullSparkFrame2x3`, `stdFullSparkFrame2x3_def`, `stdFullSparkFrame2x3_apply`,
  `inGeneralLinearPosition_stdFullSparkFrame2x3`, `isFullSpark_stdFullSparkFrame2x3`,
  `isFullSparkFrame_stdFullSparkFrame2x3`, `isUniversalKey_two_stdFullSparkFrame2x3`,
  `isPhaseRetrievableFrame_stdFullSparkFrame2x3`,
  `stdFullSparkFrame1x1`, `stdFullSparkFrame1x1_def`, `stdFullSparkFrame1x1_apply`,
  `inGeneralLinearPosition_stdFullSparkFrame1x1`, `isFullSparkFrame_stdFullSparkFrame1x1`,
  `isUniversalKey_two_stdFullSparkFrame1x1`, `isPhaseRetrievableFrame_stdFullSparkFrame1x1`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_13111

/-! ### Theorem 3 & Remark 4: Equivalence of $\alpha_A$ and $\beta_A$ for $n = 2$ -/

/-- Two-row representative characterization of `IsUniversalKey 2 A`: equal sorting-encoder outputs
force equality of $2 \times d$ matrices up to swapping the two rows. -/
theorem isUniversalKey_two_iff_forall {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ} :
    IsUniversalKey 2 A ↔
      ∀ X Y : Matrix (Fin 2) (Fin d) ℝ,
        betaRaw A X = betaRaw A Y → X = Y ∨ X = swapMatrix * Y := by
  rw [isUniversalKey_iff]
  refine ⟨fun hinj X Y hXY ↦ permQuotientMk_two_eq_iff.mp
      (hinj (by rw [betaMap_mk, betaMap_mk, hXY])),
    fun h p q hpq ↦ ?_⟩
  obtain ⟨X, rfl⟩ := permQuotientMk_surjective p
  obtain ⟨Y, rfl⟩ := permQuotientMk_surjective q
  rw [betaMap_mk, betaMap_mk] at hpq
  exact permQuotientMk_two_eq_iff.mpr (h X Y hpq)

private lemma eq_of_add_eq_and_sub_eq {d : ℕ} {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)}
    (hsum : x₁ + x₂ = y₁ + y₂) (hdiff : x₁ - x₂ = y₁ - y₂) : x₁ = y₁ ∧ x₂ = y₂ := by
  have hj (j : Fin d) : x₁ j = y₁ j ∧ x₂ j = y₂ j := by
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hsum
    have hd := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hdiff
    simp only [PiLp.add_apply, PiLp.sub_apply] at hs hd
    exact ⟨by linarith, by linarith⟩
  exact ⟨PiLp.ext fun j ↦ (hj j).1, PiLp.ext fun j ↦ (hj j).2⟩

private lemma eq_swap_of_add_eq_and_sub_eq_neg {d : ℕ} {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)}
    (hsum : x₁ + x₂ = y₁ + y₂) (hdiff : x₁ - x₂ = -(y₁ - y₂)) : x₁ = y₂ ∧ x₂ = y₁ := by
  have hj (j : Fin d) : x₁ j = y₂ j ∧ x₂ j = y₁ j := by
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hsum
    have hd := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hdiff
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hs hd
    exact ⟨by linarith, by linarith⟩
  exact ⟨PiLp.ext fun j ↦ (hj j).1, PiLp.ext fun j ↦ (hj j).2⟩

/-- Equivalence of phase retrievability and universal keys in the two-row case $n = 2$:
the columns of $A \in \mathbb{R}^{d \times D}$ form a phase retrievable frame if and only if $A$ is
a universal key for $\mathbb{R}^{2 \times d}$. -/
theorem isPhaseRetrievableFrame_iff_isUniversalKey_two {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) :
    IsPhaseRetrievableFrame A ↔ IsUniversalKey 2 A := by
  rw [isUniversalKey_two_iff_forall]
  refine ⟨fun hPR X Y hXY ↦ ?_, fun hUK ↦ isPhaseRetrievableFrame_iff_forall.mpr fun x y hxy ↦ ?_⟩
  · have hhad := congrArg (hadamardDiffSumMatrix * ·) hXY
    rw [← twoRowMatrix_rowVec X, ← twoRowMatrix_rowVec Y, hadamardDiffSumMatrix_mul_betaRaw,
      hadamardDiffSumMatrix_mul_betaRaw, twoRowMatrix_inj] at hhad
    have hsum : rowVec X 0 + rowVec X 1 = rowVec Y 0 + rowVec Y 1 :=
      hPR.injective_analysisOp hhad.2
    rcases (isPhaseRetrievableFrame_iff_forall.mp hPR) _ _ hhad.1 with hdiff | hdiff
    · obtain ⟨h0, h1⟩ := eq_of_add_eq_and_sub_eq hsum hdiff
      exact Or.inl (by rw [← twoRowMatrix_rowVec X, ← twoRowMatrix_rowVec Y, h0, h1])
    · obtain ⟨h0, h1⟩ := eq_swap_of_add_eq_and_sub_eq_neg hsum hdiff
      exact Or.inr (by
        rw [← twoRowMatrix_rowVec X, ← twoRowMatrix_rowVec Y, swapMatrix_mul_twoRowMatrix, h0, h1])
  · have htwo (z : EuclideanSpace ℝ (Fin d)) : z - (-z) = (2 : ℝ) • z := by
      rw [sub_neg_eq_add, two_smul]
    have hbeta : betaRaw A (twoRowMatrix x (-x)) = betaRaw A (twoRowMatrix y (-y)) := by
      rw [betaRaw_twoRowMatrix_eq, betaRaw_twoRowMatrix_eq, htwo x, htwo y, add_neg_cancel,
        add_neg_cancel, map_zero, alphaRaw_smul, alphaRaw_smul, hxy]
    rcases hUK (twoRowMatrix x (-x)) (twoRowMatrix y (-y)) hbeta with heq | hswap
    · exact Or.inl (twoRowMatrix_inj.mp heq).1
    · rw [swapMatrix_mul_twoRowMatrix] at hswap
      exact Or.inr (twoRowMatrix_inj.mp hswap).1

/-- Quotient-map injectivity equivalence between
$\alpha_A : \widehat{\mathbb{R}^d} \to \mathbb{R}^D$ and
$\beta_A : \widehat{\mathbb{R}^{2 \times d}} \to \mathbb{R}^{2 \times D}$. -/
theorem injective_alphaMap_iff_injective_betaMap_two {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) :
    Function.Injective (alphaMap A) ↔ Function.Injective (betaMap (n := 2) A) := by
  rw [← isPhaseRetrievableFrame_iff, ← isUniversalKey_iff]
  exact isPhaseRetrievableFrame_iff_isUniversalKey_two A

/-- Every universal key for $\mathbb{R}^{2 \times d}$ has an injective analysis operator. -/
theorem IsUniversalKey.injective_analysisOp_of_two {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (h : IsUniversalKey 2 A) : Function.Injective (analysisOp A) :=
  ((isPhaseRetrievableFrame_iff_isUniversalKey_two A).mpr h).injective_analysisOp

/-- Every universal key for $\mathbb{R}^{2 \times d}$ forms a spanning frame in $\mathbb{R}^d$. -/
theorem IsUniversalKey.isSpanningFrame_of_two {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (h : IsUniversalKey 2 A) : IsSpanningFrame A :=
  ((isPhaseRetrievableFrame_iff_isUniversalKey_two A).mpr h).isSpanningFrame

/-! ### Corollary 5: Minimum measurement bound $D \ge 2d - 1$ -/

private lemma card_ge_of_span_image_frameCol_eq_top {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {S : Finset (Fin D)}
    (hspan : Submodule.span ℝ (Matrix.frameCol A '' (S : Set (Fin D))) = ⊤) :
    d ≤ S.card := by
  set L : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Fintype.linearCombination ℝ (fun j : S ↦ Matrix.frameCol A j.1)
  have himg : Matrix.frameCol A '' (S : Set (Fin D)) =
      Set.range (fun j : S ↦ Matrix.frameCol A j.1) := Set.image_eq_range _ _
  have hrange : LinearMap.range L = ⊤ := by
    rw [Fintype.range_linearCombination, ← himg]
    exact hspan
  have hle := L.finrank_range_le
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hle
  exact hle

private lemma span_image_frameCol_eq_top_iff_linearIndependent_of_card_eq {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} {S : Finset (Fin D)} (hS : S.card = d) :
    Submodule.span ℝ (Matrix.frameCol A '' (S : Set (Fin D))) = ⊤ ↔
      LinearIndependent ℝ (fun j : S ↦ Matrix.frameCol A j.1) := by
  set L : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Fintype.linearCombination ℝ (fun j : S ↦ Matrix.frameCol A j.1)
  have himg : Matrix.frameCol A '' (S : Set (Fin D)) =
      Set.range (fun j : S ↦ Matrix.frameCol A j.1) := Set.image_eq_range _ _
  have hfin : Module.finrank ℝ (S → ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_euclideanSpace_fin, hS]
  have hli : LinearIndependent ℝ (fun j : S ↦ Matrix.frameCol A j.1) ↔ Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination
  have hsp : Submodule.span ℝ (Matrix.frameCol A '' (S : Set (Fin D))) = ⊤ ↔
      Function.Surjective L := by
    rw [himg, ← LinearMap.range_eq_top]
    exact Iff.of_eq (congrArg (· = ⊤) (Fintype.range_linearCombination ℝ _).symm)
  rw [hsp, hli, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin]

/-- Any phase retrievable frame $A \in \mathbb{R}^{d \times D}$ satisfies $2d \le D + 1$. -/
theorem two_mul_le_add_one_of_isPhaseRetrievableFrame {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (h : IsPhaseRetrievableFrame A) : 2 * d ≤ D + 1 := by
  classical
  have hCP := isPhaseRetrievableFrame_iff_hasComplementProperty.mp h
  by_contra hlt
  obtain ⟨I, -, hIcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin D)))
    (n := min (d - 1 : ℕ) D) (by simp)
  have hI_lt : I.card < d := by omega
  have hIc_lt : (Iᶜ : Finset (Fin D)).card < d := by rw [Finset.card_compl, Fintype.card_fin]; omega
  rcases hasComplementProperty_iff.mp hCP I with hspI | hspIc
  · exact absurd (card_ge_of_span_image_frameCol_eq_top hspI) (not_le.mpr hI_lt)
  · exact absurd (card_ge_of_span_image_frameCol_eq_top hspIc) (not_le.mpr hIc_lt)

/-- Minimum measurement bound (addition form): if $A \in \mathbb{R}^{d \times D}$ is a universal key
for $\mathbb{R}^{2 \times d}$, then $2d \le D + 1$. -/
theorem two_mul_le_add_one_of_isUniversalKey_two {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (h : IsUniversalKey 2 A) : 2 * d ≤ D + 1 :=
  two_mul_le_add_one_of_isPhaseRetrievableFrame
    ((isPhaseRetrievableFrame_iff_isUniversalKey_two A).mpr h)

/-- Minimum measurement bound in `ℕ`: if $A \in \mathbb{R}^{d \times D}$ is a universal key for
$\mathbb{R}^{2 \times d}$, then $2d - 1 \le D$. -/
theorem two_mul_sub_one_le_of_isUniversalKey_two {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (h : IsUniversalKey 2 A) : 2 * d - 1 ≤ D := by
  have := two_mul_le_add_one_of_isUniversalKey_two h; omega

/-- Minimum measurement bound in `ℤ` (free of natural-number subtraction truncation): if
$A \in \mathbb{R}^{d \times D}$ is a universal key for $\mathbb{R}^{2 \times d}$, then
$2d - 1 \le D$. -/
theorem two_mul_sub_one_int_le_of_isUniversalKey_two {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (h : IsUniversalKey 2 A) : (2 : ℤ) * (d : ℤ) - 1 ≤ (D : ℤ) := by
  have := two_mul_le_add_one_of_isUniversalKey_two h; omega

/-! ### Corollary 6: Full-spark characterization at $D = 2d - 1$ -/

/-- A matrix `A : Matrix (Fin d) (Fin D) ℝ` is a full-spark frame in $\mathbb{R}^d$ if its columns
span $\mathbb{R}^d$ and every subset of $d$ columns is linearly independent. -/
@[expose] def IsFullSparkFrame {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) : Prop :=
  IsSpanningFrame A ∧
    ∀ S : Finset (Fin D), S.card = d → LinearIndependent ℝ (fun j : S ↦ Matrix.frameCol A j.1)

/-- Definitional unfolding of `IsFullSparkFrame`. -/
theorem isFullSparkFrame_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    IsFullSparkFrame A = (IsSpanningFrame A ∧
      ∀ S : Finset (Fin D), S.card = d →
        LinearIndependent ℝ (fun j : S ↦ Matrix.frameCol A j.1)) := rfl

/-- Characterization of `IsFullSparkFrame` by spanning and linear independence of every $d$-subset
of columns. -/
@[simp, grind =]
theorem isFullSparkFrame_iff {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ} :
    IsFullSparkFrame A ↔ IsSpanningFrame A ∧
      ∀ S : Finset (Fin D), S.card = d →
        LinearIndependent ℝ (fun j : S ↦ Matrix.frameCol A j.1) := Iff.rfl

private lemma linearIndependent_frameCol_iff_col {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (S : Finset (Fin D)) :
    LinearIndependent ℝ (fun j : S ↦ Matrix.frameCol A j.1) ↔
      LinearIndependent ℝ (fun j : S ↦ A.col j.1) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  have hfun : (fun j : S ↦ Matrix.frameCol A j.1) = e.toLinearMap ∘ (fun j : S ↦ A.col j.1) :=
    funext fun _ ↦ rfl
  rw [hfun, e.toLinearMap.linearIndependent_iff e.ker]

/-- When $d \le D$, `IsFullSparkFrame A` is equivalent to `A.InGeneralLinearPosition`. -/
theorem isFullSparkFrame_iff_inGeneralLinearPosition {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hdD : d ≤ D) : IsFullSparkFrame A ↔ A.InGeneralLinearPosition := by
  rw [isFullSparkFrame_iff, Matrix.inGeneralLinearPosition_iff_card_eq_min]
  have hmin : min (Fintype.card (Fin d)) (Fintype.card (Fin D)) = d := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact min_eq_left hdD
  rw [hmin]
  refine ⟨fun ⟨_, hli⟩ S hS ↦ (linearIndependent_frameCol_iff_col A S).mp (hli S hS),
    fun hli ↦ ⟨?_, fun S hS ↦ (linearIndependent_frameCol_iff_col A S).mpr (hli S hS)⟩⟩
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin D)))
    (by simpa using hdD)
  have hspanS : Submodule.span ℝ (Matrix.frameCol A '' (S : Set (Fin D))) = ⊤ :=
    (span_image_frameCol_eq_top_iff_linearIndependent_of_card_eq hScard).mpr
      ((linearIndependent_frameCol_iff_col A S).mpr (hli S hScard))
  rw [isSpanningFrame_iff, eq_top_iff, ← hspanS]
  exact Submodule.span_mono (Set.image_subset_range _ _)

/-- When $d < D$, `IsFullSparkFrame A` is equivalent to `Matrix.IsFullSpark A`. -/
theorem isFullSparkFrame_iff_isFullSpark {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hdD : d < D) : IsFullSparkFrame A ↔ Matrix.IsFullSpark A := by
  rw [Matrix.isFullSpark_iff_inGeneralLinearPosition,
    isFullSparkFrame_iff_inGeneralLinearPosition hdD.le]
  simp [hdD]

/-- At the minimal measurement count $D = 2d - 1$, $A$ forms a phase retrievable frame if and only
if $A$ is a full-spark frame. -/
theorem isPhaseRetrievableFrame_iff_isFullSparkFrame {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hD : D = 2 * d - 1) :
    IsPhaseRetrievableFrame A ↔ IsFullSparkFrame A := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine iff_of_true
      (isPhaseRetrievableFrame_iff_forall.mpr fun x y _ ↦ Or.inl (Subsingleton.elim x y))
      (isFullSparkFrame_iff.mpr ⟨isSpanningFrame_iff.mpr (Subsingleton.elim _ _), fun S hS ↦ ?_⟩)
    have : IsEmpty S := Finset.isEmpty_coe_sort.mpr (Finset.card_eq_zero.mp hS)
    exact linearIndependent_empty_type
  refine ⟨fun hPR ↦ ⟨hPR.isSpanningFrame, fun S hS ↦ ?_⟩, fun ⟨_, hli⟩ ↦ ?_⟩
  · have hCP := hasComplementProperty_iff.mp
      (isPhaseRetrievableFrame_iff_hasComplementProperty.mp hPR) S
    have hSc_lt : (Sᶜ : Finset (Fin D)).card < d := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    rcases hCP with hspS | hspSc
    · exact (span_image_frameCol_eq_top_iff_linearIndependent_of_card_eq hS).mp hspS
    · exact absurd (card_ge_of_span_image_frameCol_eq_top hspSc) (not_le.mpr hSc_lt)
  · refine isPhaseRetrievableFrame_iff_hasComplementProperty.mpr
      (hasComplementProperty_iff.mpr fun I ↦ ?_)
    have hsum : I.card + (Iᶜ : Finset (Fin D)).card = D := by simp [Fintype.card_fin]
    rcases (by omega : d ≤ I.card ∨ d ≤ (Iᶜ : Finset (Fin D)).card) with hI | hIc
    · obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hI
      have hspS : Submodule.span ℝ (Matrix.frameCol A '' (S : Set (Fin D))) = ⊤ :=
        (span_image_frameCol_eq_top_iff_linearIndependent_of_card_eq hScard).mpr (hli S hScard)
      exact Or.inl (eq_top_iff.mpr (hspS ▸ Submodule.span_mono (Set.image_mono hSI)))
    · obtain ⟨S, hSIc, hScard⟩ := Finset.exists_subset_card_eq hIc
      have hspS : Submodule.span ℝ (Matrix.frameCol A '' (S : Set (Fin D))) = ⊤ :=
        (span_image_frameCol_eq_top_iff_linearIndependent_of_card_eq hScard).mpr (hli S hScard)
      exact Or.inr (eq_top_iff.mpr (hspS ▸ Submodule.span_mono (Set.image_mono hSIc)))

/-- Integer-arithmetic form of `isPhaseRetrievableFrame_iff_isFullSparkFrame`: when
$(D : \mathbb{Z}) = 2d - 1$, $A$ forms a phase retrievable frame iff $A$ is a full-spark frame. -/
theorem isPhaseRetrievableFrame_iff_isFullSparkFrame_int {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hD : (D : ℤ) = 2 * d - 1) :
    IsPhaseRetrievableFrame A ↔ IsFullSparkFrame A :=
  isPhaseRetrievableFrame_iff_isFullSparkFrame (by omega)

/-- At the minimal measurement count $D = 2d - 1$, $A$ is a universal key for
$\mathbb{R}^{2 \times d}$ if and only if $A$ is a full-spark frame. -/
theorem isUniversalKey_two_iff_isFullSparkFrame {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hD : D = 2 * d - 1) :
    IsUniversalKey 2 A ↔ IsFullSparkFrame A := by
  rw [← isPhaseRetrievableFrame_iff_isUniversalKey_two]
  exact isPhaseRetrievableFrame_iff_isFullSparkFrame hD

/-- Integer-arithmetic form of `isUniversalKey_two_iff_isFullSparkFrame`: when
$(D : \mathbb{Z}) = 2d - 1$, $A$ is a universal key for $\mathbb{R}^{2 \times d}$ iff $A$ is a
full-spark frame. -/
theorem isUniversalKey_two_iff_isFullSparkFrame_int {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hD : (D : ℤ) = 2 * d - 1) :
    IsUniversalKey 2 A ↔ IsFullSparkFrame A :=
  isUniversalKey_two_iff_isFullSparkFrame (by omega)

/-- General-linear-position form of the $D = 2d - 1$ universal-key characterization. -/
theorem isUniversalKey_two_iff_inGeneralLinearPosition {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hD : D = 2 * d - 1) :
    IsUniversalKey 2 A ↔ A.InGeneralLinearPosition := by
  rw [isUniversalKey_two_iff_isFullSparkFrame hD,
    isFullSparkFrame_iff_inGeneralLinearPosition (by omega)]

/-- Integer-arithmetic general-linear-position form of the $D = 2d - 1$ universal-key
characterization. -/
theorem isUniversalKey_two_iff_inGeneralLinearPosition_int {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hD : (D : ℤ) = 2 * d - 1) :
    IsUniversalKey 2 A ↔ A.InGeneralLinearPosition :=
  isUniversalKey_two_iff_inGeneralLinearPosition (by omega)

/-- `Matrix.IsFullSpark` form of the $D = 2d - 1$ universal-key characterization ($2 \le d$, so
$d < D$). -/
theorem isUniversalKey_two_iff_isFullSpark {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hd : 2 ≤ d) (hD : D = 2 * d - 1) :
    IsUniversalKey 2 A ↔ Matrix.IsFullSpark A := by
  rw [isUniversalKey_two_iff_isFullSparkFrame hD,
    isFullSparkFrame_iff_isFullSpark (by omega)]

/-- Integer-arithmetic `Matrix.IsFullSpark` form of the $D = 2d - 1$ universal-key
characterization ($2 \le d$). -/
theorem isUniversalKey_two_iff_isFullSpark_int {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hd : 2 ≤ d) (hD : (D : ℤ) = 2 * d - 1) :
    IsUniversalKey 2 A ↔ Matrix.IsFullSpark A :=
  isUniversalKey_two_iff_isFullSpark hd (by omega)

/-! ### Remark 7: Target embedding dimension $m = 2(2d - 1) = 4d - 2 = 2 \dim(V) - 2$ -/

/-- When $D = 2d - 1$, the ambient target space $\mathbb{R}^{2 \times D}$ of $\beta_A$ has
dimension $4d - 2 = 2 \dim(\mathbb{R}^{2 \times d}) - 2$. -/
theorem finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two {d D : ℕ}
    (hD : D = 2 * d - 1) :
    Module.finrank ℝ (Matrix (Fin 2) (Fin D) ℝ) =
      2 * Module.finrank ℝ (Matrix (Fin 2) (Fin d) ℝ) - 2 := by
  rw [Module.finrank_matrix, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one, mul_one]
  omega

/-- Integer-arithmetic form of `finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two`: when
$(D : \mathbb{Z}) = 2d - 1$, $\dim(\mathbb{R}^{2 \times D}) = 2 \dim(\mathbb{R}^{2 \times d}) - 2$.
-/
theorem finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two_int {d D : ℕ}
    (hD : (D : ℤ) = 2 * d - 1) :
    (Module.finrank ℝ (Matrix (Fin 2) (Fin D) ℝ) : ℤ) =
      2 * (Module.finrank ℝ (Matrix (Fin 2) (Fin d) ℝ) : ℤ) - 2 := by
  have heq := finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two (by omega : D = 2 * d - 1)
  have hpos : 2 ≤ 2 * Module.finrank ℝ (Matrix (Fin 2) (Fin d) ℝ) := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
    omega
  omega

/-- When $1 \le d$ and $D = 2d - 1$, the target dimension of $\beta_A$ is strictly smaller than
twice the intrinsic dimension of $\mathbb{R}^{2 \times d}$. -/
theorem finrank_codomain_betaRaw_lt_two_mul_finrank {d D : ℕ}
    (hd : 1 ≤ d) (hD : D = 2 * d - 1) :
    Module.finrank ℝ (Matrix (Fin 2) (Fin D) ℝ) <
      2 * Module.finrank ℝ (Matrix (Fin 2) (Fin d) ℝ) := by
  rw [finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two hD, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  omega

/-- Integer-arithmetic form of `finrank_codomain_betaRaw_lt_two_mul_finrank`. -/
theorem finrank_codomain_betaRaw_lt_two_mul_finrank_int {d D : ℕ}
    (hD : (D : ℤ) = 2 * d - 1) :
    (Module.finrank ℝ (Matrix (Fin 2) (Fin D) ℝ) : ℤ) <
      2 * (Module.finrank ℝ (Matrix (Fin 2) (Fin d) ℝ) : ℤ) := by
  exact_mod_cast finrank_codomain_betaRaw_lt_two_mul_finrank (by omega) (by omega)

/-! ### Non-degenerate full-spark frame witnesses ($2 \times 3$ and $1 \times 1$) -/

/-- The standard $2 \times 3$ full-spark frame matrix
$\begin{bmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{bmatrix}$ ($d = 2$, $D = 3 = 2d - 1$). -/
@[expose] def stdFullSparkFrame2x3 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1], ![0, 1, 1]]

/-- Definitional unfolding of `stdFullSparkFrame2x3`. -/
theorem stdFullSparkFrame2x3_def :
    stdFullSparkFrame2x3 = Matrix.of ![![1, 0, 1], ![0, 1, 1]] := rfl

/-- Entrywise evaluation of `stdFullSparkFrame2x3`. -/
@[simp, grind =]
theorem stdFullSparkFrame2x3_apply (i : Fin 2) (j : Fin 3) :
    stdFullSparkFrame2x3 i j = (![![1, 0, 1], ![0, 1, 1]] : Matrix (Fin 2) (Fin 3) ℝ) i j := rfl

/-- `stdFullSparkFrame2x3` is in general linear position. -/
theorem inGeneralLinearPosition_stdFullSparkFrame2x3 :
    stdFullSparkFrame2x3.InGeneralLinearPosition := by
  refine (Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (by decide)).mpr
    fun f ↦ ?_
  have hne : f 0 ≠ f 1 := f.injective.ne (by decide)
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq]
  revert hne
  generalize f 0 = a
  generalize f 1 = b
  fin_cases a <;> fin_cases b <;> simp

/-- `stdFullSparkFrame2x3` satisfies `Matrix.IsFullSpark`. -/
theorem isFullSpark_stdFullSparkFrame2x3 : Matrix.IsFullSpark stdFullSparkFrame2x3 :=
  Matrix.isFullSpark_iff_inGeneralLinearPosition.mpr
    ⟨by decide, inGeneralLinearPosition_stdFullSparkFrame2x3⟩

/-- `stdFullSparkFrame2x3` is a full-spark frame in $\mathbb{R}^2$. -/
theorem isFullSparkFrame_stdFullSparkFrame2x3 : IsFullSparkFrame stdFullSparkFrame2x3 :=
  (isFullSparkFrame_iff_inGeneralLinearPosition (by decide)).mpr
    inGeneralLinearPosition_stdFullSparkFrame2x3

/-- `stdFullSparkFrame2x3` is a universal key for $\mathbb{R}^{2 \times 2}$. -/
theorem isUniversalKey_two_stdFullSparkFrame2x3 : IsUniversalKey 2 stdFullSparkFrame2x3 :=
  (isUniversalKey_two_iff_isFullSparkFrame rfl).mpr
    isFullSparkFrame_stdFullSparkFrame2x3

/-- `stdFullSparkFrame2x3` forms a phase retrievable frame in $\mathbb{R}^2$. -/
theorem isPhaseRetrievableFrame_stdFullSparkFrame2x3 :
    IsPhaseRetrievableFrame stdFullSparkFrame2x3 :=
  (isPhaseRetrievableFrame_iff_isUniversalKey_two stdFullSparkFrame2x3).mpr
    isUniversalKey_two_stdFullSparkFrame2x3

/-- The standard $1 \times 1$ full-spark frame matrix $[1]$ ($d = 1$, $D = 1 = 2d - 1$). -/
@[expose] def stdFullSparkFrame1x1 : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![1]]

/-- Definitional unfolding of `stdFullSparkFrame1x1`. -/
theorem stdFullSparkFrame1x1_def :
    stdFullSparkFrame1x1 = Matrix.of ![![1]] := rfl

/-- Entrywise evaluation of `stdFullSparkFrame1x1`. -/
@[simp, grind =]
theorem stdFullSparkFrame1x1_apply (i j : Fin 1) :
    stdFullSparkFrame1x1 i j = (![![1]] : Matrix (Fin 1) (Fin 1) ℝ) i j := rfl

/-- `stdFullSparkFrame1x1` is in general linear position. -/
theorem inGeneralLinearPosition_stdFullSparkFrame1x1 :
    stdFullSparkFrame1x1.InGeneralLinearPosition := by
  refine (Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (le_refl 1)).mpr
    fun f ↦ ?_
  rw [Matrix.det_fin_one]
  simp [Subsingleton.elim (f 0) 0]

/-- `stdFullSparkFrame1x1` is a full-spark frame in $\mathbb{R}^1$. -/
theorem isFullSparkFrame_stdFullSparkFrame1x1 : IsFullSparkFrame stdFullSparkFrame1x1 :=
  (isFullSparkFrame_iff_inGeneralLinearPosition (le_refl 1)).mpr
    inGeneralLinearPosition_stdFullSparkFrame1x1

/-- `stdFullSparkFrame1x1` is a universal key for $\mathbb{R}^{2 \times 1}$. -/
theorem isUniversalKey_two_stdFullSparkFrame1x1 : IsUniversalKey 2 stdFullSparkFrame1x1 :=
  (isUniversalKey_two_iff_isFullSparkFrame rfl).mpr
    isFullSparkFrame_stdFullSparkFrame1x1

/-- `stdFullSparkFrame1x1` forms a phase retrievable frame in $\mathbb{R}^1$. -/
theorem isPhaseRetrievableFrame_stdFullSparkFrame1x1 :
    IsPhaseRetrievableFrame stdFullSparkFrame1x1 :=
  (isPhaseRetrievableFrame_iff_isUniversalKey_two stdFullSparkFrame1x1).mpr
    isUniversalKey_two_stdFullSparkFrame1x1

end Papers.arxiv_2306_13111
