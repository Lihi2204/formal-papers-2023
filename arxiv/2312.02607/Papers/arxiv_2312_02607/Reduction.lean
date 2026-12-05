module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Carrier, Valérian Hatey, Jean-Pierre
   Tillich, "Projective Space Stern Decoding and Application to SDitH", arXiv:2312.02607 (v1),
   https://arxiv.org/abs/2312.02607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02607.Defs

/-!
# Reduction of Fixed-Weight Syndrome Decoding to Low-Weight Codeword Search

This module formalizes Section 4 (Theorem 4.1) of `arXiv:2312.02607v1`, reducing fixed-weight
syndrome decoding `SD(H, s, t)` in an `[n, k]_q` linear code `C` to low-weight codeword search
`SD(H', 0, t)` in the augmented code `C' = C ⊔ (F ∙ z)` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

1. **Systematic presentation and augmented code (Eqs. (4.1)–(4.3))**:
   * `systematicParityCheck A`: systematic parity-check matrix `[A | I]` (`Matrix.fromCols A 1`).
   * `systematicLift s`: canonical syndrome lift `(0, s)` (`Sum.elim 0 s`) satisfying
     `(systematicParityCheck A) *ᵥ (systematicLift s) = s`.
   * `augmentedCode C z`: the augmented linear code `C ⊔ Submodule.span F {z}`
     (`\langle C, z \rangle`).
   * `systematicAugmentedGen A s`: block generator matrix `G'` of `C'` in Eq. (4.3), proved to
     generate `augmentedCode (systematicParityCheck A).checkedBy (systematicLift s)`.
2. **Core reduction lemmas (Section 4)**:
   * `augmentedCode_eq_of_mulVec_eq`: `H *ᵥ z = s` and `H *ᵥ e₀ = s` imply
     `augmentedCode H.checkedBy z = augmentedCode H.checkedBy e₀`.
   * `exists_smul_eq_of_mem_augmentedCode`: any `e ∈ augmentedCode H.checkedBy z` satisfies
     `H *ᵥ e = α • s` for some `α : F`.
   * `inv_smul_isSyndromeSolution`: when `H *ᵥ e = α • s`, `hammingNorm e = t`, and `α ≠ 0`,
     `α⁻¹ • e` solves `SD(H, s, t)`.
3. **Weight-shell coset decomposition (Section 4, proof of Theorem 4.1)**:
   * `codeWeightShell C t` and `cosetWeightShell C e₀ α t`, their disjoint partition when
     `e₀ ∉ C`, the explicit scaling equivalence `cosetWeightShell_equiv_one` for `α ≠ 0`, and
     the cardinality identity `card_codeWeightShell_augmentedCode`.
4. **Uniform parity-check expectation and Theorem 4.1**:
   * Exact expectations over uniform `H : Matrix (Fin (n - k)) (Fin n) F` for `codeWeightShell`
     (`avg_card_codeWeightShell_eq`), `cosetWeightShell C e₀ 1 t`
     (`avg_card_cosetWeightShell_one_eq`), and `codeWeightShell (augmentedCode H.checkedBy e₀) t`
     (`avg_card_codeWeightShell_augmented_eq` and `sum_card_codeWeightShell_augmented_ne_zero_eq`).
   * Reduction success probability lower bound `≥ (q - 1) / q` (`reduction_success_prob_ge`)
     and expected low-weight search bound `≤ q / (q - 1)` (`reduction_expected_calls_le`).

## Main declarations

* `Papers.«arxiv-2312.02607».systematicParityCheck`, `Papers.«arxiv-2312.02607».systematicLift`,
  `Papers.«arxiv-2312.02607».augmentedCode`, `Papers.«arxiv-2312.02607».systematicAugmentedGen`,
  `Papers.«arxiv-2312.02607».generatedBy_systematicAugmentedGen`.
* `Papers.«arxiv-2312.02607».augmentedCode_eq_of_mulVec_eq`,
  `Papers.«arxiv-2312.02607».exists_smul_eq_of_mem_augmentedCode`,
  `Papers.«arxiv-2312.02607».inv_smul_isSyndromeSolution`.
* `Papers.«arxiv-2312.02607».codeWeightShell`, `Papers.«arxiv-2312.02607».cosetWeightShell`,
  `Papers.«arxiv-2312.02607».cosetWeightShell_equiv_one`,
  `Papers.«arxiv-2312.02607».card_codeWeightShell_augmentedCode`.
* `Papers.«arxiv-2312.02607».avg_card_codeWeightShell_eq`,
  `Papers.«arxiv-2312.02607».avg_card_cosetWeightShell_one_eq`,
  `Papers.«arxiv-2312.02607».avg_card_codeWeightShell_augmented_eq`,
  `Papers.«arxiv-2312.02607».reduction_success_prob_ge`,
  `Papers.«arxiv-2312.02607».reduction_expected_calls_le`.
-/

@[expose] public section

namespace Papers.arxiv_2312_02607

open Finset Function Matrix TauCeti
open scoped BigOperators

/-! ### 1. Systematic Parity-Check Form and Augmented Code (Eqs. (4.1)–(4.3)) -/

section SystematicAndAugmented

variable {F ι κ ρ : Type*}

/-- Parity-check matrix in systematic form `H = [A | I]` (Eq. (4.1)). -/
def systematicParityCheck [Semiring F] [DecidableEq ρ] (A : Matrix ρ κ F) :
    Matrix ρ (κ ⊕ ρ) F :=
  Matrix.fromCols A 1

/-- Definitional expansion of `systematicParityCheck`. -/
theorem systematicParityCheck_def [Semiring F] [DecidableEq ρ] (A : Matrix ρ κ F) :
    systematicParityCheck A = Matrix.fromCols A 1 :=
  rfl

/-- The rows of a systematic parity-check matrix `[A | I]` are linearly independent. -/
theorem linearIndependent_row_systematicParityCheck [Semiring F] [DecidableEq ρ]
    (A : Matrix ρ κ F) :
    LinearIndependent F (systematicParityCheck A).row :=
  Matrix.linearIndependent_row_fromCols_one A

/-- Canonical lift `z = (0, s)` of a syndrome `s` to systematic coordinates (`Section 4`). -/
def systematicLift [Zero F] (s : ρ → F) : κ ⊕ ρ → F :=
  Sum.elim (0 : κ → F) s

/-- Definitional expansion of `systematicLift`. -/
theorem systematicLift_def [Zero F] (s : ρ → F) :
    (systematicLift s : κ ⊕ ρ → F) = Sum.elim (0 : κ → F) s :=
  rfl

/-- Left (information-set) coordinates of `systematicLift s` vanish. -/
@[simp, grind =]
theorem systematicLift_inl [Zero F] (s : ρ → F) (i : κ) :
    (systematicLift s : κ ⊕ ρ → F) (Sum.inl i) = 0 :=
  rfl

/-- Right (redundancy) coordinates of `systematicLift s` equal `s`. -/
@[simp, grind =]
theorem systematicLift_inr [Zero F] (s : ρ → F) (j : ρ) :
    (systematicLift s : κ ⊕ ρ → F) (Sum.inr j) = s j :=
  rfl

/-- Applying `[A | I]` to `(0, s)` recovers `s` (`Section 4`). -/
@[simp]
theorem systematicParityCheck_mulVec_systematicLift [Semiring F]
    [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ κ F) (s : ρ → F) :
    systematicParityCheck A *ᵥ (systematicLift s : κ ⊕ ρ → F) = s := by
  rw [systematicParityCheck_def, systematicLift_def, Matrix.fromCols_mulVec]
  ext j
  simp

/-- The augmented linear code `C' = ⟨C, z⟩ = C ⊔ (F ∙ z)` (Eq. (4.2)). -/
def augmentedCode [Semiring F] (C : LinearCode F ι) (z : ι → F) : LinearCode F ι :=
  C ⊔ Submodule.span F {z}

/-- Definitional expansion of `augmentedCode`. -/
theorem augmentedCode_def [Semiring F] (C : LinearCode F ι) (z : ι → F) :
    augmentedCode C z = C ⊔ Submodule.span F {z} :=
  rfl

/-- Membership characterization of `augmentedCode C z` (Eq. (4.2)): elements have the form
`c + α • z` with `c ∈ C` and `α ∈ F`. -/
@[simp, grind =]
theorem mem_augmentedCode_iff [Semiring F] {C : LinearCode F ι} {z x : ι → F} :
    x ∈ augmentedCode C z ↔ ∃ c ∈ C, ∃ α : F, c + α • z = x := by
  rw [augmentedCode_def, Submodule.mem_sup]
  constructor
  · rintro ⟨c, hc, y, hy, rfl⟩
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, hc, α, rfl⟩
  · rintro ⟨c, hc, α, rfl⟩
    exact ⟨c, hc, α • z, Submodule.mem_span_singleton.mpr ⟨α, rfl⟩, rfl⟩

/-- The original code `C` is contained in `augmentedCode C z`. -/
theorem subset_augmentedCode [Semiring F] (C : LinearCode F ι) (z : ι → F) :
    C ≤ augmentedCode C z :=
  le_sup_left

/-- The augmenting word `z` belongs to `augmentedCode C z`. -/
theorem mem_augmentedCode_self [Semiring F] (C : LinearCode F ι) (z : ι → F) :
    z ∈ augmentedCode C z :=
  mem_augmentedCode_iff.mpr ⟨0, C.zero_mem, 1, by simp⟩

/-- Augmenting `C` by a word already in `C` leaves `C` unchanged. -/
theorem augmentedCode_eq_self_of_mem [Semiring F] {C : LinearCode F ι} {z : ι → F}
    (hz : z ∈ C) :
    augmentedCode C z = C := by
  rw [augmentedCode_def, sup_eq_left, Submodule.span_singleton_le_iff_mem]
  exact hz

/-- Block generator matrix `G'` for the systematic augmented code (Eq. (4.3)):
`[[I_k, -Aᵀ], [0ᵀ, sᵀ]]`. -/
def systematicAugmentedGen [Ring F] [DecidableEq κ] (A : Matrix ρ κ F) (s : ρ → F) :
    Matrix (κ ⊕ Unit) (κ ⊕ ρ) F :=
  Matrix.fromRows
    (Matrix.fromCols (1 : Matrix κ κ F) (-Aᵀ))
    (Matrix.fromCols (0 : Matrix Unit κ F) (Matrix.replicateRow Unit s))

/-- Definitional expansion of `systematicAugmentedGen`. -/
theorem systematicAugmentedGen_def [Ring F] [DecidableEq κ] (A : Matrix ρ κ F) (s : ρ → F) :
    systematicAugmentedGen A s =
      Matrix.fromRows
        (Matrix.fromCols (1 : Matrix κ κ F) (-Aᵀ))
        (Matrix.fromCols (0 : Matrix Unit κ F) (Matrix.replicateRow Unit s)) :=
  rfl

/-- The rows of `systematicAugmentedGen A s` generate `augmentedCode C (0, s)` where `C` is
checked by `[A | I]` (Eq. (4.3)). -/
theorem generatedBy_systematicAugmentedGen [Field F]
    [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
    (A : Matrix ρ κ F) (s : ρ → F) :
    (systematicAugmentedGen A s).generatedBy =
      augmentedCode (systematicParityCheck A).checkedBy (systematicLift s) := by
  have hbase : (Matrix.fromCols (1 : Matrix κ κ F) (-Aᵀ)).generatedBy =
      (systematicParityCheck A).checkedBy := by
    have h := Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one (-Aᵀ)
    rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg] at h
    exact h
  ext x
  rw [Matrix.mem_generatedBy_iff, mem_augmentedCode_iff, ← hbase]
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(a ∘ Sum.inl) ᵥ* Matrix.fromCols (1 : Matrix κ κ F) (-Aᵀ),
      ⟨a ∘ Sum.inl, rfl⟩, a (Sum.inr ()), ?_⟩
    rw [systematicAugmentedGen_def, Matrix.vecMul_fromRows]
    congr 1
    ext (i | j) <;>
      simp [systematicLift_def, Matrix.replicateRow, Matrix.vecMul, dotProduct]
  · rintro ⟨_, ⟨u, rfl⟩, α, rfl⟩
    refine ⟨Sum.elim u (fun _ ↦ α), ?_⟩
    rw [systematicAugmentedGen_def, Matrix.vecMul_fromRows]
    congr 1
    ext (i | j) <;>
      simp [systematicLift_def, Matrix.replicateRow, Matrix.vecMul, dotProduct]

end SystematicAndAugmented

/-! ### 2. Core Reduction Equivalence (`Section 4`) -/

section CoreReduction

variable {F ι ρ : Type*}

/-- Any two vectors `z` and `e₀` with the same syndrome `s` generate the same augmented code
`⟨C, z⟩ = ⟨C, e₀⟩` (Section 4, proof of Theorem 4.1). -/
theorem augmentedCode_eq_of_mulVec_eq [Field F] [Fintype ι]
    {H : Matrix ρ ι F} {z e₀ : ι → F} {s : ρ → F}
    (hz : H *ᵥ z = s) (he₀ : H *ᵥ e₀ = s) :
    augmentedCode H.checkedBy z = augmentedCode H.checkedBy e₀ := by
  have hdiff : z - e₀ ∈ H.checkedBy := by
    rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, hz, he₀, sub_self]
  have hdiff' : e₀ - z ∈ H.checkedBy := by
    rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, he₀, hz, sub_self]
  refine le_antisymm ?_ ?_
  · rw [augmentedCode_def]
    refine sup_le (subset_augmentedCode _ _) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact mem_augmentedCode_iff.mpr ⟨z - e₀, hdiff, 1, by simp⟩
  · rw [augmentedCode_def]
    refine sup_le (subset_augmentedCode _ _) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact mem_augmentedCode_iff.mpr ⟨e₀ - z, hdiff', 1, by simp⟩

/-- Every codeword `e` in `⟨H.checkedBy, z⟩` has syndrome `H *ᵥ e = α • s` for some scalar `α : F`
whenever `H *ᵥ z = s` (`Section 4`). -/
theorem exists_smul_eq_of_mem_augmentedCode [Field F] [Fintype ι]
    {H : Matrix ρ ι F} {z e : ι → F} {s : ρ → F}
    (hz : H *ᵥ z = s) (he : e ∈ augmentedCode H.checkedBy z) :
    ∃ α : F, H *ᵥ e = α • s := by
  obtain ⟨c, hc, α, rfl⟩ := mem_augmentedCode_iff.mp he
  rw [Matrix.mem_checkedBy_iff] at hc
  refine ⟨α, ?_⟩
  rw [Matrix.mulVec_add, hc, zero_add, Matrix.mulVec_smul, hz]

/-- Rescaling a weight-`t` vector `e` with `H *ᵥ e = α • s` and `α ≠ 0` by `α⁻¹` yields a
solution to `SD(H, s, t)` (`Section 4`). -/
theorem inv_smul_isSyndromeSolution [Field F] [DecidableEq F] [Fintype ι]
    {H : Matrix ρ ι F} {s : ρ → F} {t : ℕ} {e : ι → F} {α : F}
    (he : H *ᵥ e = α • s) (hwt : hammingNorm e = t) (hα : α ≠ 0) :
    IsSyndromeSolution H s t (α⁻¹ • e) := by
  rw [isSyndromeSolution_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_smul, he, smul_smul, inv_mul_cancel₀ hα, one_smul]
  · rw [hammingNorm_smul (fun _ _ _ h ↦ mul_right_injective₀ (inv_ne_zero hα) h), hwt]

/-- When `H *ᵥ e = α • s` and `e ∉ H.checkedBy`, the scalar `α` is nonzero. -/
theorem smul_ne_zero_of_mulVec_eq_smul [Field F] [Fintype ι]
    {H : Matrix ρ ι F} {s : ρ → F} {e : ι → F} {α : F}
    (he : H *ᵥ e = α • s) (hnot : e ∉ H.checkedBy) :
    α ≠ 0 := by
  intro hα
  apply hnot
  rw [Matrix.mem_checkedBy_iff, he, hα, zero_smul]

end CoreReduction

/-! ### 3. Weight-Shell Coset Decomposition (Section 4, Proof of Theorem 4.1) -/

section WeightShellCosets

variable {F ι : Type*}

/-- The finite set `C(t) = {e ∈ C : |e| = t}` of weight-`t` codewords in `C` (`Section 4`). -/
noncomputable def codeWeightShell [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (t : ℕ) : Finset (ι → F) := by
  classical
  exact (weightShell ι F t).filter fun e ↦ e ∈ C

/-- Definitional expansion of `codeWeightShell`. -/
theorem codeWeightShell_def [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (t : ℕ) :
    codeWeightShell C t =
      let _ := Classical.decPred (· ∈ C)
      (weightShell ι F t).filter fun e ↦ e ∈ C := by
  unfold codeWeightShell
  congr 1

/-- Membership characterization of `codeWeightShell`. -/
@[simp, grind =]
theorem mem_codeWeightShell [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    {C : LinearCode F ι} {t : ℕ} {e : ι → F} :
    e ∈ codeWeightShell C t ↔ e ∈ C ∧ hammingNorm e = t := by
  classical
  rw [codeWeightShell_def]
  simp only [Finset.mem_filter, mem_weightShell, and_comm]

/-- For `C = H.checkedBy`, `codeWeightShell H.checkedBy t` coincides with
`syndromeSolutionSet H 0 t`. -/
theorem codeWeightShell_checkedBy_eq_syndromeSolutionSet [Field F] [DecidableEq F]
    [Fintype ι] {ρ : Type*} [Fintype ρ] [Fintype F]
    (H : Matrix ρ ι F) (t : ℕ) :
    codeWeightShell H.checkedBy t = syndromeSolutionSet H 0 t := by
  ext e
  rw [mem_codeWeightShell, mem_syndromeSolutionSet_zero_iff]

/-- The coset weight shell `C'_α(t) = {c + α • e₀ : c ∈ C and |c + α • e₀| = t}` (`Section 4`). -/
noncomputable def cosetWeightShell [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (e₀ : ι → F) (α : F) (t : ℕ) : Finset (ι → F) := by
  classical
  exact (weightShell ι F t).filter fun x ↦ ∃ c ∈ C, c + α • e₀ = x

/-- Definitional expansion of `cosetWeightShell`. -/
theorem cosetWeightShell_def [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (e₀ : ι → F) (α : F) (t : ℕ) :
    cosetWeightShell C e₀ α t =
      let _ := Classical.decPred fun x ↦ ∃ c ∈ C, c + α • e₀ = x
      (weightShell ι F t).filter fun x ↦ ∃ c ∈ C, c + α • e₀ = x := by
  unfold cosetWeightShell
  congr 1

/-- Membership characterization of `cosetWeightShell`. -/
@[simp, grind =]
theorem mem_cosetWeightShell [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    {C : LinearCode F ι} {e₀ x : ι → F} {α : F} {t : ℕ} :
    x ∈ cosetWeightShell C e₀ α t ↔ (∃ c ∈ C, c + α • e₀ = x) ∧ hammingNorm x = t := by
  classical
  rw [cosetWeightShell_def]
  simp only [Finset.mem_filter, mem_weightShell, and_comm]

/-- Difference characterization of `cosetWeightShell` over a ring. -/
theorem mem_cosetWeightShell_iff_sub [Ring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    {C : LinearCode F ι} {e₀ x : ι → F} {α : F} {t : ℕ} :
    x ∈ cosetWeightShell C e₀ α t ↔ x - α • e₀ ∈ C ∧ hammingNorm x = t := by
  rw [mem_cosetWeightShell]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc
  · intro hx
    exact ⟨x - α • e₀, hx, sub_add_cancel x (α • e₀)⟩

/-- At `α = 0`, `cosetWeightShell C e₀ 0 t` reduces to `codeWeightShell C t`. -/
@[simp]
theorem cosetWeightShell_zero [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (e₀ : ι → F) (t : ℕ) :
    cosetWeightShell C e₀ 0 t = codeWeightShell C t := by
  ext x
  simp [mem_cosetWeightShell, mem_codeWeightShell]

/-- For `C = H.checkedBy` and `α = 1`, `cosetWeightShell H.checkedBy e₀ 1 t` equals
`syndromeSolutionSet H (H *ᵥ e₀) t`. -/
theorem cosetWeightShell_checkedBy_one_eq_syndromeSolutionSet [Field F] [DecidableEq F]
    [Fintype ι] {ρ : Type*} [Fintype ρ] [Fintype F]
    (H : Matrix ρ ι F) (e₀ : ι → F) (t : ℕ) :
    cosetWeightShell H.checkedBy e₀ 1 t = syndromeSolutionSet H (H *ᵥ e₀) t := by
  ext x
  rw [mem_cosetWeightShell_iff_sub, mem_syndromeSolutionSet, isSyndromeSolution_iff,
    Matrix.mem_checkedBy_iff, one_smul, Matrix.mulVec_sub, sub_eq_zero, and_comm]

/-- Union decomposition of `codeWeightShell (augmentedCode C e₀) t` over `α : F`. -/
theorem codeWeightShell_augmentedCode_eq_biUnion [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (e₀ : ι → F) (t : ℕ) :
    codeWeightShell (augmentedCode C e₀) t =
      Finset.univ.biUnion fun α : F ↦ cosetWeightShell C e₀ α t := by
  ext x
  simp only [mem_codeWeightShell, mem_augmentedCode_iff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, mem_cosetWeightShell]
  tauto

/-- When `e₀ ∉ C`, the coset weight shells `cosetWeightShell C e₀ α t` (`α : F`) are pairwise
disjoint (`Section 4`). -/
theorem pairwiseDisjoint_cosetWeightShell [Field F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    {C : LinearCode F ι} {e₀ : ι → F} (he₀ : e₀ ∉ C) (t : ℕ) :
    (Set.univ : Set F).PairwiseDisjoint fun α ↦ cosetWeightShell C e₀ α t := by
  intro α _ β _ hαβ
  change Disjoint (cosetWeightShell C e₀ α t) (cosetWeightShell C e₀ β t)
  rw [Finset.disjoint_left]
  intro x hxα hxβ
  obtain ⟨hα, _⟩ := mem_cosetWeightShell_iff_sub.mp hxα
  obtain ⟨hβ, _⟩ := mem_cosetWeightShell_iff_sub.mp hxβ
  have hsub : (β - α) • e₀ ∈ C := by
    have heq : (x - α • e₀) - (x - β • e₀) = (β - α) • e₀ := by
      rw [sub_smul]
      abel
    rw [← heq]
    exact C.sub_mem hα hβ
  have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  apply he₀
  have hmem := C.smul_mem (β - α)⁻¹ hsub
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmem

/-- Explicit scaling bijection `x ↦ α⁻¹ * β • x` between `cosetWeightShell C e₀ α t` and
`cosetWeightShell C e₀ β t` for nonzero scalars `α, β ≠ 0` (`Section 4`). -/
noncomputable def cosetWeightShell_equiv [Field F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (e₀ : ι → F) {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0) (t : ℕ) :
    cosetWeightShell C e₀ α t ≃ cosetWeightShell C e₀ β t where
  toFun x :=
    ⟨(α⁻¹ * β) • x.1, by
      obtain ⟨hx, hwt⟩ := mem_cosetWeightShell_iff_sub.mp x.2
      rw [mem_cosetWeightShell_iff_sub]
      refine ⟨?_, ?_⟩
      · have heq : (α⁻¹ * β) • x.1 - β • e₀ = (α⁻¹ * β) • (x.1 - α • e₀) := by
          rw [smul_sub, smul_smul, mul_assoc, mul_comm β α, ← mul_assoc, inv_mul_cancel₀ hα,
            one_mul]
        rw [heq]
        exact C.smul_mem _ hx
      · rw [hammingNorm_smul
            (fun _ _ _ h ↦ mul_right_injective₀ (mul_ne_zero (inv_ne_zero hα) hβ) h), hwt]⟩
  invFun y :=
    ⟨(β⁻¹ * α) • y.1, by
      obtain ⟨hy, hwt⟩ := mem_cosetWeightShell_iff_sub.mp y.2
      rw [mem_cosetWeightShell_iff_sub]
      refine ⟨?_, ?_⟩
      · have heq : (β⁻¹ * α) • y.1 - α • e₀ = (β⁻¹ * α) • (y.1 - β • e₀) := by
          rw [smul_sub, smul_smul, mul_assoc, mul_comm α β, ← mul_assoc, inv_mul_cancel₀ hβ,
            one_mul]
        rw [heq]
        exact C.smul_mem _ hy
      · rw [hammingNorm_smul
            (fun _ _ _ h ↦ mul_right_injective₀ (mul_ne_zero (inv_ne_zero hβ) hα) h), hwt]⟩
  left_inv x := by
    ext1
    dsimp only
    rw [smul_smul]
    have hmul : (β⁻¹ * α) * (α⁻¹ * β) = 1 := by
      calc (β⁻¹ * α) * (α⁻¹ * β) = β⁻¹ * (α * α⁻¹) * β := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hα, mul_one, inv_mul_cancel₀ hβ]
    rw [hmul, one_smul]
  right_inv y := by
    ext1
    dsimp only
    rw [smul_smul]
    have hmul : (α⁻¹ * β) * (β⁻¹ * α) = 1 := by
      calc (α⁻¹ * β) * (β⁻¹ * α) = α⁻¹ * (β * β⁻¹) * α := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hβ, mul_one, inv_mul_cancel₀ hα]
    rw [hmul, one_smul]

/-- Explicit scaling bijection `x ↦ α⁻¹ • x` between `cosetWeightShell C e₀ α t` and
`cosetWeightShell C e₀ 1 t` for `α ≠ 0`. -/
noncomputable def cosetWeightShell_equiv_one [Field F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (e₀ : ι → F) {α : F} (hα : α ≠ 0) (t : ℕ) :
    cosetWeightShell C e₀ α t ≃ cosetWeightShell C e₀ 1 t :=
  cosetWeightShell_equiv C e₀ hα one_ne_zero t

/-- Every nonzero coset weight shell `cosetWeightShell C e₀ α t` (`α ≠ 0`) has the same
cardinality as `cosetWeightShell C e₀ 1 t` (`Section 4`). -/
theorem card_cosetWeightShell_eq_one [Field F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (e₀ : ι → F) {α : F} (hα : α ≠ 0) (t : ℕ) :
    (cosetWeightShell C e₀ α t).card = (cosetWeightShell C e₀ 1 t).card := by
  simpa using Fintype.card_congr (cosetWeightShell_equiv_one C e₀ hα t)

/-- Exact cardinality of `codeWeightShell (augmentedCode C e₀) t` when `e₀ ∉ C` (Section 4,
proof of Theorem 4.1): `|C'(t)| = |C(t)| + (q - 1) * |C'_1(t)|`. -/
theorem card_codeWeightShell_augmentedCode [Field F] [DecidableEq F]
    [Fintype ι] [Fintype F]
    {C : LinearCode F ι} {e₀ : ι → F} (he₀ : e₀ ∉ C) (t : ℕ) :
    (codeWeightShell (augmentedCode C e₀) t).card =
      (codeWeightShell C t).card +
        (Fintype.card F - 1) * (cosetWeightShell C e₀ 1 t).card := by
  rw [codeWeightShell_augmentedCode_eq_biUnion,
    Finset.card_biUnion fun α _ β _ h ↦
      pairwiseDisjoint_cosetWeightShell he₀ t (Set.mem_univ α) (Set.mem_univ β) h]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), cosetWeightShell_zero]
  congr 1
  have hconst : ∀ α ∈ Finset.univ.erase (0 : F),
      (cosetWeightShell C e₀ α t).card = (cosetWeightShell C e₀ 1 t).card := fun α hα ↦
    card_cosetWeightShell_eq_one C e₀ (Finset.ne_of_mem_erase hα) t
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul]

end WeightShellCosets

/-! ### 4. Uniform Parity-Check Expectation (Section 4, Proof of Theorem 4.1) -/

section UniformReductionExpectation

/-- Sum over all `r × n` matrices `H` over `F` of the number of weight-`t` codewords in
`H.checkedBy`, for `1 ≤ t`. -/
theorem sum_card_codeWeightShell_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n t : ℕ} (ht : 1 ≤ t) :
    ∑ H : Matrix (Fin r) (Fin n) F, (codeWeightShell H.checkedBy t).card =
      hammingSphereVolume (Fintype.card F) n t * Fintype.card F ^ (r * (n - 1)) := by
  classical
  have hswap : ∑ H : Matrix (Fin r) (Fin n) F, (codeWeightShell H.checkedBy t).card =
      ∑ e ∈ weightShell (Fin n) F t,
        (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e = 0).card := by
    simp_rw [codeWeightShell_def, Finset.card_filter, Matrix.mem_checkedBy_iff]
    rw [Finset.sum_comm]
  have hterm : ∀ e ∈ weightShell (Fin n) F t,
      (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e = 0).card =
        Fintype.card F ^ (r * (n - 1)) := by
    intro e he
    rw [mem_weightShell] at he
    have hd : e ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at he
      omega
    convert card_matrices_mulVec_eq_zero (r := r) hd
  rw [hswap, Finset.sum_congr rfl hterm, Finset.sum_const, card_weightShell, Fintype.card_fin,
    hammingSphereVolume_def, smul_eq_mul]

/-- Average over uniform `H : Matrix (Fin (n - k)) (Fin n) F` of `|C_H(t)|` (Section 4, proof of
Theorem 4.1): `\mathbb{E}_H[|\C_H(t)|] = \binom{n}{t}(q - 1)^t / q^{n - k}`. -/
theorem avg_card_codeWeightShell_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k t : ℕ} (hk : k ≤ n) (ht : 1 ≤ t) (htn : t ≤ n) :
    (∑ H : Matrix (Fin (n - k)) (Fin n) F,
        (codeWeightShell H.checkedBy t).card : ℝ) /
      (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) =
      (hammingSphereVolume (Fintype.card F) n t : ℝ) /
        (Fintype.card F : ℝ) ^ (n - k) := by
  have hn : 1 ≤ n := le_trans ht htn
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
  have hcard_mat : (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) =
      (Fintype.card F : ℝ) ^ ((n - k) * n) := by
    have hc : Fintype.card (Matrix (Fin (n - k)) (Fin n) F) =
        Fintype.card F ^ ((n - k) * n) := by
      change Fintype.card (Fin (n - k) → Fin n → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        Nat.mul_comm]
    exact_mod_cast hc
  have hsum : (∑ H : Matrix (Fin (n - k)) (Fin n) F,
      (codeWeightShell H.checkedBy t).card : ℝ) =
      (hammingSphereVolume (Fintype.card F) n t : ℝ) *
        (Fintype.card F : ℝ) ^ ((n - k) * (n - 1)) := by
    exact_mod_cast sum_card_codeWeightShell_eq (F := F) (r := n - k) ht
  have hexp : (n - k) * (n - 1) + (n - k) = (n - k) * n := by
    calc (n - k) * (n - 1) + (n - k)
        = (n - k) * (n - 1 + 1) := by ring
      _ = (n - k) * n := by rw [Nat.sub_add_cancel hn]
  have _ := hk
  rw [hsum, hcard_mat, div_eq_div_iff (pow_ne_zero _ hq_ne) (pow_ne_zero _ hq_ne)]
  calc (hammingSphereVolume (Fintype.card F) n t : ℝ) *
        (Fintype.card F : ℝ) ^ ((n - k) * (n - 1)) * (Fintype.card F : ℝ) ^ (n - k)
      = (hammingSphereVolume (Fintype.card F) n t : ℝ) *
          ((Fintype.card F : ℝ) ^ ((n - k) * (n - 1)) * (Fintype.card F : ℝ) ^ (n - k)) := by ring
    _ = (hammingSphereVolume (Fintype.card F) n t : ℝ) *
          (Fintype.card F : ℝ) ^ ((n - k) * (n - 1) + (n - k)) := by rw [← pow_add]
    _ = (hammingSphereVolume (Fintype.card F) n t : ℝ) *
          (Fintype.card F : ℝ) ^ ((n - k) * n) := by rw [hexp]

/-- Sum over all `r × n` matrices `H` of `|C'_{H,1}(t)|` for fixed `e₀` of weight `t ≥ 1`. -/
theorem sum_card_cosetWeightShell_one_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n t : ℕ} (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t) :
    ∑ H : Matrix (Fin r) (Fin n) F, (cosetWeightShell H.checkedBy e₀ 1 t).card =
      Fintype.card F ^ (r * n) +
        (hammingSphereVolume (Fintype.card F) n t - 1) * Fintype.card F ^ (r * (n - 1)) := by
  simp_rw [cosetWeightShell_checkedBy_one_eq_syndromeSolutionSet]
  exact sum_card_syndromeSolutionSet_eq ht he₀

/-- Average over uniform `H : Matrix (Fin (n - k)) (Fin n) F` of `|C'_{H,1}(t)|`:
`\mathbb{E}_H[|\C'_{H,1}(t)|] = 1 - 1 / q^{n - k} + \mathbb{E}_H[|\C_H(t)|]`. -/
theorem avg_card_cosetWeightShell_one_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k t : ℕ} (hk : k ≤ n) (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t) :
    (∑ H : Matrix (Fin (n - k)) (Fin n) F,
        (cosetWeightShell H.checkedBy e₀ 1 t).card : ℝ) /
      (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) =
      1 - 1 / (Fintype.card F : ℝ) ^ (n - k) +
        (∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell H.checkedBy t).card : ℝ) /
          (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) := by
  have htn : t ≤ n := by
    have hle : hammingNorm e₀ ≤ Fintype.card (Fin n) := hammingNorm_le_card_fintype
    rwa [he₀, Fintype.card_fin] at hle
  simp_rw [cosetWeightShell_checkedBy_one_eq_syndromeSolutionSet]
  rw [avg_card_syndromeSolutionSet_eq hk ht he₀, avg_card_codeWeightShell_eq hk ht htn,
    expectedSyndromeSolutions_def]
  ring

/-- For two linearly independent vectors `e₀, e₁ : Fin n → F`, the number of `r × n` matrices `H`
satisfying `H *ᵥ e₀ = 0 ∧ H *ᵥ e₁ = 0` is `q^{r * (n - 2)}`. -/
private theorem card_matrices_mulVec_eq_zero_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n : ℕ} {e₀ e₁ : Fin n → F} (he₀ : e₀ ≠ 0) (hli : ∀ β : F, e₁ ≠ β • e₀) :
    (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e₀ = 0 ∧ H *ᵥ e₁ = 0).card =
      Fintype.card F ^ (r * (n - 2)) := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp he₀
  have hj₀' : e₀ j₀ ≠ 0 := hj₀
  let c : F := e₁ j₀ * (e₀ j₀)⁻¹
  let d : Fin n → F := e₁ - c • e₀
  have hd_j₀ : d j₀ = 0 := by
    simp [d, c, mul_assoc, inv_mul_cancel₀ hj₀']
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (hli c)
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hd_ne
  have hj₁' : d j₁ ≠ 0 := hj₁
  have hj₀₁ : j₁ ≠ j₀ := by
    intro h
    rw [h] at hj₁'
    exact hj₁' hd_j₀
  have hiff : ∀ H : Matrix (Fin r) (Fin n) F,
      (H *ᵥ e₀ = 0 ∧ H *ᵥ e₁ = 0) ↔ (H *ᵥ e₀ = 0 ∧ H *ᵥ d = 0) := by
    intro H
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hd0⟩ ↦ ⟨h0, ?_⟩⟩
    · simp [d, Matrix.mulVec_sub, Matrix.mulVec_smul, h0, h1]
    · have he1 : e₁ = d + c • e₀ := (sub_add_cancel e₁ (c • e₀)).symm
      rw [he1, Matrix.mulVec_add, Matrix.mulVec_smul, h0, hd0, smul_zero, add_zero]
  have hfilt : (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦
      H *ᵥ e₀ = 0 ∧ H *ᵥ e₁ = 0) =
      Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e₀ = 0 ∧ H *ᵥ d = 0 := by
    ext H
    simp [hiff H]
  rw [hfilt]
  let S : Finset (Fin n) := {j₀, j₁}
  let Rest := {i : Fin n // i ∉ S}
  let val1 (W : Fin r → Rest → F) (s : Fin r) : F :=
    -(∑ k : Rest, W s k * d k.1) * (d j₁)⁻¹
  let entry (W : Fin r → Rest → F) (s : Fin r) (j : Fin n) : F :=
    if hj0 : j = j₀ then
      -(∑ i : {i : Fin n // i ≠ j₀},
        (if hi1 : i.1 = j₁ then val1 W s
         else W s ⟨i.1, by
           simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
           exact ⟨i.2, hi1⟩⟩) * e₀ i.1) * (e₀ j₀)⁻¹
    else if hj1 : j = j₁ then val1 W s
    else W s ⟨j, by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hj0, hj1⟩⟩
  let eqv : {H : Matrix (Fin r) (Fin n) F // H *ᵥ e₀ = 0 ∧ H *ᵥ d = 0} ≃ (Fin r → Rest → F) :=
    { toFun := fun H s i ↦ H.1 s i.1
      invFun := fun W ↦
        ⟨fun s j ↦ entry W s j,
         by
           refine ⟨?_, ?_⟩
           · ext s
             simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
             rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
             have h0 : entry W s j₀ * e₀ j₀ =
                 -(∑ i : {i : Fin n // i ≠ j₀},
                   (if hi1 : i.1 = j₁ then val1 W s
                    else W s ⟨i.1, by
                      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨i.2, hi1⟩⟩) * e₀ i.1) := by
               dsimp only [entry]
               rw [dite_eq_left (rfl : j₀ = j₀), mul_assoc, inv_mul_cancel₀ hj₀', mul_one]
             have hsum : ∑ i ∈ Finset.univ.erase j₀, entry W s i * e₀ i =
                 ∑ i : {i : Fin n // i ≠ j₀},
                   (if hi1 : i.1 = j₁ then val1 W s
                    else W s ⟨i.1, by
                      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨i.2, hi1⟩⟩) * e₀ i.1 := by
               rw [← Finset.sum_coe_sort (Finset.univ.erase j₀)]
               refine Finset.sum_equiv
                 { toFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
                   invFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
                   left_inv := fun _ ↦ rfl
                   right_inv := fun _ ↦ rfl }
                 (fun _ ↦ by simp)
                 (fun i _ ↦ ?_)
               have hi : i.1 ≠ j₀ := (Finset.mem_erase.mp i.2).1
               dsimp only [entry]
               rw [dite_eq_right hi]
               rfl
             rw [h0, hsum, neg_add_cancel]
           · ext s
             simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
             rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hd_j₀, mul_zero,
               zero_add]
             have hj₁_mem : j₁ ∈ Finset.univ.erase j₀ :=
               Finset.mem_erase.mpr ⟨hj₀₁, Finset.mem_univ _⟩
             rw [← Finset.add_sum_erase (Finset.univ.erase j₀) _ hj₁_mem]
             have h1 : entry W s j₁ * d j₁ = -(∑ k : Rest, W s k * d k.1) := by
               dsimp only [entry, val1]
               rw [dite_eq_right hj₀₁, dite_eq_left (rfl : j₁ = j₁), mul_assoc,
                 inv_mul_cancel₀ hj₁', mul_one]
             have hrest_sum :
                 ∑ i ∈ (Finset.univ.erase j₀).erase j₁, entry W s i * d i =
                 ∑ k : Rest, W s k * d k.1 := by
               rw [← Finset.sum_coe_sort ((Finset.univ.erase j₀).erase j₁)]
               refine Finset.sum_equiv
                 { toFun := fun i ↦ ⟨i.1, by
                     have h1 := Finset.mem_erase.mp i.2
                     have h0 := Finset.mem_erase.mp h1.2
                     simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                     exact ⟨h0.1, h1.1⟩⟩
                   invFun := fun k ↦ ⟨k.1, by
                     have hk := k.2
                     simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                     exact Finset.mem_erase.mpr
                       ⟨hk.2, Finset.mem_erase.mpr ⟨hk.1, Finset.mem_univ _⟩⟩⟩
                   left_inv := fun _ ↦ rfl
                   right_inv := fun _ ↦ rfl }
                 (fun _ ↦ by simp)
                 (fun i _ ↦ ?_)
               have h1' := Finset.mem_erase.mp i.2
               have h0' := Finset.mem_erase.mp h1'.2
               dsimp only [entry]
               rw [dite_eq_right h0'.1, dite_eq_right h1'.1]
               rfl
             rw [h1, hrest_sum, neg_add_cancel]⟩
      left_inv := by
        rintro ⟨H, hH0, hHd⟩
        ext s j
        dsimp only [entry]
        by_cases hj0 : j = j₀
        · subst hj0
          rw [dite_eq_left (rfl : j = j)]
          have hd_eq : ∀ i : {i : Fin n // i ≠ j},
              (if hi1 : i.1 = j₁ then val1 (fun s k ↦ H s k.1) s else H s i.1) = H s i.1 := by
            intro i
            by_cases hi1 : i.1 = j₁
            · rw [dite_eq_left hi1]
              dsimp only [val1]
              have hs1 : (H *ᵥ d) s = 0 := congrFun hHd s
              simp only [Matrix.mulVec, dotProduct] at hs1
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hd_j₀, mul_zero,
                zero_add] at hs1
              have hj₁_mem : j₁ ∈ Finset.univ.erase j :=
                Finset.mem_erase.mpr ⟨hj₀₁, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hj₁_mem] at hs1
              have hsub1 : ∑ k : Rest, H s k.1 * d k.1 =
                  ∑ i' ∈ (Finset.univ.erase j).erase j₁, H s i' * d i' := by
                rw [← Finset.sum_coe_sort ((Finset.univ.erase j).erase j₁)]
                exact Finset.sum_equiv
                  { toFun := fun k ↦ ⟨k.1, by
                      have hk := k.2
                      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                      exact Finset.mem_erase.mpr
                        ⟨hk.2, Finset.mem_erase.mpr ⟨hk.1, Finset.mem_univ _⟩⟩⟩
                    invFun := fun i' ↦ ⟨i'.1, by
                      have h1 := Finset.mem_erase.mp i'.2
                      have h0 := Finset.mem_erase.mp h1.2
                      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨h0.1, h1.1⟩⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
                  (fun _ ↦ by simp) (fun _ _ ↦ rfl)
              rw [hsub1, hi1]
              have hneg1 : H s j₁ * d j₁ =
                  -(∑ i' ∈ (Finset.univ.erase j).erase j₁, H s i' * d i') :=
                eq_neg_of_add_eq_zero_left hs1
              rw [← hneg1, mul_assoc, mul_inv_cancel₀ hj₁', mul_one]
            · rw [dite_eq_right hi1]
          simp_rw [hd_eq]
          have hs0 : (H *ᵥ e₀) s = 0 := congrFun hH0 s
          simp only [Matrix.mulVec, dotProduct] at hs0
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hs0
          have hsub0 : ∑ i : {i : Fin n // i ≠ j}, H s i.1 * e₀ i.1 =
              ∑ i ∈ Finset.univ.erase j, H s i * e₀ i := by
            rw [← Finset.sum_coe_sort (Finset.univ.erase j)]
            exact Finset.sum_equiv
              { toFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
                invFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
              (fun _ ↦ by simp) (fun _ _ ↦ rfl)
          rw [hsub0]
          have hneg0 : H s j * e₀ j = -(∑ i ∈ Finset.univ.erase j, H s i * e₀ i) :=
            eq_neg_of_add_eq_zero_left hs0
          rw [← hneg0, mul_assoc, mul_inv_cancel₀ hj₀', mul_one]
        · rw [dite_eq_right hj0]
          by_cases hj1 : j = j₁
          · subst hj1
            rw [dite_eq_left (rfl : j = j)]
            dsimp only [val1]
            have hs1 : (H *ᵥ d) s = 0 := congrFun hHd s
            simp only [Matrix.mulVec, dotProduct] at hs1
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hd_j₀, mul_zero,
              zero_add] at hs1
            have hj₁_mem : j ∈ Finset.univ.erase j₀ :=
              Finset.mem_erase.mpr ⟨hj₀₁, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase (Finset.univ.erase j₀) _ hj₁_mem] at hs1
            have hsub1 : ∑ k : Rest, H s k.1 * d k.1 =
                ∑ i' ∈ (Finset.univ.erase j₀).erase j, H s i' * d i' := by
              rw [← Finset.sum_coe_sort ((Finset.univ.erase j₀).erase j)]
              exact Finset.sum_equiv
                { toFun := fun k ↦ ⟨k.1, by
                    have hk := k.2
                    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                    exact Finset.mem_erase.mpr
                      ⟨hk.2, Finset.mem_erase.mpr ⟨hk.1, Finset.mem_univ _⟩⟩⟩
                  invFun := fun i' ↦ ⟨i'.1, by
                    have h1 := Finset.mem_erase.mp i'.2
                    have h0 := Finset.mem_erase.mp h1.2
                    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨h0.1, h1.1⟩⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
                (fun _ ↦ by simp) (fun _ _ ↦ rfl)
            rw [hsub1]
            have hneg1 : H s j * d j = -(∑ i' ∈ (Finset.univ.erase j₀).erase j, H s i' * d i') :=
              eq_neg_of_add_eq_zero_left hs1
            rw [← hneg1, mul_assoc, mul_inv_cancel₀ hj₁', mul_one]
          · rw [dite_eq_right hj1]
      right_inv := by
        intro W
        ext s k
        dsimp only [entry]
        have hk := k.2
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [dite_eq_right hk.1, dite_eq_right hk.2] }
  have hS_card : S.card = 2 := Finset.card_pair hj₀₁.symm
  have hrest_card : Fintype.card Rest = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card]
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, hrest_card, ← pow_mul, Nat.mul_comm]

/-- Sum over all `r × n` matrices `H` with `e₀ ∈ H.checkedBy` of `|C_H(t)|`, for a fixed weight-`t`
vector `e₀` (`1 ≤ t`). -/
private theorem sum_card_codeWeightShell_if_mem_checkedBy_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n t : ℕ} (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t) :
    ∑ H : Matrix (Fin r) (Fin n) F,
        (if H *ᵥ e₀ = 0 then (codeWeightShell H.checkedBy t).card else 0) =
      (Fintype.card F - 1) * Fintype.card F ^ (r * (n - 1)) +
        (hammingSphereVolume (Fintype.card F) n t - (Fintype.card F - 1)) *
          Fintype.card F ^ (r * (n - 2)) := by
  classical
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at he₀
    omega
  let multSet : Finset (Fin n → F) := Finset.univ.image fun β : Fˣ ↦ (β : F) • e₀
  have hmult_sub : multSet ⊆ weightShell (Fin n) F t := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨β, _, rfl⟩
    rw [mem_weightShell, hammingNorm_smul (fun _ _ _ h ↦ mul_right_injective₀ β.ne_zero h), he₀]
  have hmult_card : multSet.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ (fun β₁ β₂ h ↦
      Units.ext (smul_left_injective F he₀_ne h)), Finset.card_univ, Fintype.card_units]
  have hswap :
      ∑ H : Matrix (Fin r) (Fin n) F,
        (if H *ᵥ e₀ = 0 then (codeWeightShell H.checkedBy t).card else 0) =
      ∑ e ∈ weightShell (Fin n) F t,
        (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦
          H *ᵥ e₀ = 0 ∧ H *ᵥ e = 0).card := by
    calc ∑ H : Matrix (Fin r) (Fin n) F,
          (if H *ᵥ e₀ = 0 then (codeWeightShell H.checkedBy t).card else 0)
        = ∑ H : Matrix (Fin r) (Fin n) F,
            ∑ e ∈ weightShell (Fin n) F t, if H *ᵥ e₀ = 0 ∧ H *ᵥ e = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          by_cases hH : H *ᵥ e₀ = 0
          · rw [ite_eq_left hH, codeWeightShell_def, Finset.card_filter]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            by_cases he : H *ᵥ e = 0
            · have hm : e ∈ H.checkedBy := Matrix.mem_checkedBy_iff.mpr he
              rw [ite_eq_left hm, ite_eq_left ⟨hH, he⟩]
            · have hm : e ∉ H.checkedBy := fun h ↦ he (Matrix.mem_checkedBy_iff.mp h)
              rw [ite_eq_right hm, ite_eq_right fun h ↦ he h.2]
          · rw [ite_eq_right hH]
            symm
            refine Finset.sum_eq_zero fun e _ ↦ ?_
            rw [ite_eq_right]
            exact fun h ↦ hH h.1
      _ = ∑ e ∈ weightShell (Fin n) F t,
            ∑ H : Matrix (Fin r) (Fin n) F, if H *ᵥ e₀ = 0 ∧ H *ᵥ e = 0 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ e ∈ weightShell (Fin n) F t,
            (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦
              H *ᵥ e₀ = 0 ∧ H *ᵥ e = 0).card := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.card_filter]
  rw [hswap, ← Finset.sum_sdiff hmult_sub]
  have hterm_mult : ∀ e ∈ multSet,
      (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦
        H *ᵥ e₀ = 0 ∧ H *ᵥ e = 0).card = Fintype.card F ^ (r * (n - 1)) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨β, _, rfl⟩
    have hfilt : (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦
        H *ᵥ e₀ = 0 ∧ H *ᵥ ((β : F) • e₀) = 0) =
        Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e₀ = 0 := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro h0
      rw [Matrix.mulVec_smul, h0, smul_zero]
    rw [hfilt]
    convert card_matrices_mulVec_eq_zero (r := r) he₀_ne
  have hterm_nonmult : ∀ e ∈ weightShell (Fin n) F t \ multSet,
      (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦
        H *ᵥ e₀ = 0 ∧ H *ᵥ e = 0).card = Fintype.card F ^ (r * (n - 2)) := by
    intro e he
    obtain ⟨he_shell, he_not⟩ := Finset.mem_sdiff.mp he
    rw [mem_weightShell] at he_shell
    have hli : ∀ β : F, e ≠ β • e₀ := by
      intro β hβ
      by_cases hβ0 : β = 0
      · rw [hβ, hβ0, zero_smul, hammingNorm_zero] at he_shell
        omega
      · apply he_not
        exact Finset.mem_image.mpr ⟨Units.mk0 β hβ0, Finset.mem_univ _, hβ.symm⟩
    convert card_matrices_mulVec_eq_zero_two (r := r) he₀_ne hli
  rw [Finset.sum_congr rfl hterm_mult, Finset.sum_congr rfl hterm_nonmult,
    Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset hmult_sub,
    hmult_card, card_weightShell, Fintype.card_fin, hammingSphereVolume_def,
    smul_eq_mul, smul_eq_mul, add_comm]

/-- Exact sum over all `r × n` matrices `H` over `F` of `|C'_H(t)|` (Section 4, proof of
Theorem 4.1, in integer form), for a fixed error `e₀` of weight `t ≥ 1`. -/
theorem sum_card_codeWeightShell_augmented_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n t : ℕ} (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t) :
    (∑ H : Matrix (Fin r) (Fin n) F,
        (codeWeightShell (augmentedCode H.checkedBy e₀) t).card) +
      (Fintype.card F - 1) *
        ((Fintype.card F - 1) * Fintype.card F ^ (r * (n - 1)) +
          (hammingSphereVolume (Fintype.card F) n t - (Fintype.card F - 1)) *
            Fintype.card F ^ (r * (n - 2))) =
      hammingSphereVolume (Fintype.card F) n t * Fintype.card F ^ (r * (n - 1)) +
        (Fintype.card F - 1) *
          (Fintype.card F ^ (r * n) +
            (hammingSphereVolume (Fintype.card F) n t - 1) * Fintype.card F ^ (r * (n - 1))) := by
  classical
  have hpt : ∀ H : Matrix (Fin r) (Fin n) F,
      (codeWeightShell (augmentedCode H.checkedBy e₀) t).card +
        (if H *ᵥ e₀ = 0 then (Fintype.card F - 1) * (codeWeightShell H.checkedBy t).card
         else 0) =
      (codeWeightShell H.checkedBy t).card +
        (Fintype.card F - 1) * (cosetWeightShell H.checkedBy e₀ 1 t).card := by
    intro H
    by_cases hH : H *ᵥ e₀ = 0
    · have hmem : e₀ ∈ H.checkedBy := Matrix.mem_checkedBy_iff.mpr hH
      have hcos : cosetWeightShell H.checkedBy e₀ 1 t = codeWeightShell H.checkedBy t := by
        rw [cosetWeightShell_checkedBy_one_eq_syndromeSolutionSet, hH,
          codeWeightShell_checkedBy_eq_syndromeSolutionSet]
      rw [ite_eq_left hH, augmentedCode_eq_self_of_mem hmem, hcos]
    · have hnot : e₀ ∉ H.checkedBy := fun hm ↦ hH (Matrix.mem_checkedBy_iff.mp hm)
      rw [ite_eq_right hH, add_zero, card_codeWeightShell_augmentedCode hnot]
  have hsum := Finset.sum_congr rfl fun H (_ : H ∈ Finset.univ) ↦ hpt H
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hfactor :
      (∑ H : Matrix (Fin r) (Fin n) F,
        if H *ᵥ e₀ = 0 then (Fintype.card F - 1) * (codeWeightShell H.checkedBy t).card else 0) =
      (Fintype.card F - 1) *
        ∑ H : Matrix (Fin r) (Fin n) F,
          if H *ᵥ e₀ = 0 then (codeWeightShell H.checkedBy t).card else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    split_ifs <;> ring
  rw [hfactor, sum_card_codeWeightShell_if_mem_checkedBy_eq ht he₀,
    sum_card_codeWeightShell_eq ht, sum_card_cosetWeightShell_one_eq ht he₀] at hsum
  exact hsum

/-- Exact expectation of `|C'_H(t)|` over uniform `H : Matrix (Fin (n - k)) (Fin n) F`
(Section 4, proof of Theorem 4.1):
`\mathbb{E}_H[|\C'_H(t)|] = q \mathbb{E}_H[|\C_H(t)|] + (q - 1)(1 - q / q^{n - k} -`
`(V - q + 1) / q^{2(n - k)})`. -/
theorem avg_card_codeWeightShell_augmented_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k t : ℕ} (hk : k ≤ n) (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t) :
    (∑ H : Matrix (Fin (n - k)) (Fin n) F,
        (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) /
      (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) =
      (Fintype.card F : ℝ) *
        ((∑ H : Matrix (Fin (n - k)) (Fin n) F,
            (codeWeightShell H.checkedBy t).card : ℝ) /
          (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)) +
        ((Fintype.card F : ℝ) - 1) *
          (1 - (Fintype.card F : ℝ) / (Fintype.card F : ℝ) ^ (n - k) -
            ((hammingSphereVolume (Fintype.card F) n t : ℝ) - ((Fintype.card F : ℝ) - 1)) /
              (Fintype.card F : ℝ) ^ (2 * (n - k))) := by
  have htn : t ≤ n := by
    have hle : hammingNorm e₀ ≤ Fintype.card (Fin n) := hammingNorm_le_card_fintype
    rwa [he₀, Fintype.card_fin] at hle
  have hn : 1 ≤ n := le_trans ht htn
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
  have hq_ge : 1 ≤ Fintype.card F := Fintype.card_pos (α := F)
  have hmult_le : Fintype.card F - 1 ≤ hammingSphereVolume (Fintype.card F) n t := by
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at he₀
      omega
    let multSet : Finset (Fin n → F) := Finset.univ.image fun β : Fˣ ↦ (β : F) • e₀
    have hsub : multSet ⊆ weightShell (Fin n) F t := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨β, _, rfl⟩
      rw [mem_weightShell, hammingNorm_smul (fun _ _ _ h ↦ mul_right_injective₀ β.ne_zero h), he₀]
    have hcard : multSet.card = Fintype.card F - 1 := by
      rw [Finset.card_image_of_injective _ (fun β₁ β₂ h ↦
        Units.ext (smul_left_injective F he₀_ne h)), Finset.card_univ, Fintype.card_units]
    have hvol_eq : (weightShell (Fin n) F t).card = hammingSphereVolume (Fintype.card F) n t := by
      rw [card_weightShell, Fintype.card_fin, hammingSphereVolume_def]
    rw [← hcard, ← hvol_eq]
    exact Finset.card_le_card hsub
  have hcard_mat : (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) =
      (Fintype.card F : ℝ) ^ ((n - k) * n) := by
    have hc : Fintype.card (Matrix (Fin (n - k)) (Fin n) F) =
        Fintype.card F ^ ((n - k) * n) := by
      change Fintype.card (Fin (n - k) → Fin n → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        Nat.mul_comm]
    exact_mod_cast hc
  have hsum_nat := sum_card_codeWeightShell_augmented_eq (F := F) (r := n - k) ht he₀
  have hsum_real :
      (∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) +
        ((Fintype.card F : ℝ) - 1) *
          (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ ((n - k) * (n - 1)) +
            ((hammingSphereVolume (Fintype.card F) n t : ℝ) - ((Fintype.card F : ℝ) - 1)) *
              (Fintype.card F : ℝ) ^ ((n - k) * (n - 2))) =
        (hammingSphereVolume (Fintype.card F) n t : ℝ) *
          (Fintype.card F : ℝ) ^ ((n - k) * (n - 1)) +
          ((Fintype.card F : ℝ) - 1) *
            ((Fintype.card F : ℝ) ^ ((n - k) * n) +
              ((hammingSphereVolume (Fintype.card F) n t : ℝ) - 1) *
                (Fintype.card F : ℝ) ^ ((n - k) * (n - 1))) := by
    have hcast : (((∑ H : Matrix (Fin (n - k)) (Fin n) F,
        (codeWeightShell (augmentedCode H.checkedBy e₀) t).card) +
      (Fintype.card F - 1) *
        ((Fintype.card F - 1) * Fintype.card F ^ ((n - k) * (n - 1)) +
          (hammingSphereVolume (Fintype.card F) n t - (Fintype.card F - 1)) *
            Fintype.card F ^ ((n - k) * (n - 2))) : ℕ) : ℝ) =
      ((hammingSphereVolume (Fintype.card F) n t * Fintype.card F ^ ((n - k) * (n - 1)) +
        (Fintype.card F - 1) *
          (Fintype.card F ^ ((n - k) * n) +
            (hammingSphereVolume (Fintype.card F) n t - 1) *
              Fintype.card F ^ ((n - k) * (n - 1))) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have hvol_ge1 : 1 ≤ hammingSphereVolume (Fintype.card F) n t := by
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    push_cast [Nat.cast_sub hq_ge, Nat.cast_sub hmult_le, Nat.cast_sub hvol_ge1] at hcast
    exact hcast
  rw [avg_card_codeWeightShell_eq hk ht htn]
  set q : ℝ := (Fintype.card F : ℝ)
  set V : ℝ := (hammingSphereVolume (Fintype.card F) n t : ℝ)
  set r : ℕ := n - k
  have hM_ne : (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ) ≠ 0 := by
    rw [hcard_mat]
    exact pow_ne_zero _ hq_ne
  rw [div_eq_iff hM_ne, hcard_mat]
  have hpow1 : q ^ (r * (n - 1)) * q ^ r = q ^ (r * n) := by
    rw [← pow_add]
    congr 1
    calc r * (n - 1) + r = r * (n - 1 + 1) := by ring
      _ = r * n := by rw [Nat.sub_add_cancel hn]
  have hpow_r2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [← pow_add, two_mul]
  have hLHS :
      (∑ H : Matrix (Fin r) (Fin n) F,
        (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) =
      V * q ^ (r * (n - 1)) +
        (q - 1) * (q ^ (r * n) + (V - 1) * q ^ (r * (n - 1))) -
        (q - 1) * ((q - 1) * q ^ (r * (n - 1)) +
          (V - (q - 1)) * q ^ (r * (n - 2))) := by linarith
  have hterm1 : (V / q ^ r) * q ^ (r * n) = V * q ^ (r * (n - 1)) := by
    calc (V / q ^ r) * q ^ (r * n)
        = (V / q ^ r) * (q ^ (r * (n - 1)) * q ^ r) := by rw [hpow1]
      _ = ((V / q ^ r) * q ^ r) * q ^ (r * (n - 1)) := by ring
      _ = V * q ^ (r * (n - 1)) := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hq_ne)]
  have hterm2 : (q / q ^ r) * q ^ (r * n) = q * q ^ (r * (n - 1)) := by
    calc (q / q ^ r) * q ^ (r * n)
        = (q / q ^ r) * (q ^ (r * (n - 1)) * q ^ r) := by rw [hpow1]
      _ = ((q / q ^ r) * q ^ r) * q ^ (r * (n - 1)) := by ring
      _ = q * q ^ (r * (n - 1)) := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hq_ne)]
  by_cases hn2 : 2 ≤ n
  · have hpow2 : q ^ (r * (n - 2)) * q ^ (2 * r) = q ^ (r * n) := by
      rw [← pow_add]
      congr 1
      calc r * (n - 2) + 2 * r = r * (n - 2 + 2) := by ring
        _ = r * n := by rw [Nat.sub_add_cancel hn2]
    have hterm3 :
        ((V - (q - 1)) / q ^ (2 * r)) * q ^ (r * n) =
          (V - (q - 1)) * q ^ (r * (n - 2)) := by
      calc ((V - (q - 1)) / q ^ (2 * r)) * q ^ (r * n)
          = ((V - (q - 1)) / q ^ (2 * r)) * (q ^ (r * (n - 2)) * q ^ (2 * r)) := by rw [hpow2]
        _ = (((V - (q - 1)) / q ^ (2 * r)) * q ^ (2 * r)) * q ^ (r * (n - 2)) := by ring
        _ = (V - (q - 1)) * q ^ (r * (n - 2)) := by
            rw [div_mul_cancel₀ _ (pow_ne_zero _ hq_ne)]
    calc (∑ H : Matrix (Fin r) (Fin n) F,
          (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ)
        = q * ((V / q ^ r) * q ^ (r * n)) +
            (q - 1) * (q ^ (r * n) - (q / q ^ r) * q ^ (r * n) -
              ((V - (q - 1)) / q ^ (2 * r)) * q ^ (r * n)) := by
          rw [hterm1, hterm2, hterm3, hLHS]
          ring
      _ = (q * (V / q ^ r) +
            (q - 1) * (1 - q / q ^ r - (V - (q - 1)) / q ^ (2 * r))) * q ^ (r * n) := by ring
  · have hn1 : n = 1 := by omega
    have ht1 : t = 1 := by omega
    have hV1 : V = q - 1 := by
      simp only [V, q, hn1, ht1, hammingSphereVolume_def, Nat.choose_self, one_mul, pow_one,
        Nat.cast_sub hq_ge, Nat.cast_one]
    have hterm3 : ((V - (q - 1)) / q ^ (2 * r)) * q ^ (r * n) = 0 := by
      rw [hV1, sub_self, zero_div, zero_mul]
    calc (∑ H : Matrix (Fin r) (Fin n) F,
          (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ)
        = q * ((V / q ^ r) * q ^ (r * n)) +
            (q - 1) * (q ^ (r * n) - (q / q ^ r) * q ^ (r * n) -
              ((V - (q - 1)) / q ^ (2 * r)) * q ^ (r * n)) := by
          rw [hterm1, hterm2, hterm3, hLHS, hV1]
          ring
      _ = (q * (V / q ^ r) +
            (q - 1) * (1 - q / q ^ r - (V - (q - 1)) / q ^ (2 * r))) * q ^ (r * n) := by ring

/-- Conditional sum over parity-check matrices with `H *ᵥ e₀ ≠ 0` (`e₀ ∉ H.checkedBy`),
where the cosets `C + α • e₀` are pairwise disjoint (Section 4, proof of Theorem 4.1 on nonzero
syndromes). -/
theorem sum_card_codeWeightShell_augmented_ne_zero_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n t : ℕ} (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t) :
    (∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
        (codeWeightShell (augmentedCode H.checkedBy e₀) t).card) =
      Fintype.card F *
        (∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
          (codeWeightShell H.checkedBy t).card) +
        (Fintype.card F - 1) *
          (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0).card := by
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at he₀
    omega
  have hS_card :
      (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0).card =
        Fintype.card F ^ (r * n) - Fintype.card F ^ (r * (n - 1)) := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin r) (Fin n) F)))
      (fun H ↦ H *ᵥ e₀ = 0)
    have h0 : (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e₀ = 0).card =
        Fintype.card F ^ (r * (n - 1)) := by
      convert card_matrices_mulVec_eq_zero (r := r) he₀_ne
    have huniv : (Finset.univ : Finset (Matrix (Fin r) (Fin n) F)).card =
        Fintype.card F ^ (r * n) := by
      rw [Finset.card_univ]
      change Fintype.card (Fin r → Fin n → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        Nat.mul_comm]
    omega
  have hsum_one :
      (∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
          (cosetWeightShell H.checkedBy e₀ 1 t).card) =
        (∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
          (codeWeightShell H.checkedBy t).card) +
          (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0).card := by
    have htot1 := sum_card_cosetWeightShell_one_eq (F := F) (r := r) ht he₀
    have htot0 := sum_card_codeWeightShell_eq (F := F) (r := r) (n := n) ht
    have hsplit1 := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin r) (Fin n) F)))
      (fun H ↦ H *ᵥ e₀ = 0)
      (fun H ↦ (cosetWeightShell H.checkedBy e₀ 1 t).card)
    have hsplit0 := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin r) (Fin n) F)))
      (fun H ↦ H *ᵥ e₀ = 0)
      (fun H ↦ (codeWeightShell H.checkedBy t).card)
    have heq_zero :
        (∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e₀ = 0,
          (cosetWeightShell H.checkedBy e₀ 1 t).card) =
        ∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e₀ = 0,
          (codeWeightShell H.checkedBy t).card := by
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      have hH0 : H *ᵥ e₀ = 0 := (Finset.mem_filter.mp hH).2
      rw [cosetWeightShell_checkedBy_one_eq_syndromeSolutionSet, hH0,
        codeWeightShell_checkedBy_eq_syndromeSolutionSet]
    have h1_le : 1 ≤ hammingSphereVolume (Fintype.card F) n t := by
      have hshell := card_weightShell (Fin n) F t
      rw [Fintype.card_fin, ← hammingSphereVolume_def] at hshell
      rw [← hshell]
      exact Finset.card_pos.mpr ⟨e₀, (mem_weightShell (ι := Fin n) (F := F)).mpr he₀⟩
    have hvol_expand :
        (hammingSphereVolume (Fintype.card F) n t - 1) * Fintype.card F ^ (r * (n - 1)) =
        hammingSphereVolume (Fintype.card F) n t * Fintype.card F ^ (r * (n - 1)) -
          Fintype.card F ^ (r * (n - 1)) :=
      (Nat.sub_mul _ 1 _).trans (by rw [one_mul])
    have hvol_le : Fintype.card F ^ (r * (n - 1)) ≤
        hammingSphereVolume (Fintype.card F) n t * Fintype.card F ^ (r * (n - 1)) :=
      Nat.le_mul_of_pos_left _ h1_le
    have hF_le : Fintype.card F ^ (r * (n - 1)) ≤ Fintype.card F ^ (r * n) :=
      Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left r (Nat.sub_le n 1))
    omega
  have hpt : ∀ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
      (codeWeightShell (augmentedCode H.checkedBy e₀) t).card =
        (codeWeightShell H.checkedBy t).card +
          (Fintype.card F - 1) * (cosetWeightShell H.checkedBy e₀ 1 t).card := by
    intro H hH
    have hH0 : H *ᵥ e₀ ≠ 0 := (Finset.mem_filter.mp hH).2
    have hnot : e₀ ∉ H.checkedBy := fun hm ↦ hH0 (Matrix.mem_checkedBy_iff.mp hm)
    exact card_codeWeightShell_augmentedCode hnot t
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_one]
  have hq_ge : 1 ≤ Fintype.card F := Fintype.card_pos (α := F)
  have hq_split : Fintype.card F = 1 + (Fintype.card F - 1) := by omega
  calc (∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
          (codeWeightShell H.checkedBy t).card) +
        (Fintype.card F - 1) *
          ((∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
              (codeWeightShell H.checkedBy t).card) +
            (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0).card)
      = (1 + (Fintype.card F - 1)) *
          (∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
            (codeWeightShell H.checkedBy t).card) +
          (Fintype.card F - 1) *
            (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0).card := by ring
    _ = Fintype.card F *
          (∑ H ∈ Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0,
            (codeWeightShell H.checkedBy t).card) +
          (Fintype.card F - 1) *
            (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ ¬ H *ᵥ e₀ = 0).card := by
        rw [← hq_split]

end UniformReductionExpectation

/-! ### 5. Reduction Success Probability and Expected Calls (Theorem 4.1) -/

section Theorem1

/-- For `2 ≤ n - k` and `hammingSphereVolume q n t ≤ q ^ (n - k)` (the coding-theoretic regime
`t ≤ d_{GV}(n, k)`), the sphere volume satisfies the positivity bound for Theorem 4.1. -/
theorem sphereVolume_add_pow_le {q n k t : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ n - k)
    (hvol : hammingSphereVolume q n t ≤ q ^ (n - k)) :
    hammingSphereVolume q n t + q ^ (n - k + 1) ≤ q ^ (2 * (n - k)) + (q - 1) := by
  set r := n - k
  have h1 : q ^ (r + 1) ≤ q ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : q ^ r ≤ q ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : q ^ (r + 1) + q ^ (r + 1) ≤ q * q ^ (r + 1) := by
    have : 2 * q ^ (r + 1) ≤ q * q ^ (r + 1) := Nat.mul_le_mul_right _ hq
    linarith
  have h4 : q * q ^ (r + 1) ≤ q ^ (2 * r) := by
    calc q * q ^ (r + 1) = q ^ (r + 1 + 1) := (pow_succ' q (r + 1)).symm
      _ ≤ q ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Key expectation comparison `q * \mathbb{E}_H[|\C_H(t)|] ≤ \mathbb{E}_H[|\C'_H(t)|]`
(Theorem 4.1). -/
theorem mul_avg_card_codeWeightShell_le_avg_card_codeWeightShell_augmented
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k t : ℕ} (hk : k < n) (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t)
    (hbound : hammingSphereVolume (Fintype.card F) n t + (Fintype.card F) ^ (n - k + 1) ≤
      (Fintype.card F) ^ (2 * (n - k)) + (Fintype.card F - 1)) :
    (Fintype.card F : ℝ) *
      ((∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell H.checkedBy t).card : ℝ) /
        (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)) ≤
      (∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) /
        (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_ge : 1 ≤ Fintype.card F := by omega
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hq_sub_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_ge
    linarith
  rw [avg_card_codeWeightShell_augmented_eq hk.le ht he₀]
  suffices hnonneg :
      0 ≤ 1 - (Fintype.card F : ℝ) / (Fintype.card F : ℝ) ^ (n - k) -
        ((hammingSphereVolume (Fintype.card F) n t : ℝ) - ((Fintype.card F : ℝ) - 1)) /
          (Fintype.card F : ℝ) ^ (2 * (n - k)) by
    nlinarith
  set q : ℝ := (Fintype.card F : ℝ)
  set V : ℝ := (hammingSphereVolume (Fintype.card F) n t : ℝ)
  set r : ℕ := n - k
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hpow_r2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [← pow_add, two_mul]
  have hbound_real : V + q ^ (r + 1) ≤ q ^ (2 * r) + (q - 1) := by
    have hcast : ((hammingSphereVolume (Fintype.card F) n t + (Fintype.card F) ^ (r + 1) : ℕ) :
        ℝ) ≤ ((Fintype.card F) ^ (2 * r) + (Fintype.card F - 1) : ℕ) := by
      exact_mod_cast hbound
    push_cast [Nat.cast_sub hq_ge] at hcast
    exact hcast
  have hnum_nonneg : 0 ≤ q ^ (2 * r) - q * q ^ r - (V - (q - 1)) := by
    have hpow_succ : q ^ (r + 1) = q * q ^ r := pow_succ' q r
    linarith
  have hden_pos : 0 < q ^ (2 * r) := pow_pos hq_pos _
  have heq : 1 - q / q ^ r - (V - (q - 1)) / q ^ (2 * r) =
      (q ^ (2 * r) - q * q ^ r - (V - (q - 1))) / q ^ (2 * r) := by
    field_simp [hq_ne, pow_ne_zero r hq_ne, pow_ne_zero (2 * r) hq_ne]
    rw [hpow_r2]
    ring
  rw [heq]
  exact div_nonneg hnum_nonneg hden_pos.le

/-- **Theorem 4.1 (success probability bound)**: over uniform parity-check matrices
`H : Matrix (Fin (n - k)) (Fin n) F`, the probability that a random weight-`t` codeword of
`C' = ⟨C, e₀⟩` has nonzero `e₀`-component (yielding a valid decoding solution) is at least
`(q - 1) / q`. -/
theorem reduction_success_prob_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k t : ℕ} (hk : k < n) (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t)
    (hbound : hammingSphereVolume (Fintype.card F) n t + (Fintype.card F) ^ (n - k + 1) ≤
      (Fintype.card F) ^ (2 * (n - k)) + (Fintype.card F - 1)) :
    1 -
      ((∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell H.checkedBy t).card : ℝ) /
        (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)) /
      ((∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) /
        (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)) ≥
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) := by
  have htn : t ≤ n := by
    have hle : hammingNorm e₀ ≤ Fintype.card (Fin n) := hammingNorm_le_card_fintype
    rwa [he₀, Fintype.card_fin] at hle
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hEC_pos :
      0 < (∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell H.checkedBy t).card : ℝ) /
        (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) := by
    rw [avg_card_codeWeightShell_eq hk.le ht htn]
    have hvol_pos : 0 < (hammingSphereVolume (Fintype.card F) n t : ℝ) := by
      have hshell := card_weightShell (Fin n) F t
      rw [Fintype.card_fin, ← hammingSphereVolume_def] at hshell
      have h1 : 1 ≤ hammingSphereVolume (Fintype.card F) n t := by
        rw [← hshell]
        exact Finset.card_pos.mpr ⟨e₀, (mem_weightShell (ι := Fin n) (F := F)).mpr he₀⟩
      exact_mod_cast h1
    exact div_pos hvol_pos (pow_pos hq_pos _)
  have hmul := mul_avg_card_codeWeightShell_le_avg_card_codeWeightShell_augmented
    hk ht he₀ hbound
  set EC := (∑ H : Matrix (Fin (n - k)) (Fin n) F,
      (codeWeightShell H.checkedBy t).card : ℝ) /
    (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)
  set EC' := (∑ H : Matrix (Fin (n - k)) (Fin n) F,
      (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) /
    (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)
  set q : ℝ := (Fintype.card F : ℝ)
  have hEC'_pos : 0 < EC' := by nlinarith
  have hdiv : EC / EC' ≤ 1 / q := by
    rw [div_le_div_iff₀ hEC'_pos hq_pos]
    linarith
  have hq_sub : (q - 1) / q = 1 - 1 / q := by
    field_simp [hq_pos.ne']
  linarith

/-- **Theorem 4.1 (expected calls bound)**: on average over `H`, solving `SD(H, s, t)` requires
at most `q / (q - 1)` low-weight codeword searches in `C' = ⟨C, e₀⟩`. -/
theorem reduction_expected_calls_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k t : ℕ} (hk : k < n) (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t)
    (hbound : hammingSphereVolume (Fintype.card F) n t + (Fintype.card F) ^ (n - k + 1) ≤
      (Fintype.card F) ^ (2 * (n - k)) + (Fintype.card F - 1)) :
    ((∑ H : Matrix (Fin (n - k)) (Fin n) F,
        (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) /
      (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)) /
      (((∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) /
        (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)) -
      ((∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell H.checkedBy t).card : ℝ) /
        (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ))) ≤
      (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have htn : t ≤ n := by
    have hle : hammingNorm e₀ ≤ Fintype.card (Fin n) := hammingNorm_le_card_fintype
    rwa [he₀, Fintype.card_fin] at hle
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hq_sub_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    linarith
  have hEC_pos :
      0 < (∑ H : Matrix (Fin (n - k)) (Fin n) F,
          (codeWeightShell H.checkedBy t).card : ℝ) /
        (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) := by
    rw [avg_card_codeWeightShell_eq hk.le ht htn]
    have hvol_pos : 0 < (hammingSphereVolume (Fintype.card F) n t : ℝ) := by
      have hshell := card_weightShell (Fin n) F t
      rw [Fintype.card_fin, ← hammingSphereVolume_def] at hshell
      have h1 : 1 ≤ hammingSphereVolume (Fintype.card F) n t := by
        rw [← hshell]
        exact Finset.card_pos.mpr ⟨e₀, (mem_weightShell (ι := Fin n) (F := F)).mpr he₀⟩
      exact_mod_cast h1
    exact div_pos hvol_pos (pow_pos hq_pos _)
  have hmul := mul_avg_card_codeWeightShell_le_avg_card_codeWeightShell_augmented
    hk ht he₀ hbound
  set EC := (∑ H : Matrix (Fin (n - k)) (Fin n) F,
      (codeWeightShell H.checkedBy t).card : ℝ) /
    (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)
  set EC' := (∑ H : Matrix (Fin (n - k)) (Fin n) F,
      (codeWeightShell (augmentedCode H.checkedBy e₀) t).card : ℝ) /
    (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ge2 : (2 : ℝ) ≤ q := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    exact this
  have hdiff_pos : 0 < EC' - EC := by nlinarith
  rw [div_le_div_iff₀ hdiff_pos hq_sub_pos]
  linarith

end Theorem1

end Papers.arxiv_2312_02607
