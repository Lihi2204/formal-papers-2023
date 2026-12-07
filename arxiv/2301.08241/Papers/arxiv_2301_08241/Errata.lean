module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v3), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.Basic

/-!
# Counterexample to Unqualified Lemma 2 (`lem:paz_implies_wielandt`)

This module constructs an explicit counterexample on `Matrix (Fin 2) (Fin 2) ℂ` showing that
Lemma 2 (`lem:paz_implies_wielandt` in
`ReviewVersionQuantumfinal.tex`) requires assuming that the
generating family `S` is a *Wie-generating* (primitive) system rather than an arbitrary generating
system of `M_n(ℂ)`.

## Construction and Results

- `pauliX`, `pauliY`, `pauliXYPair`: the two-element Pauli family `![pauliX, pauliY]` in
  `Matrix (Fin 2) (Fin 2) ℂ`.
- `isGeneratingSystem_pauliXYPair`, `genLength_pauliXYPair`: `{1, pauliX, pauliY, pauliX * pauliY}`
  spans `Matrix (Fin 2) (Fin 2) ℂ`, whereas `cumulWordSpan pauliXYPair 1 ≠ ⊤` (having complex
  dimension at most `3 < 4`), so `pauliXYPair` is a generating system of length `2`.
- `IsDiagMat`, `IsOffDiagMat`, `wordProd_pauliXYPair_parity`,
  `not_isWieGeneratingSystem_pauliXYPair`: every even-length word product in `pauliXYPair` is
  diagonal and every odd-length word product is off-diagonal, so `wordSpan pauliXYPair k ≠ ⊤`
  for all `k : ℕ`, and `pauliXYPair` is not a Wie-generating system.
- `lemma2_counterexample`: existential witness `(n, g, A) = (2, 2, pauliXYPair)` with
  `IsGeneratingSystem A`, `genLength A = 2`, and `¬ IsWieGeneratingSystem A`, proved under
  standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2301_08241

section PauliCounterexample

/-- The Pauli `X` matrix in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem pauliX_def : pauliX = !![0, 1; 1, 0] := rfl

/-- The Pauli `Y` matrix in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

theorem pauliY_def : pauliY = !![0, -Complex.I; Complex.I, 0] := rfl

/-- The two-matrix Pauli pair `![pauliX, pauliY]` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliXYPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliY]

theorem pauliXYPair_def : pauliXYPair = ![pauliX, pauliY] := rfl

@[simp]
theorem pauliXYPair_zero : pauliXYPair 0 = pauliX := rfl

@[simp]
theorem pauliXYPair_one : pauliXYPair 1 = pauliY := rfl

private lemma pauliX_mem_cumulWordSpan_two : pauliX ∈ cumulWordSpan pauliXYPair 2 := by
  have h : wordProd pauliXYPair (![0] : Fin 1 → Fin 2) = pauliX := by
    rw [wordProd_succ, wordProd_zero, mul_one]; rfl
  exact h ▸ wordSpan_le_cumulWordSpan pauliXYPair (by decide : 1 ≤ 2)
    (wordProd_mem_wordSpan pauliXYPair ![0])

private lemma pauliY_mem_cumulWordSpan_two : pauliY ∈ cumulWordSpan pauliXYPair 2 := by
  have h : wordProd pauliXYPair (![1] : Fin 1 → Fin 2) = pauliY := by
    rw [wordProd_succ, wordProd_zero, mul_one]; rfl
  exact h ▸ wordSpan_le_cumulWordSpan pauliXYPair (by decide : 1 ≤ 2)
    (wordProd_mem_wordSpan pauliXYPair ![1])

private lemma pauliX_mul_pauliY_mem_cumulWordSpan_two :
    pauliX * pauliY ∈ cumulWordSpan pauliXYPair 2 := by
  have h : wordProd pauliXYPair (![0, 1] : Fin 2 → Fin 2) = pauliX * pauliY := by
    rw [wordProd_succ, wordProd_succ, wordProd_zero, mul_one]; rfl
  exact h ▸ wordSpan_le_cumulWordSpan pauliXYPair le_rfl
    (wordProd_mem_wordSpan pauliXYPair ![0, 1])

/-- Cumulative products of length at most `2` in `pauliXYPair` span `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem cumulWordSpan_pauliXYPair_two : cumulWordSpan pauliXYPair 2 = ⊤ := by
  rw [eq_top_iff]
  intro M _
  let a : ℂ := (M 0 0 + M 1 1) / 2
  let b : ℂ := (M 1 1 - M 0 0) * Complex.I / 2
  let c : ℂ := (M 0 1 + M 1 0) / 2
  let d : ℂ := (M 0 1 - M 1 0) * Complex.I / 2
  have hM : M = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • (pauliX * pauliY) +
      c • pauliX + d • pauliY := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [a, b, c, d, pauliX, pauliY]
      linear_combination ((M 0 0 - M 1 1) / 2) * Complex.I_sq
    · simp [a, b, c, d, pauliX, pauliY]
      linear_combination ((M 0 1 - M 1 0) / 2) * Complex.I_sq
    · simp [a, b, c, d, pauliX, pauliY]
      linear_combination ((M 1 0 - M 0 1) / 2) * Complex.I_sq
    · simp [a, b, c, d, pauliX, pauliY]
      linear_combination ((M 1 1 - M 0 0) / 2) * Complex.I_sq
  rw [hM]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ a (one_mem_cumulWordSpan pauliXYPair 2)
  · exact Submodule.smul_mem _ b pauliX_mul_pauliY_mem_cumulWordSpan_two
  · exact Submodule.smul_mem _ c pauliX_mem_cumulWordSpan_two
  · exact Submodule.smul_mem _ d pauliY_mem_cumulWordSpan_two

/-- The Pauli pair `![pauliX, pauliY]` is a generating system of `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isGeneratingSystem_pauliXYPair : IsGeneratingSystem pauliXYPair :=
  ⟨2, cumulWordSpan_pauliXYPair_two⟩

private def equalDiagSubmodule : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 0 0 = M 1 1}
  add_mem' {X Y} hX hY := by
    change X 0 0 = X 1 1 at hX
    change Y 0 0 = Y 1 1 at hY
    change X 0 0 + Y 0 0 = X 1 1 + Y 1 1
    rw [hX, hY]
  zero_mem' := rfl
  smul_mem' c {X} hX := by
    change X 0 0 = X 1 1 at hX
    change c * X 0 0 = c * X 1 1
    rw [hX]

private lemma cumulWordSpan_pauliXYPair_one_le_equalDiag :
    cumulWordSpan pauliXYPair 1 ≤ equalDiagSubmodule := by
  rw [cumulWordSpan_def]
  refine iSup₂_le fun k hk ↦ ?_
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · rw [wordSpan_zero]
    refine Submodule.span_le.mpr ?_
    rintro M rfl
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    simp
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    have hw : wordProd pauliXYPair w = pauliXYPair (w 0) := by
      rw [wordProd_succ, wordProd_zero, mul_one]
    change (wordProd pauliXYPair w) 0 0 = (wordProd pauliXYPair w) 1 1
    rw [hw]
    generalize w 0 = j
    fin_cases j <;> simp [pauliX, pauliY]

/-- Products of length at most `1` in `pauliXYPair` do not span `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem cumulWordSpan_pauliXYPair_one_ne_top : cumulWordSpan pauliXYPair 1 ≠ ⊤ := by
  intro htop
  have hmem : !![(1 : ℂ), 0; 0, 0] ∈ equalDiagSubmodule :=
    cumulWordSpan_pauliXYPair_one_le_equalDiag (htop ▸ Submodule.mem_top)
  change (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
    (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 at hmem
  simp at hmem

/-- The subspace spanned by words of length at most `1` in `pauliXYPair` has complex dimension at
most `3`. -/
theorem finrank_cumulWordSpan_pauliXYPair_one_le :
    Module.finrank ℂ (cumulWordSpan pauliXYPair 1) ≤ 3 := by
  have hlt : Module.finrank ℂ (cumulWordSpan pauliXYPair 1) <
      Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Submodule.finrank_lt cumulWordSpan_pauliXYPair_one_ne_top
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hlt
  omega

/-- The generating length of `pauliXYPair` equals `2`. -/
theorem genLength_pauliXYPair : genLength pauliXYPair = 2 := by
  apply le_antisymm (genLength_le_of_cumulWordSpan_eq_top cumulWordSpan_pauliXYPair_two)
  by_contra hlt
  have hle : genLength pauliXYPair ≤ 1 := by omega
  have htop : cumulWordSpan pauliXYPair 1 = ⊤ :=
    top_unique ((cumulWordSpan_genLength_eq_top isGeneratingSystem_pauliXYPair) ▸
      cumulWordSpan_mono pauliXYPair hle)
  exact cumulWordSpan_pauliXYPair_one_ne_top htop

/-- Predicate asserting that a `2 × 2` complex matrix has vanishing off-diagonal entries. -/
def IsDiagMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 0 1 = 0 ∧ M 1 0 = 0

theorem isDiagMat_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsDiagMat M ↔ M 0 1 = 0 ∧ M 1 0 = 0 := Iff.rfl

/-- Predicate asserting that a `2 × 2` complex matrix has vanishing diagonal entries. -/
def IsOffDiagMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 0 0 = 0 ∧ M 1 1 = 0

theorem isOffDiagMat_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsOffDiagMat M ↔ M 0 0 = 0 ∧ M 1 1 = 0 := Iff.rfl

private lemma isDiagMat_one : IsDiagMat (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [IsDiagMat]

private lemma isOffDiagMat_pauliXYPair (j : Fin 2) : IsOffDiagMat (pauliXYPair j) := by
  fin_cases j <;> simp [IsOffDiagMat, pauliX, pauliY]

private lemma isOffDiagMat_mul_pauliXYPair {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsDiagMat M) (j : Fin 2) : IsOffDiagMat (pauliXYPair j * M) := by
  rcases hM with ⟨h01, h10⟩
  have hdiag : (pauliXYPair j) 0 0 = 0 ∧ (pauliXYPair j) 1 1 = 0 := isOffDiagMat_pauliXYPair j
  refine ⟨?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hdiag.1, hdiag.2]

private lemma isDiagMat_mul_pauliXYPair {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsOffDiagMat M) (j : Fin 2) : IsDiagMat (pauliXYPair j * M) := by
  rcases hM with ⟨h00, h11⟩
  have hdiag : (pauliXYPair j) 0 0 = 0 ∧ (pauliXYPair j) 1 1 = 0 := isOffDiagMat_pauliXYPair j
  refine ⟨?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, hdiag.1, hdiag.2]

/-- Every even-length word in `pauliXYPair` evaluates to a diagonal matrix and every odd-length
word evaluates to an off-diagonal matrix. -/
theorem wordProd_pauliXYPair_parity (k : ℕ) (w : Fin k → Fin 2) :
    (Even k → IsDiagMat (wordProd pauliXYPair w)) ∧
      (Odd k → IsOffDiagMat (wordProd pauliXYPair w)) := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun hodd ↦ False.elim (by simp at hodd)⟩
    rw [wordProd_zero]
    exact isDiagMat_one
  | succ k ih =>
    rcases ih (fun i ↦ w i.succ) with ⟨ihe, iho⟩
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · rw [wordProd_succ]
      exact isDiagMat_mul_pauliXYPair
        (iho (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven))) (w 0)
    · rw [wordProd_succ]
      exact isOffDiagMat_mul_pauliXYPair
        (ihe (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))) (w 0)

private def diagSubmodule : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | IsDiagMat M}
  add_mem' {X Y} hX hY := ⟨by simp [hX.1, hY.1], by simp [hX.2, hY.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {X} hX := ⟨by simp [hX.1], by simp [hX.2]⟩

private def offDiagSubmodule : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | IsOffDiagMat M}
  add_mem' {X Y} hX hY := ⟨by simp [hX.1, hY.1], by simp [hX.2, hY.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {X} hX := ⟨by simp [hX.1], by simp [hX.2]⟩

/-- For every fixed word length `k : ℕ`, `wordSpan pauliXYPair k` is a proper subspace of
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem wordSpan_pauliXYPair_ne_top (k : ℕ) : wordSpan pauliXYPair k ≠ ⊤ := by
  rcases Nat.even_or_odd k with heven | hodd
  · intro htop
    have hle : wordSpan pauliXYPair k ≤ diagSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact (wordProd_pauliXYPair_parity k w).1 heven
    have hmem : pauliX ∈ diagSubmodule := hle (htop ▸ Submodule.mem_top)
    have h01 : pauliX 0 1 = 0 := hmem.1
    simp [pauliX] at h01
  · intro htop
    have hle : wordSpan pauliXYPair k ≤ offDiagSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact (wordProd_pauliXYPair_parity k w).2 hodd
    have hmem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ offDiagSubmodule :=
      hle (htop ▸ Submodule.mem_top)
    have h00 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := hmem.1
    simp at h00

/-- The Pauli pair `![pauliX, pauliY]` is not a Wie-generating system of
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem not_isWieGeneratingSystem_pauliXYPair : ¬ IsWieGeneratingSystem pauliXYPair := by
  rintro ⟨k, hk⟩
  exact wordSpan_pauliXYPair_ne_top k hk

/-- Counterexample to `lem:paz_implies_wielandt` when `S` is not assumed to be a Wie-generating
system: in `Matrix (Fin 2) (Fin 2) ℂ`, the two-element Pauli family `![X, Y]` is a generating
system of length `2` that is not a Wie-generating system. -/
theorem lemma2_counterexample :
    ∃ (n g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
      IsGeneratingSystem A ∧ genLength A = 2 ∧ ¬ IsWieGeneratingSystem A :=
  ⟨2, 2, pauliXYPair, isGeneratingSystem_pauliXYPair, genLength_pauliXYPair,
    not_isWieGeneratingSystem_pauliXYPair⟩

end PauliCounterexample

end Papers.arxiv_2301_08241
