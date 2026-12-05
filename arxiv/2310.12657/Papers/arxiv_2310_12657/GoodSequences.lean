module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeinab Roostaie, Mohammad Gholami, Farzad
   Parvaresh, "4-Cycle Free Spatially Coupled LDPC Codes with an Explicit Construction",
   arXiv:2310.12657 (v1), https://arxiv.org/abs/2310.12657. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12657.SpatiallyCoupled

/-!
# Good Sequences, Explicit Construction (Theorem 3.3), and Depth-First Search (Algorithm 1)

This module formalizes Definition 2 (Eq. (3)), Theorem 3.3, Example 3.4 (Eq. (4)), the $(5, 10)$
sequence example, and Algorithm 1 of Roostaie, Gholami, and Parvaresh (`arXiv:2310.12657v1`);
see `README.md#formalization-notes` for details on the repaired sign and guard conditions:

1. **Good sequences and MOE**: a finite non-negative integer sequence $(a_n)_{1 \le n \le p+q-1}$
   is a *good sequence* if $a_{n_1 + n_3 - n_2} - a_{n_1} + a_{n_2} - a_{n_3} \neq 0$ whenever
   $1 \le n_1 < n_2 < n_3 \le p + q - 1$, $n_2 - n_1 < p$, and $n_3 - n_2 < q$, with maximum
   of elements (MOE) $w = \max_n a_n$.
2. **Theorem 3.3**: for $0 < p < q$ and any good sequence $a$, the $p \times q$
   matrix $E = (e_{i, j})$ defined by $e_{i, j} = a_{j - i + p}$ is $4$-cycle free, so its
   SC-LDPC parity-check matrix $\mathcal{H}(E)$ on $[0, w]$ is $4$-cycle free with extended
   girth at least $6$ and coupling width $w = \mathrm{moe}(a)$.
3. **Example 3.4 (Eq. (4)) and Table I witnesses**: verification of
   $(0, 3, 2, 0, 0, 1, 3, 0)$ for $(p, q) = (3, 6)$ and
   $(6, 5, 3, 6, 1, 1, 7, 3, 0, 2, 7, 6, 7, 0)$ for $(p, q) = (5, 10)$.
4. **Algorithm 1**: depth-first backtracking generator `dfsGoodSequence` over
   $\{0, \dots, w\}^{p+q-1}$ together with proofs of soundness, completeness, and concrete
   evaluation.

## Main declarations

* `Papers.arxiv_2310_12657.IsGoodSequence`, `Papers.arxiv_2310_12657.moe`,
  `Papers.arxiv_2310_12657.matrixOfSeq`,
  `Papers.arxiv_2310_12657.isFourCycleFreeMatrix_matrixOfSeq`,
  `Papers.arxiv_2310_12657.scParityCheckOfSeq_six_le_egirth`.
* `Papers.arxiv_2310_12657.example2Seq`, `Papers.arxiv_2310_12657.isGoodSequence_example2Seq`,
  `Papers.arxiv_2310_12657.example2Matrix`, `Papers.arxiv_2310_12657.six_le_egirth_example2SC`,
  `Papers.arxiv_2310_12657.example5_10Seq`,
  `Papers.arxiv_2310_12657.isGoodSequence_example5_10Seq_and_moe`.
* `Papers.arxiv_2310_12657.dfsGoodSequence`, `Papers.arxiv_2310_12657.dfsGoodSequence_sound`,
  `Papers.arxiv_2310_12657.dfsGoodSequence_complete`.

## Source correspondence

Anchored to `arXiv:2310.12657v1`:

* Section 3 Definition 2 (Eq. (3)): `IsGoodSequence`, `moe`.
* Section 3 Theorem 3.3: `matrixOfSeq`, `isFourCycleFreeMatrix_matrixOfSeq`,
  `scParityCheckOfSeq_six_le_egirth`.
* Section 3 Example 3.4 (Eq. (4)) and the $(5, 10)$ example: `example2Seq`,
  `isGoodSequence_example2Seq`, `example2Matrix`, `six_le_egirth_example2SC`,
  `example5_10Seq`, `isGoodSequence_example5_10Seq_and_moe`.
* Section 3 Algorithm 1: `dfsGoodSequence`, `dfsGoodSequence_sound`,
  `dfsGoodSequence_complete`.
-/

public section

namespace Papers.arxiv_2310_12657

/-! ### Definition 2 (`\ref{def1}`) and Theorem 2 (`\ref{thm1}`) -/

section GoodSequenceTheory

/-- **Definition 2 (`\ref{def1}`, repaired)**: For positive integers $p < q$, a finite sequence
$(a_n)_{1 \le n \le p+q-1}$ (indexed $0$-based by `Fin (p + q - 1)`) is a **good sequence** if
$a_{n_1 + n_3 - n_2} - a_{n_1} + a_{n_2} - a_{n_3} \neq 0$ (in $\mathbb{Z}$) for all $1$-based
indices $1 \le n_1 < n_2 < n_3 \le p + q - 1$ with $n_2 - n_1 < p$ and $n_3 - n_2 < q$. -/
def IsGoodSequence (p q : ℕ) (a : Fin (p + q - 1) → ℕ) : Prop :=
  ∀ ⦃n₁ n₂ n₃ : ℕ⦄,
    1 ≤ n₁ → n₁ < n₂ → n₂ < n₃ → n₃ ≤ p + q - 1 →
      n₂ - n₁ < p → n₃ - n₂ < q →
      ∀ (h1 : n₁ - 1 < p + q - 1) (h2 : n₂ - 1 < p + q - 1)
        (h3 : n₃ - 1 < p + q - 1) (h4 : n₁ + n₃ - n₂ - 1 < p + q - 1),
        (a ⟨n₁ + n₃ - n₂ - 1, h4⟩ : ℤ) - (a ⟨n₁ - 1, h1⟩ : ℤ) +
          (a ⟨n₂ - 1, h2⟩ : ℤ) - (a ⟨n₃ - 1, h3⟩ : ℤ) ≠ 0

/-- Decidability of `IsGoodSequence p q a` via `Fin (p + q - 1)` quantification. -/
instance instDecidableIsGoodSequence (p q : ℕ) (a : Fin (p + q - 1) → ℕ) :
    Decidable (IsGoodSequence p q a) :=
  decidable_of_iff
    (∀ (k₁ k₂ k₃ : Fin (p + q - 1)),
      (h12 : k₁.1 < k₂.1) → (h23 : k₂.1 < k₃.1) → k₂.1 - k₁.1 < p → k₃.1 - k₂.1 < q →
        (a ⟨k₁.1 + k₃.1 - k₂.1, by omega⟩ : ℤ) - (a k₁ : ℤ) + (a k₂ : ℤ) - (a k₃ : ℤ) ≠ 0)
    (by
      constructor
      · intro h n₁ n₂ n₃ h12 h23 h34 h45 hp hq h1 h2 h3 h4
        have hstep := h ⟨n₁ - 1, h1⟩ ⟨n₂ - 1, h2⟩ ⟨n₃ - 1, h3⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        have hidx : (⟨n₁ - 1 + (n₃ - 1) - (n₂ - 1), by omega⟩ : Fin (p + q - 1)) =
            ⟨n₁ + n₃ - n₂ - 1, h4⟩ := by
          ext; dsimp; omega
        rw [hidx] at hstep
        exact hstep
      · intro h k₁ k₂ k₃ h12 h23 hp hq
        have hstep := h (n₁ := k₁.1 + 1) (n₂ := k₂.1 + 1) (n₃ := k₃.1 + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have hidx : (⟨k₁.1 + 1 + (k₃.1 + 1) - (k₂.1 + 1) - 1, by omega⟩ : Fin (p + q - 1)) =
            ⟨k₁.1 + k₃.1 - k₂.1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at hstep
        exact hstep)

/-- Maximum of elements (MOE) $w = \max \{a_n : 1 \le n \le p + q - 1\}$ of a finite sequence. -/
def moe {p q : ℕ} (a : Fin (p + q - 1) → ℕ) : ℕ :=
  Finset.univ.sup a

/-- Every entry of `a` is bounded above by `moe a`. -/
theorem le_moe {p q : ℕ} (a : Fin (p + q - 1) → ℕ) (n : Fin (p + q - 1)) :
    a n ≤ moe a :=
  Finset.le_sup (Finset.mem_univ n)

/-- `moe a ≤ w` if and only if every entry of `a` is at most `w`. -/
theorem moe_le_iff {p q : ℕ} (a : Fin (p + q - 1) → ℕ) (w : ℕ) :
    moe a ≤ w ↔ ∀ n, a n ≤ w := by
  simp [moe]

/-- The $p \times q$ matrix $E = (e_{i, j})$ constructed from a sequence $(a_n)_{1 \le n \le p+q-1}$
by $e_{i, j} = a_{j - i + p}$ (in $0$-based coordinates, `e i j = a ⟨j.1 + p - 1 - i.1, _⟩`). -/
def matrixOfSeq (p q : ℕ) (a : Fin (p + q - 1) → ℕ) : Matrix (Fin p) (Fin q) ℕ :=
  fun i j ↦ a ⟨j.1 + p - 1 - i.1, by omega⟩

/-- Entrywise evaluation of `matrixOfSeq`. -/
@[simp]
theorem matrixOfSeq_apply (p q : ℕ) (a : Fin (p + q - 1) → ℕ) (i : Fin p) (j : Fin q) :
    matrixOfSeq p q a i j = a ⟨j.1 + p - 1 - i.1, by omega⟩ := by
  rfl

/-- Every entry of `matrixOfSeq p q a` lies in the interval `[0, moe a]`. -/
theorem matrixOfSeq_mem_interval (p q : ℕ) (a : Fin (p + q - 1) → ℕ)
    (i : Fin p) (j : Fin q) :
    0 ≤ matrixOfSeq p q a i j ∧ matrixOfSeq p q a i j ≤ 0 + moe a := by
  rw [Nat.zero_add, matrixOfSeq]
  exact ⟨Nat.zero_le _, le_moe a _⟩

private lemma isFourCycleFreeMatrix_matrixOfSeq_lt {p q : ℕ}
    {a : Fin (p + q - 1) → ℕ} (ha : IsGoodSequence p q a)
    {i₁ i₂ : Fin p} {j₁ j₂ : Fin q} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    (matrixOfSeq p q a i₂ j₁ : ℤ) - (matrixOfSeq p q a i₁ j₁ : ℤ) ≠
      (matrixOfSeq p q a i₂ j₂ : ℤ) - (matrixOfSeq p q a i₁ j₂ : ℤ) := by
  intro heq
  let n₁ : ℕ := j₁.1 + p - i₂.1
  let n₂ : ℕ := j₁.1 + p - i₁.1
  let n₃ : ℕ := j₂.1 + p - i₁.1
  have h12 : 1 ≤ n₁ := by omega
  have h23 : n₁ < n₂ := by omega
  have h34 : n₂ < n₃ := by omega
  have h45 : n₃ ≤ p + q - 1 := by omega
  have hnp : n₂ - n₁ < p := by omega
  have hnq : n₃ - n₂ < q := by omega
  have h1 : n₁ - 1 < p + q - 1 := by omega
  have h2 : n₂ - 1 < p + q - 1 := by omega
  have h3 : n₃ - 1 < p + q - 1 := by omega
  have h4 : n₁ + n₃ - n₂ - 1 < p + q - 1 := by omega
  have idx1 : (⟨n₁ - 1, h1⟩ : Fin (p + q - 1)) = ⟨j₁.1 + p - 1 - i₂.1, by omega⟩ := by
    ext; dsimp [n₁]; omega
  have idx2 : (⟨n₂ - 1, h2⟩ : Fin (p + q - 1)) = ⟨j₁.1 + p - 1 - i₁.1, by omega⟩ := by
    ext; dsimp [n₂]; omega
  have idx3 : (⟨n₃ - 1, h3⟩ : Fin (p + q - 1)) = ⟨j₂.1 + p - 1 - i₁.1, by omega⟩ := by
    ext; dsimp [n₃]; omega
  have idx4 : (⟨n₁ + n₃ - n₂ - 1, h4⟩ : Fin (p + q - 1)) = ⟨j₂.1 + p - 1 - i₂.1, by omega⟩ := by
    ext; dsimp [n₁, n₂, n₃]; omega
  have hgood := ha h12 h23 h34 h45 hnp hnq h1 h2 h3 h4
  rw [idx1, idx2, idx3, idx4] at hgood
  dsimp [matrixOfSeq] at heq
  omega

/-- **Theorem 2 (`\ref{thm1}`)**: For positive integers $p < q$, if $a$ is a good sequence of
length $p + q - 1$, then the matrix $E = (e_{i, j})_{p \times q}$ with $e_{i, j} = a_{j - i + p}$
is $4$-cycle free. -/
theorem isFourCycleFreeMatrix_matrixOfSeq {p q : ℕ} (_hp : 0 < p) (_hpq : p < q)
    {a : Fin (p + q - 1) → ℕ} (ha : IsGoodSequence p q a) :
    IsFourCycleFreeMatrix (matrixOfSeq p q a) := by
  rw [isFourCycleFreeMatrix_iff_ne]
  intro i₁ i₂ j₁ j₂ hi hj
  rcases lt_or_gt_of_ne hi with hi | hi <;> rcases lt_or_gt_of_ne hj with hj | hj
  · exact isFourCycleFreeMatrix_matrixOfSeq_lt ha hi hj
  · exact (isFourCycleFreeMatrix_matrixOfSeq_lt ha hi hj).symm
  · intro heq
    exact isFourCycleFreeMatrix_matrixOfSeq_lt ha hi hj (by omega)
  · intro heq
    exact isFourCycleFreeMatrix_matrixOfSeq_lt ha hi hj (by omega)

/-- Combined corollary of Theorems 1 and 2: any good sequence $a$ of length $p + q - 1$ with MOE
$w = \mathrm{moe}(a)$ produces an SC-LDPC parity-check matrix $\mathcal{H}(E)$ of coupling width
$w$ whose Tanner graph has extended girth at least $6$. -/
theorem scParityCheckOfSeq_six_le_egirth {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    {a : Fin (p + q - 1) → ℕ} (ha : IsGoodSequence p q a) :
    (6 : ℕ∞) ≤
      (PaperLib.InformationTheory.tannerGraph
        (scParityCheckOfInterval (matrixOfSeq p q a) 0 (moe a))).egirth :=
  (scParityCheckOfInterval_six_le_egirth_iff (matrixOfSeq p q a) 0 (moe a)
    (matrixOfSeq_mem_interval p q a)).mpr
    (isFourCycleFreeMatrix_matrixOfSeq hp hpq ha)

end GoodSequenceTheory

/-! ### Example 2 (`\ref{ex1}` / Eq. `eq1`) and Table 1 Good Sequence Witnesses -/

section GoodSequenceExamples

/-- The good sequence $(0, 3, 2, 0, 0, 1, 3, 0)$ for $(p, q) = (3, 6)$ from Example 2. -/
def example2Seq : Fin (3 + 6 - 1) → ℕ :=
  ![0, 3, 2, 0, 0, 1, 3, 0]

/-- Entrywise evaluation of `example2Seq`. -/
@[simp]
theorem example2Seq_apply (k : Fin (3 + 6 - 1)) :
    example2Seq k = (![0, 3, 2, 0, 0, 1, 3, 0] : Fin 8 → ℕ) k := by
  rfl

/-- `example2Seq` is a good sequence for $(p, q) = (3, 6)$. -/
theorem isGoodSequence_example2Seq : IsGoodSequence 3 6 example2Seq := by
  decide

/-- The MOE of `example2Seq` is $3$. -/
theorem moe_example2Seq : moe example2Seq = 3 := by
  decide

/-- The explicit $3 \times 6$ matrix $E$ in Eq. `\ref{eq1}` of Example 2. -/
def example2Matrix : Matrix (Fin 3) (Fin 6) ℕ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 3 | 0, 5 => 0
    | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 3
    | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 0 | 2, 4 => 0 | 2, 5 => 1
    | _, _ => 0

/-- Entrywise evaluation of `example2Matrix`. -/
@[simp]
theorem example2Matrix_apply (i : Fin 3) (j : Fin 6) :
    example2Matrix i j =
      match i.1, j.1 with
      | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 3 | 0, 5 => 0
      | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 3
      | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 0 | 2, 4 => 0 | 2, 5 => 1
      | _, _ => 0 := by
  rfl

/-- `example2Matrix` equals `matrixOfSeq 3 6 example2Seq`. -/
theorem example2Matrix_eq_matrixOfSeq :
    example2Matrix = matrixOfSeq 3 6 example2Seq := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The SC-LDPC Tanner graph constructed from `example2Matrix` on $[0, 3]$ has extended girth at
least $6$ and coupling width $w = 3$ (Example 2). -/
theorem six_le_egirth_example2SC :
    (6 : ℕ∞) ≤
      (PaperLib.InformationTheory.tannerGraph
        (scParityCheckOfInterval example2Matrix 0 3)).egirth := by
  have h1 : scParityCheckOfInterval example2Matrix 0 3 =
      scParityCheckOfInterval (matrixOfSeq 3 6 example2Seq) 0 (moe example2Seq) := by
    rw [example2Matrix_eq_matrixOfSeq, moe_example2Seq]
  rw [h1]
  exact scParityCheckOfSeq_six_le_egirth (by decide) (by decide) isGoodSequence_example2Seq

/-- The good sequence $(6, 5, 3, 6, 1, 1, 7, 3, 0, 2, 7, 6, 7, 0)$ for $(p, q) = (5, 10)$ with
MOE $7$ (Section 3, line 295). -/
def example5_10Seq : Fin (5 + 10 - 1) → ℕ :=
  ![6, 5, 3, 6, 1, 1, 7, 3, 0, 2, 7, 6, 7, 0]

/-- `example5_10Seq` is a good sequence for $(p, q) = (5, 10)$ with MOE $7$. -/
theorem isGoodSequence_example5_10Seq_and_moe :
    IsGoodSequence 5 10 example5_10Seq ∧ moe example5_10Seq = 7 := by
  decide

end GoodSequenceExamples

/-! ### Algorithm 1 (`\ref{alg1}`): Depth-First Backtracking Search for Good Sequences -/

section AlgorithmOne

/-- One-step validity predicate for Algorithm 1: given a prefix `pref` of length `k` and
candidate value `cand` at index `k`, checks that `cand ≠ pref[j₂] + pref[j₃] - pref[j₁]`
for every $0 \le j_1 < j_2 \le j_3 < k$ with $j_1 + k = j_2 + j_3$, $j_2 - j_1 < p$, and
$k - j_2 < q$. -/
def isValidGoodNext (p q : ℕ) (pref : List ℕ) (cand : ℕ) : Bool :=
  let k := pref.length
  (List.range k).all fun j₁ ↦
    (List.range k).all fun j₂ ↦
      (List.range k).all fun j₃ ↦
        if j₁ < j₂ ∧ j₂ ≤ j₃ ∧ j₁ + k = j₂ + j₃ ∧ j₂ - j₁ < p ∧ k - j₂ < q then
          decide ((cand : ℤ) ≠ (pref[j₂]! : ℤ) + (pref[j₃]! : ℤ) - (pref[j₁]! : ℤ))
        else
          true

/-- List-level prefix invariant corresponding to `IsGoodSequence p q`: for every
$0 \le j_1 < j_2 \le j_3 < j_4 < \mathrm{pref.length}$ with $j_1 + j_4 = j_2 + j_3$,
$j_2 - j_1 < p$, and $j_4 - j_2 < q$, we have
$\mathrm{pref}[j_4] \neq \mathrm{pref}[j_2] + \mathrm{pref}[j_3] - \mathrm{pref}[j_1]$. -/
private def IsGoodPrefix (p q : ℕ) (pref : List ℕ) : Prop :=
  ∀ ⦃j₁ j₂ j₃ j₄ : ℕ⦄,
    j₁ < j₂ → j₂ ≤ j₃ → j₃ < j₄ → j₄ < pref.length →
      j₁ + j₄ = j₂ + j₃ → j₂ - j₁ < p → j₄ - j₂ < q →
      (pref[j₄]! : ℤ) ≠ (pref[j₂]! : ℤ) + (pref[j₃]! : ℤ) - (pref[j₁]! : ℤ)

private lemma isGoodPrefix_nil (p q : ℕ) : IsGoodPrefix p q [] := by
  intro _ _ _ j₄ _ _ _ h4
  simp at h4

private lemma isValidGoodNext_iff (p q : ℕ) (pref : List ℕ) (cand : ℕ) :
    isValidGoodNext p q pref cand = true ↔
      ∀ ⦃j₁ j₂ j₃ : ℕ⦄,
        j₁ < j₂ → j₂ ≤ j₃ → j₃ < pref.length →
          j₁ + pref.length = j₂ + j₃ → j₂ - j₁ < p → pref.length - j₂ < q →
          (cand : ℤ) ≠ (pref[j₂]! : ℤ) + (pref[j₃]! : ℤ) - (pref[j₁]! : ℤ) := by
  simp only [isValidGoodNext, List.all_eq_true, List.mem_range]
  constructor
  · intro h j₁ j₂ j₃ h12 h23 h3k heq hp hq
    have hstep := h j₁ (by omega) j₂ (by omega) j₃ h3k
    split_ifs at hstep with hcond
    · exact decide_eq_true_eq.mp hstep
    · exact False.elim (hcond ⟨h12, h23, heq, hp, hq⟩)
  · intro h j₁ _ j₂ _ j₃ h3k
    split_ifs with hcond
    · rw [decide_eq_true_eq]
      exact h hcond.1 hcond.2.1 h3k hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
    · rfl

private lemma isGoodPrefix_append {p q : ℕ} {pref : List ℕ} (hpref : IsGoodPrefix p q pref)
    {cand : ℕ} (hcand : isValidGoodNext p q pref cand = true) :
    IsGoodPrefix p q (pref ++ [cand]) := by
  intro j₁ j₂ j₃ j₄ h12 h23 h34 h4len heq hp hq
  rw [List.length_append, List.length_singleton] at h4len
  have h1 : j₁ < pref.length := by omega
  have h2 : j₂ < pref.length := by omega
  have h3 : j₃ < pref.length := by omega
  have get_lt : ∀ (i : ℕ), i < pref.length → (pref ++ [cand])[i]! = pref[i]! := by
    intro i hi
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]
  rw [get_lt j₁ h1, get_lt j₂ h2, get_lt j₃ h3]
  by_cases hj4 : j₄ < pref.length
  · rw [get_lt j₄ hj4]
    exact hpref h12 h23 h34 hj4 heq hp hq
  · have hj4_eq : j₄ = pref.length := by omega
    subst hj4_eq
    have get_end : (pref ++ [cand])[pref.length]! = cand := by simp
    rw [get_end]
    exact (isValidGoodNext_iff p q pref cand).mp hcand h12 h23 h3 heq hp hq

private lemma isGoodPrefix_take {p q : ℕ} {l : List ℕ} (hl : IsGoodPrefix p q l) (k : ℕ) :
    IsGoodPrefix p q (l.take k) := by
  intro j₁ j₂ j₃ j₄ h12 h23 h34 h4len heq hp hq
  rw [List.length_take] at h4len
  have h1 : j₁ < k := by omega
  have h2 : j₂ < k := by omega
  have h3 : j₃ < k := by omega
  have h4 : j₄ < k := by omega
  have h4l : j₄ < l.length := by omega
  have get_take : ∀ (i : ℕ), i < k → (l.take k)[i]! = l[i]! := by
    intro i hi
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  rw [get_take j₁ h1, get_take j₂ h2, get_take j₃ h3, get_take j₄ h4]
  exact hl h12 h23 h34 h4l heq hp hq

/-- Recursive depth-first search over `{0, ..., w}` extending `pref` by `rem` steps. -/
def dfsGoodList (w p q : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, pref => some pref
  | rem + 1, pref =>
    (List.range (w + 1)).findSome? fun cand ↦
      if isValidGoodNext p q pref cand then
        dfsGoodList w p q rem (pref ++ [cand])
      else
        none

private lemma dfsGoodList_sound {w p q : ℕ} :
    ∀ (rem : ℕ) {pref res : List ℕ},
      IsGoodPrefix p q pref → (∀ x ∈ pref, x ≤ w) →
      dfsGoodList w p q rem pref = some res →
      res.length = pref.length + rem ∧ IsGoodPrefix p q res ∧ ∀ x ∈ res, x ≤ w
  | 0, pref, res, hpref, hbound, h => by
    simp only [dfsGoodList, Option.some.injEq] at h
    subst h
    exact ⟨by simp, hpref, hbound⟩
  | rem + 1, pref, res, hpref, hbound, h => by
    simp only [dfsGoodList, List.findSome?_eq_some_iff] at h
    rcases h with ⟨l₁, cand, l₂, hrange, hstep, _⟩
    have hc_mem : cand ∈ List.range (w + 1) := by rw [hrange]; simp
    have hc_le : cand ≤ w := Nat.lt_succ_iff.mp (List.mem_range.mp hc_mem)
    split at hstep
    · rename_i hvalid
      have hbound' : ∀ x ∈ pref ++ [cand], x ≤ w := by
        intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hbound x hx'
        · simp only [List.mem_singleton] at hx'
          exact hx' ▸ hc_le
      obtain ⟨hlen, hgood, hb⟩ :=
        dfsGoodList_sound rem (isGoodPrefix_append hpref hvalid) hbound' hstep
      refine ⟨?_, hgood, hb⟩
      rw [List.length_append, List.length_singleton] at hlen
      omega
    · cases hstep

private lemma dfsGoodList_complete {w p q : ℕ} :
    ∀ (rem : ℕ) {pref target : List ℕ},
      target.length = pref.length + rem →
      target.take pref.length = pref →
      IsGoodPrefix p q target →
      (∀ x ∈ target, x ≤ w) →
      (dfsGoodList w p q rem pref).isSome
  | 0, pref, _, _, _, _, _ => by
    simp [dfsGoodList]
  | rem + 1, pref, target, hlen, htake, htarget, hbound => by
    have hk_lt : pref.length < target.length := by omega
    let cand : ℕ := target[pref.length]
    have hcand_mem : cand ∈ target := List.getElem_mem hk_lt
    have hcand_le : cand ≤ w := hbound cand hcand_mem
    have htake_succ : target.take (pref.length + 1) = pref ++ [cand] := by
      rw [List.take_add_one, htake, List.getElem?_eq_getElem hk_lt]
      simp [cand]
    have hpref_succ : IsGoodPrefix p q (pref ++ [cand]) := by
      rw [← htake_succ]
      exact isGoodPrefix_take htarget (pref.length + 1)
    have hvalid : isValidGoodNext p q pref cand = true := by
      rw [isValidGoodNext_iff]
      intro j₁ j₂ j₃ h12 h23 h3k heq hp hq
      have h4len : pref.length < (pref ++ [cand]).length := by simp
      have hstep := hpref_succ h12 h23 h3k h4len heq hp hq
      have get_lt : ∀ (i : ℕ), i < pref.length → (pref ++ [cand])[i]! = pref[i]! := by
        intro i hi
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]
      have get_end : (pref ++ [cand])[pref.length]! = cand := by simp
      rw [get_lt j₁ (by omega), get_lt j₂ (by omega), get_lt j₃ h3k, get_end] at hstep
      exact hstep
    have hlen' : target.length = (pref ++ [cand]).length + rem := by simp; omega
    have htake' : target.take (pref ++ [cand]).length = pref ++ [cand] := by
      simpa using htake_succ
    have hrec : (dfsGoodList w p q rem (pref ++ [cand])).isSome :=
      dfsGoodList_complete rem hlen' htake' htarget hbound
    simp only [dfsGoodList, List.findSome?_isSome_iff]
    exact ⟨cand, List.mem_range.mpr (Nat.lt_succ_of_le hcand_le), by simp [hvalid, hrec]⟩

/-- **Algorithm 1 (`\ref{alg1}`)**: Depth-first backtracking search returning a good sequence
of length $p + q - 1$ with entries in $\{0, \dots, w\}$ whenever one exists. -/
def dfsGoodSequence (w p q : ℕ) : Option (Fin (p + q - 1) → ℕ) :=
  match dfsGoodList w p q (p + q - 1) [] with
  | none => none
  | some res =>
    if hlen : res.length = p + q - 1 then
      some fun n ↦ res[n.1]'(by omega)
    else
      none

/-- **Soundness of Algorithm 1**: for $p < q$, every sequence returned by `dfsGoodSequence w p q`
is a valid good sequence with entries bounded by `w` (hence `moe a ≤ w`). -/
theorem dfsGoodSequence_sound {w p q : ℕ} (hpq : p < q) {a : Fin (p + q - 1) → ℕ}
    (h : dfsGoodSequence w p q = some a) :
    IsGoodSequence p q a ∧ moe a ≤ w := by
  unfold dfsGoodSequence at h
  split at h
  · cases h
  · rename_i res hdfs
    split at h
    · rename_i hlen
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨_, hgood, hbound⟩ :=
        dfsGoodList_sound (p + q - 1) (isGoodPrefix_nil p q) (by simp) hdfs
      have get_eq : ∀ (i : ℕ) (hi : i < res.length), res[i]! = res[i]'hi := by
        intro i hi
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      constructor
      · intro n₁ n₂ n₃ h12 h23 h34 h45 hp hq h1 h2 h3 h4
        let j₁ : ℕ := n₁ - 1
        let j₂ : ℕ := n₂ - 1
        let j₃ : ℕ := n₁ + n₃ - n₂ - 1
        let j₄ : ℕ := n₃ - 1
        have h1' : j₁ < res.length := by dsimp [j₁]; omega
        have h2' : j₂ < res.length := by dsimp [j₂]; omega
        have h3' : j₄ < res.length := by dsimp [j₄]; omega
        have h4' : j₃ < res.length := by dsimp [j₃]; omega
        by_cases hj23 : j₂ ≤ j₃
        · have hstep := hgood (j₁ := j₁) (j₂ := j₂) (j₃ := j₃) (j₄ := j₄)
            (by dsimp [j₁, j₂]; omega) hj23 (by dsimp [j₃, j₄]; omega) h3'
            (by dsimp [j₁, j₂, j₃, j₄]; omega) (by dsimp [j₁, j₂]; omega)
            (by dsimp [j₂, j₄]; omega)
          rw [get_eq j₄ h3', get_eq j₂ h2', get_eq j₃ h4', get_eq j₁ h1'] at hstep
          dsimp only [j₁, j₂, j₃, j₄] at hstep
          dsimp only
          omega
        · have hstep := hgood (j₁ := j₁) (j₂ := j₃) (j₃ := j₂) (j₄ := j₄)
            (by dsimp [j₁, j₃]; omega) (by omega) (by dsimp [j₂, j₄]; omega) h3'
            (by dsimp [j₁, j₂, j₃, j₄]; omega) (by dsimp [j₁, j₃]; omega)
            (by dsimp [j₃, j₄]; omega)
          rw [get_eq j₄ h3', get_eq j₃ h4', get_eq j₂ h2', get_eq j₁ h1'] at hstep
          dsimp only [j₁, j₂, j₃, j₄] at hstep
          dsimp only
          omega
      · rw [moe_le_iff]
        intro n
        have hn : n.1 < res.length := by omega
        exact hbound (res[n.1]'hn) (List.getElem_mem hn)
    · cases h

/-- **Completeness of Algorithm 1**: if there exists a good sequence of length $p + q - 1$
with entries at most `w`, then `dfsGoodSequence w p q` succeeds (`isSome`). -/
theorem dfsGoodSequence_complete {w p q : ℕ} {a : Fin (p + q - 1) → ℕ}
    (ha : IsGoodSequence p q a) (hw : moe a ≤ w) :
    (dfsGoodSequence w p q).isSome := by
  let target : List ℕ := List.ofFn a
  have htarget_len : target.length = p + q - 1 := by simp [target]
  have get_ofFn : ∀ (i : ℕ) (hi : i < p + q - 1), target[i]! = a ⟨i, hi⟩ := by
    intro i hi
    simp [target, hi]
  have htarget_good : IsGoodPrefix p q target := by
    intro j₁ j₂ j₃ j₄ h12 h23 h34 h4len heq hp hq
    rw [htarget_len] at h4len
    rw [get_ofFn j₄ h4len, get_ofFn j₂ (by omega), get_ofFn j₃ (by omega), get_ofFn j₁ (by omega)]
    by_cases hj23_lt : j₂ < j₃
    · have hstep := ha (n₁ := j₁ + 1) (n₂ := j₂ + 1) (n₃ := j₄ + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hval : j₁ + 1 + (j₄ + 1) - (j₂ + 1) - 1 = j₃ := by omega
      have idx_eq : (⟨j₁ + 1 + (j₄ + 1) - (j₂ + 1) - 1, by omega⟩ : Fin (p + q - 1)) =
          ⟨j₃, by omega⟩ := Fin.ext hval
      rw [idx_eq] at hstep
      omega
    · have hj23_eq : j₂ = j₃ := by omega
      subst hj23_eq
      have hstep := ha (n₁ := j₁ + 1) (n₂ := j₂ + 1) (n₃ := j₄ + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hval : j₁ + 1 + (j₄ + 1) - (j₂ + 1) - 1 = j₂ := by omega
      have idx_eq : (⟨j₁ + 1 + (j₄ + 1) - (j₂ + 1) - 1, by omega⟩ : Fin (p + q - 1)) =
          ⟨j₂, by omega⟩ := Fin.ext hval
      rw [idx_eq] at hstep
      omega
  have htarget_bound : ∀ x ∈ target, x ≤ w := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨n, rfl⟩
    exact le_trans (le_moe a n) hw
  have hsome := dfsGoodList_complete (p + q - 1) (pref := []) (target := target)
    (by simp [htarget_len]) (by simp) htarget_good htarget_bound
  rcases Option.isSome_iff_exists.mp hsome with ⟨res, hres⟩
  obtain ⟨hlen, _, _⟩ :=
    dfsGoodList_sound (p + q - 1) (isGoodPrefix_nil p q) (by simp) hres
  rw [List.length_nil, Nat.zero_add] at hlen
  simp [dfsGoodSequence, hres, hlen]

/-- Concrete check of Algorithm 1 on $(w, p, q) = (1, 2, 3)$ reproducing $(0, 0, 1, 0)$ from
Table 1, row 1. -/
theorem dfsGoodSequence_two_three :
    dfsGoodSequence 1 2 3 = some ![0, 0, 1, 0] := by
  have hlist : dfsGoodList 1 2 3 4 [] = some [0, 0, 1, 0] := by decide
  simp only [dfsGoodSequence, hlist, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd, ↓reduceDIte, Option.some.injEq]
  ext i
  fin_cases i <;> rfl

end AlgorithmOne

end Papers.arxiv_2310_12657
