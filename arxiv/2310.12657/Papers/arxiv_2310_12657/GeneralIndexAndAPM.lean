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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2310_12657.GoodSequences

import Mathlib.Tactic.NormNum

/-!
# Non-Consecutive Index Sets (Theorem 3), APM-LDPC Codes, and Source Discrepancy Witnesses

This module formalizes the second half of Section 3 (Definition 3, Theorem 3 `\ref{thm2}`, and
Remark 3.5), Section 4 (affine permutation matrix SC-LDPC codes), and formal counterexamples
for the compiled source discrepancies documented in `README.md#formalization-notes`:

1. **Representative block matrix $B_R(E)$ and index matrix $B_R^{(I)}(E)$**: exact characterization
   of Tanner $4$-cycle freeness of $\mathcal{H}(E)$ for an arbitrary strictly increasing index
   sequence $I = \{i_0 < i_1 < \dots < i_w\} \supseteq \mathcal{E}$ (**Theorem 3, `\ref{thm2}`**),
   equivalence with $4$-cycle freeness of $B_R(E)$, and verification of **Remark 3.5**.
2. **Affine permutation matrix (APM) SC-LDPC codes (Section 4)**: definition of $\mathcal{I}^{s,a}$
   for $(s, a) \in \mathbb{Z}_m \times \mathbb{Z}_m^*$, identification of circulant permutation
   matrices $\mathcal{I}^{s,1}$ with `Matrix.circulant`, preservation of $4$-cycle freeness
   under APM lifting, and verification of the $(L = 100, m = 100)$ code parameters (length
   $60000$, rate $0.485$).
3. **Formal disproofs of unamended source equations**: compiling finite counterexamples for the
   sign-inverted equations in Definition 1 (line 203) and Definition 2 / Eq. `eq3` (line 290),
   the missing row/column swaps in Theorem 3 (line 478), and the swapped guard in Algorithm 1
   (line 360).

## Main declarations

* `Papers.arxiv_2310_12657.representativeBlockMatrix`,
  `Papers.arxiv_2310_12657.representativeIndexMatrix`,
  `Papers.arxiv_2310_12657.HasRepUpperRightTwoByTwo`,
  `Papers.arxiv_2310_12657.AvoidsNonConsecutiveForbiddenPatterns`,
  `Papers.arxiv_2310_12657.scParityCheckOfIndexSeq_isTannerFourCycleFree_iff`,
  `Papers.arxiv_2310_12657.scParityCheckOfIndexSeq_isTannerFourCycleFree_iff_repBlock`.
* `Papers.arxiv_2310_12657.remark3_5Matrix`, `Papers.arxiv_2310_12657.remark3_5Idx`,
  `Papers.arxiv_2310_12657.remark3_5_fourCycleFree`.
* `Papers.arxiv_2310_12657.affinePermMatrix`, `Papers.arxiv_2310_12657.circulantPermMatrix`,
  `Papers.arxiv_2310_12657.circulantPermMatrix_eq_circulant`,
  `Papers.arxiv_2310_12657.apmLiftMatrix`,
  `Papers.arxiv_2310_12657.apmLiftMatrix_isTannerFourCycleFree`,
  `Papers.arxiv_2310_12657.apmExampleParams_check`.
* `Papers.arxiv_2310_12657.erratum1_counterexample`,
  `Papers.arxiv_2310_12657.erratum2_counterexample`,
  `Papers.arxiv_2310_12657.erratum3_counterexample`,
  `Papers.arxiv_2310_12657.erratum4_counterexample`.

## Source correspondence

Anchored to `paper_of_Spatially_Coupled,_12-12-2022.tex`
(`arXiv:2310.12657v1`):

* Section 3 Definition 3 (lines 454–475): `representativeBlockMatrix`,
  `representativeIndexMatrix`.
* Section 3 Theorem 3 (`\label{thm2}`, lines 476–496): `HasRepUpperRightTwoByTwo`,
  `AvoidsNonConsecutiveForbiddenPatterns`,
  `scParityCheckOfIndexSeq_isTannerFourCycleFree_iff`,
  `scParityCheckOfIndexSeq_isTannerFourCycleFree_iff_repBlock`.
* Section 3 Remark 3.5 (lines 497–505): `remark3_5Matrix`, `remark3_5Idx`,
  `remark3_5_fourCycleFree`.
* Section 4 (lines 512–516): `affinePermMatrix`, `circulantPermMatrix`,
  `circulantPermMatrix_eq_circulant`, `apmLiftMatrix`,
  `apmLiftMatrix_isTannerFourCycleFree`, `apmExampleParams_check`.

## Formalization Notes

* Theorem 3 (`\label{thm2}`, line 478) omits the row and column permutations of $2 \times 2$
  upper-right submatrices of $B_R^{(I)}(E)$ (corresponding to $c_1 > c_2$ or $r_1 > r_2$ in
  $E$); `AvoidsNonConsecutiveForbiddenPatterns` includes all four orientations, and
  `erratum3_counterexample` refutes the unamended statement.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12657

/-! ### Definition 3, Theorem 3 (`\ref{thm2}`), and Remark 3.5 -/

section NonConsecutiveIndices

/-- **Definition 3**: The representative block matrix $B_R(E)$ of size $(w + 1)p \times (w + 1)q$
whose $(r, c)$-th block ($0 \le r, c \le w$) is $\mathcal{M}_{i_{w - c + r}}$ for $r \le c$
and $0$ for $c < r$. -/
def representativeBlockMatrix {p q w : ℕ} (E : Matrix (Fin p) (Fin q) ℕ)
    (idx : Fin (w + 1) → ℕ) :
    Matrix (Fin (w + 1) × Fin p) (Fin (w + 1) × Fin q) ℕ :=
  fun r c ↦
    if h : r.1.1 ≤ c.1.1 then
      incidenceMatrix E (idx ⟨w - c.1.1 + r.1.1, by omega⟩) r.2 c.2
    else
      0

/-- **Definition 3**: The $(w + 1) \times (w + 1)$ representative index matrix $B_R^{(I)}(E)$
whose $(r, c)$-th entry is $i_{w - c + r}$ for $r \le c$ and $-1$ below the main diagonal. -/
def representativeIndexMatrix {w : ℕ} (idx : Fin (w + 1) → ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) ℤ :=
  fun r c ↦
    if h : r.1 ≤ c.1 then
      (idx ⟨w - c.1 + r.1, by omega⟩ : ℤ)
    else
      -1

/-- Predicate asserting that $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ appears as a
$2 \times 2$ submatrix in the upper-right triangle ($r_1 < r_2 \le c_1 < c_2$) of
$B_R^{(I)}(E)$. -/
def HasRepUpperRightTwoByTwo {w : ℕ} (idx : Fin (w + 1) → ℕ) (a b c d : ℕ) : Prop :=
  ∃ (r₁ r₂ c₁ c₂ : Fin (w + 1)),
    r₁ < r₂ ∧ c₁ < c₂ ∧ r₂ ≤ c₁ ∧
      representativeIndexMatrix idx r₁ c₁ = (a : ℤ) ∧
      representativeIndexMatrix idx r₁ c₂ = (b : ℤ) ∧
      representativeIndexMatrix idx r₂ c₁ = (c : ℤ) ∧
      representativeIndexMatrix idx r₂ c₂ = (d : ℤ)

/-- **Theorem 3 (`\ref{thm2}`, repaired)**: A matrix $E \in \mathbb{N}^{p \times q}$ with SOE
contained in the strictly increasing sequence `idx : Fin (w + 1) → ℕ` avoids the forbidden
non-consecutive $2 \times 2$ patterns if and only if for every $i_1 < i_2$ and $j_1 < j_2$, the
$2 \times 2$ submatrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix} =
\begin{pmatrix} E_{i_1, j_1} & E_{i_1, j_2} \\ E_{i_2, j_1} & E_{i_2, j_2} \end{pmatrix}$ is
not of the form $\begin{pmatrix} x & x \\ x & x \end{pmatrix}$,
$\begin{pmatrix} x & x \\ y & y \end{pmatrix}$, or
$\begin{pmatrix} x & y \\ x & y \end{pmatrix}$, and neither
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ nor any of its three row/column permutations
appears in the upper-right triangle of $B_R^{(I)}(E)$. -/
def AvoidsNonConsecutiveForbiddenPatterns {p q w : ℕ} (E : Matrix (Fin p) (Fin q) ℕ)
    (idx : Fin (w + 1) → ℕ) : Prop :=
  ∀ ⦃i₁ i₂ : Fin p⦄ ⦃j₁ j₂ : Fin q⦄, i₁ < i₂ → j₁ < j₂ →
    let a := E i₁ j₁
    let b := E i₁ j₂
    let c := E i₂ j₁
    let d := E i₂ j₂
    ¬ (a = b ∧ b = c ∧ c = d) ∧
    ¬ (a = b ∧ c = d) ∧
    ¬ (a = c ∧ b = d) ∧
    ¬ HasRepUpperRightTwoByTwo idx a b c d ∧
    ¬ HasRepUpperRightTwoByTwo idx b a d c ∧
    ¬ HasRepUpperRightTwoByTwo idx c d a b ∧
    ¬ HasRepUpperRightTwoByTwo idx d c b a

/-- Algebraic characterization of `HasRepUpperRightTwoByTwo` for a strictly increasing index
sequence `idx`. -/
private lemma hasRepUpperRightTwoByTwo_iff {w : ℕ} {idx : Fin (w + 1) → ℕ}
    (hmono : StrictMono idx) {k₁ k₂ k₃ k₄ : Fin (w + 1)} :
    HasRepUpperRightTwoByTwo idx (idx k₁) (idx k₂) (idx k₃) (idx k₄) ↔
      ∃ h : ℕ, 1 ≤ h ∧ k₂ < k₁ ∧ k₁.1 + h = k₃.1 ∧ k₂.1 + h = k₄.1 := by
  constructor
  · rintro ⟨r₁, r₂, c₁, c₂, hr, hc, hr2c1, h11, h12, h21, h22⟩
    have hr1c1 : r₁.1 ≤ c₁.1 := by omega
    have hr1c2 : r₁.1 ≤ c₂.1 := by omega
    have hr2c1' : r₂.1 ≤ c₁.1 := hr2c1
    have hr2c2 : r₂.1 ≤ c₂.1 := by omega
    simp only [representativeIndexMatrix, hr1c1, hr1c2, hr2c1', hr2c2, ↓reduceDIte,
      Nat.cast_inj] at h11 h12 h21 h22
    have e11 := hmono.injective h11
    have e12 := hmono.injective h12
    have e21 := hmono.injective h21
    have e22 := hmono.injective h22
    refine ⟨r₂.1 - r₁.1, by omega, ?_, ?_, ?_⟩
    · rw [Fin.lt_def, ← e12, ← e11]
      dsimp
      omega
    · rw [← e11, ← e21]
      dsimp
      omega
    · rw [← e12, ← e22]
      dsimp
      omega
  · rintro ⟨h, hh, hk21, hk13, hk24⟩
    have hk1_le : k₁.1 ≤ w := Nat.lt_succ_iff.mp k₁.2
    have hk2_le : k₂.1 ≤ w := Nat.lt_succ_iff.mp k₂.2
    have hk3_le : k₃.1 ≤ w := Nat.lt_succ_iff.mp k₃.2
    let r₁ : Fin (w + 1) := ⟨0, Nat.zero_lt_succ w⟩
    let r₂ : Fin (w + 1) := ⟨h, by omega⟩
    let c₁ : Fin (w + 1) := ⟨w - k₁.1, by omega⟩
    let c₂ : Fin (w + 1) := ⟨w - k₂.1, by omega⟩
    have hr : r₁ < r₂ := Fin.mk_lt_mk.mpr (by omega)
    have hc : c₁ < c₂ := Fin.mk_lt_mk.mpr (by omega)
    have hr2c1 : r₂ ≤ c₁ := Fin.mk_le_mk.mpr (by omega)
    have hr1c1' : r₁.1 ≤ c₁.1 := by dsimp [r₁, c₁]; omega
    have hr1c2' : r₁.1 ≤ c₂.1 := by dsimp [r₁, c₂]; omega
    have hr2c1' : r₂.1 ≤ c₁.1 := hr2c1
    have hr2c2' : r₂.1 ≤ c₂.1 := by dsimp [r₂, c₂]; omega
    refine ⟨r₁, r₂, c₁, c₂, hr, hc, hr2c1, ?_, ?_, ?_, ?_⟩
    · simp only [representativeIndexMatrix, hr1c1', ↓reduceDIte, Nat.cast_inj]
      congr 1; ext; dsimp [r₁, c₁]; omega
    · simp only [representativeIndexMatrix, hr1c2', ↓reduceDIte, Nat.cast_inj]
      congr 1; ext; dsimp [r₁, c₂]; omega
    · simp only [representativeIndexMatrix, hr2c1', ↓reduceDIte, Nat.cast_inj]
      congr 1; ext; dsimp [r₂, c₁]; omega
    · simp only [representativeIndexMatrix, hr2c2', ↓reduceDIte, Nat.cast_inj]
      congr 1; ext; dsimp [r₂, c₂]; omega

/-- Equivalence between `AvoidsNonConsecutiveForbiddenPatterns E idx` and $4$-cycle freeness of
the index matrix $K$ (`idx (K i j) = E i j`). -/
theorem avoidsPatterns_iff_indexMatrix_fourCycleFree {p q w : ℕ}
    (E : Matrix (Fin p) (Fin q) ℕ) (idx : Fin (w + 1) → ℕ)
    (hmono : StrictMono idx) (K : Matrix (Fin p) (Fin q) (Fin (w + 1)))
    (hK : ∀ i j, idx (K i j) = E i j) :
    AvoidsNonConsecutiveForbiddenPatterns E idx ↔
      ∀ ⦃i₁ i₂ : Fin p⦄ ⦃j₁ j₂ : Fin q⦄, i₁ < i₂ → j₁ < j₂ →
        (K i₂ j₁ : ℤ) - (K i₁ j₁ : ℤ) ≠ (K i₂ j₂ : ℤ) - (K i₁ j₂ : ℤ) := by
  constructor
  · intro havoid i₁ i₂ j₁ j₂ hi hj heq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := havoid hi hj
    rw [← hK i₁ j₁, ← hK i₁ j₂, ← hK i₂ j₁, ← hK i₂ j₂] at h1 h2 h3 h4 h5 h6 h7
    set k₁ := K i₁ j₁
    set k₂ := K i₁ j₂
    set k₃ := K i₂ j₁
    set k₄ := K i₂ j₂
    by_cases hk12 : k₁ = k₂
    · have hk34 : k₃ = k₄ := by ext; omega
      exact h2 ⟨congrArg idx hk12, congrArg idx hk34⟩
    · by_cases hk13 : k₁ = k₃
      · have hk24 : k₂ = k₄ := by ext; omega
        exact h3 ⟨congrArg idx hk13, congrArg idx hk24⟩
      · rcases lt_or_gt_of_ne hk12 with h12 | h21
        · rcases lt_or_gt_of_ne hk13 with h13 | h31
          · exact h5 ((hasRepUpperRightTwoByTwo_iff hmono).mpr
              ⟨k₃.1 - k₁.1, by omega, h12, by omega, by omega⟩)
          · exact h7 ((hasRepUpperRightTwoByTwo_iff hmono).mpr
              ⟨k₁.1 - k₃.1, by omega, by omega, by omega, by omega⟩)
        · rcases lt_or_gt_of_ne hk13 with h13 | h31
          · exact h4 ((hasRepUpperRightTwoByTwo_iff hmono).mpr
              ⟨k₃.1 - k₁.1, by omega, h21, by omega, by omega⟩)
          · exact h6 ((hasRepUpperRightTwoByTwo_iff hmono).mpr
              ⟨k₁.1 - k₃.1, by omega, by omega, by omega, by omega⟩)
  · intro hK4 i₁ i₂ j₁ j₂ hi hj
    have hdiff := hK4 hi hj
    dsimp only
    rw [← hK i₁ j₁, ← hK i₁ j₂, ← hK i₂ j₁, ← hK i₂ j₂]
    set k₁ := K i₁ j₁
    set k₂ := K i₁ j₂
    set k₃ := K i₂ j₁
    set k₄ := K i₂ j₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h12, _, h34⟩
      have e12 := hmono.injective h12
      have e34 := hmono.injective h34
      omega
    · rintro ⟨h12, h34⟩
      have e12 := hmono.injective h12
      have e34 := hmono.injective h34
      omega
    · rintro ⟨h13, h24⟩
      have e13 := hmono.injective h13
      have e24 := hmono.injective h24
      omega
    · intro hrep
      rcases (hasRepUpperRightTwoByTwo_iff hmono).mp hrep with ⟨h, _, _, hk13, hk24⟩
      omega
    · intro hrep
      rcases (hasRepUpperRightTwoByTwo_iff hmono).mp hrep with ⟨h, _, _, hk24, hk13⟩
      omega
    · intro hrep
      rcases (hasRepUpperRightTwoByTwo_iff hmono).mp hrep with ⟨h, _, _, hk31, hk42⟩
      omega
    · intro hrep
      rcases (hasRepUpperRightTwoByTwo_iff hmono).mp hrep with ⟨h, _, _, hk42, hk31⟩
      omega

/-- **Theorem 3 (`\ref{thm2}`)**: For any strictly increasing index sequence
`idx : Fin (w + 1) → ℕ` whose range contains all entries of $E$, the SC-LDPC parity-check
matrix $\mathcal{H}(E)$ is Tanner $4$-cycle free if and only if
`AvoidsNonConsecutiveForbiddenPatterns E idx`. -/
theorem scParityCheckOfIndexSeq_isTannerFourCycleFree_iff {p q w : ℕ}
    (E : Matrix (Fin p) (Fin q) ℕ) (idx : Fin (w + 1) → ℕ)
    (hmono : StrictMono idx) (hI : ∀ i j, ∃ k : Fin (w + 1), idx k = E i j) :
    PaperLib.Matrix.IsTannerFourCycleFree (scParityCheckOfIndexSeq E idx) ↔
      AvoidsNonConsecutiveForbiddenPatterns E idx := by
  let K : Matrix (Fin p) (Fin q) (Fin (w + 1)) := fun i j ↦ Classical.choose (hI i j)
  have hK : ∀ i j, idx (K i j) = E i j := fun i j ↦ Classical.choose_spec (hI i j)
  rw [avoidsPatterns_iff_indexMatrix_fourCycleFree E idx hmono K hK]
  let KNat : Matrix (Fin p) (Fin q) ℕ := fun i j ↦ (K i j).1
  have hKInt : IsFourCycleFreeMatrix KNat ↔
      ∀ ⦃i₁ i₂ : Fin p⦄ ⦃j₁ j₂ : Fin q⦄, i₁ < i₂ → j₁ < j₂ →
        (K i₂ j₁ : ℤ) - (K i₁ j₁ : ℤ) ≠ (K i₂ j₂ : ℤ) - (K i₁ j₂ : ℤ) :=
    isFourCycleFreeMatrix_iff KNat
  rw [← hKInt, ← scParityCheckOfInterval_isTannerFourCycleFree_iff KNat 0 w
    (fun i j ↦ ⟨Nat.zero_le _, by dsimp [KNat]; have := (K i j).2; omega⟩)]
  have heq : scParityCheckOfIndexSeq E idx = scParityCheckOfInterval KNat 0 w := by
    ext ⟨t, i⟩ ⟨s, j⟩
    by_cases hb : s ≤ t ∧ t ≤ s + w
    · rw [scParityCheckOfInterval_apply]
      have hiff : E i j = idx ⟨t - s, by omega⟩ ↔ (K i j).1 = t - s := by
        rw [← hK i j]
        constructor
        · intro h
          exact congrArg Fin.val (hmono.injective h)
        · intro h
          congr 1
          exact Fin.ext h
      simp only [scParityCheckOfIndexSeq_apply, hb, and_self, ↓reduceDIte, ↓reduceIte,
        incidenceMatrix_apply, hiff, KNat, Nat.zero_add]
      change (if ↑(K i j) = t - s then 1 else 0) = incidenceMatrix KNat (t - s) i j
      rw [incidenceMatrix_apply]
    · rw [scParityCheckOfInterval_apply]
      simp [scParityCheckOfIndexSeq_apply, hb]
  rw [heq]

/-- Equivalence between Tanner $4$-cycle freeness of $\mathcal{H}(E)$ and of the representative
block matrix $B_R(E)$ (line 464). -/
theorem scParityCheckOfIndexSeq_isTannerFourCycleFree_iff_repBlock {p q w : ℕ}
    (E : Matrix (Fin p) (Fin q) ℕ) (idx : Fin (w + 1) → ℕ)
    (hmono : StrictMono idx) (hI : ∀ i j, ∃ k : Fin (w + 1), idx k = E i j) :
    PaperLib.Matrix.IsTannerFourCycleFree (scParityCheckOfIndexSeq E idx) ↔
      PaperLib.Matrix.IsTannerFourCycleFree (representativeBlockMatrix E idx) := by
  constructor
  · intro hH
    have heq : representativeBlockMatrix E idx =
        (scParityCheckOfIndexSeq E idx).submatrix
          (fun r ↦ (w + r.1.1, r.2)) (fun c ↦ (c.1.1, c.2)) := by
      ext ⟨r, i⟩ ⟨c, j⟩
      have hrw : r.1 ≤ w := Nat.lt_succ_iff.mp r.2
      have hcw : c.1 ≤ w := Nat.lt_succ_iff.mp c.2
      by_cases hrc : r.1 ≤ c.1
      · have hb : c.1 ≤ w + r.1 ∧ w + r.1 ≤ c.1 + w := by omega
        have hidx : (⟨w - c.1 + r.1, by omega⟩ : Fin (w + 1)) =
            ⟨w + r.1 - c.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [representativeBlockMatrix, hrc, ↓reduceDIte, Matrix.submatrix_apply,
          scParityCheckOfIndexSeq_apply, hb, and_self, incidenceMatrix_apply, hidx]
      · have hb : ¬ (c.1 ≤ w + r.1 ∧ w + r.1 ≤ c.1 + w) := by omega
        simp only [representativeBlockMatrix, hrc, ↓reduceDIte, Matrix.submatrix_apply,
          scParityCheckOfIndexSeq_apply, hb]
    rw [heq]
    refine hH.submatrix ?_ ?_
    · rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext (by dsimp; omega)) h.2
    · rintro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) h.2
  · intro hBR
    rw [scParityCheckOfIndexSeq_isTannerFourCycleFree_iff E idx hmono hI]
    let K : Matrix (Fin p) (Fin q) (Fin (w + 1)) := fun i j ↦ Classical.choose (hI i j)
    have hK : ∀ i j, idx (K i j) = E i j := fun i j ↦ Classical.choose_spec (hI i j)
    refine (avoidsPatterns_iff_indexMatrix_fourCycleFree E idx hmono K hK).mpr ?_
    intro i₁ i₂ j₁ j₂ hi hj heq
    rw [PaperLib.Matrix.isTannerFourCycleFree_iff] at hBR
    let k₁ := (K i₁ j₁).1
    let k₂ := (K i₁ j₂).1
    let k₃ := (K i₂ j₁).1
    let k₄ := (K i₂ j₂).1
    let m := min k₁ k₃
    let d := k₂ - (k₁ - m)
    let r₁ : Fin (w + 1) := ⟨k₁ - m, by omega⟩
    let r₂ : Fin (w + 1) := ⟨k₃ - m, by omega⟩
    let c₁ : Fin (w + 1) := ⟨w - m, by omega⟩
    let c₂ : Fin (w + 1) := ⟨w - d, by omega⟩
    have hr : (r₁, i₁) ≠ (r₂, i₂) := fun h ↦ hi.ne (Prod.mk.inj h).2
    have hc : (c₁, j₁) ≠ (c₂, j₂) := fun h ↦ hj.ne (Prod.mk.inj h).2
    have h11 : representativeBlockMatrix E idx (r₁, i₁) (c₁, j₁) ≠ 0 := by
      have hrc : r₁.1 ≤ c₁.1 := by dsimp [r₁, c₁]; omega
      simp only [representativeBlockMatrix, hrc, ↓reduceDIte, incidenceMatrix_ne_zero_iff]
      rw [← hK i₁ j₁]
      congr 1; ext; dsimp [r₁, c₁]; omega
    have h12 : representativeBlockMatrix E idx (r₁, i₁) (c₂, j₂) ≠ 0 := by
      have hrc : r₁.1 ≤ c₂.1 := by dsimp [r₁, c₂, d]; omega
      simp only [representativeBlockMatrix, hrc, ↓reduceDIte, incidenceMatrix_ne_zero_iff]
      rw [← hK i₁ j₂]
      congr 1; ext; dsimp [r₁, c₂, d]; omega
    have h21 : representativeBlockMatrix E idx (r₂, i₂) (c₁, j₁) ≠ 0 := by
      have hrc : r₂.1 ≤ c₁.1 := by dsimp [r₂, c₁]; omega
      simp only [representativeBlockMatrix, hrc, ↓reduceDIte, incidenceMatrix_ne_zero_iff]
      rw [← hK i₂ j₁]
      congr 1; ext; dsimp [r₂, c₁]; omega
    have h22 : representativeBlockMatrix E idx (r₂, i₂) (c₂, j₂) ≠ 0 := by
      have hrc : r₂.1 ≤ c₂.1 := by dsimp [r₂, c₂, d]; omega
      simp only [representativeBlockMatrix, hrc, ↓reduceDIte, incidenceMatrix_ne_zero_iff]
      rw [← hK i₂ j₂]
      congr 1; ext; dsimp [r₂, c₂, d]; omega
    exact hBR hr hc h11 h12 h21 h22

/-- The $3 \times 7$ matrix $E$ from Remark 3.5 (lines 499–503) with non-consecutive index set
$I = \{0, 2, 3, 4, 5, 6, 7, 8\}$. -/
def remark3_5Matrix : Matrix (Fin 3) (Fin 7) ℕ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 8 | 0, 1 => 2 | 0, 2 => 5 | 0, 3 => 5 | 0, 4 => 7 | 0, 5 => 3 | 0, 6 => 8
    | 1, 0 => 8 | 1, 1 => 0 | 1, 2 => 8 | 1, 3 => 6 | 1, 4 => 0 | 1, 5 => 7 | 1, 6 => 0
    | 2, 0 => 4 | 2, 1 => 6 | 2, 2 => 7 | 2, 3 => 3 | 2, 4 => 8 | 2, 5 => 2 | 2, 6 => 3
    | _, _ => 0

/-- The strictly increasing index sequence $I = \{0, 2, 3, 4, 5, 6, 7, 8\}$ for Remark 3.5. -/
def remark3_5Idx : Fin 8 → ℕ :=
  ![0, 2, 3, 4, 5, 6, 7, 8]

/-- Verification of Remark 3.5: the SC-LDPC parity-check matrix $\mathcal{H}(E)$ constructed
from `remark3_5Matrix` and `remark3_5Idx` is Tanner $4$-cycle free (hence extended girth
$\ge 6$). -/
theorem remark3_5_fourCycleFree :
    PaperLib.Matrix.IsTannerFourCycleFree
      (scParityCheckOfIndexSeq remark3_5Matrix remark3_5Idx) := by
  have hmono : StrictMono remark3_5Idx := by
    intro a b hab
    revert hab
    fin_cases a <;> fin_cases b <;> decide
  let K : Matrix (Fin 3) (Fin 7) (Fin 8) :=
    Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 7 | 0, 1 => 1 | 0, 2 => 4 | 0, 3 => 4 | 0, 4 => 6 | 0, 5 => 2 | 0, 6 => 7
      | 1, 0 => 7 | 1, 1 => 0 | 1, 2 => 7 | 1, 3 => 5 | 1, 4 => 0 | 1, 5 => 6 | 1, 6 => 0
      | 2, 0 => 3 | 2, 1 => 5 | 2, 2 => 6 | 2, 3 => 2 | 2, 4 => 7 | 2, 5 => 1 | 2, 6 => 2
      | _, _ => 0
  have hK : ∀ i j, remark3_5Idx (K i j) = remark3_5Matrix i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  rw [scParityCheckOfIndexSeq_isTannerFourCycleFree_iff remark3_5Matrix remark3_5Idx hmono
      (fun i j ↦ ⟨K i j, hK i j⟩),
    avoidsPatterns_iff_indexMatrix_fourCycleFree remark3_5Matrix remark3_5Idx hmono K hK]
  intro i₁ i₂ j₁ j₂ hi hj
  revert hi hj
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

end NonConsecutiveIndices

/-! ### Section 4: Affine Permutation Matrix (APM) SC-LDPC Codes -/

section APMCodes

/-- **Section 4**: The $m \times m$ *affine permutation matrix (APM)* $\mathcal{I}^{s, a}$ for
$(s, a) \in \mathbb{Z}_m \times \mathbb{Z}_m^*$, whose $(i, j)$-th entry is $1$ if
$i - j a = s \pmod m$ and $0$ otherwise. -/
def affinePermMatrix (m : ℕ) (s : ZMod m) (a : (ZMod m)ˣ) :
    Matrix (ZMod m) (ZMod m) ℕ :=
  fun i j ↦ if i - j * a.1 = s then 1 else 0

/-- **Section 4**: The $m \times m$ *circulant permutation matrix (CPM)* $\mathcal{I}^s =
\mathcal{I}^{s, 1}$. -/
def circulantPermMatrix (m : ℕ) (s : ZMod m) :
    Matrix (ZMod m) (ZMod m) ℕ :=
  affinePermMatrix m s 1

/-- Identification of `circulantPermMatrix m s` with `Matrix.circulant`. -/
theorem circulantPermMatrix_eq_circulant (m : ℕ) (s : ZMod m) :
    circulantPermMatrix m s = Matrix.circulant (fun d : ZMod m ↦ if d = s then 1 else 0) := by
  ext i j
  simp [circulantPermMatrix, affinePermMatrix, Matrix.circulant]

/-- Row uniqueness of `affinePermMatrix`: in each row `i`, at most one column `j` has a nonzero
entry. -/
theorem affinePermMatrix_row_unique {m : ℕ} (s : ZMod m) (a : (ZMod m)ˣ)
    (i j₁ j₂ : ZMod m)
    (h₁ : affinePermMatrix m s a i j₁ ≠ 0) (h₂ : affinePermMatrix m s a i j₂ ≠ 0) :
    j₁ = j₂ := by
  simp only [affinePermMatrix, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Classical.not_not] at h₁ h₂
  have hmul : j₁ * a.1 = j₂ * a.1 := by
    calc
      j₁ * a.1 = i - s := by linear_combination -h₁
      _ = j₂ * a.1 := by linear_combination h₂
  calc
    j₁ = j₁ * a.1 * a.inv := by rw [mul_assoc, a.val_inv, mul_one]
    _ = j₂ * a.1 * a.inv := by rw [hmul]
    _ = j₂ := by rw [mul_assoc, a.val_inv, mul_one]

/-- Column uniqueness of `affinePermMatrix`: in each column `j`, at most one row `i` has a
nonzero entry. -/
theorem affinePermMatrix_col_unique {m : ℕ} (s : ZMod m) (a : (ZMod m)ˣ)
    (i₁ i₂ j : ZMod m)
    (h₁ : affinePermMatrix m s a i₁ j ≠ 0) (h₂ : affinePermMatrix m s a i₂ j ≠ 0) :
    i₁ = i₂ := by
  simp only [affinePermMatrix, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Classical.not_not] at h₁ h₂
  linear_combination h₁ - h₂

/-- The $m$-fold APM lifting of a base parity-check matrix $H \in \mathbb{N}^{R \times C}$,
replacing each $0$ by the $m \times m$ zero matrix and each nonzero entry at $(r, c)$ by
$\mathcal{I}^{s_{r,c}, a_{r,c}}$. -/
def apmLiftMatrix {R C m : ℕ} (H : Matrix (Fin R) (Fin C) ℕ)
    (shift : Fin R → Fin C → ZMod m) (scale : Fin R → Fin C → (ZMod m)ˣ) :
    Matrix (Fin R × ZMod m) (Fin C × ZMod m) ℕ :=
  fun r c ↦
    if H r.1 c.1 ≠ 0 then
      affinePermMatrix m (shift r.1 c.1) (scale r.1 c.1) r.2 c.2
    else
      0

/-- **Section 4**: Lifting any Tanner $4$-cycle free base matrix $H$ by $m \times m$ affine
permutation matrices preserves Tanner $4$-cycle freeness (and hence extended girth $\ge 6$). -/
theorem apmLiftMatrix_isTannerFourCycleFree {R C m : ℕ}
    {H : Matrix (Fin R) (Fin C) ℕ} (hH : PaperLib.Matrix.IsTannerFourCycleFree H)
    (shift : Fin R → Fin C → ZMod m) (scale : Fin R → Fin C → (ZMod m)ˣ) :
    PaperLib.Matrix.IsTannerFourCycleFree (apmLiftMatrix H shift scale) := by
  refine PaperLib.Matrix.IsTannerFourCycleFree.of_block (M := H) ?_ ?_ ?_ hH
  · intro r c i j h
    by_cases hrc : H r c = 0
    · simp [apmLiftMatrix, hrc] at h
    · exact hrc
  · intro r c i j₁ j₂ h₁ h₂
    by_cases hrc : H r c = 0
    · simp [apmLiftMatrix, hrc] at h₁
    · simp only [apmLiftMatrix, ne_eq, hrc, not_false_eq_true, ↓reduceIte] at h₁ h₂
      exact affinePermMatrix_row_unique (shift r c) (scale r c) i j₁ j₂ h₁ h₂
  · intro r c i₁ i₂ j h₁ h₂
    by_cases hrc : H r c = 0
    · simp [apmLiftMatrix, hrc] at h₁
    · simp only [apmLiftMatrix, ne_eq, hrc, not_false_eq_true, ↓reduceIte] at h₁ h₂
      exact affinePermMatrix_col_unique (shift r c) (scale r c) i₁ i₂ j h₁ h₂

/-- Verification of the concrete Section 4 code parameters for `example2Matrix` ($p = 3, q = 6,
w = 3$) with coupling length $L = 100$ and APM lifting degree $m = 100$: code length $60000$,
check count $30900$, and design rate $1 - \frac{30900}{60000} = 0.485$. -/
theorem apmExampleParams_check :
    let L := 100
    let w := 3
    let p := 3
    let q := 6
    let m := 100
    (L * q) * m = 60000 ∧
    ((L + w) * p) * m = 30900 ∧
    (1 : ℚ) - (30900 : ℚ) / (60000 : ℚ) = (97 : ℚ) / (200 : ℚ) := by
  dsimp only
  norm_num

end APMCodes

/-! ### Formal Disproofs of Unamended Source Equations (`README.md#formalization-notes`
Witnesses) -/

section ErrataCounterexamples

/-- Literal printed inequality of Definition 1 (line 203):
$e_{i_2, j_1} - e_{i_1, j_1} \neq e_{i_1, j_2} - e_{i_2, j_2}$. -/
def UnamendedDef1 {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∀ ⦃i₁ i₂ : Fin p⦄ ⦃j₁ j₂ : Fin q⦄,
    i₁ < i₂ → j₁ < j₂ →
      (E i₂ j₁ : ℤ) - (E i₁ j₁ : ℤ) ≠ (E i₁ j₂ : ℤ) - (E i₂ j₂ : ℤ)

/-- **Erratum 1 counterexample**: the $2 \times 2$ matrix $E_1 = \begin{pmatrix} 1 & 1 \\ 2 & 2
\end{pmatrix}$ satisfies `UnamendedDef1` ($1 \neq -1$), yet $\mathcal{H}(E_1)$ on $[1, 2]$ is not
Tanner $4$-cycle free; conversely `example2Matrix` (Eq. `eq1`) fails `UnamendedDef1`. -/
theorem erratum1_counterexample :
    let E₁ : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 2, 2]
    UnamendedDef1 E₁ ∧
      ¬ PaperLib.Matrix.IsTannerFourCycleFree (scParityCheckOfInterval E₁ 1 1) ∧
      ¬ UnamendedDef1 example2Matrix := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ j₁ j₂ hi hj
    revert hi hj
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
  · rw [scParityCheckOfInterval_isTannerFourCycleFree_iff _ 1 1
      (by intro i j; fin_cases i <;> fin_cases j <;> decide), isFourCycleFreeMatrix_iff]
    intro h
    have h0 := @h 0 1 0 1 (by decide) (by decide)
    revert h0
    decide
  · intro h
    have h0 := @h 0 1 1 4 (by decide) (by decide)
    simp [example2Matrix_apply] at h0

/-- Literal printed inequality of Definition 2 / Eq. `eq3` (line 290):
$a_{n_1 - n_2 + n_3} + a_{n_1} - a_{n_2} + a_{n_3} \neq 0$. -/
def UnamendedEq3 (p q : ℕ) (a : Fin (p + q - 1) → ℕ) : Prop :=
  ∀ ⦃n₁ n₂ n₃ : ℕ⦄,
    1 ≤ n₁ → n₁ < n₂ → n₂ < n₃ → n₃ ≤ p + q - 1 →
      n₂ - n₁ < p → n₃ - n₂ < q →
      ∀ (h1 : n₁ - 1 < p + q - 1) (h2 : n₂ - 1 < p + q - 1)
        (h3 : n₃ - 1 < p + q - 1) (h4 : n₁ + n₃ - n₂ - 1 < p + q - 1),
        (a ⟨n₁ + n₃ - n₂ - 1, h4⟩ : ℤ) + (a ⟨n₁ - 1, h1⟩ : ℤ) -
          (a ⟨n₂ - 1, h2⟩ : ℤ) + (a ⟨n₃ - 1, h3⟩ : ℤ) ≠ 0

/-- **Erratum 2 counterexample**: for $(p, q) = (2, 3)$, the constant sequence $(1, 1, 1, 1)$
satisfies `UnamendedEq3` ($1 + 1 - 1 + 1 = 2 \neq 0$) while producing the all-$1$ matrix $E$
with $4$-cycles, whereas `example2Seq` fails `UnamendedEq3` at $(n_1, n_2, n_3) = (1, 3, 5)$. -/
theorem erratum2_counterexample :
    let aConst : Fin (2 + 3 - 1) → ℕ := ![1, 1, 1, 1]
    UnamendedEq3 2 3 aConst ∧
      ¬ IsFourCycleFreeMatrix (matrixOfSeq 2 3 aConst) ∧
      ¬ UnamendedEq3 3 6 example2Seq := by
  dsimp only
  have ha : ∀ idx : Fin (2 + 3 - 1), (![1, 1, 1, 1] : Fin 4 → ℕ) idx = 1 := by
    intro idx; fin_cases idx <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ n₃ _ _ _ _ _ _ h1 h2 h3 h4
    rw [ha, ha, ha, ha]
    omega
  · rw [isFourCycleFreeMatrix_iff]
    intro h
    have h0 := @h 0 1 0 1 (by decide) (by decide)
    simp [matrixOfSeq_apply, ha] at h0
  · intro h
    have h0 := @h 1 3 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    simp [example2Seq_apply] at h0

/-- **Erratum 3 counterexample**: for $I = \{0, 1, 2\}$ ($w = 2$), the $2 \times 3$ matrix
$E_3 = \begin{pmatrix} 0 & 1 & 2 \\ 1 & 2 & 0 \end{pmatrix}$ contains no identical-row,
identical-column, or upper-right $2 \times 2$ submatrix of $B_R^{(I)}(E_3)$, yet
$\mathcal{H}(E_3)$ has a $4$-cycle (because $\begin{pmatrix} 0 & 1 \\ 1 & 2 \end{pmatrix}$ is a
column-swapped upper-right submatrix of $B_R^{(I)}(E_3)$). -/
theorem erratum3_counterexample :
    let idx3 : Fin 3 → ℕ := ![0, 1, 2]
    let E₃ : Matrix (Fin 2) (Fin 3) ℕ := !![0, 1, 2; 1, 2, 0]
    (∀ ⦃i₁ i₂ : Fin 2⦄ ⦃j₁ j₂ : Fin 3⦄, i₁ < i₂ → j₁ < j₂ →
      ¬ (E₃ i₁ j₁ = E₃ i₁ j₂ ∧ E₃ i₂ j₁ = E₃ i₂ j₂) ∧
      ¬ (E₃ i₁ j₁ = E₃ i₂ j₁ ∧ E₃ i₁ j₂ = E₃ i₂ j₂) ∧
      ¬ HasRepUpperRightTwoByTwo idx3 (E₃ i₁ j₁) (E₃ i₁ j₂) (E₃ i₂ j₁) (E₃ i₂ j₂)) ∧
      ¬ PaperLib.Matrix.IsTannerFourCycleFree (scParityCheckOfIndexSeq E₃ idx3) := by
  dsimp only
  have hmono : StrictMono (![0, 1, 2] : Fin 3 → ℕ) := by
    intro a b hab; revert hab; fin_cases a <;> fin_cases b <;> decide
  let K₃ : Matrix (Fin 2) (Fin 3) (Fin 3) := !![0, 1, 2; 1, 2, 0]
  have hK₃ : ∀ i j, (![0, 1, 2] : Fin 3 → ℕ) (K₃ i j) =
      (!![0, 1, 2; 1, 2, 0] : Matrix (Fin 2) (Fin 3) ℕ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨?_, ?_⟩
  · intro i₁ i₂ j₁ j₂ hi hj
    refine ⟨?_, ?_, ?_⟩
    · revert hi hj
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
    · revert hi hj
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
    · rw [← hK₃ i₁ j₁, ← hK₃ i₁ j₂, ← hK₃ i₂ j₁, ← hK₃ i₂ j₂,
        hasRepUpperRightTwoByTwo_iff hmono]
      rintro ⟨h, hh, hk21, hk13, hk24⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [K₃] at hi hj hk21 hk13 hk24 ⊢
  · rw [scParityCheckOfIndexSeq_isTannerFourCycleFree_iff _ _ hmono
      (fun i j ↦ ⟨K₃ i j, hK₃ i j⟩)]
    intro h
    have h4 := (h (i₁ := 0) (i₂ := 1) (j₁ := 0) (j₂ := 1) (by decide) (by decide)).2.2.2.2.1
    exact h4 ⟨0, 1, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩

/-- **Erratum 4 counterexample**: for $(w, p, q) = (0, 2, 3)$, the literal guard
`n_4 - n_2 < p ∧ n_4 - n_3 < q` (Algorithm 1, line 360) is vacuous because $n_4 - n_2 = n_3 - n_1
\ge 2 = p$, so it accepts $(0, 0, 0, 0)$, which is not a good sequence. -/
theorem erratum4_counterexample :
    (∀ n₁ n₂ n₃ n₄ : ℕ, 1 ≤ n₁ → n₁ < n₂ → n₂ < n₃ → n₃ < n₄ → ¬ (n₄ - n₂ < 2)) ∧
      ¬ IsGoodSequence 2 3 ![0, 0, 0, 0] := by
  refine ⟨fun n₁ n₂ n₃ n₄ _ h12 h23 h34 hlt ↦ by omega, ?_⟩
  decide

end ErrataCounterexamples

end Papers.arxiv_2310_12657
