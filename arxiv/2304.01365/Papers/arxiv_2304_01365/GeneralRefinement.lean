module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan
   Shomorony, Olgica Milenkovic, "Finding a Burst of Positives via Nonadaptive Semiquantitative
   Group Testing", arXiv:2304.01365 (v1), https://arxiv.org/abs/2304.01365v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01365.Formulation
public import Papers.arxiv_2304_01365.LowerBounds
import Mathlib.Tactic

/-!
# General Refinement Scheme for Fixed-Length Burst Identification

This module formalizes Section IV-A2 ("Proof of Theorem 3", Lemma 3, Example 3, and Theorem 3),
together with the single-largest-threshold reduction `singleLargestThreshold`, of Yun-Han Li,
Ryan Gabrys, Jin Sima, Ilan Shomorony, and Olgica Milenkovic, *"Finding a Burst of Positives via
Nonadaptive Semiquantitative Group Testing"* (`arXiv:2304.01365v1`), under standard Lean axioms.

## Main declarations

* Distance-bounded burst distinguishability and single-largest-threshold reduction:
  - `DistinguishesBurstsLt`: predicate that a binary measurement matrix distinguishes all valid
    fixed-length bursts $\mathbf{b}^i \ne \mathbf{b}^j$ at head distance $|i - j| < d$.
  - `singleLargestThreshold`, `measOutcome_ne_of_singleLargestThreshold`,
    `solvesFixedBurst_of_singleLargestThreshold`: reduction from any multi-threshold vector
    $\underline{\eta}$ to the single largest threshold $(\eta_s)$.
* Lemma 3 and the General Refinement matrix construction from a base matrix $\mathbf{B}$:
  - `binaryComp`: entrywise binary complement $\bar{\mathbf{B}}$ sending $x \mapsto 1 - x$.
  - `IsRefinementBaseMatrix`: Conditions 1–3 on an $h_{\mathbf{B}} \times \ell$ binary base matrix
    $\mathbf{B}$ with parameter $\eta_s$.
  - `refinementNeg`, `refinementPos`, `refinementFromBase`: negative part $\mathbf{R}^-$, modified
    positive part $\mathbf{R}^+$, and periodic refinement matrix
    $\mathbf{R} = [\mathbf{R}^-, \mathbf{R}^+, \mathbf{R}^-, \mathbf{R}^+, \dots]$ truncated to $n$
    columns.
  - `measApply_refinementFromBase`: closed-form measurement product $\mathbf{R}\mathbf{b}^i$
    equaling $(\eta_s - 1)\mathbf{1} + \mathbf{B}(*, i \bmod \ell)$ when
    $i \bmod 2\ell < \ell$ and $\eta_s\mathbf{1} - \mathbf{B}(*, i \bmod \ell)$ when
    $\ell \le i \bmod 2\ell$.
  - `lemma_refinementFromBase`: proof that $\mathbf{R}$ distinguishes all bursts at head distance
    $< 2\ell$ using only the largest threshold $\eta_s$.
* Construction of the base matrix $\mathbf{B}$, Example 3, and Theorem 3:
  - `shiftedGrayBlock`, `refinementBaseMatrix`, `generalRefinementMatrix`: cyclically shifted binary
    Gray code blocks $\bar{\mathbf{G}}_{2, h, i}$, the $c \times (c 2^h + 1)$ base matrix
    $\mathbf{B}$, and the $c \times n$ general refinement matrix $\mathbf{R}$.
  - `exampleB_seven_two`: concrete verification of all rows of Example 3 ($c = 7$, $h = 2$,
    $\ell = 29$, $\eta_s = 4$).
  - `isRefinementBaseMatrix_refinementBaseMatrix`, `theorem_General_Refined`: proof that
    $\mathbf{B}$ satisfies Conditions 1–3 for $h \ge 1$, $c > 2(h + 1)$, $\eta_s = 2^{h-1} + 2$,
    and that $\mathbf{R}$ distinguishes all bursts at distance $< 2\ell$.

## Source correspondence

* Theorem 3 (`sec_results.tex`, lines 15–18):
  `generalRefinementMatrix`, `theorem_General_Refined`, `benchmark_generalRefinement_seven_two`.
* Lemma 3 and Equation (5) (`sec_results.tex`, lines 123–176):
  `IsRefinementBaseMatrix`, `refinementNeg`, `refinementPos`, `refinementFromBase`,
  `measApply_refinementFromBase`, `lemma_refinementFromBase`.
* Construction of $\mathbf{B}$ and Example 3 (`sec_results.tex`, lines 177–226):
  `shiftedGrayBlock`, `refinementBaseMatrix`,
  `exampleB_seven_two`, `isRefinementBaseMatrix_refinementBaseMatrix`.
-/

public section

namespace Papers.arxiv_2304_01365

/-! ### Distance-Bounded Burst Distinguishability and Single-Largest-Threshold Reduction -/

/-- A binary measurement matrix $\mathbf{M}$ of size $m \times n$ distinguishes all fixed-length
bursts of length $\ell$ at head distance $< d$ under thresholds $\underline{\eta}$ if every pair of
distinct valid bursts $\mathbf{b}^i \ne \mathbf{b}^j$ with $|i - j| < d$ produces distinct
quantized outcome vectors
$\underline{\eta}(\mathbf{M}\mathbf{b}^i) \ne \underline{\eta}(\mathbf{M}\mathbf{b}^j)$. -/
@[expose] def DistinguishesBurstsLt (d n ℓ : ℕ) {s m : ℕ} (T : Thresholds s n)
    (M : Fin m → Fin n → ℕ) : Prop :=
  IsBinaryMatrix M ∧
    ∀ i j : ℕ, i + ℓ ≤ n → j + ℓ ≤ n → i ≠ j → burstDist i j < d →
      measOutcome T M (fixedBurstVec n ℓ i) ≠ measOutcome T M (fixedBurstVec n ℓ j)

theorem DistinguishesBurstsLt_def (d n ℓ : ℕ) {s m : ℕ} (T : Thresholds s n)
    (M : Fin m → Fin n → ℕ) :
    DistinguishesBurstsLt d n ℓ T M ↔
      IsBinaryMatrix M ∧
        ∀ i j : ℕ, i + ℓ ≤ n → j + ℓ ≤ n → i ≠ j → burstDist i j < d →
          measOutcome T M (fixedBurstVec n ℓ i) ≠ measOutcome T M (fixedBurstVec n ℓ j)
  := by rfl

/-- For any threshold sequence $T : \text{Thresholds } s\ n$ with $0 < s$ and largest threshold
$\eta_s = T.\eta(s - 1)$, quantizing $\eta_s - 1$ yields $s - 1$. -/
theorem Thresholds.quantize_last_sub_one {s n : ℕ} (T : Thresholds s n) (hs : 0 < s) :
    T.quantize (T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) = s - 1 := by
  rw [Thresholds.quantize_def]; have hpos := T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hfilter :
      Finset.univ.filter (fun j : Fin s ↦ T.η j ≤ T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) =
        Finset.univ.filter (fun j : Fin s ↦ j.1 < s - 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ ?_, fun hjlt ↦ by
      have : T.η j < T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := T.strictMono hjlt; omega⟩
    by_contra hge
    have hj_eq : j = ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := Fin.ext (by dsimp; have := j.2; omega)
    rw [hj_eq] at hj; omega
  have hbij :
      (Finset.univ.filter (fun j : Fin s ↦ j.1 < s - 1)).card = (Finset.range (s - 1)).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
  rw [hfilter, hbij, Finset.card_range]

/-- For any threshold sequence $T : \text{Thresholds } s\ n$ with $0 < s$, largest threshold
$\eta_s = T.\eta(s - 1)$, and binary offset $x \le 1$,
$\underline{\eta}((\eta_s - 1) + x) = (s - 1) + x$. -/
theorem Thresholds.quantize_last_sub_one_add_bit {s n : ℕ} (T : Thresholds s n) (hs : 0 < s)
    {x : ℕ} (hx : x ≤ 1) :
    T.quantize ((T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) + x) = (s - 1) + x := by
  have hpos : 0 < T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
  · simp [T.quantize_last_sub_one hs]
  · have hEq : (T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) + 1 =
        T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := by omega
    rw [hEq, (T.quantize_eq_s_iff hs _).mpr le_rfl]; omega

/-- The single-threshold sequence $(\eta_s)$ retaining only the largest threshold
$\eta_s = T.\eta(s - 1)$ of a threshold sequence $T : \text{Thresholds } s\ n$ ($0 < s$). -/
@[expose] def singleLargestThreshold {s n : ℕ} (T : Thresholds s n) (hs : 0 < s) :
    Thresholds 1 n where
  η _ := T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  pos _ := T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  strictMono _ _ hij := by omega
  le_n _ := T.le_n ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩

@[simp]
theorem singleLargestThreshold_η {s n : ℕ} (T : Thresholds s n) (hs : 0 < s) (i : Fin 1) :
    (singleLargestThreshold T hs).η i = T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := rfl

/-- Quantization under `singleLargestThreshold T hs` equals $1$ if and only if quantization under
$T$ equals $s$ (and $0$ otherwise). -/
theorem quantize_singleLargestThreshold {s n : ℕ} (T : Thresholds s n) (hs : 0 < s) (x : ℕ) :
    (singleLargestThreshold T hs).quantize x = if T.quantize x = s then 1 else 0 := by
  split_ifs with hqs
  · exact ((singleLargestThreshold T hs).quantize_eq_s_iff Nat.one_pos x).mpr
      ((T.quantize_eq_s_iff hs x).mp hqs)
  · have hlt : x < T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := by
      by_contra hge; exact hqs ((T.quantize_eq_s_iff hs x).mpr (Nat.le_of_not_lt hge))
    exact ((singleLargestThreshold T hs).quantize_eq_zero_iff Nat.one_pos x).mpr hlt

/-- Any pair of vectors distinguished under the single largest threshold $(\eta_s)$ is also
distinguished under the full threshold sequence $\underline{\eta}$. -/
theorem measOutcome_ne_of_singleLargestThreshold {s m n : ℕ} (T : Thresholds s n) (hs : 0 < s)
    (M : Fin m → Fin n → ℕ) (b₁ b₂ : Fin n → ℕ)
    (hne : measOutcome (singleLargestThreshold T hs) M b₁ ≠
      measOutcome (singleLargestThreshold T hs) M b₂) :
    measOutcome T M b₁ ≠ measOutcome T M b₂ := by
  intro hEq; apply hne; ext r; have hr := congrFun hEq r
  simp only [measOutcome_apply, quantize_singleLargestThreshold T hs] at hr ⊢; rw [hr]

theorem DistinguishesBurstsLt.of_singleLargestThreshold {d n ℓ s m : ℕ} {T : Thresholds s n}
    (hs : 0 < s) {M : Fin m → Fin n → ℕ}
    (hM : DistinguishesBurstsLt d n ℓ (singleLargestThreshold T hs) M) :
    DistinguishesBurstsLt d n ℓ T M :=
  ⟨hM.1, fun i j hi hj hij hd ↦
    measOutcome_ne_of_singleLargestThreshold T hs M _ _ (hM.2 i j hi hj hij hd)⟩

theorem solvesFixedBurst_of_singleLargestThreshold {n ℓ s m : ℕ} {T : Thresholds s n}
    (hs : 0 < s) {M : Fin m → Fin n → ℕ}
    (hM : SolvesFixedBurst n ℓ (singleLargestThreshold T hs) M) :
    SolvesFixedBurst n ℓ T M :=
  ⟨hM.1, fun i j hi hj hij ↦
    measOutcome_ne_of_singleLargestThreshold T hs M _ _ (hM.2 i j hi hj hij)⟩

/-! ### Lemma 3: General Refinement Matrix from a Base Matrix $\mathbf{B}$ -/

/-- Entrywise binary complement $\bar{\mathbf{B}}$ of a matrix $\mathbf{B}$, sending entry $x$ to
$1 - x$. -/
def binaryComp {h w : ℕ} (B : Fin h → Fin w → ℕ) : Fin h → Fin w → ℕ := fun r j ↦ 1 - B r j

@[simp]
theorem binaryComp_apply {h w : ℕ} (B : Fin h → Fin w → ℕ) (r : Fin h) (j : Fin w) :
    binaryComp B r j = 1 - B r j := by
  rfl

theorem IsBinaryMatrix.binaryComp {h w : ℕ} {B : Fin h → Fin w → ℕ} (hbin : IsBinaryMatrix B) :
    IsBinaryMatrix (Papers.arxiv_2304_01365.binaryComp B) := by
  intro r j; rcases hbin r j with h0 | h1 <;> simp [binaryComp_apply, *]

theorem IsBinaryMatrix.binaryComp_binaryComp {h w : ℕ} {B : Fin h → Fin w → ℕ}
    (hbin : IsBinaryMatrix B) :
    Papers.arxiv_2304_01365.binaryComp (Papers.arxiv_2304_01365.binaryComp B) = B := by
  ext r j; rcases hbin r j with h0 | h1 <;> simp [binaryComp_apply, *]

/-- Conditions 1–3 for a binary base matrix $\mathbf{B}$ of size $h_{\mathbf{B}} \times \ell$ in the
General Refinement Scheme with largest threshold $\eta_s$:
1. all columns of $\mathbf{B}$ and their binary complements in $\bar{\mathbf{B}}$ are pairwise
   distinct,
2. the first column $\mathbf{B}(*, 0)$ is the zero vector, and
3. each row of $\overleftarrow{\mathbf{B}} - \mathbf{B}$ contains $\eta_s - 1$ entries equal to
   $-1$ (positions $j$ where $\mathbf{B}(r, j) = 1$ and $\overleftarrow{\mathbf{B}}(r, j) = 0$). -/
structure IsRefinementBaseMatrix (ηs : ℕ) {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) : Prop where
  /-- Every entry of $\mathbf{B}$ lies in $\{0, 1\}$. -/
  isBinary : IsBinaryMatrix B
  /-- The $\ell$ columns of $\mathbf{B}$ are pairwise distinct. -/
  cols_injective : ∀ i j : Fin ℓ, (fun r ↦ B r i) = (fun r ↦ B r j) → i = j
  /-- No column of $\mathbf{B}$ equals any column of its binary complement $\bar{\mathbf{B}}$. -/
  col_ne_binaryComp : ∀ i j : Fin ℓ, (fun r ↦ B r i) ≠ (fun r ↦ binaryComp B r j)
  /-- The first column $\mathbf{B}(*, 0)$ is the zero vector. -/
  first_col_zero : ∀ (hℓ : 0 < ℓ) (r : Fin hB), B r ⟨0, hℓ⟩ = 0
  /-- Each row of $\overleftarrow{\mathbf{B}} - \mathbf{B}$ has $\eta_s - 1$ entries of $-1$. -/
  card_neg_one : ∀ r : Fin hB,
    (Finset.univ.filter (fun j : Fin ℓ ↦ B r j = 1 ∧ shiftLeftCols B r j = 0)).card = ηs - 1

theorem IsRefinementBaseMatrix.binaryComp_cols_injective {ηs hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix ηs B) (i j : Fin ℓ)
    (h : (fun r ↦ binaryComp B r i) = (fun r ↦ binaryComp B r j)) : i = j := by
  apply hbase.cols_injective; funext r; have hr := congrFun h r
  rcases hbase.isBinary r i with hi0 | hi1 <;> rcases hbase.isBinary r j with hj0 | hj1 <;>
    simp_all [binaryComp_apply]

/-- The negative part $\mathbf{R}^-$ of $\overleftarrow{\mathbf{B}} - \mathbf{B}$, equal to $1$ at
entries where $\overleftarrow{\mathbf{B}} - \mathbf{B} = -1$ (i.e., $\mathbf{B}(r, j) = 1$ and
$\overleftarrow{\mathbf{B}}(r, j) = 0$) and $0$ elsewhere. -/
def refinementNeg {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) : Fin hB → Fin ℓ → ℕ :=
  fun r j ↦ if B r j = 1 ∧ shiftLeftCols B r j = 0 then 1 else 0

@[simp]
theorem refinementNeg_apply {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) (r : Fin hB) (j : Fin ℓ) :
    refinementNeg B r j = if B r j = 1 ∧ shiftLeftCols B r j = 0 then 1 else 0 := by
  rfl

theorem isBinaryMatrix_refinementNeg {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) :
    IsBinaryMatrix (refinementNeg B) := by
  intro r j; simp only [refinementNeg_apply]; split_ifs <;> simp

/-- The modified positive part $\mathbf{R}^+$ of $\overleftarrow{\mathbf{B}} - \mathbf{B}$, equal to
$1$ on the last column $j = \ell - 1$, and for $j < \ell - 1$ equal to $1$ where
$\overleftarrow{\mathbf{B}} - \mathbf{B} = 1$ (i.e., $\mathbf{B}(r, j) = 0$ and
$\overleftarrow{\mathbf{B}}(r, j) = 1$) and $0$ elsewhere. -/
def refinementPos {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) : Fin hB → Fin ℓ → ℕ :=
  fun r j ↦ if j.1 + 1 = ℓ then 1 else if B r j = 0 ∧ shiftLeftCols B r j = 1 then 1 else 0

@[simp]
theorem refinementPos_apply {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) (r : Fin hB) (j : Fin ℓ) :
    refinementPos B r j =
      if j.1 + 1 = ℓ then 1 else if B r j = 0 ∧ shiftLeftCols B r j = 1 then 1 else 0 := by
  rfl

theorem isBinaryMatrix_refinementPos {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) :
    IsBinaryMatrix (refinementPos B) := by
  intro r j; simp only [refinementPos_apply]; split_ifs <;> simp

/-- The periodic refinement matrix $\mathbf{R} = [\mathbf{R}^-, \mathbf{R}^+, \mathbf{R}^-,
\mathbf{R}^+, \dots]$ of period $2\ell$ truncated to $n$ columns. -/
def refinementFromBase (n : ℕ) {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) : Fin hB → Fin n → ℕ :=
  periodicCols n (hcat (refinementNeg B) (refinementPos B))

theorem refinementFromBase_def (n : ℕ) {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) :
    refinementFromBase n B = periodicCols n (hcat (refinementNeg B) (refinementPos B)) := by
  rfl

theorem isBinaryMatrix_refinementFromBase (n : ℕ) {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) :
    IsBinaryMatrix (refinementFromBase n B) :=
  ((isBinaryMatrix_refinementNeg B).hcat (isBinaryMatrix_refinementPos B)).periodicCols n

/-- Pointwise difference identity for $\mathbf{R}^+$ and $\mathbf{R}^-$ at interior columns
$j + 1 < \ell$: $\mathbf{R}^+(r, j) + \mathbf{B}(r, j) = \mathbf{R}^-(r, j) + \mathbf{B}(r, j+1)$.
-/
private theorem refinementPos_add_eq_refinementNeg_add {hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbin : IsBinaryMatrix B) (r : Fin hB) {j : ℕ} (hj : j + 1 < ℓ) :
    refinementPos B r ⟨j, Nat.lt_of_succ_lt hj⟩ + B r ⟨j, Nat.lt_of_succ_lt hj⟩ =
      refinementNeg B r ⟨j, Nat.lt_of_succ_lt hj⟩ + B r ⟨j + 1, hj⟩ := by
  have hshift : shiftLeftCols B r ⟨j, Nat.lt_of_succ_lt hj⟩ = B r ⟨j + 1, hj⟩ := by
    simp [shiftLeftCols_apply, Nat.mod_eq_of_lt hj]
  have hne : j + 1 ≠ ℓ := Nat.ne_of_lt hj
  simp only [refinementPos_apply, refinementNeg_apply, hne, ↓reduceIte, hshift]
  rcases hbin r ⟨j, Nat.lt_of_succ_lt hj⟩ with h0 | h1 <;>
    rcases hbin r ⟨j + 1, hj⟩ with h0' | h1' <;> simp [*]

/-- Pointwise identity for $\mathbf{R}^+$ and $\mathbf{R}^-$ at the boundary column $j = \ell - 1$
when $\mathbf{B}(r, 0) = 0$: $\mathbf{R}^+(r, \ell - 1) = 1$ and
$\mathbf{R}^-(r, \ell - 1) = \mathbf{B}(r, \ell - 1)$. -/
private theorem refinementPos_and_Neg_last {ηs hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix ηs B) (hℓ : 0 < ℓ) (r : Fin hB) :
    refinementPos B r ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ = 1 ∧
      refinementNeg B r ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ =
        B r ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := by
  have hlast : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ
  have hshift : shiftLeftCols B r ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ = 0 := by
    simp only [shiftLeftCols_apply, hlast, Nat.mod_self]; exact hbase.first_col_zero hℓ r
  refine ⟨by simp [refinementPos_apply, hlast], ?_⟩
  simp only [refinementNeg_apply, hshift, and_true]
  rcases hbase.isBinary r ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ with h0 | h1 <;> simp [*]

/-- Sliding-window step identity for any sequence $f : \mathbb{N} \to \mathbb{N}$:
$(\sum_{d < \ell} f(k + d)) + f(k + \ell) = (\sum_{d < \ell} f(k + 1 + d)) + f(k)$. -/
private theorem sum_range_shift_step (f : ℕ → ℕ) (k ℓ : ℕ) :
    (∑ d ∈ Finset.range ℓ, f (k + d)) + f (k + ℓ) =
      (∑ d ∈ Finset.range ℓ, f (k + 1 + d)) + f k := by
  have h1 := Finset.sum_range_succ (fun d ↦ f (k + d)) ℓ
  have h2 := Finset.sum_range_succ' (fun d ↦ f (k + d)) ℓ
  have hconv : (∑ d ∈ Finset.range ℓ, f (k + (d + 1))) = ∑ d ∈ Finset.range ℓ, f (k + 1 + d) :=
    Finset.sum_congr rfl (fun d _ ↦ by ring_nf)
  rw [← h1, h2, hconv, add_zero]

private theorem measApply_fixedBurstVec_eq_sum_fin {m n ℓ : ℕ}
    (M : Fin m → Fin n → ℕ) {i : ℕ} (hi : i + ℓ ≤ n) (r : Fin m) :
    measApply M (fixedBurstVec n ℓ i) r = ∑ d : Fin ℓ, M r ⟨i + d.1, by omega⟩ := by
  simp only [measApply_apply, measDot_def, fixedBurstVec_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun (d : Fin ℓ) _ ↦ (⟨i + d.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro d _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro d₁ _ d₂ _ hEq; have hval := congrArg Fin.val hEq; dsimp at hval; exact Fin.ext (by omega)
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.1 - i, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private def refinementPeriodSeq {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) (hℓ : 0 < ℓ)
    (r : Fin hB) (m : ℕ) : ℕ :=
  hcat (refinementNeg B) (refinementPos B) r ⟨m % (ℓ + ℓ), Nat.mod_lt _ (by omega)⟩

private theorem refinementPeriodSeq_lt {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) (hℓ : 0 < ℓ)
    (r : Fin hB) {j : ℕ} (hj : j < ℓ) :
    refinementPeriodSeq B hℓ r j = refinementNeg B r ⟨j, hj⟩ := by
  unfold refinementPeriodSeq
  have hmod : j % (ℓ + ℓ) = j := Nat.mod_eq_of_lt (by omega)
  simp [hcat_apply, hmod, hj]

private theorem refinementPeriodSeq_add_ell {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) (hℓ : 0 < ℓ)
    (r : Fin hB) {j : ℕ} (hj : j < ℓ) :
    refinementPeriodSeq B hℓ r (j + ℓ) = refinementPos B r ⟨j, hj⟩ := by
  unfold refinementPeriodSeq
  have hmod : (j + ℓ) % (ℓ + ℓ) = j + ℓ := Nat.mod_eq_of_lt (by omega)
  have hnot : ¬ (j + ℓ < ℓ) := by omega
  simp [hcat_apply, hmod, hnot]

private theorem refinementPeriodSeq_ell_add_ell {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) (hℓ : 0 < ℓ)
    (r : Fin hB) {j : ℕ} (hj : j < ℓ) :
    refinementPeriodSeq B hℓ r (ℓ + j + ℓ) = refinementNeg B r ⟨j, hj⟩ := by
  rw [← refinementPeriodSeq_lt B hℓ r hj]; unfold refinementPeriodSeq; congr 1; ext
  change (ℓ + j + ℓ) % (ℓ + ℓ) = j % (ℓ + ℓ)
  have hEq : ℓ + j + ℓ = j + (ℓ + ℓ) := by omega
  rw [hEq, Nat.add_mod_right]

private def refinementWindowSum {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) (hℓ : 0 < ℓ)
    (r : Fin hB) (k : ℕ) : ℕ :=
  ∑ d ∈ Finset.range ℓ, refinementPeriodSeq B hℓ r (k + d)

private theorem measApply_refinementFromBase_eq_windowSum {n hB ℓ : ℕ}
    (B : Fin hB → Fin ℓ → ℕ) (hℓ : 0 < ℓ) {i : ℕ} (hi : i + ℓ ≤ n) (r : Fin hB) :
    measApply (refinementFromBase n B) (fixedBurstVec n ℓ i) r = refinementWindowSum B hℓ r i := by
  rw [measApply_fixedBurstVec_eq_sum_fin _ hi r]
  have h1 : (∑ d : Fin ℓ, refinementFromBase n B r ⟨i + d.1, by omega⟩) =
      ∑ d : Fin ℓ, refinementPeriodSeq B hℓ r (i + d.1) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [refinementFromBase, periodicCols_apply_of_pos n _ (by omega : 0 < ℓ + ℓ)]; rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun d ↦ refinementPeriodSeq B hℓ r (i + d)) ℓ]; rfl

private theorem refinementWindowSum_mod {hB ℓ : ℕ} (B : Fin hB → Fin ℓ → ℕ) (hℓ : 0 < ℓ)
    (r : Fin hB) (i : ℕ) :
    refinementWindowSum B hℓ r (i % (2 * ℓ)) = refinementWindowSum B hℓ r i := by
  unfold refinementWindowSum; refine Finset.sum_congr rfl fun d _ ↦ ?_
  unfold refinementPeriodSeq; congr 1; ext
  change (i % (2 * ℓ) + d) % (ℓ + ℓ) = (i + d) % (ℓ + ℓ)
  have h2 : 2 * ℓ = ℓ + ℓ := by omega
  rw [h2, Nat.mod_add_mod]

private theorem refinementWindowSum_zero {ηs hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix ηs B) (hℓ : 0 < ℓ) (r : Fin hB) :
    refinementWindowSum B hℓ r 0 = ηs - 1 := by
  unfold refinementWindowSum
  rw [← Fin.sum_univ_eq_sum_range (fun d ↦ refinementPeriodSeq B hℓ r (0 + d)) ℓ]
  have hsum : (∑ d : Fin ℓ, refinementPeriodSeq B hℓ r (0 + d.1)) =
      ∑ d : Fin ℓ, refinementNeg B r d :=
    Finset.sum_congr rfl (fun d _ ↦ by rw [zero_add, refinementPeriodSeq_lt B hℓ r d.2])
  rw [hsum]
  simp only [refinementNeg_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  exact hbase.card_neg_one r

private theorem refinementWindowSum_lt_ell {ηs hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix ηs B) (hℓ : 0 < ℓ) (r : Fin hB) :
    ∀ k (hk : k < ℓ), refinementWindowSum B hℓ r k = (ηs - 1) + B r ⟨k, hk⟩ := by
  intro k; induction k with
  | zero =>
    intro hk; rw [refinementWindowSum_zero hbase hℓ r, hbase.first_col_zero hℓ r, add_zero]
  | succ k ih =>
    intro hk1; have hk : k < ℓ := Nat.lt_of_succ_lt hk1
    have hstep := sum_range_shift_step (refinementPeriodSeq B hℓ r) k ℓ
    change refinementWindowSum B hℓ r k + refinementPeriodSeq B hℓ r (k + ℓ) =
      refinementWindowSum B hℓ r (k + 1) + refinementPeriodSeq B hℓ r k at hstep
    rw [refinementPeriodSeq_add_ell B hℓ r hk, refinementPeriodSeq_lt B hℓ r hk, ih hk] at hstep
    have hdiff := refinementPos_add_eq_refinementNeg_add hbase.isBinary r hk1; omega

private theorem refinementWindowSum_ell {ηs hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix ηs B) (hℓ : 0 < ℓ) (r : Fin hB) :
    refinementWindowSum B hℓ r ℓ = (ηs - 1) + 1 := by
  have hlt : ℓ - 1 < ℓ := Nat.sub_lt hℓ Nat.one_pos
  have hlast : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ
  have hstep := sum_range_shift_step (refinementPeriodSeq B hℓ r) (ℓ - 1) ℓ
  change refinementWindowSum B hℓ r (ℓ - 1) + refinementPeriodSeq B hℓ r ((ℓ - 1) + ℓ) =
    refinementWindowSum B hℓ r ((ℓ - 1) + 1) + refinementPeriodSeq B hℓ r (ℓ - 1) at hstep
  rw [refinementPeriodSeq_add_ell B hℓ r hlt, refinementPeriodSeq_lt B hℓ r hlt,
    refinementWindowSum_lt_ell hbase hℓ r (ℓ - 1) hlt,
    (refinementPos_and_Neg_last hbase hℓ r).1, (refinementPos_and_Neg_last hbase hℓ r).2,
    hlast] at hstep; omega

private theorem refinementWindowSum_ell_add {ηs hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix ηs B) (hℓ : 0 < ℓ) (r : Fin hB) :
    ∀ m (hm : m < ℓ), refinementWindowSum B hℓ r (ℓ + m) + B r ⟨m, hm⟩ = (ηs - 1) + 1 := by
  intro m; induction m with
  | zero =>
    intro hm; rw [add_zero, refinementWindowSum_ell hbase hℓ r, hbase.first_col_zero hℓ r, add_zero]
  | succ m ih =>
    intro hm1; have hm : m < ℓ := Nat.lt_of_succ_lt hm1
    have hstep := sum_range_shift_step (refinementPeriodSeq B hℓ r) (ℓ + m) ℓ
    change refinementWindowSum B hℓ r (ℓ + m) + refinementPeriodSeq B hℓ r (ℓ + m + ℓ) =
      refinementWindowSum B hℓ r (ℓ + m + 1) + refinementPeriodSeq B hℓ r (ℓ + m) at hstep
    have hpos : refinementPeriodSeq B hℓ r (ℓ + m) = refinementPos B r ⟨m, hm⟩ := by
      rw [Nat.add_comm ℓ m]; exact refinementPeriodSeq_add_ell B hℓ r hm
    rw [refinementPeriodSeq_ell_add_ell B hℓ r hm, hpos] at hstep
    have hdiff := refinementPos_add_eq_refinementNeg_add hbase.isBinary r hm1
    have hih := ih hm; have hadd : ℓ + (m + 1) = ℓ + m + 1 := by omega
    rw [hadd]; omega

/-- For any base matrix $\mathbf{B}$ satisfying the refinement base-matrix conditions with
parameter $\eta_s$ ($0 < \ell$), and any valid burst head $i$ ($i + \ell \le n$), the unquantized
measurement product $\mathbf{R}\mathbf{b}^i$ satisfies:
$$\mathbf{R}\mathbf{b}^i(r) = \begin{cases}
(\eta_s - 1) + \mathbf{B}(r, i \bmod \ell) & \text{if } i \bmod 2\ell < \ell, \\
(\eta_s - 1) + \bar{\mathbf{B}}(r, i \bmod \ell) & \text{if } \ell \le i \bmod 2\ell.
\end{cases}$$ -/
theorem measApply_refinementFromBase {n ηs hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix ηs B) (hℓ : 0 < ℓ) {i : ℕ} (hi : i + ℓ ≤ n) (r : Fin hB) :
    measApply (refinementFromBase n B) (fixedBurstVec n ℓ i) r =
      if i % (2 * ℓ) < ℓ then (ηs - 1) + B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩
      else (ηs - 1) + binaryComp B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩ := by
  rw [measApply_refinementFromBase_eq_windowSum B hℓ hi r, ← refinementWindowSum_mod B hℓ r i]
  have hmod2 : i % (2 * ℓ) < 2 * ℓ := Nat.mod_lt i (by omega)
  have hmod_ell : (i % (2 * ℓ)) % ℓ = i % ℓ := Nat.mod_mod_of_dvd i ⟨2, by ring⟩
  split_ifs with hlt
  · rw [refinementWindowSum_lt_ell hbase hℓ r (i % (2 * ℓ)) hlt]
    congr 2; ext; dsimp; rw [← hmod_ell, Nat.mod_eq_of_lt hlt]
  · set m := i % (2 * ℓ) - ℓ
    have hm : m < ℓ := by omega
    have hdecomp : i % (2 * ℓ) = ℓ + m := by omega
    have hm_eq : m = i % ℓ := by rw [← hmod_ell, hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt hm]
    have hsum := refinementWindowSum_ell_add hbase hℓ r m hm; rw [← hdecomp] at hsum
    have hbin : B r ⟨m, hm⟩ ≤ 1 := hbase.isBinary.le_one r ⟨m, hm⟩
    have hidx : (⟨m, hm⟩ : Fin ℓ) = ⟨i % ℓ, Nat.mod_lt _ hℓ⟩ := Fin.ext hm_eq
    rw [hidx] at hsum hbin; simp only [binaryComp_apply]; omega

/-- When $0 < \eta_s$ and $\ell \le i \bmod 2\ell$, the measurement product
$\mathbf{R}\mathbf{b}^i(r)$ equals $\eta_s - \mathbf{B}(r, i \bmod \ell)$. -/
theorem measApply_refinementFromBase_of_ge {n ηs hB ℓ : ℕ} {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix ηs B) (hℓ : 0 < ℓ) (hηs : 0 < ηs)
    {i : ℕ} (hi : i + ℓ ≤ n) (hge : ℓ ≤ i % (2 * ℓ)) (r : Fin hB) :
    measApply (refinementFromBase n B) (fixedBurstVec n ℓ i) r =
      ηs - B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩ := by
  have hnot : ¬ (i % (2 * ℓ) < ℓ) := by omega
  rw [measApply_refinementFromBase hbase hℓ hi r]; simp only [hnot, ↓reduceIte, binaryComp_apply]
  have hbin := hbase.isBinary.le_one r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩; omega

/-- Quantized outcome formula for the refinement matrix $\mathbf{R}$: each entry of
$\underline{\eta}(\mathbf{R}\mathbf{b}^i)$ equals $(s - 1) + \mathbf{B}(r, i \bmod \ell)$ when
$i \bmod 2\ell < \ell$ and $(s - 1) + \bar{\mathbf{B}}(r, i \bmod \ell)$ when
$\ell \le i \bmod 2\ell$. -/
theorem measOutcome_refinementFromBase {s n hB ℓ : ℕ} (T : Thresholds s n) (hs : 0 < s)
    {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix (T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) B)
    (hℓ : 0 < ℓ) {i : ℕ} (hi : i + ℓ ≤ n) (r : Fin hB) :
    measOutcome T (refinementFromBase n B) (fixedBurstVec n ℓ i) r =
      if i % (2 * ℓ) < ℓ then (s - 1) + B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩
      else (s - 1) + binaryComp B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩ := by
  simp only [measOutcome_apply, measApply_refinementFromBase hbase hℓ hi r]
  split_ifs with hlt
  · exact T.quantize_last_sub_one_add_bit hs (hbase.isBinary.le_one r _)
  · exact T.quantize_last_sub_one_add_bit hs (hbase.isBinary.binaryComp.le_one r _)

private theorem mod_ne_of_lt_of_sub_lt {d i j : ℕ} (hlt : i < j) (hsub : j - i < d) :
    i % d ≠ j % d := by
  intro hmod
  have hdiv : d * (j / d - i / d) = j - i := by
    have h1 := (Nat.div_add_mod i d).symm; have h2 := (Nat.div_add_mod j d).symm
    rw [Nat.mul_sub_left_distrib]; omega
  have hpos : 0 < j / d - i / d := by
    by_contra h0; have : j / d - i / d = 0 := by omega
    rw [this, mul_zero] at hdiv; omega
  have hge : d ≤ j - i := hdiv ▸ Nat.le_mul_of_pos_right d hpos; omega

private theorem mod_ne_of_burstDist_lt {d i j : ℕ} (hij : i ≠ j) (hdist : burstDist i j < d) :
    i % d ≠ j % d := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [burstDist_comm, burstDist_eq_sub_of_le (Nat.le_of_lt hlt)] at hdist
    exact mod_ne_of_lt_of_sub_lt hlt hdist
  · exact (hij rfl).elim
  · rw [burstDist_eq_sub_of_le (Nat.le_of_lt hgt)] at hdist
    exact Ne.symm (mod_ne_of_lt_of_sub_lt hgt hdist)

/-- For any threshold sequence $T : \text{Thresholds } s\ n$ ($0 < s$) and any
$h_{\mathbf{B}} \times \ell$ base matrix $\mathbf{B}$ ($0 < \ell$) satisfying
`IsRefinementBaseMatrix` with parameter $\eta_s = T.\eta(s - 1)$, the periodic refinement matrix
$\mathbf{R} = [\mathbf{R}^-, \mathbf{R}^+, \mathbf{R}^-, \mathbf{R}^+, \dots]$ truncated to $n$
columns distinguishes all valid length-$\ell$ bursts at head distance $< 2\ell$. -/
theorem lemma_refinementFromBase {s n hB ℓ : ℕ} (T : Thresholds s n) (hs : 0 < s)
    {B : Fin hB → Fin ℓ → ℕ}
    (hbase : IsRefinementBaseMatrix (T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) B)
    (hℓ : 0 < ℓ) :
    DistinguishesBurstsLt (2 * ℓ) n ℓ T (refinementFromBase n B) := by
  refine ⟨isBinaryMatrix_refinementFromBase n B, fun i j hi hj hij hdist hEq ↦ ?_⟩
  have hmod_ne : i % (2 * ℓ) ≠ j % (2 * ℓ) := mod_ne_of_burstDist_lt hij hdist
  have hmod_ell (m : ℕ) : (m % (2 * ℓ)) % ℓ = m % ℓ := Nat.mod_mod_of_dvd m ⟨2, by ring⟩
  have hmod_ge (m : ℕ) (hge : ¬ m % (2 * ℓ) < ℓ) : m % (2 * ℓ) = ℓ + m % ℓ := by
    have hm2 : m % (2 * ℓ) < 2 * ℓ := Nat.mod_lt m (by omega)
    have h1 : m % (2 * ℓ) = ℓ + (m % (2 * ℓ) - ℓ) := by omega
    have h2 : m % (2 * ℓ) - ℓ = m % ℓ := by
      rw [← hmod_ell m]; conv_rhs => rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hrow : ∀ r : Fin hB,
      (if i % (2 * ℓ) < ℓ then B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩
        else binaryComp B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩) =
      (if j % (2 * ℓ) < ℓ then B r ⟨j % ℓ, Nat.mod_lt _ hℓ⟩
        else binaryComp B r ⟨j % ℓ, Nat.mod_lt _ hℓ⟩) := by
    intro r; have hr := congrFun hEq r
    rw [measOutcome_refinementFromBase T hs hbase hℓ hi r,
      measOutcome_refinementFromBase T hs hbase hℓ hj r] at hr
    split_ifs at hr ⊢ <;> omega
  by_cases hi_lt : i % (2 * ℓ) < ℓ <;> by_cases hj_lt : j % (2 * ℓ) < ℓ
  · have hcols : (fun r ↦ B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩) =
        (fun r ↦ B r ⟨j % ℓ, Nat.mod_lt _ hℓ⟩) :=
      funext (fun r ↦ by simpa [hi_lt, hj_lt] using hrow r)
    have hfin := congrArg Fin.val (hbase.cols_injective _ _ hcols); dsimp at hfin
    have hi_eq : i % (2 * ℓ) = i % ℓ := by rw [← hmod_ell i, Nat.mod_eq_of_lt hi_lt]
    have hj_eq : j % (2 * ℓ) = j % ℓ := by rw [← hmod_ell j, Nat.mod_eq_of_lt hj_lt]
    omega
  · exact hbase.col_ne_binaryComp _ _ (funext (fun r ↦ by simpa [hi_lt, hj_lt] using hrow r))
  · exact hbase.col_ne_binaryComp _ _
      (funext (fun r ↦ by simpa [hi_lt, hj_lt] using (hrow r).symm))
  · have hcols : (fun r ↦ binaryComp B r ⟨i % ℓ, Nat.mod_lt _ hℓ⟩) =
        (fun r ↦ binaryComp B r ⟨j % ℓ, Nat.mod_lt _ hℓ⟩) :=
      funext (fun r ↦ by simpa [hi_lt, hj_lt] using hrow r)
    have hfin := congrArg Fin.val (hbase.binaryComp_cols_injective _ _ hcols); dsimp at hfin
    have hi_eq := hmod_ge i hi_lt; have hj_eq := hmod_ge j hj_lt; omega

/-! ### Construction of Base Matrix $\mathbf{B}$, Example 3, and Theorem 3 -/

/-- Cyclically shifted Gray code block $\bar{\mathbf{G}}_{2, h, i}$ of size $c \times 2^h$:
row $i \bmod c$ (cyclic offset $d = 0$) is the all-ones row $\mathbf{1}^{1 \times 2^h}$,
rows $(i + 1) \bmod c, \dots, (i + h) \bmod c$ (cyclic offsets $1 \le d \le h$) are rows
$0, \dots, h - 1$ of the binary Gray code $\mathbf{G}_{2, h}$, and the remaining rows ($d > h$)
are all zeros. -/
def shiftedGrayBlock (c h i : ℕ) : Fin c → Fin (2 ^ h) → ℕ :=
  fun r j ↦
    let d := (r.1 + c - i % c) % c
    if d = 0 then 1 else if hd : d - 1 < h then grayCode 2 h ⟨d - 1, hd⟩ j else 0

@[simp]
theorem shiftedGrayBlock_apply (c h i : ℕ) (r : Fin c) (j : Fin (2 ^ h)) :
    shiftedGrayBlock c h i r j =
      let d := (r.1 + c - i % c) % c
      if d = 0 then 1 else if hd : d - 1 < h then grayCode 2 h ⟨d - 1, hd⟩ j else 0 := by
  rfl

theorem isBinaryMatrix_shiftedGrayBlock (c h i : ℕ) :
    IsBinaryMatrix (shiftedGrayBlock c h i) := by
  intro r j; simp only [shiftedGrayBlock_apply]
  split_ifs with h0 hd
  · exact Or.inr rfl
  · have hlt := grayCode_lt Nat.two_pos ⟨(r.1 + c - i % c) % c - 1, hd⟩ j; omega
  · exact Or.inl rfl

/-- The $c \times (c 2^h + 1)$ base matrix
$\mathbf{B} = [\mathbf{0}^{c \times 1}, \bar{\mathbf{G}}_{2, h, c - 1}, \dots,
\bar{\mathbf{G}}_{2, h, 0}]$ for the General Refinement Scheme. -/
def refinementBaseMatrix (c h : ℕ) : Fin c → Fin (c * 2 ^ h + 1) → ℕ :=
  fun r j ↦
    if j.1 = 0 then 0
    else shiftedGrayBlock c h (c - 1 - (j.1 - 1) / 2 ^ h) r
      ⟨(j.1 - 1) % 2 ^ h, Nat.mod_lt _ (Nat.pow_pos Nat.two_pos)⟩

@[simp]
theorem refinementBaseMatrix_zero (c h : ℕ) (r : Fin c) :
    refinementBaseMatrix c h r 0 = 0 := by
  rfl

theorem isBinaryMatrix_refinementBaseMatrix (c h : ℕ) :
    IsBinaryMatrix (refinementBaseMatrix c h) := by
  intro r j; unfold refinementBaseMatrix; split_ifs
  · exact Or.inl rfl
  · exact isBinaryMatrix_shiftedGrayBlock c h _ r _

private def colBlock (h j : ℕ) : ℕ := (j - 1) / 2 ^ h

private def colRem (h j : ℕ) : ℕ := (j - 1) % 2 ^ h

private theorem colBlock_lt {c h : ℕ} (j : Fin (c * 2 ^ h + 1)) (hj : 0 < j.1) :
    colBlock h j.1 < c := by
  unfold colBlock; have hlt : j.1 - 1 < c * 2 ^ h := by have := j.2; omega
  exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)

private theorem colRem_lt (h j : ℕ) : colRem h j < 2 ^ h :=
  Nat.mod_lt _ (Nat.pow_pos Nat.two_pos)

private theorem colBlock_mul_add_colRem (h j : ℕ) :
    2 ^ h * colBlock h j + colRem h j = j - 1 := Nat.div_add_mod (j - 1) (2 ^ h)

private theorem mul_add_lt_mul {a b : ℕ} (k : Fin a) (rem : Fin b) :
    k.1 * b + rem.1 < a * b := by
  have hk : (k.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.2)
  have hmul : (k.1 + 1) * b = k.1 * b + b := Nat.succ_mul k.1 b; have := rem.2; omega

private def blockColIdx {c h : ℕ} (k : Fin c) (rem : Fin (2 ^ h)) : Fin (c * 2 ^ h + 1) :=
  ⟨k.1 * 2 ^ h + rem.1 + 1, Nat.succ_lt_succ (mul_add_lt_mul k rem)⟩

private theorem colBlock_blockColIdx {c h : ℕ} (k : Fin c) (rem : Fin (2 ^ h)) :
    colBlock h (blockColIdx k rem).1 = k.1 := by
  unfold colBlock blockColIdx; dsimp
  rw [Nat.mul_comm k.1, Nat.mul_add_div (Nat.pow_pos Nat.two_pos),
    Nat.div_eq_of_lt rem.2, add_zero]

private theorem colRem_blockColIdx {c h : ℕ} (k : Fin c) (rem : Fin (2 ^ h)) :
    colRem h (blockColIdx k rem).1 = rem.1 := by
  unfold colRem blockColIdx; dsimp
  rw [Nat.mul_comm k.1, Nat.mul_add_mod, Nat.mod_eq_of_lt rem.2]

private theorem refinementBaseMatrix_pos_eq {c h : ℕ} (r : Fin c) (j : Fin (c * 2 ^ h + 1))
    (hj : 0 < j.1) :
    refinementBaseMatrix c h r j =
      let d := (r.1 + colBlock h j.1 + 1) % c
      if d = 0 then 1
      else if hd : d - 1 < h then grayCode 2 h ⟨d - 1, hd⟩ ⟨colRem h j.1, colRem_lt h j.1⟩
      else 0 := by
  have hj_ne : j.1 ≠ 0 := by omega
  have hk_lt : colBlock h j.1 < c := colBlock_lt j hj
  have hmod_sub : (c - 1 - colBlock h j.1) % c = c - 1 - colBlock h j.1 :=
    Nat.mod_eq_of_lt (by omega)
  have hadd : r.1 + c - (c - 1 - colBlock h j.1) % c = r.1 + colBlock h j.1 + 1 := by
    rw [hmod_sub]; omega
  change (if j.1 = 0 then 0 else
      shiftedGrayBlock c h (c - 1 - colBlock h j.1) r ⟨colRem h j.1, colRem_lt h j.1⟩) = _
  simp only [hj_ne, ↓reduceIte, shiftedGrayBlock_apply, hadd]

private theorem refinementBaseMatrix_block_apply {c h : ℕ} (r k : Fin c) (rem : Fin (2 ^ h)) :
    refinementBaseMatrix c h r (blockColIdx k rem) =
      let d := (r.1 + k.1 + 1) % c
      if d = 0 then 1 else if hd : d - 1 < h then grayCode 2 h ⟨d - 1, hd⟩ rem else 0 := by
  have hj : 0 < (blockColIdx k rem).1 := by change 0 < k.1 * 2 ^ h + rem.1 + 1; omega
  rw [refinementBaseMatrix_pos_eq r (blockColIdx k rem) hj]
  have hk := colBlock_blockColIdx k rem
  have hrem : (⟨colRem h (blockColIdx k rem).1, colRem_lt h _⟩ : Fin (2 ^ h)) = rem :=
    Fin.ext (colRem_blockColIdx k rem)
  rw [hk, hrem]

private theorem refinementBaseMatrix_at_block_row {c h : ℕ} (j : Fin (c * 2 ^ h + 1))
    (hj : 0 < j.1) :
    refinementBaseMatrix c h ⟨c - 1 - colBlock h j.1, by
      have := colBlock_lt j hj; omega⟩ j = 1 := by
  have hk := colBlock_lt j hj; rw [refinementBaseMatrix_pos_eq _ j hj]
  have hsum : (c - 1 - colBlock h j.1 + colBlock h j.1 + 1) % c = 0 := by
    have hEq : c - 1 - colBlock h j.1 + colBlock h j.1 + 1 = c := by omega
    rw [hEq, Nat.mod_self]
  change (if (c - 1 - colBlock h j.1 + colBlock h j.1 + 1) % c = 0 then 1 else _) = 1; simp [hsum]

private theorem refinementBaseMatrix_eq_zero_of_offset_gt {c h : ℕ}
    (r : Fin c) (j : Fin (c * 2 ^ h + 1)) (hj : 0 < j.1)
    (hgt : h < (r.1 + colBlock h j.1 + 1) % c) :
    refinementBaseMatrix c h r j = 0 := by
  rw [refinementBaseMatrix_pos_eq r j hj]
  have hne : (r.1 + colBlock h j.1 + 1) % c ≠ 0 := by omega
  have hnot : ¬ ((r.1 + colBlock h j.1 + 1) % c - 1 < h) := by omega
  simp only [hne, ↓reduceIte, hnot, ↓reduceDIte]

private theorem cyclic_offset_gt_or_gt_of_lt {c h k₁ k₂ : ℕ} (hc : 2 * (h + 1) < c)
    (hk₂ : k₂ < c) (hlt : k₁ < k₂) :
    h < (c - 1 - k₁ + k₂ + 1) % c ∨ h < (c - 1 - k₂ + k₁ + 1) % c := by
  have h1 : (c - 1 - k₁ + k₂ + 1) % c = k₂ - k₁ := by
    have hEq : c - 1 - k₁ + k₂ + 1 = c + (k₂ - k₁) := by omega
    rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (c - 1 - k₂ + k₁ + 1) % c = c - (k₂ - k₁) := by
    have hEq : c - 1 - k₂ + k₁ + 1 = c - (k₂ - k₁) := by omega
    rw [hEq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]; omega

private theorem cyclic_offset_gt_or_gt {c h k₁ k₂ : ℕ} (hc : 2 * (h + 1) < c)
    (hk₁ : k₁ < c) (hk₂ : k₂ < c) (hne : k₁ ≠ k₂) :
    h < (c - 1 - k₁ + k₂ + 1) % c ∨ h < (c - 1 - k₂ + k₁ + 1) % c := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact cyclic_offset_gt_or_gt_of_lt hc hk₂ hlt
  · exact (hne rfl).elim
  · exact (cyclic_offset_gt_or_gt_of_lt hc hk₁ hgt).symm

private theorem refinementBaseMatrix_gray_row {c h : ℕ} (hc : 2 * (h + 1) < c)
    (j : Fin (c * 2 ^ h + 1)) (hj : 0 < j.1) (s : Fin h) :
    refinementBaseMatrix c h
      ⟨(c - 1 - colBlock h j.1 + s.1 + 1) % c, Nat.mod_lt _ (by omega)⟩ j =
      grayCode 2 h s ⟨colRem h j.1, colRem_lt h j.1⟩ := by
  have hk := colBlock_lt j hj
  let r : Fin c := ⟨(c - 1 - colBlock h j.1 + s.1 + 1) % c, Nat.mod_lt _ (by omega)⟩
  have hd : (r.1 + colBlock h j.1 + 1) % c = s.1 + 1 := by
    change ((c - 1 - colBlock h j.1 + s.1 + 1) % c + colBlock h j.1 + 1) % c = s.1 + 1
    have hassoc : (c - 1 - colBlock h j.1 + s.1 + 1) % c + colBlock h j.1 + 1 =
        (c - 1 - colBlock h j.1 + s.1 + 1) % c + (colBlock h j.1 + 1) := by omega
    rw [hassoc, Nat.mod_add_mod]
    have hEq : c - 1 - colBlock h j.1 + s.1 + 1 + (colBlock h j.1 + 1) = c + (s.1 + 1) := by omega
    rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := s.2; omega)]
  have hne0 : (r.1 + colBlock h j.1 + 1) % c ≠ 0 := by omega
  have hslt : (r.1 + colBlock h j.1 + 1) % c - 1 < h := by have := s.2; omega
  have hs_idx : (⟨(r.1 + colBlock h j.1 + 1) % c - 1, hslt⟩ : Fin h) = s :=
    Fin.ext (by change (r.1 + colBlock h j.1 + 1) % c - 1 = s.1; omega)
  rw [refinementBaseMatrix_pos_eq r j hj]; simp only [hne0, ↓reduceIte, hslt, ↓reduceDIte, hs_idx]

private theorem refinementBaseMatrix_cols_injective {c h : ℕ} (hc : 2 * (h + 1) < c)
    (j₁ j₂ : Fin (c * 2 ^ h + 1))
    (hcol : (fun r ↦ refinementBaseMatrix c h r j₁) =
      (fun r ↦ refinementBaseMatrix c h r j₂)) : j₁ = j₂ := by
  rcases Nat.eq_zero_or_pos j₁.1 with hj₁0 | hj₁pos <;>
    rcases Nat.eq_zero_or_pos j₂.1 with hj₂0 | hj₂pos
  · exact Fin.ext (by omega)
  · have h1 := refinementBaseMatrix_at_block_row j₂ hj₂pos; have hk₂ := colBlock_lt j₂ hj₂pos
    have hr := congrFun hcol ⟨c - 1 - colBlock h j₂.1, by omega⟩
    have h0 : refinementBaseMatrix c h ⟨c - 1 - colBlock h j₂.1, by omega⟩ j₁ = 0 := by
      unfold refinementBaseMatrix; simp [hj₁0]
    rw [h0, h1] at hr; exact absurd hr zero_ne_one
  · have h1 := refinementBaseMatrix_at_block_row j₁ hj₁pos; have hk₁ := colBlock_lt j₁ hj₁pos
    have hr := congrFun hcol ⟨c - 1 - colBlock h j₁.1, by omega⟩
    have h0 : refinementBaseMatrix c h ⟨c - 1 - colBlock h j₁.1, by omega⟩ j₂ = 0 := by
      unfold refinementBaseMatrix; simp [hj₂0]
    rw [h1, h0] at hr; exact absurd hr one_ne_zero
  · have hk₁ : colBlock h j₁.1 < c := colBlock_lt j₁ hj₁pos
    have hk₂ : colBlock h j₂.1 < c := colBlock_lt j₂ hj₂pos
    have hk_eq : colBlock h j₁.1 = colBlock h j₂.1 := by
      by_contra hne
      rcases cyclic_offset_gt_or_gt hc hk₁ hk₂ hne with hgt1 | hgt2
      · let r₁ : Fin c := ⟨c - 1 - colBlock h j₁.1, by omega⟩; have hr := congrFun hcol r₁
        rw [refinementBaseMatrix_at_block_row j₁ hj₁pos,
          refinementBaseMatrix_eq_zero_of_offset_gt r₁ j₂ hj₂pos hgt1] at hr; exact one_ne_zero hr
      · let r₂ : Fin c := ⟨c - 1 - colBlock h j₂.1, by omega⟩; have hr := congrFun hcol r₂
        rw [refinementBaseMatrix_eq_zero_of_offset_gt r₂ j₁ hj₁pos hgt2,
          refinementBaseMatrix_at_block_row j₂ hj₂pos] at hr; exact zero_ne_one hr
    have hgray_eq : (fun s : Fin h ↦ grayCode 2 h s ⟨colRem h j₁.1, colRem_lt h j₁.1⟩) =
        (fun s : Fin h ↦ grayCode 2 h s ⟨colRem h j₂.1, colRem_lt h j₂.1⟩) := by
      funext s
      have hr1 := refinementBaseMatrix_gray_row hc j₁ hj₁pos s
      have hr2 := refinementBaseMatrix_gray_row hc j₂ hj₂pos s
      let r : Fin c := ⟨(c - 1 - colBlock h j₁.1 + s.1 + 1) % c, Nat.mod_lt _ (by omega)⟩
      have hr2' : refinementBaseMatrix c h r j₂ =
          grayCode 2 h s ⟨colRem h j₂.1, colRem_lt h j₂.1⟩ := by simpa [r, ← hk_eq] using hr2
      exact hr1.symm.trans ((congrFun hcol r).trans hr2')
    have hrem_eq : colRem h j₁.1 = colRem h j₂.1 :=
      congrArg Fin.val ((isGrayCode_grayCode 2 h).2.2 hgray_eq)
    have hdiv1 := colBlock_mul_add_colRem h j₁.1; have hdiv2 := colBlock_mul_add_colRem h j₂.1
    rw [hk_eq, hrem_eq] at hdiv1; exact Fin.ext (by omega)

private theorem cyclic_shift_inj {c : ℕ} (a : ℕ) {r₁ r₂ : Fin c}
    (h : (r₁.1 + a) % c = (r₂.1 + a) % c) : r₁ = r₂ := by
  have hc : 0 < c := Nat.zero_lt_of_lt r₁.2
  have hmod : ∀ r : Fin c,
      (r.1 + a) % c = if r.1 + a % c < c then r.1 + a % c else r.1 + a % c - c := by
    intro r; rw [← Nat.add_mod_mod]
    have ha : a % c < c := Nat.mod_lt a hc; have hr := r.2
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hEq : r.1 + a % c = c + (r.1 + a % c - c) := by omega
      conv_lhs => rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h1 := (hmod r₁).symm.trans (h.trans (hmod r₂))
  have ha : a % c < c := Nat.mod_lt a hc; have := r₁.2; have := r₂.2
  ext; split_ifs at h1 <;> omega

private theorem sum_col_refinementBaseMatrix_le {c h : ℕ} (j : Fin (c * 2 ^ h + 1)) :
    ∑ r : Fin c, refinementBaseMatrix c h r j ≤ h + 1 := by
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have h0 : ∀ r : Fin c, refinementBaseMatrix c h r j = 0 := by
      intro r; unfold refinementBaseMatrix; simp [hj0]
    simp [h0]
  · let S := Finset.univ.filter (fun r : Fin c ↦ (r.1 + colBlock h j.1 + 1) % c < h + 1)
    have hle : ∑ r : Fin c, refinementBaseMatrix c h r j ≤ S.card := by
      calc
        ∑ r : Fin c, refinementBaseMatrix c h r j = ∑ r ∈ S, refinementBaseMatrix c h r j := by
          symm; apply Finset.sum_subset (Finset.subset_univ S); intro r _ hr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact refinementBaseMatrix_eq_zero_of_offset_gt r j hjpos (by omega)
        _ ≤ ∑ _r ∈ S, 1 :=
          Finset.sum_le_sum (fun r _ ↦ (isBinaryMatrix_refinementBaseMatrix c h).le_one r j)
        _ = S.card := by simp
    have hcard : S.card ≤ (Finset.range (h + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun r : Fin c ↦ (r.1 + colBlock h j.1 + 1) % c) ?_ ?_
      · intro r hr
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.mpr hr
      · intro r₁ _ r₂ _ hEq
        have hEq' : (r₁.1 + (colBlock h j.1 + 1)) % c = (r₂.1 + (colBlock h j.1 + 1)) % c := by
          simpa [Nat.add_assoc] using hEq
        exact cyclic_shift_inj (colBlock h j.1 + 1) hEq'
    rw [Finset.card_range] at hcard; exact hle.trans hcard

private theorem refinementBaseMatrix_col_ne_binaryComp {c h : ℕ} (hc : 2 * (h + 1) < c)
    (j₁ j₂ : Fin (c * 2 ^ h + 1)) :
    (fun r ↦ refinementBaseMatrix c h r j₁) ≠
      (fun r ↦ binaryComp (refinementBaseMatrix c h) r j₂) := by
  intro hEq
  have hsum_eq : ∑ r : Fin c, refinementBaseMatrix c h r j₁ =
      ∑ r : Fin c, binaryComp (refinementBaseMatrix c h) r j₂ :=
    Finset.sum_congr rfl (fun r _ ↦ congrFun hEq r)
  have h1 := sum_col_refinementBaseMatrix_le (c := c) (h := h) j₁
  have h2 := sum_col_refinementBaseMatrix_le (c := c) (h := h) j₂
  have hcomp : (∑ r : Fin c, refinementBaseMatrix c h r j₂) +
      (∑ r : Fin c, binaryComp (refinementBaseMatrix c h) r j₂) = c := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ r : Fin c,
        refinementBaseMatrix c h r j₂ + binaryComp (refinementBaseMatrix c h) r j₂ = 1 := by
      intro r; have hle := (isBinaryMatrix_refinementBaseMatrix c h).le_one r j₂
      simp only [binaryComp_apply]; omega
    calc
      ∑ r : Fin c, (refinementBaseMatrix c h r j₂ + binaryComp (refinementBaseMatrix c h) r j₂)
        = ∑ _r : Fin c, 1 := Finset.sum_congr rfl (fun r _ ↦ hpt r)
      _ = c := by simp
  omega

private theorem sum_fin_mul {a b : ℕ} (hb : 0 < b) (f : Fin (a * b) → ℕ) :
    ∑ m : Fin (a * b), f m =
      ∑ k : Fin a, ∑ rem : Fin b, f ⟨k.1 * b + rem.1, mul_add_lt_mul k rem⟩ := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij
    (fun (p : Fin a × Fin b) _ ↦ (⟨p.1.1 * b + p.2.1, mul_add_lt_mul p.1 p.2⟩ : Fin (a * b)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨k₁, rem₁⟩ _ ⟨k₂, rem₂⟩ _ hEq
    have hval := congrArg Fin.val hEq; dsimp at hval
    have hk_eq : k₁.1 = k₂.1 := by
      have hd1 : (k₁.1 * b + rem₁.1) / b = k₁.1 := by
        rw [Nat.mul_comm k₁.1, Nat.mul_add_div hb, Nat.div_eq_of_lt rem₁.2, add_zero]
      have hd2 : (k₂.1 * b + rem₂.1) / b = k₂.1 := by
        rw [Nat.mul_comm k₂.1, Nat.mul_add_div hb, Nat.div_eq_of_lt rem₂.2, add_zero]
      rw [← hd1, ← hd2, hval]
    rw [hk_eq] at hval; exact Prod.ext (Fin.ext hk_eq) (Fin.ext (by dsimp; omega))
  · intro m _
    have hdiv : m.1 / b < a := Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, m.2])
    have hmod : m.1 % b < b := Nat.mod_lt m.1 hb
    refine ⟨(⟨m.1 / b, hdiv⟩, ⟨m.1 % b, hmod⟩), Finset.mem_univ _, ?_⟩
    ext; dsimp; rw [Nat.mul_comm (m.1 / b) b]; exact Nat.div_add_mod m.1 b

private theorem shiftLeftCols_refinementBaseMatrix_last_of_offset_le {c h : ℕ}
    (hc : 2 * (h + 1) < c) (r k : Fin c) (hd_le : (r.1 + k.1 + 1) % c ≤ h) :
    shiftLeftCols (refinementBaseMatrix c h) r
      (blockColIdx k ⟨2 ^ h - 1, Nat.sub_lt (Nat.pow_pos Nat.two_pos) Nat.one_pos⟩) = 0 := by
  have hpow : 0 < 2 ^ h := Nat.pow_pos Nat.two_pos
  have hj_eq : (blockColIdx k ⟨2 ^ h - 1, Nat.sub_lt hpow Nat.one_pos⟩).1 = (k.1 + 1) * 2 ^ h := by
    unfold blockColIdx; dsimp; rw [Nat.succ_mul]; omega
  simp only [shiftLeftCols_apply]
  by_cases hkc : k.1 + 1 = c
  · have hmod :
        ((blockColIdx k ⟨2 ^ h - 1, Nat.sub_lt hpow Nat.one_pos⟩).1 + 1) % (c * 2 ^ h + 1) = 0 := by
      rw [hj_eq, hkc, Nat.mod_self]
    have hidx : (⟨((blockColIdx k ⟨2 ^ h - 1, Nat.sub_lt hpow Nat.one_pos⟩).1 + 1) %
        (c * 2 ^ h + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (c * 2 ^ h + 1)) =
      ⟨0, Nat.succ_pos _⟩ := Fin.ext hmod
    rw [hidx]; rfl
  · have hkc_lt : k.1 + 1 < c := by have := k.2; omega
    have hlt_w : (k.1 + 1) * 2 ^ h + 1 < c * 2 ^ h + 1 := by
      have : (k.1 + 1) * 2 ^ h < c * 2 ^ h := Nat.mul_lt_mul_of_pos_right hkc_lt hpow; omega
    have hidx : (⟨((blockColIdx k ⟨2 ^ h - 1, Nat.sub_lt hpow Nat.one_pos⟩).1 + 1) %
        (c * 2 ^ h + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (c * 2 ^ h + 1)) =
      blockColIdx ⟨k.1 + 1, hkc_lt⟩ ⟨0, hpow⟩ := Fin.ext (by
      change ((blockColIdx k ⟨2 ^ h - 1, Nat.sub_lt hpow Nat.one_pos⟩).1 + 1) % (c * 2 ^ h + 1) =
        (k.1 + 1) * 2 ^ h + 0 + 1
      rw [hj_eq, Nat.mod_eq_of_lt hlt_w, add_zero])
    rw [hidx, refinementBaseMatrix_block_apply r ⟨k.1 + 1, hkc_lt⟩ ⟨0, hpow⟩]
    have hd'_eq : (r.1 + (k.1 + 1) + 1) % c = (r.1 + k.1 + 1) % c + 1 := by
      have hadd : r.1 + (k.1 + 1) + 1 = (r.1 + k.1 + 1) + 1 := by omega
      rw [hadd, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < c),
        Nat.mod_eq_of_lt (by omega : (r.1 + k.1 + 1) % c + 1 < c)]
    have hd'_ne : (r.1 + (k.1 + 1) + 1) % c ≠ 0 := by omega
    simp only [hd'_ne, ↓reduceIte]
    split_ifs with hd'
    · exact grayCode_two_first_col h _
    · rfl

private theorem shiftLeftCols_refinementBaseMatrix_interior {c h : ℕ}
    (r k : Fin c) (rem : Fin (2 ^ h)) (hlt : rem.1 + 1 < 2 ^ h) :
    shiftLeftCols (refinementBaseMatrix c h) r (blockColIdx k rem) =
      refinementBaseMatrix c h r (blockColIdx k ⟨rem.1 + 1, hlt⟩) := by
  simp only [shiftLeftCols_apply]
  have hlt_w : (blockColIdx k rem).1 + 1 < c * 2 ^ h + 1 := by
    have := (blockColIdx k ⟨rem.1 + 1, hlt⟩).2
    unfold blockColIdx at this ⊢; dsimp at this ⊢; omega
  congr 1; ext; dsimp [blockColIdx] at hlt_w ⊢; rw [Nat.mod_eq_of_lt hlt_w]; omega

private def blockRuns (c h : ℕ) (d : Fin c) : ℕ :=
  if d.1 = 0 then 1 else if hd : d.1 - 1 < h then numOneRuns (grayCode 2 h ⟨d.1 - 1, hd⟩) else 0

private theorem sum_refinementNeg_block_eq_blockRuns {c h : ℕ} (hc : 2 * (h + 1) < c)
    (r k : Fin c) :
    (∑ rem : Fin (2 ^ h), refinementNeg (refinementBaseMatrix c h) r (blockColIdx k rem)) =
      blockRuns c h ⟨(r.1 + k.1 + 1) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt r.2)⟩ := by
  have hpow : 0 < 2 ^ h := Nat.pow_pos Nat.two_pos
  change (∑ rem : Fin (2 ^ h), refinementNeg (refinementBaseMatrix c h) r (blockColIdx k rem)) =
    if (r.1 + k.1 + 1) % c = 0 then 1
    else if hd : (r.1 + k.1 + 1) % c - 1 < h then
      numOneRuns (grayCode 2 h ⟨(r.1 + k.1 + 1) % c - 1, hd⟩) else 0
  by_cases hd0 : (r.1 + k.1 + 1) % c = 0
  · simp only [hd0, ↓reduceIte]
    let remLast : Fin (2 ^ h) := ⟨2 ^ h - 1, Nat.sub_lt hpow Nat.one_pos⟩
    have hterm : ∀ rem : Fin (2 ^ h),
        refinementNeg (refinementBaseMatrix c h) r (blockColIdx k rem) =
        if rem = remLast then 1 else 0 := by
      intro rem; rw [refinementNeg_apply]
      have hB_val : refinementBaseMatrix c h r (blockColIdx k rem) = 1 := by
        rw [refinementBaseMatrix_block_apply r k rem]; simp only [hd0, ↓reduceIte]
      rw [hB_val]
      by_cases hrem : rem = remLast
      · subst hrem
        have hlast0 : shiftLeftCols (refinementBaseMatrix c h) r (blockColIdx k remLast) = 0 :=
          shiftLeftCols_refinementBaseMatrix_last_of_offset_le hc r k (by omega)
        rw [hlast0]; simp
      · have hlt : rem.1 + 1 < 2 ^ h := by
          have : rem.1 ≠ 2 ^ h - 1 := fun hEq ↦ hrem (Fin.ext hEq); have := rem.2; omega
        have hnext1 : shiftLeftCols (refinementBaseMatrix c h) r (blockColIdx k rem) = 1 := by
          rw [shiftLeftCols_refinementBaseMatrix_interior r k rem hlt,
            refinementBaseMatrix_block_apply r k ⟨rem.1 + 1, hlt⟩]; simp only [hd0, ↓reduceIte]
        rw [hnext1]; simp [hrem]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hd0, ↓reduceIte]
    split_ifs with hd_lt
    · rw [numOneRuns_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun rem _ ↦ ?_
      rw [refinementNeg_apply]; congr 1
      have hB_val : refinementBaseMatrix c h r (blockColIdx k rem) =
          grayCode 2 h ⟨(r.1 + k.1 + 1) % c - 1, hd_lt⟩ rem := by
        rw [refinementBaseMatrix_block_apply r k rem]
        simp only [hd0, ↓reduceIte, hd_lt, ↓reduceDIte]
      rw [hB_val]; apply propext; apply and_congr_right; intro _
      by_cases hlt : rem.1 + 1 < 2 ^ h
      · rw [shiftLeftCols_refinementBaseMatrix_interior r k rem hlt]
        have hB_next : refinementBaseMatrix c h r (blockColIdx k ⟨rem.1 + 1, hlt⟩) =
            grayCode 2 h ⟨(r.1 + k.1 + 1) % c - 1, hd_lt⟩ ⟨rem.1 + 1, hlt⟩ := by
          rw [refinementBaseMatrix_block_apply r k ⟨rem.1 + 1, hlt⟩]
          simp only [hd0, ↓reduceIte, hd_lt, ↓reduceDIte]
        rw [hB_next]; exact ⟨fun h _ ↦ h, fun h ↦ h hlt⟩
      · have hrem_eq : rem = ⟨2 ^ h - 1, Nat.sub_lt hpow Nat.one_pos⟩ :=
          Fin.ext (by dsimp; have := rem.2; omega)
        have hlast0 : shiftLeftCols (refinementBaseMatrix c h) r (blockColIdx k rem) = 0 := by
          rw [hrem_eq]; exact shiftLeftCols_refinementBaseMatrix_last_of_offset_le hc r k (by omega)
        rw [hlast0]; exact ⟨fun _ hlt' ↦ (hlt hlt').elim, fun _ ↦ rfl⟩
    · convert Finset.sum_const_zero with rem _
      rw [refinementNeg_apply]
      have hB_val : refinementBaseMatrix c h r (blockColIdx k rem) = 0 := by
        rw [refinementBaseMatrix_block_apply r k rem]
        simp only [hd0, ↓reduceIte, hd_lt, ↓reduceDIte]
      simp [hB_val]

private theorem sum_blockRuns {c h : ℕ} (hh : 0 < h) (hc : 2 * (h + 1) < c) :
    ∑ d : Fin c, blockRuns c h d = 2 ^ (h - 1) + 1 := by
  have hsplit : ∑ d : Fin c, blockRuns c h d =
      blockRuns c h ⟨0, by omega⟩ +
        ∑ i : Fin h, blockRuns c h ⟨i.1 + 1, by have := i.2; omega⟩ := by
    let S : Finset (Fin c) := insert (⟨0, by omega⟩ : Fin c)
      (Finset.univ.image (fun i : Fin h ↦ (⟨i.1 + 1, by have := i.2; omega⟩ : Fin c)))
    have hsub : ∑ d : Fin c, blockRuns c h d = ∑ d ∈ S, blockRuns c h d := by
      symm; apply Finset.sum_subset (Finset.subset_univ S); intro d _ hd
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff] at hd
      push Not at hd
      have hnot_lt : ¬ (d.1 - 1 < h) := fun hlt ↦ hd.2 ⟨d.1 - 1, hlt⟩ (by dsimp; omega)
      simp [blockRuns, hd.1, hnot_lt]
    have hnot_mem : (⟨0, by omega⟩ : Fin c) ∉
        Finset.univ.image (fun i : Fin h ↦ (⟨i.1 + 1, by have := i.2; omega⟩ : Fin c)) := by
      simp [Fin.ext_iff]
    rw [hsub, Finset.sum_insert hnot_mem, Finset.sum_image]
    intro i₁ _ i₂ _ hEq; have hval := congrArg Fin.val hEq; dsimp at hval; exact Fin.ext (by omega)
  rw [hsplit]
  have h0 : blockRuns c h ⟨0, by omega⟩ = 1 := rfl
  have hgray : (∑ i : Fin h, blockRuns c h ⟨i.1 + 1, by have := i.2; omega⟩) =
      ∑ i : Fin h, numOneRuns (grayCode 2 h i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (if i.1 + 1 = 0 then 1
      else if hd : (i.1 + 1) - 1 < h then numOneRuns (grayCode 2 h ⟨(i.1 + 1) - 1, hd⟩)
      else 0) = numOneRuns (grayCode 2 h i)
    have hne : i.1 + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel, i.2, ↓reduceDIte]
  rw [h0, hgray, sum_numOneRuns_grayCode_two hh, add_comm]

private theorem refinementBaseMatrix_card_neg_one {c h : ℕ} (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (r : Fin c) :
    (Finset.univ.filter (fun j : Fin (c * 2 ^ h + 1) ↦
      refinementBaseMatrix c h r j = 1 ∧
        shiftLeftCols (refinementBaseMatrix c h) r j = 0)).card = (2 ^ (h - 1) + 2) - 1 := by
  have hpow : 0 < 2 ^ h := Nat.pow_pos Nat.two_pos
  have hcard_eq : (Finset.univ.filter (fun j : Fin (c * 2 ^ h + 1) ↦
      refinementBaseMatrix c h r j = 1 ∧
        shiftLeftCols (refinementBaseMatrix c h) r j = 0)).card =
      ∑ j : Fin (c * 2 ^ h + 1), refinementNeg (refinementBaseMatrix c h) r j := by
    simp only [refinementNeg_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard_eq, Fin.sum_univ_succ]
  have h0 : refinementNeg (refinementBaseMatrix c h) r 0 = 0 := rfl
  rw [h0, zero_add,
    sum_fin_mul hpow (fun m : Fin (c * 2 ^ h) ↦ refinementNeg (refinementBaseMatrix c h) r m.succ)]
  have hblocks :
      (∑ k : Fin c, ∑ rem : Fin (2 ^ h),
        refinementNeg (refinementBaseMatrix c h) r
          (⟨k.1 * 2 ^ h + rem.1, mul_add_lt_mul k rem⟩ : Fin (c * 2 ^ h)).succ) =
      ∑ k : Fin c, blockRuns c h ⟨(r.1 + k.1 + 1) % c, Nat.mod_lt _ (by omega)⟩ :=
    Finset.sum_congr rfl (fun k _ ↦ sum_refinementNeg_block_eq_blockRuns hc r k)
  rw [hblocks]
  have hcyc : (∑ k : Fin c, blockRuns c h ⟨(r.1 + k.1 + 1) % c, Nat.mod_lt _ (by omega)⟩) =
      ∑ d : Fin c, blockRuns c h d := by
    refine Finset.sum_bij (fun (k : Fin c) _ ↦
        (⟨(r.1 + k.1 + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro k₁ _ k₂ _ hEq; have hval := congrArg Fin.val hEq; dsimp at hval
      have hEq' : (k₁.1 + (r.1 + 1)) % c = (k₂.1 + (r.1 + 1)) % c := by
        have h1 : k₁.1 + (r.1 + 1) = r.1 + k₁.1 + 1 := by omega
        have h2 : k₂.1 + (r.1 + 1) = r.1 + k₂.1 + 1 := by omega
        rw [h1, h2, hval]
      exact cyclic_shift_inj (r.1 + 1) hEq'
    · intro d _
      let k : Fin c := ⟨(d.1 + c - (r.1 + 1) % c) % c, Nat.mod_lt _ (by omega)⟩
      refine ⟨k, Finset.mem_univ k, ?_⟩; ext; dsimp [k]
      have hrmod : (r.1 + 1) % c < c := Nat.mod_lt _ (by omega)
      have hEq : (r.1 + ((d.1 + c - (r.1 + 1) % c) % c) + 1) % c =
          ((r.1 + 1) % c + (d.1 + c - (r.1 + 1) % c)) % c := by
        have h1 : r.1 + ((d.1 + c - (r.1 + 1) % c) % c) + 1 =
            (r.1 + 1) + ((d.1 + c - (r.1 + 1) % c) % c) := by omega
        rw [h1, Nat.add_mod_mod, Nat.add_mod ((r.1 + 1) % c), Nat.mod_mod, ← Nat.add_mod]
      have hsum : (r.1 + 1) % c + (d.1 + c - (r.1 + 1) % c) = c + d.1 := by omega
      rw [hEq, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt d.2]
  rw [hcyc, sum_blockRuns hh hc]; rfl

/-- For any $h \ge 1$ and $c > 2(h + 1)$, the $c \times (c 2^h + 1)$ matrix
`refinementBaseMatrix c h` satisfies `IsRefinementBaseMatrix` with parameter
$\eta_s = 2^{h-1} + 2$. -/
theorem isRefinementBaseMatrix_refinementBaseMatrix {c h : ℕ} (hh : 0 < h)
    (hc : 2 * (h + 1) < c) :
    IsRefinementBaseMatrix (2 ^ (h - 1) + 2) (refinementBaseMatrix c h) where
  isBinary := isBinaryMatrix_refinementBaseMatrix c h
  cols_injective := refinementBaseMatrix_cols_injective hc
  col_ne_binaryComp := refinementBaseMatrix_col_ne_binaryComp hc
  first_col_zero _ _ := by rfl
  card_neg_one := refinementBaseMatrix_card_neg_one hh hc

/-- For $c = h_{\mathbf{B}} = 7$ and $h = 2$ ($\ell = 29$, $\eta_s = 2^{2-1} + 2 = 4$),
`refinementBaseMatrix 7 2` satisfies `IsRefinementBaseMatrix 4` and matches the explicit
$7 \times 29$ matrix of cyclically shifted blocks $[1111, 0011, 0110]^\intercal$. -/
theorem exampleB_seven_two :
    IsRefinementBaseMatrix 4 (refinementBaseMatrix 7 2) ∧
    (∀ j : Fin 29, refinementBaseMatrix 7 2 0 j =
      [0, 0,0,1,1, 0,1,1,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 1,1,1,1].getD j.1 0) ∧
    (∀ j : Fin 29, refinementBaseMatrix 7 2 1 j =
      [0, 0,1,1,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 1,1,1,1, 0,0,1,1].getD j.1 0) ∧
    (∀ j : Fin 29, refinementBaseMatrix 7 2 2 j =
      [0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 1,1,1,1, 0,0,1,1, 0,1,1,0].getD j.1 0) ∧
    (∀ j : Fin 29, refinementBaseMatrix 7 2 3 j =
      [0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 1,1,1,1, 0,0,1,1, 0,1,1,0, 0,0,0,0].getD j.1 0) ∧
    (∀ j : Fin 29, refinementBaseMatrix 7 2 4 j =
      [0, 0,0,0,0, 0,0,0,0, 1,1,1,1, 0,0,1,1, 0,1,1,0, 0,0,0,0, 0,0,0,0].getD j.1 0) ∧
    (∀ j : Fin 29, refinementBaseMatrix 7 2 5 j =
      [0, 0,0,0,0, 1,1,1,1, 0,0,1,1, 0,1,1,0, 0,0,0,0, 0,0,0,0, 0,0,0,0].getD j.1 0) ∧
    (∀ j : Fin 29, refinementBaseMatrix 7 2 6 j =
      [0, 1,1,1,1, 0,0,1,1, 0,1,1,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0].getD j.1 0) := by
  refine ⟨isRefinementBaseMatrix_refinementBaseMatrix (c := 7) (h := 2) (by decide) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The $c \times n$ General Refinement measurement matrix $\mathbf{R}$ constructed from
`refinementBaseMatrix c h`. -/
def generalRefinementMatrix (n c h : ℕ) : Fin c → Fin n → ℕ :=
  refinementFromBase n (refinementBaseMatrix c h)

theorem generalRefinementMatrix_def (n c h : ℕ) :
    generalRefinementMatrix n c h = refinementFromBase n (refinementBaseMatrix c h) := by
  rfl

theorem isBinaryMatrix_generalRefinementMatrix (n c h : ℕ) :
    IsBinaryMatrix (generalRefinementMatrix n c h) :=
  isBinaryMatrix_refinementFromBase n (refinementBaseMatrix c h)

/-- For $h \ge 1$, $c > 2(h + 1)$, burst length $\ell = c 2^h + 1$, and any threshold sequence
$T : \text{Thresholds } s\ n$ ($0 < s$) with largest threshold
$\eta_s = T.\eta(s - 1) = 2^{h-1} + 2$, the $c \times n$ matrix `generalRefinementMatrix n c h`
distinguishes all valid length-$\ell$ bursts at head distance $< 2\ell$, with measurement count $c$
satisfying $c (2\eta_s - 4) = \ell - 1 < \ell$. -/
theorem theorem_General_Refined {s n c h : ℕ} (T : Thresholds s n) (hs : 0 < s)
    (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (hηs : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ (h - 1) + 2) :
    DistinguishesBurstsLt (2 * (c * 2 ^ h + 1)) n (c * 2 ^ h + 1) T
      (generalRefinementMatrix n c h) ∧
    c * (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 4) = c * 2 ^ h := by
  have hbase : IsRefinementBaseMatrix (T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)
      (refinementBaseMatrix c h) := by
    rw [hηs]; exact isRefinementBaseMatrix_refinementBaseMatrix hh hc
  refine ⟨lemma_refinementFromBase T hs hbase (Nat.succ_pos _), ?_⟩
  rw [hηs]
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  have hsub : 2 * (2 ^ (h - 1) + 2) - 4 = 2 ^ h := by omega
  rw [hsub]

/-! ### Non-Vacuity Benchmarks -/

/-- Non-degenerate benchmark threshold sequence $\underline{\eta} = (1, 2, 4)$ for $s = 3$ and
$n = 60$, with $h = 2$, $c = 7$, $\ell = c 2^h + 1 = 29$, and $\eta_3 = 2^{2-1} + 2 = 4$. -/
def benchmarkThresholds60 : Thresholds 3 60 where
  η i := if i.1 = 0 then 1 else if i.1 = 1 then 2 else 4
  pos i := by fin_cases i <;> decide
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  le_n i := by fin_cases i <;> decide

/-- Concrete non-vacuity verification on the benchmark parameters $n = 60$, $s = 3$,
$\underline{\eta} = (1, 2, 4)$, $h = 2$, $c = 7$, $\ell = 29$: the $7 \times 60$ refinement matrix
`generalRefinementMatrix 60 7 2` distinguishes all length-$29$ bursts at head distance $< 58$. -/
theorem benchmark_generalRefinement_seven_two :
    DistinguishesBurstsLt 58 60 29 benchmarkThresholds60
      (generalRefinementMatrix 60 7 2) ∧
    DistinguishesBurstsLt 58 60 29 (singleLargestThreshold benchmarkThresholds60 (by decide))
      (generalRefinementMatrix 60 7 2) :=
  ⟨(theorem_General_Refined (n := 60) (c := 7) (h := 2)
      benchmarkThresholds60 (by decide) (by decide) (by decide) rfl).1,
   (theorem_General_Refined (n := 60) (c := 7) (h := 2)
      (singleLargestThreshold benchmarkThresholds60 (by decide))
      Nat.one_pos (by decide) (by decide) rfl).1⟩

attribute [nolint defsWithUnderscore] DistinguishesBurstsLt singleLargestThreshold binaryComp
  refinementNeg refinementPos refinementFromBase shiftedGrayBlock refinementBaseMatrix
  generalRefinementMatrix benchmarkThresholds60

end Papers.arxiv_2304_01365
