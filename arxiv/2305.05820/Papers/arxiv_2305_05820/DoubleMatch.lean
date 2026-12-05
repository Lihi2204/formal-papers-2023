module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kel Levick, Ilan Shomorony, "Fundamental
   Limits of Multiple Sequence Reconstruction from Substrings", arXiv:2305.05820 (v1),
   https://arxiv.org/abs/2305.05820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05820.Converse

/-!
# Section V.B — Event $\mathcal{H}$, Double-Crossover Middle Swap, and First Moments

This module formalizes the first part of Section V.B (`main.tex` lines 783–817) of Kel Levick
and Ilan Shomorony, *Fundamental Limits of Multiple Sequence Reconstruction from Substrings*
(`arXiv:2305.05820v1`):

1. **Event $\mathcal{H}$ and double-crossover middle-segment swap**:
   - `eventH`, `swapMiddleSeq1`, `swapMiddleSeq2`, `swapMiddleEnsemble`, and
     `spectrum_swapMiddleEnsemble_eq` (`main.tex` lines 785–796).
   - Boundary errata counterexamples `errata_swapMiddleEnsemble_zero_sameUpToRelabeling` and
     `errata_eventH_not_subset_errorEvent` (`README.md#formalization-notes` §4): the naive inclusion
     $\mathcal{H} \subseteq \mathcal{E}$ fails without interior separation and distinct flanking
     bits (e.g., at $m = 2, n = 5, k = 2$).
   - Flanked repair `not_sameUpToRelabeling_swapMiddleEnsemble` and
     `mem_errorEvent_of_flanked_double_match`.
2. **Coordinate box and first moments of $U$ and $U^\circ$**:
   - `doubleMatchBox1`, `doubleMatchBox2`, `doubleMatchBox3`, `doubleMatchBox`, `fourthWindow`,
     and box cardinality bounds `card_doubleMatchBox_mul_sixteen_le` and
     `card_doubleMatchBox_ge`.
   - `doubleMatchIndicator`, `doubleMatchCount` ($U$), `flankedDoubleMatchIndicator`,
     `flankedDoubleMatchCount` ($U^\circ$), `setOf_flankedDoubleMatchCount_pos_subset_eventH`,
     `setOf_flankedDoubleMatchCount_pos_subset_errorEvent`, and exact first-moment formulas
     `integral_doubleMatchCount_ge` (`main.tex` Eq. (15), line 816) and
     `integral_flankedDoubleMatchCount_ge`.

## Main declarations

- `Papers.arxiv_2305_05820.eventH`, `Papers.arxiv_2305_05820.swapMiddleSeq1`,
  `Papers.arxiv_2305_05820.swapMiddleSeq2`, `Papers.arxiv_2305_05820.swapMiddleEnsemble`,
  `Papers.arxiv_2305_05820.spectrum_swapMiddleEnsemble_eq`
- `Papers.arxiv_2305_05820.errata_swapMiddleEnsemble_zero_sameUpToRelabeling`,
  `Papers.arxiv_2305_05820.errata_eventH_not_subset_errorEvent`,
  `Papers.arxiv_2305_05820.not_sameUpToRelabeling_swapMiddleEnsemble`,
  `Papers.arxiv_2305_05820.mem_errorEvent_of_flanked_double_match`
- `Papers.arxiv_2305_05820.doubleMatchBox`, `Papers.arxiv_2305_05820.fourthWindow`,
  `Papers.arxiv_2305_05820.doubleMatchCount`, `Papers.arxiv_2305_05820.flankedDoubleMatchCount`
- `Papers.arxiv_2305_05820.setOf_doubleMatchCount_pos_subset_eventH`,
  `Papers.arxiv_2305_05820.setOf_flankedDoubleMatchCount_pos_subset_errorEvent`
- `Papers.arxiv_2305_05820.integral_doubleMatchCount`,
  `Papers.arxiv_2305_05820.integral_doubleMatchCount_ge`,
  `Papers.arxiv_2305_05820.integral_flankedDoubleMatchCount`,
  `Papers.arxiv_2305_05820.integral_flankedDoubleMatchCount_ge`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`), Section V
(lines 783–817, Eq. (15)).

## Formalization Notes

`errata_swapMiddleEnsemble_zero_sameUpToRelabeling` and `errata_eventH_not_subset_errorEvent`
document `README.md#formalization-notes` §4 (`main.tex` lines 785–796): at unseparated or boundary
positions, the
middle-segment swap can preserve the ensemble up to relabeling, and $\mathcal{H} \not\subseteq
\mathcal{E}$.
-/

public section

namespace Papers.arxiv_2305_05820

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Event $\mathcal{H}$, double-crossover swap, and boundary errata -/

/-- Event $\mathcal{H}$ (`main.tex` lines 785–788): there exist distinct sequences $i \ne j$ and
positions $a < b$, $c$ with $c + (b - a) < n + 1 - k$ such that
$\mathbf{x}_i(a) = \mathbf{x}_j(c)$ and $\mathbf{x}_i(b) = \mathbf{x}_j(c + b - a)$. -/
def eventH (m n k : ℕ) : Set (SeqEnsemble m n) :=
  {X | ∃ (i j : Fin m) (a b c : Fin (n + 1 - k)) (hcd : c.val + (b.val - a.val) < n + 1 - k),
    i ≠ j ∧ a.val < b.val ∧ kmerAt k (X i) a = kmerAt k (X j) c ∧
    kmerAt k (X i) b = kmerAt k (X j) ⟨c.val + (b.val - a.val), hcd⟩}

/-- Definitional equation for `eventH`. -/
theorem eventH_def (m n k : ℕ) : eventH m n k =
    {X | ∃ (i j : Fin m) (a b c : Fin (n + 1 - k)) (hcd : c.val + (b.val - a.val) < n + 1 - k),
      i ≠ j ∧ a.val < b.val ∧ kmerAt k (X i) a = kmerAt k (X j) c ∧
      kmerAt k (X i) b = kmerAt k (X j) ⟨c.val + (b.val - a.val), hcd⟩} := by rfl

/-- Membership characterization for `eventH m n k`. -/
@[simp, grind =]
theorem mem_eventH {m n k : ℕ} {X : SeqEnsemble m n} :
    X ∈ eventH m n k ↔
      ∃ (i j : Fin m) (a b c : Fin (n + 1 - k)) (hcd : c.val + (b.val - a.val) < n + 1 - k),
        i ≠ j ∧ a.val < b.val ∧ kmerAt k (X i) a = kmerAt k (X j) c ∧
        kmerAt k (X i) b = kmerAt k (X j) ⟨c.val + (b.val - a.val), hcd⟩ :=
  Iff.rfl

/-- First sequence $\tilde{\mathbf{x}}_i$ produced by swapping the middle segments of $\mathbf{x}$
and $\mathbf{y}$ (`main.tex` line 793). -/
def swapMiddleSeq1 {n : ℕ} (x y : Seq n) (a₁ a₂ a₃ : ℕ) : Seq n := fun r ↦
  if r.val < a₁ then x r
  else if h : r.val < a₂ ∧ a₃ + (r.val - a₁) < n then y ⟨a₃ + (r.val - a₁), h.2⟩ else x r

/-- Definitional equation for `swapMiddleSeq1`. -/
theorem swapMiddleSeq1_def {n : ℕ} (x y : Seq n) (a₁ a₂ a₃ : ℕ) :
    swapMiddleSeq1 x y a₁ a₂ a₃ = fun r ↦ if r.val < a₁ then x r
      else if h : r.val < a₂ ∧ a₃ + (r.val - a₁) < n then y ⟨a₃ + (r.val - a₁), h.2⟩ else x r := by
  rfl

/-- Coordinatewise evaluation of `swapMiddleSeq1`. -/
@[simp]
theorem swapMiddleSeq1_apply {n : ℕ} (x y : Seq n) (a₁ a₂ a₃ : ℕ) (r : Fin n) :
    swapMiddleSeq1 x y a₁ a₂ a₃ r = if r.val < a₁ then x r
      else if h : r.val < a₂ ∧ a₃ + (r.val - a₁) < n then y ⟨a₃ + (r.val - a₁), h.2⟩ else x r := by
  rfl

/-- Second sequence $\tilde{\mathbf{x}}_j$ produced by swapping the middle segments of $\mathbf{x}$
and $\mathbf{y}$ (`main.tex` line 794). -/
def swapMiddleSeq2 {n : ℕ} (x y : Seq n) (a₁ a₂ a₃ : ℕ) : Seq n :=
  swapMiddleSeq1 y x a₃ (a₃ + (a₂ - a₁)) a₁

/-- Definitional equation for `swapMiddleSeq2`. -/
theorem swapMiddleSeq2_def {n : ℕ} (x y : Seq n) (a₁ a₂ a₃ : ℕ) :
    swapMiddleSeq2 x y a₁ a₂ a₃ = swapMiddleSeq1 y x a₃ (a₃ + (a₂ - a₁)) a₁ := by rfl

/-- Coordinatewise evaluation of `swapMiddleSeq2`. -/
@[simp]
theorem swapMiddleSeq2_apply {n : ℕ} (x y : Seq n) (a₁ a₂ a₃ : ℕ) (r : Fin n) :
    swapMiddleSeq2 x y a₁ a₂ a₃ r = swapMiddleSeq1 y x a₃ (a₃ + (a₂ - a₁)) a₁ r := by rfl

/-- Ensemble $\tilde{\mathcal{X}}$ obtained by replacing $\mathbf{x}_i$ and $\mathbf{x}_j$ with
`swapMiddleSeq1` and `swapMiddleSeq2` (`main.tex` lines 791–796). -/
def swapMiddleEnsemble {m n : ℕ} (X : SeqEnsemble m n) (i j : Fin m)
    (a₁ a₂ a₃ : ℕ) : SeqEnsemble m n := fun r ↦
  if r = i then swapMiddleSeq1 (X i) (X j) a₁ a₂ a₃
  else if r = j then swapMiddleSeq2 (X i) (X j) a₁ a₂ a₃ else X r

/-- Definitional equation for `swapMiddleEnsemble`. -/
theorem swapMiddleEnsemble_def {m n : ℕ} (X : SeqEnsemble m n) (i j : Fin m) (a₁ a₂ a₃ : ℕ) :
    swapMiddleEnsemble X i j a₁ a₂ a₃ = fun r ↦
      if r = i then swapMiddleSeq1 (X i) (X j) a₁ a₂ a₃
      else if r = j then swapMiddleSeq2 (X i) (X j) a₁ a₂ a₃ else X r := by rfl

/-- Sequencewise evaluation of `swapMiddleEnsemble`. -/
@[simp]
theorem swapMiddleEnsemble_apply {m n : ℕ} (X : SeqEnsemble m n) (i j : Fin m)
    (a₁ a₂ a₃ : ℕ) (r : Fin m) :
    swapMiddleEnsemble X i j a₁ a₂ a₃ r =
      if r = i then swapMiddleSeq1 (X i) (X j) a₁ a₂ a₃
      else if r = j then swapMiddleSeq2 (X i) (X j) a₁ a₂ a₃ else X r := by rfl

private lemma kp1merAt_swapMiddleSeq1_of_lt {n k : ℕ} {x y : Seq n}
    {a₁ a₂ a₃ : Fin (n + 1 - k)} (hm1 : kmerAt k x a₁ = kmerAt k y a₃)
    {b : Fin (n - k)} (hb : b.val < a₁.val) :
    kp1merAt k (swapMiddleSeq1 x y a₁.val a₂.val a₃.val) b = kp1merAt k x b := by
  ext r; simp only [kp1merAt_apply, swapMiddleSeq1_apply]; split_ifs with h1 h2
  · rfl
  · have hxy := congr_fun hm1 ⟨b.val + r.val - a₁.val, by omega⟩
    simp only [kmerAt_apply] at hxy; convert hxy.symm using 2; ext; dsimp; omega
  · rfl

private lemma kp1merAt_swapMiddleSeq1_of_ge {n k : ℕ} {x y : Seq n}
    {a₁ a₂ a₃ : ℕ} (ha₁₂ : a₁ ≤ a₂) {b : Fin (n - k)} (hb : a₂ ≤ b.val) :
    kp1merAt k (swapMiddleSeq1 x y a₁ a₂ a₃) b = kp1merAt k x b := by
  ext r; simp only [kp1merAt_apply, swapMiddleSeq1_apply]
  simp [show ¬ (b.val + r.val < a₁) by omega,
    show ¬ (b.val + r.val < a₂ ∧ a₃ + (b.val + r.val - a₁) < n) by omega]

private lemma kp1merAt_swapMiddleSeq1_of_mid {n k : ℕ} {x y : Seq n}
    {a₁ a₂ a₃ : Fin (n + 1 - k)} (ha₄ : a₃.val + (a₂.val - a₁.val) < n + 1 - k)
    (hm2 : kmerAt k x a₂ = kmerAt k y ⟨a₃.val + (a₂.val - a₁.val), ha₄⟩)
    {b : Fin (n - k)} (hb1 : a₁.val ≤ b.val) (hb2 : b.val < a₂.val) :
    kp1merAt k (swapMiddleSeq1 x y a₁.val a₂.val a₃.val) b =
      kp1merAt k y ⟨a₃.val + (b.val - a₁.val), by omega⟩ := by
  ext r
  simp only [kp1merAt_apply, swapMiddleSeq1_apply, show ¬ (b.val + r.val < a₁.val) by omega,
    ↓reduceIte]
  split_ifs with h2
  · congr 1; ext; dsimp; omega
  · have hxy := congr_fun hm2 ⟨b.val + r.val - a₂.val, by omega⟩
    simp only [kmerAt_apply] at hxy; convert hxy using 2 <;> (ext; dsimp; omega)

/-- Swapping the middle segments of two distinct sequences $\mathbf{x}_i, \mathbf{x}_j$ ($i \ne j$)
at a matched pair of $k$-mers preserves the $(k+1)$-mer spectrum $\mathcal{Y}(\mathcal{X})$
(`main.tex` lines 791–796). -/
theorem spectrum_swapMiddleEnsemble_eq {m n k : ℕ} (X : SeqEnsemble m n) {i j : Fin m}
    (hij : i ≠ j) (a₁ a₂ a₃ : Fin (n + 1 - k)) (ha₁₂ : a₁.val ≤ a₂.val)
    (ha₄ : a₃.val + (a₂.val - a₁.val) < n + 1 - k)
    (hm1 : kmerAt k (X i) a₁ = kmerAt k (X j) a₃)
    (hm2 : kmerAt k (X i) a₂ = kmerAt k (X j) ⟨a₃.val + (a₂.val - a₁.val), ha₄⟩) :
    spectrum k (swapMiddleEnsemble X i j a₁.val a₂.val a₃.val) = spectrum k X := by
  let a₄ : Fin (n + 1 - k) := ⟨a₃.val + (a₂.val - a₁.val), ha₄⟩
  have ha₃₄ : a₃.val ≤ a₄.val := by dsimp [a₄]; omega
  have ha₂' : a₁.val + (a₄.val - a₃.val) < n + 1 - k := by dsimp [a₄]; omega
  have hm2_symm : kmerAt k (X j) a₄ = kmerAt k (X i) ⟨a₁.val + (a₄.val - a₃.val), ha₂'⟩ := by
    rw [show (⟨a₁.val + (a₄.val - a₃.val), ha₂'⟩ : Fin (n + 1 - k)) = a₂ by
      ext; dsimp [a₄]; omega]; exact hm2.symm
  ext e; simp only [mem_spectrum]; constructor
  · rintro ⟨r, b, rfl⟩; by_cases hri : r = i
    · subst hri; simp only [swapMiddleEnsemble_apply, ↓reduceIte]; by_cases hb1 : b.val < a₁.val
      · exact ⟨r, b, (kp1merAt_swapMiddleSeq1_of_lt hm1 hb1).symm⟩
      · by_cases hb2 : b.val < a₂.val
        · exact ⟨j, ⟨a₃.val + (b.val - a₁.val), by omega⟩,
            (kp1merAt_swapMiddleSeq1_of_mid ha₄ hm2 (by omega) hb2).symm⟩
        · exact ⟨r, b, (kp1merAt_swapMiddleSeq1_of_ge ha₁₂ (by omega)).symm⟩
    · by_cases hrj : r = j
      · subst hrj; simp only [swapMiddleEnsemble_apply, hri, ↓reduceIte, swapMiddleSeq2_def]
        by_cases hb1 : b.val < a₃.val
        · exact ⟨r, b, (kp1merAt_swapMiddleSeq1_of_lt (a₂ := a₄) hm1.symm hb1).symm⟩
        · by_cases hb2 : b.val < a₄.val
          · exact ⟨i, ⟨a₁.val + (b.val - a₃.val), by dsimp [a₄] at hb2; omega⟩,
              (kp1merAt_swapMiddleSeq1_of_mid ha₂' hm2_symm (by omega) hb2).symm⟩
          · exact ⟨r, b, (kp1merAt_swapMiddleSeq1_of_ge ha₃₄ (by omega)).symm⟩
      · simp only [swapMiddleEnsemble_apply, hri, hrj, ↓reduceIte]; exact ⟨r, b, rfl⟩
  · rintro ⟨r, b, rfl⟩; by_cases hri : r = i
    · subst hri; by_cases hb1 : b.val < a₁.val
      · exact ⟨r, b, by
          simp only [swapMiddleEnsemble_apply, ↓reduceIte]
          exact kp1merAt_swapMiddleSeq1_of_lt hm1 hb1⟩
      · by_cases hb2 : b.val < a₂.val
        · refine ⟨j, ⟨a₃.val + (b.val - a₁.val), by omega⟩, ?_⟩
          simp only [swapMiddleEnsemble_apply, Ne.symm hij, ↓reduceIte, swapMiddleSeq2_def]
          convert kp1merAt_swapMiddleSeq1_of_mid ha₂' hm2_symm
            (b := ⟨a₃.val + (b.val - a₁.val), by omega⟩) (by dsimp; omega)
            (by dsimp [a₄]; omega) using 2; ext; dsimp; omega
        · exact ⟨r, b, by
            simp only [swapMiddleEnsemble_apply, ↓reduceIte]
            exact kp1merAt_swapMiddleSeq1_of_ge ha₁₂ (by omega)⟩
    · by_cases hrj : r = j
      · subst hrj; by_cases hb1 : b.val < a₃.val
        · exact ⟨r, b, by
            simp only [swapMiddleEnsemble_apply, hri, ↓reduceIte, swapMiddleSeq2_def]
            exact kp1merAt_swapMiddleSeq1_of_lt (a₂ := a₄) hm1.symm hb1⟩
        · by_cases hb2 : b.val < a₄.val
          · refine ⟨i, ⟨a₁.val + (b.val - a₃.val), by dsimp [a₄] at hb2; omega⟩, ?_⟩
            simp only [swapMiddleEnsemble_apply, ↓reduceIte]
            convert kp1merAt_swapMiddleSeq1_of_mid ha₄ hm2
              (b := ⟨a₁.val + (b.val - a₃.val), by dsimp [a₄] at hb2; omega⟩)
              (by dsimp; omega) (by dsimp [a₄] at hb2 ⊢; omega) using 2; ext; dsimp; omega
          · exact ⟨r, b, by
            simp only [swapMiddleEnsemble_apply, hri, ↓reduceIte, swapMiddleSeq2_def]
            exact kp1merAt_swapMiddleSeq1_of_ge ha₃₄ (by omega)⟩
      · exact ⟨r, b, by simp [swapMiddleEnsemble_apply, hri, hrj]⟩

/-- Concrete sequence `00010` used in the $\mathcal{H} \not\subseteq \mathcal{E}$ counterexample
(`README.md#formalization-notes` §4). -/
def errataHSeq0 : Seq 5 := fun r ↦ decide (r.val = 3)

/-- Concrete sequence `00110` used in the $\mathcal{H} \not\subseteq \mathcal{E}$ counterexample
(`README.md#formalization-notes` §4). -/
def errataHSeq1 : Seq 5 := fun r ↦ decide (r.val = 2 ∨ r.val = 3)

/-- Concrete ensemble `[00010, 00110]` witnessing `eventH 2 5 2` while being uniquely
reconstructible (`README.md#formalization-notes` §4). -/
def errataHX : SeqEnsemble 2 5 := fun i ↦ if i.val = 0 then errataHSeq0 else errataHSeq1

/-- **Errata counterexample 3** (`README.md#formalization-notes` §4): at $a_1 = 0, a_2 = 3, a_3 = 0$
on
`errataHX = [00010, 00110]`, `swapMiddleEnsemble errataHX 0 1 0 3 0` merely swaps the two sequences
and is therefore a relabeling of `errataHX` (`main.tex` lines 785–796). -/
theorem errata_swapMiddleEnsemble_zero_sameUpToRelabeling :
    SameUpToRelabeling errataHX (swapMiddleEnsemble errataHX 0 1 0 3 0) := by
  rw [sameUpToRelabeling_iff]
  refine ⟨Equiv.swap 0 1, ?_⟩
  ext i r
  fin_cases i <;> fin_cases r <;> decide

/-- **Errata counterexample 4** (`README.md#formalization-notes` §4): Event $\mathcal{H}$ is not a
subset of
$\mathcal{E}$ (`main.tex` lines 785–796): at $m = 2, n = 5, k = 2$, `errataHX = [00010, 00110]` lies
in $\mathcal{H}$ (witnessed by $a = 0, b = 3, c = 0$) yet is uniquely reconstructible up to
relabeling (`Reconstructs 2 errataHX`). -/
theorem errata_eventH_not_subset_errorEvent : ¬ (eventH 2 5 2 ⊆ errorEvent 2 5 2) := by
  have hH : errataHX ∈ eventH 2 5 2 := by
    rw [mem_eventH]
    refine ⟨0, 1, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, by omega,
      by decide, by decide, ?_, ?_⟩ <;> decide
  have notMem100 : (fun r : Fin 3 ↦ decide (r.val = 0)) ∉ spectrum 2 errataHX := by
    rw [mem_spectrum]; decide
  have notMem101 : (fun r : Fin 3 ↦ decide (r.val = 0 ∨ r.val = 2)) ∉ spectrum 2 errataHX := by
    rw [mem_spectrum]; decide
  have notMem111 : (fun _ : Fin 3 ↦ true) ∉ spectrum 2 errataHX := by
    rw [mem_spectrum]; decide
  have hrec : Reconstructs 2 errataHX := by
    rw [reconstructs_iff]; intro X' hspec
    have hmem' : ∀ (r : Fin 2) (j : Fin 3), kp1merAt 2 (X' r) j ∈ spectrum 2 errataHX :=
      fun r j ↦ by rw [← hspec, mem_spectrum]; exact ⟨r, j, rfl⟩
    have no10 : ∀ (r : Fin 2) (j : Fin 3),
        X' r ⟨j.val, by omega⟩ = true → X' r ⟨j.val + 1, by omega⟩ = false → False :=
      fun r j h0 h1 ↦ by
        cases h2 : X' r ⟨j.val + 2, by omega⟩
        · apply notMem100
          have hfin : kp1merAt 2 (X' r) j = fun s : Fin 3 ↦ decide (s.val = 0) := by
            ext s; fin_cases s <;> [exact h0; exact h1; exact h2]
          exact hfin ▸ hmem' r j
        · apply notMem101
          have hfin : kp1merAt 2 (X' r) j = fun s : Fin 3 ↦ decide (s.val = 0 ∨ s.val = 2) := by
            ext s; fin_cases s <;> [exact h0; exact h1; exact h2]
          exact hfin ▸ hmem' r j
    have hm010 : kp1merAt 2 (errataHX 0) ⟨2, by omega⟩ ∈ spectrum 2 X' := by
      rw [hspec, mem_spectrum]; exact ⟨0, ⟨2, by omega⟩, rfl⟩
    rw [mem_spectrum] at hm010
    obtain ⟨r₀, j₀, hj₀⟩ := hm010
    have hj0_val : j₀.val = 2 := by
      by_contra hne
      have h1 := congr_fun hj₀ ⟨1, by omega⟩; have h2 := congr_fun hj₀ ⟨2, by omega⟩
      simp only [kp1merAt_apply] at h1 h2
      exact no10 r₀ ⟨j₀.val + 1, by omega⟩ (h1.trans rfl) (h2.trans rfl)
    have hr0_2 : X' r₀ ⟨2, by omega⟩ = false := by
      have h := congr_fun hj₀ ⟨0, by omega⟩; simp only [kp1merAt_apply] at h
      exact (congrArg (X' r₀) (Fin.ext hj0_val).symm).trans (h.trans rfl)
    have hr0_3 : X' r₀ ⟨3, by omega⟩ = true := by
      have h := congr_fun hj₀ ⟨1, by omega⟩; simp only [kp1merAt_apply] at h
      exact (congrArg (X' r₀) (Fin.ext (by dsimp; omega))).trans (h.trans rfl)
    have hr0_4 : X' r₀ ⟨4, by omega⟩ = false := by
      have h := congr_fun hj₀ ⟨2, by omega⟩; simp only [kp1merAt_apply] at h
      exact (congrArg (X' r₀) (Fin.ext (by dsimp; omega))).trans (h.trans rfl)
    have hr0_1 : X' r₀ ⟨1, by omega⟩ = false := by
      by_contra h1; have h1t : X' r₀ ⟨1, by omega⟩ = true := Bool.eq_true_of_not_eq_false h1
      exact no10 r₀ ⟨1, by omega⟩ h1t hr0_2
    have hr0_0 : X' r₀ ⟨0, by omega⟩ = false := by
      by_contra h0; have h0t : X' r₀ ⟨0, by omega⟩ = true := Bool.eq_true_of_not_eq_false h0
      exact no10 r₀ ⟨0, by omega⟩ h0t hr0_1
    have hX0 : X' r₀ = errataHX 0 := by
      ext t; fin_cases t <;>
        first | exact hr0_0 | exact hr0_1 | exact hr0_2 | exact hr0_3 | exact hr0_4
    have hm110 : kp1merAt 2 (errataHX 1) ⟨2, by omega⟩ ∈ spectrum 2 X' := by
      rw [hspec, mem_spectrum]; exact ⟨1, ⟨2, by omega⟩, rfl⟩
    rw [mem_spectrum] at hm110
    obtain ⟨r₁, j₁, hj₁⟩ := hm110
    have hj1_val : j₁.val = 2 := by
      by_contra hne
      have h1 := congr_fun hj₁ ⟨1, by omega⟩; have h2 := congr_fun hj₁ ⟨2, by omega⟩
      simp only [kp1merAt_apply] at h1 h2
      exact no10 r₁ ⟨j₁.val + 1, by omega⟩ (h1.trans rfl) (h2.trans rfl)
    have hr1_2 : X' r₁ ⟨2, by omega⟩ = true := by
      have h := congr_fun hj₁ ⟨0, by omega⟩; simp only [kp1merAt_apply] at h
      exact (congrArg (X' r₁) (Fin.ext hj1_val).symm).trans (h.trans rfl)
    have hr1_3 : X' r₁ ⟨3, by omega⟩ = true := by
      have h := congr_fun hj₁ ⟨1, by omega⟩; simp only [kp1merAt_apply] at h
      exact (congrArg (X' r₁) (Fin.ext (by dsimp; omega))).trans (h.trans rfl)
    have hr1_4 : X' r₁ ⟨4, by omega⟩ = false := by
      have h := congr_fun hj₁ ⟨2, by omega⟩; simp only [kp1merAt_apply] at h
      exact (congrArg (X' r₁) (Fin.ext (by dsimp; omega))).trans (h.trans rfl)
    have hr1_1 : X' r₁ ⟨1, by omega⟩ = false := by
      by_contra h1; have h1t : X' r₁ ⟨1, by omega⟩ = true := Bool.eq_true_of_not_eq_false h1
      apply notMem111
      have hfin : kp1merAt 2 (X' r₁) ⟨1, by omega⟩ = fun _ : Fin 3 ↦ true := by
        ext s; fin_cases s <;> [exact h1t; exact hr1_2; exact hr1_3]
      exact hfin ▸ hmem' r₁ ⟨1, by omega⟩
    have hr1_0 : X' r₁ ⟨0, by omega⟩ = false := by
      by_contra h0; have h0t : X' r₁ ⟨0, by omega⟩ = true := Bool.eq_true_of_not_eq_false h0
      exact no10 r₁ ⟨0, by omega⟩ h0t hr1_1
    have hX1 : X' r₁ = errataHX 1 := by
      ext t; fin_cases t <;>
        first | exact hr1_0 | exact hr1_1 | exact hr1_2 | exact hr1_3 | exact hr1_4
    have hr01 : r₀ ≠ r₁ := fun h ↦ by
      have hv := congr_fun (hX0.symm.trans (h ▸ hX1)) ⟨2, by omega⟩
      exact Bool.false_ne_true hv
    rw [sameUpToRelabeling_iff]
    fin_cases r₀ <;> fin_cases r₁
    · exact absurd rfl hr01
    · refine ⟨Equiv.refl (Fin 2), ?_⟩
      ext i t; fin_cases i <;> [exact congr_fun hX0 t; exact congr_fun hX1 t]
    · refine ⟨Equiv.swap 0 1, ?_⟩
      ext i t; fin_cases i <;> [exact congr_fun hX1 t; exact congr_fun hX0 t]
    · exact absurd rfl hr01
  exact fun hsub ↦ (mem_errorEvent.mp (hsub hH)) hrec

/-- When $a_1 \ge 1$, $a_1 + k < a_2$, $x_i(0) \ne x_j(0)$, and
$x_i(a_1 + k) \ne x_j(a_3 + k)$, `swapMiddleEnsemble` is not a relabeling of `X`. -/
theorem not_sameUpToRelabeling_swapMiddleEnsemble {m n k : ℕ} (X : SeqEnsemble m n)
    (i j : Fin m) (a₁ a₂ a₃ : Fin (n + 1 - k))
    (ha₁ : 1 ≤ a₁.val) (ha₁₂ : a₁.val + k < a₂.val)
    (ha₄ : a₃.val + (a₂.val - a₁.val) < n + 1 - k)
    (h0 : X i ⟨0, by omega⟩ ≠ X j ⟨0, by omega⟩)
    (hmid : X i ⟨a₁.val + k, by omega⟩ ≠ X j ⟨a₃.val + k, by omega⟩) :
    ¬ SameUpToRelabeling X (swapMiddleEnsemble X i j a₁.val a₂.val a₃.val) := by
  rw [swapMiddleEnsemble_def]; apply not_sameUpToRelabeling_of_updatePair X i j
  · intro hEq; have h := congr_fun hEq ⟨a₁.val + k, by omega⟩
    have h1 : ¬ (a₁.val + k < a₁.val) := by omega
    have h2 : a₁.val + k < a₂.val ∧ a₃.val + (a₁.val + k - a₁.val) < n := ⟨ha₁₂, by omega⟩
    simp only [swapMiddleSeq1_apply, h1, ↓reduceIte, h2, and_self, ↓reduceDIte] at h
    rw [show (⟨a₃.val + (a₁.val + k - a₁.val), by omega⟩ : Fin n) = ⟨a₃.val + k, by omega⟩ by
      ext; dsimp; omega] at h; exact hmid h.symm
  · intro hEq; have h := congr_fun hEq ⟨0, by omega⟩
    simp only [swapMiddleSeq1_apply, show 0 < a₁.val by omega, ↓reduceIte] at h; exact h0 h

/-- Every flanked double $k$-mer match forces $\mathcal{X} \in \mathcal{E}$. -/
theorem mem_errorEvent_of_flanked_double_match {m n k : ℕ} {X : SeqEnsemble m n}
    {i j : Fin m} (hij : i ≠ j) (a₁ a₂ a₃ : Fin (n + 1 - k))
    (ha₁ : 1 ≤ a₁.val) (ha₁₂ : a₁.val + k < a₂.val)
    (ha₄ : a₃.val + (a₂.val - a₁.val) < n + 1 - k)
    (hm1 : kmerAt k (X i) a₁ = kmerAt k (X j) a₃)
    (hm2 : kmerAt k (X i) a₂ = kmerAt k (X j) ⟨a₃.val + (a₂.val - a₁.val), ha₄⟩)
    (h0 : X i ⟨0, by omega⟩ ≠ X j ⟨0, by omega⟩)
    (hmid : X i ⟨a₁.val + k, by omega⟩ ≠ X j ⟨a₃.val + k, by omega⟩) :
    X ∈ errorEvent m n k := by
  rw [mem_errorEvent, reconstructs_iff]; intro hrec
  exact not_sameUpToRelabeling_swapMiddleEnsemble X i j a₁ a₂ a₃ ha₁ ha₁₂ ha₄ h0 hmid
    (hrec (swapMiddleEnsemble X i j a₁.val a₂.val a₃.val)
      (spectrum_swapMiddleEnsemble_eq X hij a₁ a₂ a₃ (by omega) ha₄ hm1 hm2))

/-! ### 2. Double-match coordinate box and first moments of $U$ and $U^\circ$ -/

/-- First coordinate box $a_1 \in (0, n'/4)$ where $n' = n + 1 - k$ (`main.tex` line 812). -/
def doubleMatchBox1 (n k : ℕ) : Finset (Fin (n + 1 - k)) :=
  Finset.univ.filter fun a₁ : Fin (n + 1 - k) ↦ 0 < a₁.val ∧ a₁.val < (n + 1 - k) / 4

/-- Definitional equation for `doubleMatchBox1`. -/
theorem doubleMatchBox1_def (n k : ℕ) : doubleMatchBox1 n k =
    Finset.univ.filter fun a₁ : Fin (n + 1 - k) ↦ 0 < a₁.val ∧ a₁.val < (n + 1 - k) / 4 := by rfl

/-- Second coordinate box $a_2 \in (n'/4 + k, n'/2)$ where $n' = n + 1 - k$ (`main.tex` line 812).
-/
def doubleMatchBox2 (n k : ℕ) : Finset (Fin (n + 1 - k)) :=
  Finset.univ.filter fun a₂ : Fin (n + 1 - k) ↦
    (n + 1 - k) / 4 + k < a₂.val ∧ a₂.val < (n + 1 - k) / 2

/-- Definitional equation for `doubleMatchBox2`. -/
theorem doubleMatchBox2_def (n k : ℕ) : doubleMatchBox2 n k = Finset.univ.filter fun
    a₂ : Fin (n + 1 - k) ↦ (n + 1 - k) / 4 + k < a₂.val ∧ a₂.val < (n + 1 - k) / 2 := by rfl

/-- Third coordinate box $a_3 \in (n'/4, n'/2)$ where $n' = n + 1 - k$ (`main.tex` line 812). -/
def doubleMatchBox3 (n k : ℕ) : Finset (Fin (n + 1 - k)) :=
  Finset.univ.filter fun a₃ : Fin (n + 1 - k) ↦
    (n + 1 - k) / 4 < a₃.val ∧ a₃.val < (n + 1 - k) / 2

/-- Definitional equation for `doubleMatchBox3`. -/
theorem doubleMatchBox3_def (n k : ℕ) : doubleMatchBox3 n k = Finset.univ.filter fun
    a₃ : Fin (n + 1 - k) ↦ (n + 1 - k) / 4 < a₃.val ∧ a₃.val < (n + 1 - k) / 2 := by rfl

/-- Product box $\mathrm{doubleMatchBox}\ n\ k \subseteq \mathrm{Fin}(n + 1 - k)^3$ of valid
index triples $\mathbf{a} = (a_1, a_2, a_3)$ (`main.tex` line 812). -/
def doubleMatchBox (n k : ℕ) :
    Finset (Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) :=
  doubleMatchBox1 n k ×ˢ (doubleMatchBox2 n k ×ˢ doubleMatchBox3 n k)

/-- Definitional equation for `doubleMatchBox`. -/
theorem doubleMatchBox_def (n k : ℕ) : doubleMatchBox n k =
    doubleMatchBox1 n k ×ˢ (doubleMatchBox2 n k ×ˢ doubleMatchBox3 n k) := by rfl

/-- Membership characterization for `doubleMatchBox n k`. -/
theorem mem_doubleMatchBox {n k : ℕ}
    {a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)} :
    a ∈ doubleMatchBox n k ↔
      (0 < a.1.val ∧ a.1.val < (n + 1 - k) / 4) ∧
      ((n + 1 - k) / 4 + k < a.2.1.val ∧ a.2.1.val < (n + 1 - k) / 2) ∧
      ((n + 1 - k) / 4 < a.2.2.val ∧ a.2.2.val < (n + 1 - k) / 2) := by
  simp [doubleMatchBox_def, doubleMatchBox1_def, doubleMatchBox2_def, doubleMatchBox3_def]

/-- Fourth window position $a_4 = a_3 + (a_2 - a_1) \in \mathrm{Fin}(n + 1 - k)$. -/
def fourthWindow {n k : ℕ}
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) : Fin (n + 1 - k) :=
  if h : a.2.2.val + (a.2.1.val - a.1.val) < n + 1 - k then
    ⟨a.2.2.val + (a.2.1.val - a.1.val), h⟩ else a.2.2

/-- Definitional equation for `fourthWindow`. -/
theorem fourthWindow_def {n k : ℕ}
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) :
    fourthWindow a = if h : a.2.2.val + (a.2.1.val - a.1.val) < n + 1 - k then
      ⟨a.2.2.val + (a.2.1.val - a.1.val), h⟩ else a.2.2 := by rfl

/-- For every triple $\mathbf{a} \in \mathrm{doubleMatchBox}\ n\ k$, `fourthWindow a` evaluates to
$a_3 + (a_2 - a_1)$. -/
theorem fourthWindow_val_of_mem_doubleMatchBox {n k : ℕ}
    {a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)} (ha : a ∈ doubleMatchBox n k) :
    (fourthWindow a).val = a.2.2.val + (a.2.1.val - a.1.val) := by
  have ha' := mem_doubleMatchBox.mp ha
  simp [fourthWindow_def, show a.2.2.val + (a.2.1.val - a.1.val) < n + 1 - k by omega]

/-- Cardinality bound $4 |\mathrm{doubleMatchBox1}\ n\ k| \le n$ for $k \ge 1$. -/
theorem card_doubleMatchBox1_mul_four_le {n k : ℕ} (hk : 1 ≤ k) :
    4 * (doubleMatchBox1 n k).card ≤ n := by
  by_cases hkn : k ≤ n
  · have hsub : doubleMatchBox1 n k ⊆ Finset.Iio ⟨(n + 1 - k) / 4, by omega⟩ := fun a ha ↦ by
      simp only [doubleMatchBox1_def, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [Fin.lt_def, ha.2]
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iio] at hle; dsimp at hle; omega
  · rw [show doubleMatchBox1 n k = ∅ by ext a; exact Fin.elim0 (Fin.cast (by omega) a)]; simp

/-- Cardinality bound $4 |\mathrm{doubleMatchBox2}\ n\ k| \le n$ for $k \ge 1$. -/
theorem card_doubleMatchBox2_mul_four_le {n k : ℕ} (hk : 1 ≤ k) :
    4 * (doubleMatchBox2 n k).card ≤ n := by
  by_cases hkn : k ≤ n
  · have hsub : doubleMatchBox2 n k ⊆
        Finset.Ioo ⟨(n + 1 - k) / 4, by omega⟩ ⟨(n + 1 - k) / 2, by omega⟩ := fun a ha ↦ by
      simp only [doubleMatchBox2_def, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [Fin.lt_def]; omega
    have hle := Finset.card_le_card hsub; rw [Fin.card_Ioo] at hle; dsimp at hle; omega
  · rw [show doubleMatchBox2 n k = ∅ by ext a; exact Fin.elim0 (Fin.cast (by omega) a)]; simp

/-- Cardinality bound $|\mathrm{doubleMatchBox2}\ n\ k| \le n$ for $k \ge 1$. -/
theorem card_doubleMatchBox2_le {n k : ℕ} (hk : 1 ≤ k) : (doubleMatchBox2 n k).card ≤ n :=
  (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)

/-- Cardinality bound $|\mathrm{doubleMatchBox3}\ n\ k| \le n$ for $k \ge 1$. -/
theorem card_doubleMatchBox3_le {n k : ℕ} (hk : 1 ≤ k) : (doubleMatchBox3 n k).card ≤ n :=
  (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)

/-- Upper bound $16 |\mathrm{doubleMatchBox}\ n\ k| \le n^3$ for $k \ge 1$. -/
theorem card_doubleMatchBox_mul_sixteen_le {n k : ℕ} (hk : 1 ≤ k) :
    16 * (doubleMatchBox n k).card ≤ n ^ 3 := by
  rw [doubleMatchBox_def, Finset.card_product, Finset.card_product]
  calc 16 * ((doubleMatchBox1 n k).card * ((doubleMatchBox2 n k).card * (doubleMatchBox3 n k).card))
      = (4 * (doubleMatchBox1 n k).card) *
          ((4 * (doubleMatchBox2 n k).card) * (doubleMatchBox3 n k).card) := by ring
    _ ≤ n * (n * n) := Nat.mul_le_mul (card_doubleMatchBox1_mul_four_le hk)
        (Nat.mul_le_mul (card_doubleMatchBox2_mul_four_le hk) (card_doubleMatchBox3_le hk))
    _ = n ^ 3 := by ring

/-- Lower bound $((n - k + 1)/4 - k - 1)^3 \le |\mathrm{doubleMatchBox}\ n\ k|$ for
$12(k + 2) \le n$. -/
theorem card_doubleMatchBox_ge {n k : ℕ} (hkn : 12 * (k + 2) ≤ n) :
    ((n - k + 1) / 4 - k - 1) ^ 3 ≤ (doubleMatchBox n k).card := by
  have h1 : (n - k + 1) / 4 - k - 1 ≤ (doubleMatchBox1 n k).card := by
    rw [show doubleMatchBox1 n k = Finset.Ioo (⟨0, by omega⟩ : Fin (n + 1 - k))
      ⟨(n + 1 - k) / 4, by omega⟩ by ext a; simp [doubleMatchBox1_def, Fin.lt_def],
      Fin.card_Ioo]; dsimp; omega
  have h2 : (n - k + 1) / 4 - k - 1 ≤ (doubleMatchBox2 n k).card := by
    rw [show doubleMatchBox2 n k = Finset.Ioo (⟨(n + 1 - k) / 4 + k, by omega⟩ : Fin (n + 1 - k))
      ⟨(n + 1 - k) / 2, by omega⟩ by ext a; simp [doubleMatchBox2_def, Fin.lt_def],
      Fin.card_Ioo]; dsimp; omega
  have h3 : (n - k + 1) / 4 - k - 1 ≤ (doubleMatchBox3 n k).card := by
    rw [show doubleMatchBox3 n k = Finset.Ioo (⟨(n + 1 - k) / 4, by omega⟩ : Fin (n + 1 - k))
      ⟨(n + 1 - k) / 2, by omega⟩ by ext a; simp [doubleMatchBox3_def, Fin.lt_def],
      Fin.card_Ioo]; dsimp; omega
  rw [doubleMatchBox_def, Finset.card_product, Finset.card_product, pow_three]
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)

/-- Predicate asserting a double $k$-mer match between sequences $i$ and $j$ at box triple
$\mathbf{a} = (a_1, a_2, a_3)$. -/
def doubleMatchEvent {m n : ℕ} (k : ℕ) (i j : Fin m)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (X : SeqEnsemble m n) : Prop :=
  kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
    kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a)

/-- Equivalence unfolding `doubleMatchEvent`. -/
@[simp, grind =]
theorem doubleMatchEvent_iff {m n : ℕ} (k : ℕ) (i j : Fin m)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (X : SeqEnsemble m n) :
    doubleMatchEvent k i j a X ↔
      kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
        kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a) := Iff.rfl

/-- Indicator $W_{i,j,\mathbf{a}} = \mathbbm{1}_{\mathbf{x}_i(a_1) = \mathbf{x}_j(a_3),\,
\mathbf{x}_i(a_2) = \mathbf{x}_j(a_3 + a_2 - a_1)}$ (`main.tex` line 799). -/
def doubleMatchIndicator {m n : ℕ} (k : ℕ) (i j : Fin m)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (X : SeqEnsemble m n) : ℝ :=
  if kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
      kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a) then 1 else 0

/-- Definitional equation for `doubleMatchIndicator`. -/
theorem doubleMatchIndicator_def {m n : ℕ} (k : ℕ) (i j : Fin m)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (X : SeqEnsemble m n) :
    doubleMatchIndicator k i j a X = if kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
      kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a) then 1 else 0 := by rfl

/-- Total double-match count $U = \sum_{i < j} \sum_{\mathbf{a} \in \mathrm{doubleMatchBox}}
W_{i,j,\mathbf{a}}$ (`main.tex` line 799). -/
def doubleMatchCount {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : ℝ :=
  ∑ p ∈ samePosPairs m, ∑ a ∈ doubleMatchBox n k, doubleMatchIndicator k p.1 p.2 a X

/-- Definitional equation for `doubleMatchCount`. -/
theorem doubleMatchCount_def {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : doubleMatchCount k X =
    ∑ p ∈ samePosPairs m, ∑ a ∈ doubleMatchBox n k, doubleMatchIndicator k p.1 p.2 a X := by rfl

/-- Indicator $W^\circ_{i,j,\mathbf{a}}$ of a flanked double $k$-mer match. -/
def flankedDoubleMatchIndicator {m n : ℕ} (k : ℕ) (i j : Fin m)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (X : SeqEnsemble m n) : ℝ :=
  if h : 0 < n ∧ a.1.val + k < n ∧ a.2.2.val + k < n then
    if kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
        kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a) ∧
        X i ⟨0, h.1⟩ ≠ X j ⟨0, h.1⟩ ∧
        X i ⟨a.1.val + k, h.2.1⟩ ≠ X j ⟨a.2.2.val + k, h.2.2⟩ then 1 else 0 else 0

/-- Definitional equation for `flankedDoubleMatchIndicator`. -/
theorem flankedDoubleMatchIndicator_def {m n : ℕ} (k : ℕ) (i j : Fin m)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (X : SeqEnsemble m n) :
    flankedDoubleMatchIndicator k i j a X =
      if h : 0 < n ∧ a.1.val + k < n ∧ a.2.2.val + k < n then
        if kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
            kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a) ∧
            X i ⟨0, h.1⟩ ≠ X j ⟨0, h.1⟩ ∧
            X i ⟨a.1.val + k, h.2.1⟩ ≠ X j ⟨a.2.2.val + k, h.2.2⟩ then 1 else 0 else 0 := by
  rfl

/-- Flanked double-match count $U^\circ = \sum_{i < j} \sum_{\mathbf{a} \in \mathrm{doubleMatchBox}}
W^\circ_{i,j,\mathbf{a}}$. -/
def flankedDoubleMatchCount {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : ℝ :=
  ∑ p ∈ samePosPairs m, ∑ a ∈ doubleMatchBox n k, flankedDoubleMatchIndicator k p.1 p.2 a X

/-- Definitional equation for `flankedDoubleMatchCount`. -/
theorem flankedDoubleMatchCount_def {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) :
    flankedDoubleMatchCount k X = ∑ p ∈ samePosPairs m, ∑ a ∈ doubleMatchBox n k,
      flankedDoubleMatchIndicator k p.1 p.2 a X := by rfl

/-- Nonnegativity of `flankedDoubleMatchIndicator`. -/
theorem flankedDoubleMatchIndicator_nonneg {m n k : ℕ} (i j : Fin m)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (X : SeqEnsemble m n) :
    0 ≤ flankedDoubleMatchIndicator k i j a X := by
  rw [flankedDoubleMatchIndicator_def]; split_ifs <;> norm_num

/-- Pointwise bound $W^\circ_{i,j,\mathbf{a}} \le W_{i,j,\mathbf{a}}$. -/
theorem flankedDoubleMatchIndicator_le_doubleMatchIndicator {m n k : ℕ} (i j : Fin m)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (X : SeqEnsemble m n) :
    flankedDoubleMatchIndicator k i j a X ≤ doubleMatchIndicator k i j a X := by
  rw [flankedDoubleMatchIndicator_def, doubleMatchIndicator_def]; split_ifs <;> simp_all

/-- Nonnegativity of `flankedDoubleMatchCount` ($U^\circ \ge 0$). -/
theorem flankedDoubleMatchCount_nonneg {m n k : ℕ} (X : SeqEnsemble m n) :
    0 ≤ flankedDoubleMatchCount k X := by
  rw [flankedDoubleMatchCount_def]
  exact Finset.sum_nonneg fun p _ ↦
    Finset.sum_nonneg fun a _ ↦ flankedDoubleMatchIndicator_nonneg p.1 p.2 a X

/-- Pointwise bound $U^\circ(\mathcal{X}) \le U(\mathcal{X})$. -/
theorem flankedDoubleMatchCount_le_doubleMatchCount {m n k : ℕ} (X : SeqEnsemble m n) :
    flankedDoubleMatchCount k X ≤ doubleMatchCount k X := by
  rw [flankedDoubleMatchCount_def, doubleMatchCount_def]
  exact Finset.sum_le_sum fun p _ ↦
    Finset.sum_le_sum fun a _ ↦ flankedDoubleMatchIndicator_le_doubleMatchIndicator p.1 p.2 a X

/-- Whenever $U(\mathcal{X}) > 0$, $\mathcal{X} \in \mathcal{H}$. -/
theorem setOf_doubleMatchCount_pos_subset_eventH (m n k : ℕ) :
    {X : SeqEnsemble m n | 0 < doubleMatchCount k X} ⊆ eventH m n k := by
  intro X hX
  simp only [Set.mem_ofPred_eq, doubleMatchCount_def, mem_eventH] at hX ⊢
  contrapose! hX
  refine Finset.sum_nonpos fun p hp ↦ Finset.sum_nonpos fun a ha ↦ ?_
  have ha' := mem_doubleMatchBox.mp ha
  have ha₄ : a.2.2.val + (a.2.1.val - a.1.val) < n + 1 - k := by omega
  have hfw : fourthWindow a = ⟨_, ha₄⟩ := by simp [fourthWindow_def, ha₄]
  rw [doubleMatchIndicator_def]; split_ifs with hmatch
  · refine False.elim (hX p.1 p.2 a.1 a.2.1 a.2.2 ha₄ (ne_of_lt (mem_samePosPairs.mp hp))
      (by omega) hmatch.1 ?_)
    simpa [hfw] using hmatch.2
  · exact le_rfl

/-- Whenever $U^\circ(\mathcal{X}) > 0$, $\mathcal{X} \in \mathcal{E}$. -/
theorem setOf_flankedDoubleMatchCount_pos_subset_errorEvent (m n k : ℕ) :
    {X : SeqEnsemble m n | 0 < flankedDoubleMatchCount k X} ⊆ errorEvent m n k := by
  intro X hX; simp only [Set.mem_ofPred_eq, flankedDoubleMatchCount_def] at hX; contrapose! hX
  refine Finset.sum_nonpos fun p hp ↦ Finset.sum_nonpos fun a ha ↦ ?_
  have ha' := mem_doubleMatchBox.mp ha
  have ha₄ : a.2.2.val + (a.2.1.val - a.1.val) < n + 1 - k := by omega
  have hfw : fourthWindow a = ⟨_, ha₄⟩ := by simp [fourthWindow_def, ha₄]
  rw [flankedDoubleMatchIndicator_def]; split_ifs with h1 h2 <;>
    [exact False.elim (by rw [hfw] at h2; exact hX (mem_errorEvent_of_flanked_double_match
      (ne_of_lt (mem_samePosPairs.mp hp)) a.1 a.2.1 a.2.2 (by omega) (by omega) ha₄
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2)); exact le_rfl; exact le_rfl]

private lemma doubleSupport_eq_iff {n k : ℕ} {x y : Seq n}
    {a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)} (ha : a ∈ doubleMatchBox n k) :
    (kmerAt k x a.1 = kmerAt k y a.2.2 ∧ kmerAt k x a.2.1 = kmerAt k y (fourthWindow a)) ↔
      ∀ u ∈ kmerSupport k a.1 ∪ kmerSupport k a.2.1,
        x u = y (if u ∈ kmerSupport k a.1 then shiftIdx a.1 a.2.2 u
          else shiftIdx a.2.1 (fourthWindow a) u) := by
  have ha' := mem_doubleMatchBox.mp ha
  have hdisj : Disjoint (kmerSupport k a.1) (kmerSupport k a.2.1) :=
    disjoint_kmerSupport_of_not_overlap (by omega)
  rw [kmerAt_eq_iff_forall_kmerSupport a.1 a.2.2,
    kmerAt_eq_iff_forall_kmerSupport a.2.1 (fourthWindow a)]
  refine ⟨fun ⟨h1, h2⟩ u hu ↦ ?_, fun hall ↦ ⟨fun u hu1 ↦ ?_, fun u hu2 ↦ ?_⟩⟩
  · rcases Finset.mem_union.mp hu with hu1 | hu2 <;>
      [simp [hu1, h1 u hu1]; simp [Finset.disjoint_right.mp hdisj hu2, h2 u hu2]]
  · simpa [hu1] using hall u (Finset.mem_union_left _ hu1)
  · simpa [Finset.disjoint_right.mp hdisj hu2] using hall u (Finset.mem_union_right _ hu2)

/-- Oriented $2k$-coordinate support set for `doubleMatchEvent`. -/
theorem exists_oriented_double_support {m n k : ℕ} {p : Fin m × Fin m} {u v : Fin m}
    (hor : (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1))
    {a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)} (ha : a ∈ doubleMatchBox n k) :
    ∃ (S : Finset (Fin n)) (ψ : Fin n → Fin n), S.card = 2 * k ∧
      ∀ X : SeqEnsemble m n, doubleMatchEvent k p.1 p.2 a X → ∀ r ∈ S, X u r = X v (ψ r) := by
  classical
  have ha' := mem_doubleMatchBox.mp ha; have hfw := fourthWindow_val_of_mem_doubleMatchBox ha
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨kmerSupport k a.1 ∪ kmerSupport k a.2.1,
      fun r ↦ if r ∈ kmerSupport k a.1 then shiftIdx a.1 a.2.2 r
        else shiftIdx a.2.1 (fourthWindow a) r,
      by rw [Finset.card_union_of_disjoint (disjoint_kmerSupport_of_not_overlap (by omega)),
          card_kmerSupport, card_kmerSupport, two_mul],
      fun X hX ↦ (doubleSupport_eq_iff ha).mp hX⟩
  · have hdisj : Disjoint (kmerSupport k a.2.2) (kmerSupport k (fourthWindow a)) :=
      disjoint_kmerSupport_of_not_overlap (by omega)
    refine ⟨kmerSupport k a.2.2 ∪ kmerSupport k (fourthWindow a),
      fun r ↦ if r ∈ kmerSupport k a.2.2 then shiftIdx a.2.2 a.1 r
        else shiftIdx (fourthWindow a) a.2.1 r,
      by rw [Finset.card_union_of_disjoint hdisj, card_kmerSupport, card_kmerSupport, two_mul],
      fun X hX r hr ↦ ?_⟩
    rcases doubleMatchEvent_iff k p.1 p.2 a X |>.mp hX with ⟨h1, h2⟩
    rcases Finset.mem_union.mp hr with hr1 | hr2 <;>
      [simp [hr1, (kmerAt_eq_iff_forall_kmerSupport _ _).mp h1.symm r hr1];
       simp [Finset.disjoint_right.mp hdisj hr2,
         (kmerAt_eq_iff_forall_kmerSupport _ _).mp h2.symm r hr2]]

/-- Exact probability $2^{-2k}$ of a double $k$-mer match for any $\mathbf{a} \in
\mathrm{doubleMatchBox}\ n\ k$ and $i \ne j$. -/
theorem sourceProb_double_match {m n k : ℕ} {i j : Fin m} (hij : i ≠ j)
    {a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)} (ha : a ∈ doubleMatchBox n k) :
    sourceProb m n {X | kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
      kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a)} = ((2 : ℝ) ^ (2 * k))⁻¹ := by
  classical
  have ha' := mem_doubleMatchBox.mp ha
  simp_rw [doubleSupport_eq_iff ha]; rw [sourceProb_forall_single_row_eq hij]
  rw [Finset.card_union_of_disjoint (disjoint_kmerSupport_of_not_overlap (by omega)),
    card_kmerSupport, card_kmerSupport, two_mul]

/-- Exact probability $\frac{1}{4} 2^{-2k}$ of a flanked double $k$-mer match for any
$\mathbf{a} \in \mathrm{doubleMatchBox}\ n\ k$ and $i \ne j$. -/
theorem sourceProb_flanked_double_match {m n k : ℕ} {i j : Fin m} (hij : i ≠ j)
    {a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)} (ha : a ∈ doubleMatchBox n k) :
    have ha' := mem_doubleMatchBox.mp ha
    sourceProb m n {X | kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
      kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a) ∧
      X i ⟨0, by omega⟩ ≠ X j ⟨0, by omega⟩ ∧
      X i ⟨a.1.val + k, by omega⟩ ≠ X j ⟨a.2.2.val + k, by omega⟩} =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  classical
  dsimp only; have ha' := mem_doubleMatchBox.mp ha
  have hset : {X : SeqEnsemble m n | kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
      kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a) ∧
      X i ⟨0, by omega⟩ ≠ X j ⟨0, by omega⟩ ∧
      X i ⟨a.1.val + k, by omega⟩ ≠ X j ⟨a.2.2.val + k, by omega⟩} =
      {X | (∀ u ∈ kmerSupport k a.1 ∪ kmerSupport k a.2.1, X i u = X j
        (if u ∈ kmerSupport k a.1 then shiftIdx a.1 a.2.2 u
         else shiftIdx a.2.1 (fourthWindow a) u)) ∧
        X i ⟨0, by omega⟩ ≠ X j ⟨0, by omega⟩ ∧
        X i ⟨a.1.val + k, by omega⟩ ≠ X j ⟨a.2.2.val + k, by omega⟩} := by
    ext X; simp only [Set.mem_ofPred_eq, ← and_assoc, doubleSupport_eq_iff ha]
  rw [hset, sourceProb_eq_and_two_ne hij (kmerSupport k a.1 ∪ kmerSupport k a.2.1) _
    ⟨0, by omega⟩ ⟨a.2.2.val + k, by omega⟩
    (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega)
    (by simp [mem_kmerSupport]; omega) (by simp [mem_kmerSupport]; omega),
    Finset.card_union_of_disjoint (disjoint_kmerSupport_of_not_overlap (by omega)),
    card_kmerSupport, card_kmerSupport, two_mul]

/-- Exact first moment $\mathbb{E}[U] = \binom{m}{2} |\mathrm{doubleMatchBox}\ n\ k|\, 2^{-2k}$. -/
theorem integral_doubleMatchCount (m n k : ℕ) :
    ∫ X, doubleMatchCount k X ∂(sourceMeasure m n) =
      (Nat.choose m 2 : ℝ) * ((doubleMatchBox n k).card : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  simp_rw [doubleMatchCount_def, doubleMatchIndicator_def, integral_finset_sum_sourceMeasure,
    integral_indicator_eq_sourceProb]
  have hinner : ∀ p ∈ samePosPairs m, ∑ a ∈ doubleMatchBox n k, sourceProb m n
      {X | kmerAt k (X p.1) a.1 = kmerAt k (X p.2) a.2.2 ∧
        kmerAt k (X p.1) a.2.1 = kmerAt k (X p.2) (fourthWindow a)} =
        ((doubleMatchBox n k).card : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := fun p hp ↦ by
    rw [Finset.sum_congr rfl (fun a ha ↦
      sourceProb_double_match (ne_of_lt (mem_samePosPairs.mp hp)) ha),
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_samePosPairs, nsmul_eq_mul, mul_assoc]

/-- First moment lower bound $\mathbb{E}[U] \ge \binom{m}{2} ((n - k + 1) / 4 - k - 1)^3 2^{-2k}$
(`main.tex` lines 815–817). -/
theorem integral_doubleMatchCount_ge {m n k : ℕ} (hkn : 12 * (k + 2) ≤ n) :
    (Nat.choose m 2 : ℝ) * (((n - k + 1) / 4 - k - 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹ ≤
      ∫ X, doubleMatchCount k X ∂(sourceMeasure m n) := by
  rw [integral_doubleMatchCount]; gcongr; exact_mod_cast card_doubleMatchBox_ge hkn

/-- Exact first moment $\mathbb{E}[U^\circ] = \frac{1}{4}\binom{m}{2}
|\mathrm{doubleMatchBox}\ n\ k|\, 2^{-2k}$. -/
theorem integral_flankedDoubleMatchCount (m n k : ℕ) :
    ∫ X, flankedDoubleMatchCount k X ∂(sourceMeasure m n) =
      (1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * ((doubleMatchBox n k).card : ℝ) *
        ((2 : ℝ) ^ (2 * k))⁻¹ := by
  simp_rw [flankedDoubleMatchCount_def, integral_finset_sum_sourceMeasure]
  have hinner : ∀ p ∈ samePosPairs m, ∑ a ∈ doubleMatchBox n k,
      ∫ X, flankedDoubleMatchIndicator k p.1 p.2 a X ∂(sourceMeasure m n) =
        (1 / 4 : ℝ) * ((doubleMatchBox n k).card : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := fun p hp ↦ by
    have hterm : ∀ a ∈ doubleMatchBox n k,
        ∫ X, flankedDoubleMatchIndicator k p.1 p.2 a X ∂(sourceMeasure m n) =
          (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := fun a ha ↦ by
      have ha' := mem_doubleMatchBox.mp ha
      have hcond : 0 < n ∧ a.1.val + k < n ∧ a.2.2.val + k < n := ⟨by omega, by omega, by omega⟩
      simp only [flankedDoubleMatchIndicator_def, hcond, and_self, ↓reduceDIte,
        integral_indicator_eq_sourceProb]
      exact sourceProb_flanked_double_match (ne_of_lt (mem_samePosPairs.mp hp)) ha
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_samePosPairs, nsmul_eq_mul]; ring

/-- First moment lower bound $\mathbb{E}[U^\circ] \ge \frac{1}{4}\binom{m}{2}
((n - k + 1) / 4 - k - 1)^3 2^{-2k}$ for $12(k + 2) \le n$. -/
theorem integral_flankedDoubleMatchCount_ge {m n k : ℕ} (hkn : 12 * (k + 2) ≤ n) :
    (1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * (((n - k + 1) / 4 - k - 1 : ℕ) : ℝ) ^ 3 *
        ((2 : ℝ) ^ (2 * k))⁻¹ ≤
      ∫ X, flankedDoubleMatchCount k X ∂(sourceMeasure m n) := by
  rw [integral_flankedDoubleMatchCount]; gcongr; exact_mod_cast card_doubleMatchBox_ge hkn

end Papers.arxiv_2305_05820
