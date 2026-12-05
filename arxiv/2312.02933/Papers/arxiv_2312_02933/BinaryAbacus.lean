module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.HookMultiplicity
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith

/-!
# Canonical Bi-Infinite Binary Sequences and the Littlewood Decomposition

This module formalizes the binary-sequence encoding of Young diagrams and the general Littlewood
decomposition $\phi_t$ from Section 2 of Amdeberhan–Andrews–Ono–Singh, *Hook lengths in
self-conjugate partitions* (`arXiv:2312.02933`):

1. **Canonical bi-infinite binary sequences $\varphi : \mathcal{P} \to \mathcal{B}$**:
   `IsCanonicalBinarySeq`, `toBinarySeq`, `equivCanonicalBinarySeq`, and the conjugation
   reflection law `toBinarySeq_transpose` ($c_{\mu^t}(i) = \neg c_\mu(-i - 1)$).
2. **Littlewood decomposition $\phi_t$**:
   `littlewoodRunner` ($b^{(k)}_q = c_{tq+k}$), `littlewoodEquiv`, `littlewoodCharge`, runner
   characterizations `littlewoodEquiv_eq_iff` / `littlewoodEquiv_symm_eq_iff`, and the cell-weight
   identity `card_eq_card_littlewoodCore_add`
   ($|\mu| = |\omega| + t \sum_{k = 0}^{t - 1} |\nu^{(k)}|$).
3. **Hook-length bijection `(SC4)` for all Young diagrams**:
   `hookCellsMulEquiv` constructs an explicit bijection between cells of $\mu$ whose hook length
   is divisible by $t$ and cells across the $t$-quotient diagrams, scaling hook lengths by $t$
   (`hookLength_hookCellsMulEquiv`), yielding `hookCount_mul_eq_sum_littlewood`,
   `hookCount_eq_sum_littlewood_one`, and `hookLengths_filter_dvd_eq`.

## Main declarations

- `Papers.arxiv_2312_02933.IsCanonicalBinarySeq`, `Papers.arxiv_2312_02933.toBinarySeq`,
  `Papers.arxiv_2312_02933.equivCanonicalBinarySeq`,
  `Papers.arxiv_2312_02933.mem_range_intBetaNumber_transpose_iff`,
  `Papers.arxiv_2312_02933.mem_shiftedBetaSet_neg_one_transpose_iff`,
  `Papers.arxiv_2312_02933.toBinarySeq_transpose`: canonical bi-infinite binary sequence
  encoding $\varphi$ and its conjugation symmetry.
- `Papers.arxiv_2312_02933.littlewoodRunner`, `Papers.arxiv_2312_02933.littlewoodEquiv`,
  `Papers.arxiv_2312_02933.littlewoodCharge`,
  `Papers.arxiv_2312_02933.littlewoodRunner_eq_shiftedBetaSet`,
  `Papers.arxiv_2312_02933.littlewoodRunner_core_eq_shiftedBetaSet_bot`,
  `Papers.arxiv_2312_02933.littlewoodEquiv_eq_iff`,
  `Papers.arxiv_2312_02933.littlewoodEquiv_symm_eq_iff`,
  `Papers.arxiv_2312_02933.card_eq_card_littlewoodCore_add`: Littlewood decomposition $\phi_t$,
  runner characterizations, and weight identity.
- `Papers.arxiv_2312_02933.hookCellsMulEquiv`,
  `Papers.arxiv_2312_02933.hookLength_hookCellsMulEquiv`,
  `Papers.arxiv_2312_02933.hookCount_mul_eq_sum_littlewood`,
  `Papers.arxiv_2312_02933.hookCount_eq_sum_littlewood_one`,
  `Papers.arxiv_2312_02933.hookLengths_filter_dvd_eq`: hook-length bijection and multiplicity
  identities for multiples of $t$.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex` (Section 2,
`arXiv:2312.02933`):

- Bijection $\varphi : \mathcal{P} \to \mathcal{B}$: `IsCanonicalBinarySeq`, `toBinarySeq`,
  `equivCanonicalBinarySeq`, `toBinarySeq_transpose`.
- Equation `\label{phit}`: `littlewoodEquiv`, `card_eq_card_littlewoodCore_add`.
- Hook-length scaling `(SC4)` on general partitions: `hookCellsMulEquiv`,
  `hookLength_hookCellsMulEquiv`, `hookCount_mul_eq_sum_littlewood`,
  `hookCount_eq_sum_littlewood_one`, `hookLengths_filter_dvd_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02933

open scoped BigOperators

/-! ### Canonical Bi-Infinite Binary Sequences and Conjugation Symmetry -/

/-- A bi-infinite binary sequence `c : ℤ → Bool` is **canonical** (`IsCanonicalBinarySeq`) if it
is eventually `false` as $i \to -\infty$, eventually `true` as $i \to +\infty$, and has equal
counts of `true` entries on $\{i \le -1\}$ and `false` entries on $\{i \ge 0\}$. -/
def IsCanonicalBinarySeq (c : ℤ → Bool) : Prop :=
  (∃ A : ℤ, ∀ i ≤ A, c i = false) ∧
  (∃ B : ℤ, ∀ i ≥ B, c i = true) ∧
  Set.ncard {i : ℤ | i ≤ -1 ∧ c i = true} = Set.ncard {i : ℤ | 0 ≤ i ∧ c i = false}

/-- Defining characterization of `IsCanonicalBinarySeq`. -/
@[simp, grind =]
theorem isCanonicalBinarySeq_iff {c : ℤ → Bool} :
    IsCanonicalBinarySeq c ↔
      (∃ A : ℤ, ∀ i ≤ A, c i = false) ∧
      (∃ B : ℤ, ∀ i ≥ B, c i = true) ∧
      Set.ncard {i : ℤ | i ≤ -1 ∧ c i = true} = Set.ncard {i : ℤ | 0 ≤ i ∧ c i = false} :=
  Iff.rfl

/-- The canonical bi-infinite binary sequence $\varphi(\mu) : \mathbb{Z} \to \mathrm{Bool}$ of a
Young diagram `μ`, taking value `false` ($0$) at $i \in \mathcal{B}_{-1}(\mu)$ and `true` ($1$)
otherwise. -/
noncomputable def toBinarySeq (μ : YoungDiagram) (i : ℤ) : Bool := by
  classical
  exact decide (i ∉ μ.shiftedBetaSet (-1))

/-- Definitional formula for `toBinarySeq`. -/
theorem toBinarySeq_def (μ : YoungDiagram) (i : ℤ) :
    toBinarySeq μ i = by classical exact decide (i ∉ μ.shiftedBetaSet (-1)) :=
  (rfl)

/-- `toBinarySeq μ i = false` if and only if $i \in \mathcal{B}_{-1}(\mu)$. -/
@[simp, grind =]
theorem toBinarySeq_eq_false_iff (μ : YoungDiagram) (i : ℤ) :
    toBinarySeq μ i = false ↔ i ∈ μ.shiftedBetaSet (-1) := by
  classical
  simp [toBinarySeq]

/-- `toBinarySeq μ i = true` if and only if $i \notin \mathcal{B}_{-1}(\mu)$. -/
@[simp, grind =]
theorem toBinarySeq_eq_true_iff (μ : YoungDiagram) (i : ℤ) :
    toBinarySeq μ i = true ↔ i ∉ μ.shiftedBetaSet (-1) := by
  classical
  simp [toBinarySeq]

private theorem ncard_shiftedBetaSet_balance (μ : YoungDiagram) (c : ℤ) :
    ((Set.ncard {i : ℤ | 0 ≤ i ∧ i ∈ μ.shiftedBetaSet c} : ℤ) -
      (Set.ncard {i : ℤ | i ≤ -1 ∧ i ∉ μ.shiftedBetaSet c} : ℤ)) = c + 1 := by
  classical
  let M : ℤ := min (c - (μ.colLen 0 : ℤ)) (-1)
  let B : ℤ := max ((μ.rowLen 0 : ℤ) + c) 0
  have hlow : ∀ q ≤ M, q ∈ μ.shiftedBetaSet c := fun q hq ↦ by
    rw [YoungDiagram.mem_shiftedBetaSet_iff]; refine ⟨(c - q).toNat, ?_⟩
    rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega), Int.toNat_of_nonneg (by omega)]; ring
  have hhigh : ∀ q ∈ μ.shiftedBetaSet c, q ≤ B := fun q hq ↦ by
    rw [YoungDiagram.mem_shiftedBetaSet_iff] at hq; rcases hq with ⟨i, rfl⟩
    have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
    simp only [YoungDiagram.intBetaNumber_apply] at hle ⊢; omega
  let S_pos := Abacus.mayaCutoffFinset (μ.shiftedBetaSet c) 0 B
  let S_neg := Abacus.mayaCutoffFinset (μ.shiftedBetaSet c) M (-1)
  let S_all := Abacus.mayaCutoffFinset (μ.shiftedBetaSet c) M B
  let I_neg := (Finset.range (-M).toNat).image (fun k : ℕ ↦ M + (k : ℤ))
  have hpos_eq : {i : ℤ | 0 ≤ i ∧ i ∈ μ.shiftedBetaSet c} = (S_pos : Set ℤ) := by
    ext i; simp only [S_pos, Finset.mem_coe, Abacus.mem_mayaCutoffFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h0, hm⟩ ↦ ⟨⟨h0, hhigh i hm⟩, hm⟩, fun ⟨⟨h0, _⟩, hm⟩ ↦ ⟨h0, hm⟩⟩
  have hneg_eq :
      {i : ℤ | i ≤ -1 ∧ i ∉ μ.shiftedBetaSet c} = ((I_neg \ S_neg : Finset ℤ) : Set ℤ) := by
    ext i
    simp only [I_neg, S_neg, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range,
      Abacus.mem_mayaCutoffFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hi1, hinot⟩
      have hiM : M ≤ i := by by_contra hlt; exact hinot (hlow i (by omega))
      exact ⟨⟨(i - M).toNat, by omega, by omega⟩, fun h ↦ hinot h.2⟩
    · rintro ⟨⟨k, hk, rfl⟩, hnot⟩
      exact ⟨by omega, fun hmem ↦ hnot ⟨⟨by omega, by omega⟩, hmem⟩⟩
  have hsub : S_neg ⊆ I_neg := fun q hq ↦ by
    simp only [S_neg, I_neg, Abacus.mem_mayaCutoffFinset, Finset.mem_image, Finset.mem_range]
      at hq ⊢
    exact ⟨(q - M).toNat, by omega, by omega⟩
  have hunion : S_all = S_neg ∪ S_pos := by
    ext q; simp only [S_all, S_neg, S_pos, Finset.mem_union, Abacus.mem_mayaCutoffFinset]
    by_cases hq : q ∈ μ.shiftedBetaSet c
    · simp only [hq, and_true]; omega
    · simp only [hq, and_false, or_self]
  have hdisj : Disjoint S_neg S_pos := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [S_neg, S_pos, Abacus.mem_mayaCutoffFinset] at h1 h2; omega
  have hcard_I : (I_neg.card : ℤ) = -M := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]; omega
  have hcard_all : (S_all.card : ℤ) = c - M + 1 := by
    have hEq :
        S_all = (Finset.range (c - M + 1).toNat).image (fun i : ℕ ↦ μ.intBetaNumber i + c) := by
      ext q
      simp only [S_all, Abacus.mem_mayaCutoffFinset, YoungDiagram.mem_shiftedBetaSet_iff,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hqM, _⟩, ⟨i, rfl⟩⟩
        refine ⟨i, ?_, rfl⟩
        by_contra hge; rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hqM; omega
      · rintro ⟨i, hi, rfl⟩
        have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
        simp only [YoungDiagram.intBetaNumber_apply] at hle ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩
    rw [hEq, Finset.card_image_of_injective _
      (fun _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith)), Finset.card_range]
    omega
  have hcard_union : S_all.card = S_neg.card + S_pos.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_sdiff : (I_neg \ S_neg).card = I_neg.card - S_neg.card :=
    Finset.card_sdiff_of_subset hsub
  have hle_neg : S_neg.card ≤ I_neg.card := Finset.card_le_card hsub
  rw [hpos_eq, hneg_eq, Set.ncard_coe_finset, Set.ncard_coe_finset, hcard_sdiff]; omega

/-- Every Young diagram `μ` maps under `toBinarySeq` to a canonical bi-infinite binary
sequence. -/
theorem isCanonicalBinarySeq_toBinarySeq (μ : YoungDiagram) :
    IsCanonicalBinarySeq (toBinarySeq μ) := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := Abacus.isMayaSet_iff.mp (Abacus.isMayaSet_shiftedBetaSet (-1) μ)
  refine ⟨⟨A, fun i hi ↦ (toBinarySeq_eq_false_iff μ i).mpr (hA i hi)⟩,
    ⟨B + 1, fun i hi ↦ (toBinarySeq_eq_true_iff μ i).mpr fun hmem ↦ by have := hB i hmem; omega⟩,
    ?_⟩
  have hbal := ncard_shiftedBetaSet_balance μ (-1)
  have h1 : {i : ℤ | i ≤ -1 ∧ toBinarySeq μ i = true} =
      {i : ℤ | i ≤ -1 ∧ i ∉ μ.shiftedBetaSet (-1)} := by ext i; simp
  have h2 : {i : ℤ | 0 ≤ i ∧ toBinarySeq μ i = false} =
      {i : ℤ | 0 ≤ i ∧ i ∈ μ.shiftedBetaSet (-1)} := by ext i; simp
  rw [h1, h2]; omega

/-- **Canonical binary sequence bijection** $\varphi : \mathcal{P} \simeq \mathcal{B}$ identifying
Young diagrams with canonical bi-infinite binary sequences. -/
noncomputable def equivCanonicalBinarySeq :
    YoungDiagram ≃ {c : ℤ → Bool // IsCanonicalBinarySeq c} :=
  Equiv.ofBijective (fun μ ↦ ⟨toBinarySeq μ, isCanonicalBinarySeq_toBinarySeq μ⟩) <| by
    refine ⟨fun μ₁ μ₂ h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hset : μ₁.shiftedBetaSet (-1) = μ₂.shiftedBetaSet (-1) := by
        ext i
        have hi : toBinarySeq μ₁ i = toBinarySeq μ₂ i := congrFun (congrArg Subtype.val h) i
        rw [← toBinarySeq_eq_false_iff, ← toBinarySeq_eq_false_iff, hi]
      exact (YoungDiagram.shiftedBetaSet_inj.mp hset).2
    · rcases isCanonicalBinarySeq_iff.mp hc with ⟨⟨A, hA⟩, ⟨B, hB⟩, hbal⟩
      have hmaya : Abacus.IsMayaSet {i : ℤ | c i = false} :=
        Abacus.isMayaSet_iff.mpr ⟨⟨A, fun q hq ↦ hA q hq⟩, ⟨B, fun q hq ↦ by
          by_contra hgt; have htrue := hB q (by omega)
          simp only [Set.mem_ofPred_eq] at hq; rw [hq] at htrue; exact Bool.false_ne_true htrue⟩⟩
      obtain ⟨⟨k, μ⟩, hμ, _⟩ := hmaya.existsUnique_shiftedBetaSet; dsimp only at hμ
      have hk : k = -1 := by
        have hdiff := ncard_shiftedBetaSet_balance μ k
        have h1 : {i : ℤ | 0 ≤ i ∧ i ∈ μ.shiftedBetaSet k} = {i : ℤ | 0 ≤ i ∧ c i = false} := by
          rw [hμ]; rfl
        have h2 : {i : ℤ | i ≤ -1 ∧ i ∉ μ.shiftedBetaSet k} = {i : ℤ | i ≤ -1 ∧ c i = true} := by
          rw [hμ]; ext i; simp
        rw [h1, h2, hbal] at hdiff; omega
      subst hk
      refine ⟨μ, Subtype.ext (funext fun i ↦ ?_)⟩; dsimp only
      by_cases hci : c i = false
      · rw [hci, toBinarySeq_eq_false_iff, hμ]; exact hci
      · have htrue : c i = true := by cases h : c i <;> simp_all
        rw [htrue, toBinarySeq_eq_true_iff, hμ]; exact hci

/-- Evaluation of `equivCanonicalBinarySeq`. -/
@[simp, grind =]
theorem equivCanonicalBinarySeq_apply_val (μ : YoungDiagram) :
    (equivCanonicalBinarySeq μ).1 = toBinarySeq μ :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ μ)

/-- Evaluation of `Equiv.symm` of `equivCanonicalBinarySeq` via `toBinarySeq`. -/
@[simp, grind =]
theorem toBinarySeq_equivCanonicalBinarySeq_symm
    (c : {c : ℤ → Bool // IsCanonicalBinarySeq c}) :
    toBinarySeq (equivCanonicalBinarySeq.symm c) = c.1 := by
  rw [← equivCanonicalBinarySeq_apply_val]
  exact congrArg Subtype.val (equivCanonicalBinarySeq.apply_symm_apply c)

/-- **Conjugation duality for integer $\beta$-numbers**: $z$ lies in the range of
`μ.transpose.intBetaNumber` if and only if $1 - z$ does not lie in the range of
`μ.intBetaNumber`. -/
theorem mem_range_intBetaNumber_transpose_iff (μ : YoungDiagram) (z : ℤ) :
    z ∈ Set.range μ.transpose.intBetaNumber ↔ 1 - z ∉ Set.range μ.intBetaNumber := by
  constructor
  · rintro ⟨j, hj⟩ ⟨i, hi⟩
    have hne := μ.rowLen_add_colLen_ne_add_add_one i j
    rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_transpose] at hj
    rw [YoungDiagram.intBetaNumber_apply] at hi; omega
  · intro hnot; classical
    have hex : ∃ i : ℕ, μ.intBetaNumber i ≤ 1 - z :=
      ⟨μ.colLen 0 + (z - 1).toNat, by
        rw [μ.intBetaNumber_eq_neg_of_colLen_le (Nat.le_add_right _ _)]; omega⟩
    let i₀ := Nat.find hex
    have hi₀ : μ.intBetaNumber i₀ ≤ 1 - z := Nat.find_spec hex
    rcases eq_or_lt_of_le hi₀ with heq | hlt
    · exact False.elim (hnot ⟨i₀, heq⟩)
    · rw [YoungDiagram.intBetaNumber_apply] at hlt
      let j₀ := ((i₀ : ℤ) - z).toNat
      have hj₀ : (j₀ : ℤ) = (i₀ : ℤ) - z := Int.toNat_of_nonneg (by omega)
      have hcol_le : μ.colLen j₀ ≤ i₀ :=
        not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr
          (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega))
      have hi₀_le : i₀ ≤ μ.colLen j₀ := by
        rcases eq_or_ne i₀ 0 with hi0 | hipos
        · omega
        · have hprev_lt : 1 - z < μ.intBetaNumber (i₀ - 1) :=
            not_le.mp (Nat.find_min hex (by omega : i₀ - 1 < i₀))
          rw [YoungDiagram.intBetaNumber_apply] at hprev_lt
          have : i₀ - 1 < μ.colLen j₀ :=
            YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
          omega
      have hcol_eq : μ.colLen j₀ = i₀ := le_antisymm hcol_le hi₀_le
      exact ⟨j₀, by
        rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_transpose, hcol_eq]; omega⟩

/-- **Conjugation duality for $(-1)$-shifted $\beta$-sets**: $i \in \mathcal{B}_{-1}(\mu^t)$ if and
only if $-i - 1 \notin \mathcal{B}_{-1}(\mu)$. -/
theorem mem_shiftedBetaSet_neg_one_transpose_iff (μ : YoungDiagram) (i : ℤ) :
    i ∈ μ.transpose.shiftedBetaSet (-1) ↔ -i - 1 ∉ μ.shiftedBetaSet (-1) := by
  have hshift : ∀ (ν : YoungDiagram) (x : ℤ),
      x ∈ ν.shiftedBetaSet (-1) ↔ x + 1 ∈ Set.range ν.intBetaNumber := fun ν x ↦ by
    simp only [YoungDiagram.mem_shiftedBetaSet_iff, Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩
  rw [hshift, hshift, mem_range_intBetaNumber_transpose_iff,
    show (1 : ℤ) - (i + 1) = -i - 1 + 1 by ring]

/-- **Transposition symmetry of canonical binary sequences**: reflecting and complementing
$c_\mu$ gives $c_{\mu^t}$, i.e. $c_{\mu^t}(i) = \neg c_\mu(-i - 1)$. -/
@[simp, grind =]
theorem toBinarySeq_transpose (μ : YoungDiagram) (i : ℤ) :
    toBinarySeq μ.transpose i = !(toBinarySeq μ (-i - 1)) := by
  by_cases h : -i - 1 ∈ μ.shiftedBetaSet (-1)
  · rw [(toBinarySeq_eq_false_iff _ _).mpr h, (toBinarySeq_eq_true_iff _ i).mpr
      (mt (mem_shiftedBetaSet_neg_one_transpose_iff μ i).mp (not_not.mpr h))]; rfl
  · rw [(toBinarySeq_eq_true_iff _ _).mpr h, (toBinarySeq_eq_false_iff _ i).mpr
      ((mem_shiftedBetaSet_neg_one_transpose_iff μ i).mpr h)]; rfl

/-! ### The Littlewood Decomposition $\phi_t$ -/

/-- The **$k$-th Littlewood $t$-runner** of a Young diagram `μ`, corresponding to the residue
subsequence $q \mapsto c_\mu(t q + k)$ via $q \in \mathcal{L}_{t, k}(\mu) \iff
t q + k \in \mathcal{B}_{-1}(\mu)$. -/
def littlewoodRunner (t : ℕ) (μ : YoungDiagram) (k : ℕ) : Set ℤ :=
  {q : ℤ | (t : ℤ) * q + (k : ℤ) ∈ μ.shiftedBetaSet (-1)}

/-- Definitional formula for `littlewoodRunner`. -/
theorem littlewoodRunner_def (t : ℕ) (μ : YoungDiagram) (k : ℕ) :
    littlewoodRunner t μ k = {q : ℤ | (t : ℤ) * q + (k : ℤ) ∈ μ.shiftedBetaSet (-1)} :=
  (rfl)

/-- Membership characterization for `littlewoodRunner`. -/
@[simp, grind =]
theorem mem_littlewoodRunner_iff {t : ℕ} {μ : YoungDiagram} {k : ℕ} {q : ℤ} :
    q ∈ littlewoodRunner t μ k ↔ (t : ℤ) * q + (k : ℤ) ∈ μ.shiftedBetaSet (-1) :=
  Iff.rfl

private def littlewoodShiftEquiv (t : ℕ) (ht : 1 ≤ t) : Fin t ≃ Fin t where
  toFun k := ⟨(k.1 + 1) % t, Nat.mod_lt _ ht⟩
  invFun r := ⟨(r.1 + t - 1) % t, Nat.mod_lt _ ht⟩
  left_inv k := by
    ext; dsimp only; have hk : k.1 < t := k.2
    by_cases hlt : k.1 + 1 < t
    · rw [Nat.mod_eq_of_lt hlt, show k.1 + 1 + t - 1 = k.1 + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · rw [show k.1 + 1 = t by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv r := by
    ext; dsimp only; have hr : r.1 < t := r.2
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega : t - 1 < t), Nat.sub_add_cancel ht,
        Nat.mod_self]
    · rw [show r.1 + t - 1 = (r.1 - 1) + t by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : r.1 - 1 < t), Nat.sub_add_cancel hrpos, Nat.mod_eq_of_lt hr]

private theorem mem_littlewoodRunner_iff_abacusRunner {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (k : Fin t) (q : ℤ) :
    q ∈ littlewoodRunner t μ k.1 ↔
      (if k.1 + 1 = t then q + 1 else q) ∈ μ.abacusRunner t (littlewoodShiftEquiv t ht k).1 := by
  simp only [mem_littlewoodRunner_iff, YoungDiagram.mem_shiftedBetaSet_iff,
    YoungDiagram.mem_abacusRunner_iff, littlewoodShiftEquiv, Equiv.coe_fn_mk]
  have hk : k.1 < t := k.2
  split_ifs with hlast
  · rw [show (k.1 + 1) % t = 0 by rw [hlast, Nat.mod_self]]
    have hkt : (k.1 : ℤ) + 1 = (t : ℤ) := by exact_mod_cast hlast
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by push_cast; linarith⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by push_cast at hi; linarith⟩⟩
  · rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < t)]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by push_cast; linarith⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by push_cast at hi; linarith⟩⟩

private theorem shiftedBetaSet_sub_one (ν : YoungDiagram) (c : ℤ) :
    {q : ℤ | q + 1 ∈ ν.shiftedBetaSet c} = ν.shiftedBetaSet (c - 1) := by
  ext q; simp only [Set.mem_ofPred_eq, YoungDiagram.mem_shiftedBetaSet_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩

/-- **The Littlewood bijection** $\phi_t : \mathcal{P} \simeq \mathcal{P}_t \times \mathcal{P}^t$
for $1 \le t$, obtained from `YoungDiagram.pCoreQuotientEquiv` by re-indexing the $t$-quotient via
the cyclic residue shift $k \mapsto (k + 1) \bmod t$ matching the binary sequence decomposition of
$\mathcal{B}_{-1}(\mu)$. -/
noncomputable def littlewoodEquiv (t : ℕ) (ht : 1 ≤ t) :
    YoungDiagram ≃ {ω : YoungDiagram // ω.IsCore t} × (Fin t → YoungDiagram) :=
  (YoungDiagram.pCoreQuotientEquiv t ht).trans
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (littlewoodShiftEquiv t ht).symm (Equiv.refl _)))

/-- The $k$-th **Littlewood runner charge** $c_k(\mu) \in \mathbb{Z}$ for $1 \le t$, satisfying
$\mathcal{L}_{t, k}(\mu) = \mathcal{B}_{c_k(\mu)}(\nu^{(k)})$ and
$\mathcal{L}_{t, k}(\omega) = \mathcal{B}_{c_k(\mu)}(\bot)$. -/
noncomputable def littlewoodCharge (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (k : Fin t) : ℤ :=
  μ.pAbacusCharge t ht (littlewoodShiftEquiv t ht k) - if k.1 + 1 = t then 1 else 0

/-- The $t$-core component of `littlewoodEquiv` coincides with that of
`YoungDiagram.pCoreQuotientEquiv`. -/
@[simp, grind =]
theorem littlewoodEquiv_fst (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    (littlewoodEquiv t ht μ).1 = (YoungDiagram.pCoreQuotientEquiv t ht μ).1 :=
  (rfl)

/-- The $k$-th quotient component of `littlewoodEquiv` is the
$((k + 1) \bmod t)$-th quotient component of `YoungDiagram.pCoreQuotientEquiv`. -/
theorem littlewoodEquiv_snd (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (k : Fin t) :
    (littlewoodEquiv t ht μ).2 k =
      (YoungDiagram.pCoreQuotientEquiv t ht μ).2 ⟨(k.1 + 1) % t, Nat.mod_lt _ ht⟩ :=
  (rfl)

/-- Runner characterization of `littlewoodEquiv`: for $1 \le t$ and $k \in \mathrm{Fin}\, t$,
$\mathcal{L}_{t, k}(\mu) = \mathcal{B}_{c_k(\mu)}(\nu^{(k)})$. -/
theorem littlewoodRunner_eq_shiftedBetaSet (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (k : Fin t) :
    littlewoodRunner t μ k.1 =
      ((littlewoodEquiv t ht μ).2 k).shiftedBetaSet (littlewoodCharge t ht μ k) := by
  have hr := YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ
    (littlewoodShiftEquiv t ht k)
  ext q; rw [mem_littlewoodRunner_iff_abacusRunner ht μ k q, hr]
  change (if k.1 + 1 = t then q + 1 else q) ∈ ((littlewoodEquiv t ht μ).2 k).shiftedBetaSet _ ↔ _
  simp only [littlewoodCharge]
  split_ifs with hlast
  · exact Set.ext_iff.mp (shiftedBetaSet_sub_one _ _) q
  · simp

/-- Runner characterization of the $t$-core under `littlewoodEquiv`: for $1 \le t$ and
$k \in \mathrm{Fin}\, t$, $\mathcal{L}_{t, k}(\omega) = \mathcal{B}_{c_k(\mu)}(\bot)$. -/
theorem littlewoodRunner_core_eq_shiftedBetaSet_bot (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (k : Fin t) :
    littlewoodRunner t (littlewoodEquiv t ht μ).1.1 k.1 =
      (⊥ : YoungDiagram).shiftedBetaSet (littlewoodCharge t ht μ k) := by
  have hr :=
    YoungDiagram.abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot t ht μ
      (littlewoodShiftEquiv t ht k)
  ext q; rw [littlewoodEquiv_fst, mem_littlewoodRunner_iff_abacusRunner ht _ k q, hr]
  simp only [littlewoodCharge]
  split_ifs with hlast
  · exact Set.ext_iff.mp (shiftedBetaSet_sub_one _ _) q
  · simp

/-- Uniqueness characterization of `littlewoodEquiv`: $\phi_t(\mu) = (\omega, \nu)$ if and only if
there exists a shared charge tuple $c : \mathrm{Fin}\, t \to \mathbb{Z}$ with
$\mathcal{L}_{t, k}(\mu) = \mathcal{B}_{c_k}(\nu^{(k)})$ and
$\mathcal{L}_{t, k}(\omega) = \mathcal{B}_{c_k}(\bot)$ for all $k$. -/
theorem littlewoodEquiv_eq_iff (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (x : {ω : YoungDiagram // ω.IsCore t} × (Fin t → YoungDiagram)) :
    littlewoodEquiv t ht μ = x ↔
      ∃ c : Fin t → ℤ,
        (∀ k : Fin t, littlewoodRunner t μ k.1 = (x.2 k).shiftedBetaSet (c k)) ∧
        (∀ k : Fin t, littlewoodRunner t x.1.1 k.1 = (⊥ : YoungDiagram).shiftedBetaSet (c k)) := by
  constructor
  · rintro rfl
    exact ⟨littlewoodCharge t ht μ, littlewoodRunner_eq_shiftedBetaSet t ht μ,
      littlewoodRunner_core_eq_shiftedBetaSet_bot t ht μ⟩
  · rintro ⟨c, h1, h2⟩
    have hcore : x.1.1 = (littlewoodEquiv t ht μ).1.1 := by
      have hβ : x.1.1.shiftedBetaSet (-1) = (littlewoodEquiv t ht μ).1.1.shiftedBetaSet (-1) := by
        ext z
        have hr_nonneg : 0 ≤ z % (t : ℤ) := Int.emod_nonneg z (by omega)
        have hr_lt : (z % (t : ℤ)).toNat < t := by
          have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < t); omega
        let k : Fin t := ⟨(z % (t : ℤ)).toNat, hr_lt⟩
        have hz : z = (t : ℤ) * (z / (t : ℤ)) + (k.1 : ℤ) := by
          dsimp only [k]; rw [Int.toNat_of_nonneg hr_nonneg]
          exact (Int.mul_ediv_add_emod z (t : ℤ)).symm
        have hck : c k = littlewoodCharge t ht μ k :=
          (YoungDiagram.shiftedBetaSet_inj.mp
            ((h1 k).symm.trans (littlewoodRunner_eq_shiftedBetaSet t ht μ k))).1
        rw [hz]
        change z / (t : ℤ) ∈ littlewoodRunner t x.1.1 k.1 ↔
          z / (t : ℤ) ∈ littlewoodRunner t (littlewoodEquiv t ht μ).1.1 k.1
        rw [h2 k, littlewoodRunner_core_eq_shiftedBetaSet_bot t ht μ k, hck]
      exact (YoungDiagram.shiftedBetaSet_inj.mp hβ).2
    refine Prod.ext (Subtype.ext hcore.symm) (funext fun k ↦ ?_)
    exact (YoungDiagram.shiftedBetaSet_inj.mp
      ((littlewoodRunner_eq_shiftedBetaSet t ht μ k).symm.trans (h1 k))).2

/-- Every $t$-core $\omega$ satisfies $\mathcal{L}_{t, k}(\omega) = \mathcal{B}_{c_k(\omega)}(\bot)$
for all $k \in \mathrm{Fin}\, t$. -/
theorem littlewoodRunner_eq_shiftedBetaSet_bot_of_isCore (t : ℕ) (ht : 1 ≤ t)
    {ω : YoungDiagram} (hω : ω.IsCore t) (k : Fin t) :
    littlewoodRunner t ω k.1 = (⊥ : YoungDiagram).shiftedBetaSet (littlewoodCharge t ht ω k) := by
  have hr := YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hω
    (littlewoodShiftEquiv t ht k)
  ext q; rw [mem_littlewoodRunner_iff_abacusRunner ht ω k q, hr]; simp only [littlewoodCharge]
  split_ifs with hlast
  · exact Set.ext_iff.mp (shiftedBetaSet_sub_one _ _) q
  · simp

/-- Uniqueness characterization of the inverse `Equiv.symm` of `littlewoodEquiv`. -/
theorem littlewoodEquiv_symm_eq_iff (t : ℕ) (ht : 1 ≤ t)
    (x : {ω : YoungDiagram // ω.IsCore t} × (Fin t → YoungDiagram)) (μ : YoungDiagram) :
    (littlewoodEquiv t ht).symm x = μ ↔
      ∀ k : Fin t,
        littlewoodRunner t μ k.1 = (x.2 k).shiftedBetaSet (littlewoodCharge t ht x.1.1 k) := by
  rw [Equiv.symm_apply_eq, eq_comm, littlewoodEquiv_eq_iff]
  refine ⟨fun ⟨c, h1, h2⟩ k ↦ ?_, fun h ↦ ⟨littlewoodCharge t ht x.1.1, h,
    fun k ↦ littlewoodRunner_eq_shiftedBetaSet_bot_of_isCore t ht x.1.2 k⟩⟩
  have hc : c k = littlewoodCharge t ht x.1.1 k :=
    (YoungDiagram.shiftedBetaSet_inj.mp
      ((h2 k).symm.trans (littlewoodRunner_eq_shiftedBetaSet_bot_of_isCore t ht x.1.2 k))).1
  exact hc ▸ h1 k

/-- **Weight identity for the Littlewood decomposition**: for every $1 \le t$ and Young diagram `μ`,
$|\mu| = |\omega| + t \sum_{k = 0}^{t - 1} |\nu^{(k)}|$. -/
theorem card_eq_card_littlewoodCore_add (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.card = (littlewoodEquiv t ht μ).1.1.card +
      t * ∑ k : Fin t, ((littlewoodEquiv t ht μ).2 k).card := by
  rw [YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient t ht μ, littlewoodEquiv_fst]
  congr 2
  exact (Equiv.sum_comp (littlewoodShiftEquiv t ht)
    (fun r : Fin t ↦ ((YoungDiagram.pCoreQuotientEquiv t ht μ).2 r).card)).symm

/-! ### Hook-Length Bijection `(SC4)` for All Young Diagrams -/

private theorem exists_mem_and_hookLength_eq_iff_shiftedBetaSet_neg_one (μ : YoungDiagram) (i : ℕ)
    {h : ℕ} (hh : 1 ≤ h) :
    (∃ j : ℕ, (i, j) ∈ μ ∧ μ.hookLength (i, j) = h) ↔
      (μ.intBetaNumber i - 1) - (h : ℤ) ∉ μ.shiftedBetaSet (-1) := by
  rw [μ.exists_mem_and_hookLength_eq_iff i hh]
  refine not_congr ?_; simp only [Set.mem_range, YoungDiagram.mem_shiftedBetaSet_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩

private theorem hookCell_data_of_dvd {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (c : ℕ × ℕ) (hc : c ∈ μ) (hdvd : t ∣ μ.hookLength c) :
    ∃! p : Σ k : Fin t, {d : ℕ × ℕ // d ∈ (littlewoodEquiv t ht μ).2 k},
      μ.intBetaNumber c.1 - 1 =
        (t : ℤ) * (((littlewoodEquiv t ht μ).2 p.1).intBetaNumber p.2.1.1 +
          littlewoodCharge t ht μ p.1) + (p.1.1 : ℤ) ∧
      μ.hookLength c = t * ((littlewoodEquiv t ht μ).2 p.1).hookLength p.2.1 := by
  rcases c with ⟨i, j⟩; obtain ⟨m, hm⟩ := hdvd
  have hpos : 0 < μ.hookLength (i, j) := μ.hookLength_pos (i, j)
  have hm1 : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with rfl | h <;> omega
  let z : ℤ := μ.intBetaNumber i - 1
  have hr_nonneg : 0 ≤ z % (t : ℤ) := Int.emod_nonneg z (by omega)
  have hr_lt : (z % (t : ℤ)).toNat < t := by
    have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < t); omega
  let k : Fin t := ⟨(z % (t : ℤ)).toNat, hr_lt⟩
  let q : ℤ := z / (t : ℤ)
  have hz_eq : z = (t : ℤ) * q + (k.1 : ℤ) := by
    dsimp only [q, k]; rw [Int.toNat_of_nonneg hr_nonneg]
    exact (Int.mul_ediv_add_emod z (t : ℤ)).symm
  have hq_mem : q ∈ littlewoodRunner t μ k.1 := by
    rw [mem_littlewoodRunner_iff, ← hz_eq, YoungDiagram.mem_shiftedBetaSet_iff]
    exact ⟨i, by dsimp [z]; ring⟩
  rw [littlewoodRunner_eq_shiftedBetaSet t ht μ k, YoungDiagram.mem_shiftedBetaSet_iff] at hq_mem
  obtain ⟨i', hi'⟩ := hq_mem
  have hnot_z : z - (t * m : ℕ) ∉ μ.shiftedBetaSet (-1) :=
    (exists_mem_and_hookLength_eq_iff_shiftedBetaSet_neg_one μ i (hm ▸ hpos)).mp ⟨j, hc, hm⟩
  have hnot_q : ((littlewoodEquiv t ht μ).2 k).intBetaNumber i' - (m : ℤ) ∉
      Set.range ((littlewoodEquiv t ht μ).2 k).intBetaNumber := by
    rintro ⟨r, hr⟩; apply hnot_z
    have hq_sub : q - (m : ℤ) ∈ littlewoodRunner t μ k.1 := by
      rw [littlewoodRunner_eq_shiftedBetaSet t ht μ k, YoungDiagram.mem_shiftedBetaSet_iff]
      exact ⟨r, by linarith⟩
    rw [mem_littlewoodRunner_iff] at hq_sub
    rwa [show z - ((t * m : ℕ) : ℤ) = (t : ℤ) * (q - (m : ℤ)) + (k.1 : ℤ) by push_cast; linarith]
  obtain ⟨j', hj'mem, hj'len⟩ :=
    (((littlewoodEquiv t ht μ).2 k).exists_mem_and_hookLength_eq_iff i' hm1).mpr hnot_q
  refine ⟨⟨k, ⟨(i', j'), hj'mem⟩⟩,
    ⟨by dsimp only; rw [hi']; exact hz_eq, by dsimp only; rw [hm, hj'len]⟩, ?_⟩
  rintro ⟨k₂, ⟨⟨i₂, j₂⟩, hmem₂⟩⟩ ⟨hz₂, hlen₂⟩; dsimp only at hz₂ hlen₂
  have hk₂ : k₂ = k := by
    have hmod := congrArg (· % (t : ℤ)) (hz₂.symm.trans hz_eq)
    rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast k₂.2),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.2)] at hmod
    exact Fin.ext (by omega)
  subst hk₂
  have hi₂_eq : i₂ = i' := by
    have hq₂ : ((littlewoodEquiv t ht μ).2 k).intBetaNumber i₂ + littlewoodCharge t ht μ k = q :=
      mul_left_cancel₀ (by omega : (t : ℤ) ≠ 0) (by linarith)
    exact ((littlewoodEquiv t ht μ).2 k).strictAnti_intBetaNumber.injective (by linarith)
  subst hi₂_eq
  have hj₂_len : ((littlewoodEquiv t ht μ).2 k).hookLength (i₂, j₂) = m :=
    mul_left_cancel₀ (by omega : t ≠ 0) (by linarith)
  obtain rfl : j₂ = j' :=
    YoungDiagram.eq_of_hookLength_eq_row hmem₂ hj'mem (hj₂_len.trans hj'len.symm)
  rfl

private theorem hookCell_preimage_of_quotient {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (k : Fin t) (d : ℕ × ℕ) (hd : d ∈ (littlewoodEquiv t ht μ).2 k) :
    ∃! c : {c : ℕ × ℕ // c ∈ μ ∧ t ∣ μ.hookLength c},
      μ.intBetaNumber c.1.1 - 1 =
        (t : ℤ) * (((littlewoodEquiv t ht μ).2 k).intBetaNumber d.1 +
          littlewoodCharge t ht μ k) + (k.1 : ℤ) ∧
      μ.hookLength c.1 = t * ((littlewoodEquiv t ht μ).2 k).hookLength d := by
  rcases d with ⟨i', j'⟩
  let ν := (littlewoodEquiv t ht μ).2 k; let m := ν.hookLength (i', j')
  have hm1 : 1 ≤ m := ν.hookLength_pos (i', j')
  let q : ℤ := ν.intBetaNumber i' + littlewoodCharge t ht μ k
  have hq_mem : q ∈ littlewoodRunner t μ k.1 := by
    rw [littlewoodRunner_eq_shiftedBetaSet t ht μ k, YoungDiagram.mem_shiftedBetaSet_iff]
    exact ⟨i', rfl⟩
  rw [mem_littlewoodRunner_iff, YoungDiagram.mem_shiftedBetaSet_iff] at hq_mem
  obtain ⟨i, hi⟩ := hq_mem
  have hnot_ν : ν.intBetaNumber i' - (m : ℤ) ∉ Set.range ν.intBetaNumber :=
    (ν.exists_mem_and_hookLength_eq_iff i' hm1).mp ⟨j', hd, rfl⟩
  have hnot_μ : (μ.intBetaNumber i - 1) - (t * m : ℕ) ∉ μ.shiftedBetaSet (-1) := by
    intro hmem
    have hq_sub : q - (m : ℤ) ∈ littlewoodRunner t μ k.1 := by
      rw [mem_littlewoodRunner_iff]
      rwa [show (t : ℤ) * (q - (m : ℤ)) + (k.1 : ℤ) =
        (μ.intBetaNumber i - 1) - ((t * m : ℕ) : ℤ) by push_cast; linarith]
    rw [littlewoodRunner_eq_shiftedBetaSet t ht μ k, YoungDiagram.mem_shiftedBetaSet_iff] at hq_sub
    obtain ⟨r, hr⟩ := hq_sub; exact hnot_ν ⟨r, by linarith⟩
  obtain ⟨j, hjmem, hjlen⟩ :=
    (exists_mem_and_hookLength_eq_iff_shiftedBetaSet_neg_one μ i (Nat.mul_pos ht hm1)).mpr hnot_μ
  refine ⟨⟨(i, j), hjmem, ⟨m, hjlen⟩⟩, ⟨by dsimp only; linarith, hjlen⟩, ?_⟩
  rintro ⟨⟨i₂, j₂⟩, hmem₂, _⟩ ⟨hi₂, hlen₂⟩; dsimp only at hi₂ hlen₂
  obtain rfl : i₂ = i := μ.strictAnti_intBetaNumber.injective (by linarith)
  obtain rfl : j₂ = j := YoungDiagram.eq_of_hookLength_eq_row hmem₂ hjmem (hlen₂.trans hjlen.symm)
  rfl

/-- **Littlewood hook-length bijection**: for $1 \le t$ and any Young diagram `μ`, cells of `μ`
whose hook length is a multiple of $t$ correspond bijectively to cells across the $t$-quotient
diagrams of `littlewoodEquiv`. -/
noncomputable def hookCellsMulEquiv (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    {c : ℕ × ℕ // c ∈ μ ∧ t ∣ μ.hookLength c} ≃
      Σ k : Fin t, {c : ℕ × ℕ // c ∈ (littlewoodEquiv t ht μ).2 k} :=
  Equiv.ofBijective (fun x ↦ (hookCell_data_of_dvd ht μ x.1 x.2.1 x.2.2).choose)
    ⟨fun x₁ x₂ h ↦ by
      dsimp only at h
      have h₁ := (hookCell_data_of_dvd ht μ x₁.1 x₁.2.1 x₁.2.2).choose_spec.1
      have h₂ := (hookCell_data_of_dvd ht μ x₂.1 x₂.2.1 x₂.2.2).choose_spec.1
      rw [← h] at h₂
      let p := (hookCell_data_of_dvd ht μ x₁.1 x₁.2.1 x₁.2.2).choose
      have hu := hookCell_preimage_of_quotient ht μ p.1 p.2.1 p.2.2
      exact (hu.choose_spec.2 x₁ h₁).trans (hu.choose_spec.2 x₂ h₂).symm,
    fun p ↦ by
      obtain ⟨c, hc, _⟩ := hookCell_preimage_of_quotient ht μ p.1 p.2.1 p.2.2
      exact ⟨c, ((hookCell_data_of_dvd ht μ c.1 c.2.1 c.2.2).choose_spec.2 p hc).symm⟩⟩

/-- **Hook-length scaling under `hookCellsMulEquiv`**: every cell of `μ` with hook length
divisible by $t$ has hook length equal to $t$ times the hook length of its image cell in the
$t$-quotient. -/
theorem hookLength_hookCellsMulEquiv (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (x : {c : ℕ × ℕ // c ∈ μ ∧ t ∣ μ.hookLength c}) :
    μ.hookLength x.1 =
      t * ((littlewoodEquiv t ht μ).2 (hookCellsMulEquiv t ht μ x).1).hookLength
        (hookCellsMulEquiv t ht μ x).2.1 :=
  (hookCell_data_of_dvd ht μ x.1 x.2.1 x.2.2).choose_spec.1.2

/-- **Hook-length multiplicity identity for multiples of $t$**: for $1 \le t$ and any $m \in \N$,
$n_{t m}(\mu) = \sum_{k = 0}^{t - 1} n_m(\nu^{(k)})$. -/
theorem hookCount_mul_eq_sum_littlewood (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (m : ℕ) :
    μ.hookCount (t * m) = ∑ k : Fin t, ((littlewoodEquiv t ht μ).2 k).hookCount m := by
  have ht_ne : t ≠ 0 := by omega
  let e := hookCellsMulEquiv t ht μ
  rw [YoungDiagram.hookCount_def]; simp_rw [YoungDiagram.hookCount_def, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun c hc ↦
      let p :=
        e ⟨c, (YoungDiagram.mem_hookCells.mp hc).1, ⟨m, (YoungDiagram.mem_hookCells.mp hc).2⟩⟩
      ⟨p.1, p.2.1⟩) ?_ ?_ ?_
  · intro c hc
    let x : {c : ℕ × ℕ // c ∈ μ ∧ t ∣ μ.hookLength c} :=
      ⟨c, (YoungDiagram.mem_hookCells.mp hc).1, ⟨m, (YoungDiagram.mem_hookCells.mp hc).2⟩⟩
    have hscale := hookLength_hookCellsMulEquiv t ht μ x
    refine Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, YoungDiagram.mem_hookCells.mpr ⟨(e x).2.2, ?_⟩⟩
    exact mul_left_cancel₀ ht_ne (hscale.symm.trans (YoungDiagram.mem_hookCells.mp hc).2)
  · intro c₁ hc₁ c₂ hc₂ h
    let x₁ : {c : ℕ × ℕ // c ∈ μ ∧ t ∣ μ.hookLength c} :=
      ⟨c₁, (YoungDiagram.mem_hookCells.mp hc₁).1, ⟨m, (YoungDiagram.mem_hookCells.mp hc₁).2⟩⟩
    let x₂ : {c : ℕ × ℕ // c ∈ μ ∧ t ∣ μ.hookLength c} :=
      ⟨c₂, (YoungDiagram.mem_hookCells.mp hc₂).1, ⟨m, (YoungDiagram.mem_hookCells.mp hc₂).2⟩⟩
    have hp : e x₁ = e x₂ := by
      rcases hx₁ : e x₁ with ⟨k₁, ⟨d₁, hd₁⟩⟩; rcases hx₂ : e x₂ with ⟨k₂, ⟨d₂, hd₂⟩⟩
      dsimp only [x₁, x₂] at hx₁ hx₂; rw [hx₁, hx₂] at h; cases h; rfl
    exact congrArg Subtype.val (e.injective hp)
  · rintro ⟨k, d⟩ hp
    have hd := YoungDiagram.mem_hookCells.mp (Finset.mem_sigma.mp hp).2
    let q : Σ k : Fin t, {c : ℕ × ℕ // c ∈ (littlewoodEquiv t ht μ).2 k} := ⟨k, ⟨d, hd.1⟩⟩
    let x := e.symm q
    have hscale : μ.hookLength x.1 = t * m := by
      have h := hookLength_hookCellsMulEquiv t ht μ x
      rw [e.apply_symm_apply q] at h; exact h.trans (congrArg (t * ·) hd.2)
    refine ⟨x.1, YoungDiagram.mem_hookCells.mpr ⟨x.2.1, hscale⟩, ?_⟩
    have hx_eq : (⟨x.1, x.2.1, ⟨m, hscale⟩⟩ : {c : ℕ × ℕ // c ∈ μ ∧ t ∣ μ.hookLength c}) = x :=
      Subtype.ext rfl
    change (⟨(e ⟨x.1, x.2.1, ⟨m, hscale⟩⟩).1, (e ⟨x.1, x.2.1, ⟨m, hscale⟩⟩).2.1⟩ :
      Σ _ : Fin t, ℕ × ℕ) = ⟨k, d⟩
    rw [hx_eq, e.apply_symm_apply q]

/-- **Multiplicity of $t$-hooks via the $t$-quotient**: for $1 \le t$ and any Young diagram `μ`,
$n_t(\mu) = \sum_{k = 0}^{t - 1} n_1(\nu^{(k)})$. -/
theorem hookCount_eq_sum_littlewood_one (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.hookCount t = ∑ k : Fin t, ((littlewoodEquiv t ht μ).2 k).hookCount 1 := by
  simpa using hookCount_mul_eq_sum_littlewood t ht μ 1

/-- **Multiset identity `(SC4)` for all Young diagrams**: for $1 \le t$, the multiset
$\mathcal{H}_t(\mu)$ of hook lengths of `μ` divisible by $t$ equals
$t \cdot \sum_{k = 0}^{t - 1} \mathcal{H}(\nu^{(k)})$. -/
theorem hookLengths_filter_dvd_eq (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    (μ.cells.val.map μ.hookLength).filter (t ∣ ·) =
      ∑ k : Fin t,
        (((littlewoodEquiv t ht μ).2 k).cells.val.map
          ((littlewoodEquiv t ht μ).2 k).hookLength).map (t * ·) := by
  ext h; rw [Multiset.count_filter, Multiset.count_sum']
  by_cases hdvd : t ∣ h
  · rw [ite_eq_left hdvd]; obtain ⟨m, rfl⟩ := hdvd
    have hcount : ∀ (ν : YoungDiagram) (a : ℕ),
        Multiset.count a (ν.cells.val.map ν.hookLength) = ν.hookCount a := fun ν a ↦ by
      rw [YoungDiagram.hookCount_def, YoungDiagram.hookCells_def, Finset.card_def,
        Finset.filter_val, Multiset.count_map]
      exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
    rw [hcount μ (t * m), hookCount_mul_eq_sum_littlewood t ht μ m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hcount ((littlewoodEquiv t ht μ).2 k) m,
      Multiset.count_map_eq_count' (t * ·) _ (mul_right_injective₀ (by omega : t ≠ 0))]
  · rw [ite_eq_right hdvd]; symm
    refine Finset.sum_eq_zero fun k _ ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hmem; exact hdvd ⟨a, rfl⟩

end Papers.arxiv_2312_02933

end
