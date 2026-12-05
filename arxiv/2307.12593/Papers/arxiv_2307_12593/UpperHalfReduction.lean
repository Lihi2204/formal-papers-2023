module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v1),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12593.Optimization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper-Half Reduction of SQN(q, n)

This module formalizes Section 4.2 (`lines 628–810`) of Stanovnik, Moškon, and Mraz
(`arXiv:2307.12593v1`):

- **Definition 9** (`\label{definition:coefficients}`, `lines 632–653`): indicator coefficients
  $\delta_{R,k}, \delta_{L,k}$, transition coefficients $p_{jk}$, and optimality sign test $c_i$.
- **Proposition 11** (`\label{lemma:upper_half_size}`, `lines 655–706`): closed-form expansion
  of $|L_{i+j}|$ and $|R_{i+j}|$ in terms of levels $1 \dots i$ when $|L_k||R_k| = 0$ for all
  $k > i > n / 2$.
- **Theorem 4** (`\label{theorem:maximum}`, `lines 708–791`): existence of a maximum
  non-overlapping code satisfying $|L_i||R_i| = 0$ for all $i > n / 2$, and the sign conditions
  $c_i \geq 0$ when $R_i = \emptyset$ and $c_i \leq 0$ when $L_i = \emptyset$.
- **Corollary 4** (`\label{cor:1}`, `lines 796–810`): generating alternative maximum
  non-overlapping codes when $c_m = 0$ for some $m > n / 2$.

## Main declarations

- `Papers.arxiv_2307_12593.deltaR`, `deltaL`, `pCoeff`, `condC`: Definition 9.
- `Papers.arxiv_2307_12593.card_upper_half_of_mul_eq_zero`: Proposition 11.
- `Papers.arxiv_2307_12593.exists_maximum_upper_half_zero`,
  `Papers.arxiv_2307_12593.condC_nonneg_of_right_empty`,
  `Papers.arxiv_2307_12593.condC_nonpos_of_left_empty`: Theorem 4.
- `Papers.arxiv_2307_12593.isMaximumNonOverlappingCode_of_condC_eq_zero`: Corollary 4.

## Source correspondence

- `main.tex`:
  - Definition 9 (`lines 632–653`) —
    `deltaR`, `deltaL`, `pCoeff`, `condC`.
  - Proposition 11 (`lines 655–706`) —
    `card_upper_half_of_mul_eq_zero`.
  - Theorem 4 (`lines 708–791`) —
    `exists_maximum_upper_half_zero`, `condC_nonneg_of_right_empty`, `condC_nonpos_of_left_empty`.
  - Corollary 4 (`lines 796–810`) —
    `isMaximumNonOverlappingCode_of_condC_eq_zero`.

## Formalization Notes

None (in the proof of Theorem 4, `lines 774–775` and `783` print `m - 1 - i` as a typographical
slip for `m - i`, while the statement of Theorem 4 is exact).
-/

@[expose] public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def IsMaximalNonOverlappingCode
  isMaximalNonOverlappingCode_def isMaximalNonOverlappingCode_iff_forall_insert
  IsMaximumNonOverlappingCode isMaximumNonOverlappingCode_def
  isMaximumNonOverlappingCode_iff_card_eq isMaximumNonOverlappingCode_iff_card_eq_of_fintype
  nonOverlappingCodes mem_nonOverlappingCodes_iff maxNonOverlappingSize maxNonOverlappingSize_def
  card_le_maxNonOverlappingSize card_le_maxNonOverlappingSize_of_fintype
  exists_isMaximumNonOverlappingCode mapCodeEquiv card_mapCodeEquiv
  isNonOverlappingCode_mapCodeEquiv_iff wordConcat wordConcat_def mem_wordConcat_iff
  card_wordConcat_of_length_eq wordSetPow wordSetPow_zero wordSetPow_succ
  card_wordSetPow_of_length_eq)

section CoefficientsAndUpperHalf

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ k ∈ Finset.Icc a c, f k =
      (∑ k ∈ Finset.Icc a b, f k) + ∑ k ∈ Finset.Icc (b + 1) c, f k := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Icc_top_of_pos {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = (∑ k ∈ Finset.Icc a (b - 1), f k) + f b := by
  by_cases heq : a = b
  · subst heq
    have hemp : Finset.Icc a (a - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, zero_add]
    have hsing : Finset.Icc a a = {a} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hsing, Finset.sum_singleton]
  · have hI : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp; omega), add_comm]

private lemma sum_Icc_bot_of_le {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hI : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]

private lemma mul_sum_finset {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (c : R) (f : ι → R) : c * ∑ x ∈ s, f x = ∑ x ∈ s, c * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mul_add, ih]

private lemma sum_finset_mul {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R) (c : R) : (∑ x ∈ s, f x) * c = ∑ x ∈ s, f x * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_mul, ih]

private lemma sum_comm_finset {M : Type*} [AddCommMonoid M] {α₁ β₁ : Type*}
    (s : Finset α₁) (t : Finset β₁) (f : α₁ → β₁ → M) :
    (∑ x ∈ s, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]

private lemma sum_Icc_tri_comm {M : Type*} [AddCommMonoid M] (b : ℕ) (f : ℕ → ℕ → M) :
    (∑ m ∈ Finset.Icc 1 b, ∑ l ∈ Finset.Icc 1 m, f m l) =
      ∑ l ∈ Finset.Icc 1 b, ∑ m ∈ Finset.Icc l b, f m l := by
  induction b with
  | zero => simp
  | succ b ih =>
      have h1 : ∀ c : ℕ, Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
        intro c; ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsing : Finset.Icc (b + 1) (b + 1) = {b + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      have hterm : ∀ l ∈ Finset.Icc 1 b,
          (∑ m ∈ Finset.Icc l (b + 1), f m l) =
            (∑ m ∈ Finset.Icc l b, f m l) + f (b + 1) l := by
        intro l hl
        rcases Finset.mem_Icc.mp hl with ⟨hl1, hlb⟩
        exact sum_Icc_top_of_pos (fun m ↦ f m l) hl1 (by omega)
      conv_lhs => rw [h1 b, Finset.sum_insert (by simp), ih, h1 b, Finset.sum_insert (by simp)]
      conv_rhs => rw [h1 b, Finset.sum_insert (by simp), hsing, Finset.sum_singleton,
        Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      ac_rfl

omit [Fintype α] in
/-- Indicator `δ_{R,k}` equal to `1` if `L_k = ∅` and `0` otherwise (`Definition 9(i)`). -/
def deltaR (L : ℕ → Finset (List α)) (k : ℕ) : ℕ :=
  if L k = ∅ then 1 else 0

omit [Fintype α] in
/-- Indicator `δ_{L,k}` equal to `1` if `R_k = ∅` and `0` otherwise (`Definition 9(i)`). -/
def deltaL (R : ℕ → Finset (List α)) (k : ℕ) : ℕ :=
  if R k = ∅ then 1 else 0

omit [Fintype α] in
/-- Transition coefficients `p_{jk}` anchored at level `i` (`Definition 9(ii)`, `lines 644–646`). -/
def pCoeff (L R : ℕ → Finset (List α)) (i : ℕ) : ℕ → ℕ → ℕ
  | j, k =>
      if _ : k < j then
        (Finset.Icc k (j - 1)).attach.sum fun ⟨m, _⟩ ↦
          (deltaL R (i + m) * (R (j - m)).card + deltaR L (i + m) * (L (j - m)).card) *
            pCoeff L R i m k
      else if j = k then 1
      else 0
termination_by j _ => j
decreasing_by
  rcases Finset.mem_Icc.mp ‹_› with ⟨_, hmj⟩
  omega

omit [Fintype α] in
@[simp] lemma pCoeff_self (L R : ℕ → Finset (List α)) (i j : ℕ) :
    pCoeff L R i j j = 1 := by
  conv_lhs => unfold pCoeff
  simp

omit [Fintype α] in
lemma pCoeff_of_lt (L R : ℕ → Finset (List α)) (i : ℕ) {j k : ℕ} (hkj : k < j) :
    pCoeff L R i j k =
      ∑ m ∈ Finset.Icc k (j - 1),
        (deltaL R (i + m) * (R (j - m)).card + deltaR L (i + m) * (L (j - m)).card) *
          pCoeff L R i m k := by
  conv_lhs => unfold pCoeff
  rw [dite_eq_left_of_eq_true (eq_true hkj)]
  exact Finset.sum_attach (Finset.Icc k (j - 1)) fun m ↦
    (deltaL R (i + m) * (R (j - m)).card + deltaR L (i + m) * (L (j - m)).card) *
      pCoeff L R i m k

omit [Fintype α] in
/-- Optimality test value `c_i` (`Definition 9(iii)`, `lines 650–651`). -/
def condC (n : ℕ) (L R : ℕ → Finset (List α)) (i : ℕ) : ℤ :=
  (∑ j ∈ Finset.Icc 1 (n - 1 - i),
    ((deltaL R (i + j) * (R (n - i - j)).card + deltaR L (i + j) * (L (n - i - j)).card : ℕ) : ℤ) *
      (∑ l ∈ Finset.Icc 1 j,
        (pCoeff L R i j l : ℤ) * (((R l).card : ℤ) - ((L l).card : ℤ)))) +
  (((R (n - i)).card : ℤ) - ((L (n - i)).card : ℤ))

private lemma card_eq_delta_mul_sum_of_mul_eq_zero {n k : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hmul : (L k).card * (R k).card = 0) :
    (L k).card = deltaL R k * ((L k).card + (R k).card) ∧
    (R k).card = deltaR L k * ((L k).card + (R k).card) := by
  have hne := left_union_right_nonempty hLR hk1 hkn
  have hpos : 0 < (L k).card + (R k).card := by
    rw [← Finset.card_union_of_disjoint (disjoint_left_right hLR hk1 hkn)]
    exact Finset.card_pos.mpr hne
  rcases Nat.mul_eq_zero.mp hmul with hL0 | hR0
  · have hLe : L k = ∅ := Finset.card_eq_zero.mp hL0
    have hRe : R k ≠ ∅ := fun h ↦ by simp [hLe, h, Finset.card_empty] at hpos
    simp [deltaL, deltaR, hLe, hRe]
  · have hRe : R k = ∅ := Finset.card_eq_zero.mp hR0
    have hLe : L k ≠ ∅ := fun h ↦ by simp [h, hRe, Finset.card_empty] at hpos
    simp [deltaL, deltaR, hLe, hRe]

/-- Proposition 11 (`\label{lemma:upper_half_size}`, `lines 655–706`): when `n / 2 < i < n` and
`|L_{i+j}| |R_{i+j}| = 0` for all `1 ≤ j < n - i`, the sizes `|L_{i+j}|` and `|R_{i+j}|` are
determined linearly in terms of `|L_k| |R_{i+l-k}|` (`1 ≤ l ≤ k ≤ i`). -/
theorem card_upper_half_of_mul_eq_zero {n i : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hi_half : n < 2 * i) (hin : i < n)
    (hmul : ∀ j ∈ Finset.Icc 1 (n - 1 - i), (L (i + j)).card * (R (i + j)).card = 0) :
    ∀ j ∈ Finset.Icc 1 (n - 1 - i),
      (L (i + j)).card =
        deltaL R (i + j) * ∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc l i,
          pCoeff L R i j l * (L k).card * (R (i + l - k)).card ∧
      (R (i + j)).card =
        deltaR L (i + j) * ∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc l i,
          pCoeff L R i j l * (L k).card * (R (i + l - k)).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      have hij_lo : 2 ≤ i + j := by omega
      have hij_hi : i + j ≤ n - 1 := by omega
      obtain ⟨hL_delta, hR_delta⟩ :=
        card_eq_delta_mul_sum_of_mul_eq_zero hLR (by omega) hij_hi (hmul j hj)
      have hunion_card : (L (i + j)).card + (R (i + j)).card =
          ∑ k ∈ Finset.Icc 1 (i + j - 1), (L k).card * (R (i + j - k)).card := by
        have hamb := card_fimmelAmbient_of_lt (L := L) (R := R) hij_lo
          ⟨hLR.2.1.1, hLR.2.1.2.1, hLR.2.1.2.2.1, hLR.2.1.2.2.2⟩
          (fun k hk ↦ by
            rcases Finset.mem_Icc.mp hk with ⟨hk2, hkij⟩
            exact hLR.2.2 k (Finset.mem_Icc.mpr ⟨hk2, by omega⟩))
        simp only [fimmelAmbient_def, show i + j ≠ 1 by omega, ↓reduceIte] at hamb
        rw [← Finset.card_union_of_disjoint
              (hLR.2.2 (i + j) (Finset.mem_Icc.mpr ⟨hij_lo, hij_hi⟩)).2,
          (hLR.2.2 (i + j) (Finset.mem_Icc.mpr ⟨hij_lo, hij_hi⟩)).1, hamb]
      have hj_le_i : j ≤ i := by omega
      have hsplit1 : ∑ k ∈ Finset.Icc 1 (i + j - 1), (L k).card * (R (i + j - k)).card =
          (∑ k ∈ Finset.Icc 1 i, (L k).card * (R (i + j - k)).card) +
          (∑ k ∈ Finset.Icc (i + 1) (i + j - 1), (L k).card * (R (i + j - k)).card) :=
        sum_Icc_split _ (by omega) (by omega)
      have hsplit2 : ∑ k ∈ Finset.Icc 1 i, (L k).card * (R (i + j - k)).card =
          (∑ k ∈ Finset.Icc 1 (j - 1), (L k).card * (R (i + j - k)).card) +
          (∑ k ∈ Finset.Icc j i, (L k).card * (R (i + j - k)).card) := by
        rcases eq_or_lt_of_le hj1 with rfl | hj_gt1
        · simp
        · have hs := sum_Icc_split (fun k ↦ (L k).card * (R (i + j - k)).card)
            (by omega : 1 ≤ j - 1) (by omega : j - 1 ≤ i)
          rwa [Nat.sub_add_cancel hj1] at hs
      have hreflect : ∑ k ∈ Finset.Icc 1 (j - 1), (L k).card * (R (i + j - k)).card =
          ∑ k ∈ Finset.Icc (i + 1) (i + j - 1), (R k).card * (L (i + j - k)).card := by
        refine Finset.sum_bij (fun k _ ↦ i + j - k)
          (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
        · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rcases Finset.mem_Icc.mp hk₁ with ⟨_, hkj₁⟩
          rcases Finset.mem_Icc.mp hk₂ with ⟨_, hkj₂⟩
          omega
        · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
          exact ⟨i + j - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
          rw [Nat.mul_comm, show i + j - (i + j - k) = k by omega]
      have hmid_sum : ∑ k ∈ Finset.Icc j i, (L k).card * (R (i + j - k)).card =
          ∑ k ∈ Finset.Icc j i, pCoeff L R i j j * (L k).card * (R (i + j - k)).card := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      have htail_sum :
          (∑ k ∈ Finset.Icc (i + 1) (i + j - 1), (R k).card * (L (i + j - k)).card) +
          (∑ k ∈ Finset.Icc (i + 1) (i + j - 1), (L k).card * (R (i + j - k)).card) =
          ∑ l ∈ Finset.Icc 1 (j - 1), ∑ k ∈ Finset.Icc l i,
            pCoeff L R i j l * (L k).card * (R (i + l - k)).card := by
        rw [← Finset.sum_add_distrib]
        have hshift :
            ∑ k ∈ Finset.Icc (i + 1) (i + j - 1),
              ((R k).card * (L (i + j - k)).card + (L k).card * (R (i + j - k)).card) =
            ∑ m ∈ Finset.Icc 1 (j - 1),
              ((R (i + m)).card * (L (j - m)).card + (L (i + m)).card * (R (j - m)).card) := by
          refine Finset.sum_bij (fun k _ ↦ k - i)
            (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_)
          · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · rcases Finset.mem_Icc.mp hk₁ with ⟨hk1, _⟩
            rcases Finset.mem_Icc.mp hk₂ with ⟨hk2, _⟩
            omega
          · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmj⟩
            exact ⟨i + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
            rw [show i + (k - i) = k by omega, show j - (k - i) = i + j - k by omega]
        rw [hshift]
        have hsub_ih :
            ∑ m ∈ Finset.Icc 1 (j - 1),
              ((R (i + m)).card * (L (j - m)).card + (L (i + m)).card * (R (j - m)).card) =
            ∑ m ∈ Finset.Icc 1 (j - 1), ∑ l ∈ Finset.Icc 1 m,
              (deltaL R (i + m) * (R (j - m)).card + deltaR L (i + m) * (L (j - m)).card) *
                (∑ k ∈ Finset.Icc l i, pCoeff L R i m l * (L k).card * (R (i + l - k)).card) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmj⟩
          obtain ⟨hLm_ih, hRm_ih⟩ := ih m (by omega) (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
          rw [hLm_ih, hRm_ih, mul_sum_finset, sum_finset_mul, mul_sum_finset, sum_finset_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hsub_ih, sum_Icc_tri_comm]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rcases Finset.mem_Icc.mp hl with ⟨hl1, hlj⟩
        rw [pCoeff_of_lt L R i (by omega)]
        have hinner :
            (∑ m ∈ Finset.Icc l (j - 1),
              (deltaL R (i + m) * (R (j - m)).card + deltaR L (i + m) * (L (j - m)).card) *
                ∑ k ∈ Finset.Icc l i, pCoeff L R i m l * (L k).card * (R (i + l - k)).card) =
            ∑ m ∈ Finset.Icc l (j - 1), ∑ k ∈ Finset.Icc l i,
              (deltaL R (i + m) * (R (j - m)).card + deltaR L (i + m) * (L (j - m)).card) *
                pCoeff L R i m l * (L k).card * (R (i + l - k)).card := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_sum_finset]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have houter :
            (∑ k ∈ Finset.Icc l i,
              (∑ m ∈ Finset.Icc l (j - 1),
                (deltaL R (i + m) * (R (j - m)).card + deltaR L (i + m) * (L (j - m)).card) *
                  pCoeff L R i m l) * (L k).card * (R (i + l - k)).card) =
            ∑ k ∈ Finset.Icc l i, ∑ m ∈ Finset.Icc l (j - 1),
              (deltaL R (i + m) * (R (j - m)).card + deltaR L (i + m) * (L (j - m)).card) *
                pCoeff L R i m l * (L k).card * (R (i + l - k)).card := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_finset_mul, sum_finset_mul]
        rw [hinner, houter, sum_comm_finset]
      have htotal : (L (i + j)).card + (R (i + j)).card =
          ∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc l i,
            pCoeff L R i j l * (L k).card * (R (i + l - k)).card := by
        rw [hunion_card, hsplit1, hsplit2, hreflect, hmid_sum]
        have hrearr :
            (∑ k ∈ Finset.Icc (i + 1) (i + j - 1), (R k).card * (L (i + j - k)).card) +
            (∑ k ∈ Finset.Icc j i, pCoeff L R i j j * (L k).card * (R (i + j - k)).card) +
            (∑ k ∈ Finset.Icc (i + 1) (i + j - 1), (L k).card * (R (i + j - k)).card) =
            ((∑ k ∈ Finset.Icc (i + 1) (i + j - 1), (R k).card * (L (i + j - k)).card) +
             (∑ k ∈ Finset.Icc (i + 1) (i + j - 1), (L k).card * (R (i + j - k)).card)) +
            (∑ k ∈ Finset.Icc j i, pCoeff L R i j j * (L k).card * (R (i + j - k)).card) := by ring
        rw [hrearr, htail_sum, sum_Icc_top_of_pos _ (le_refl 1) hj1]
      rw [htotal] at hL_delta hR_delta
      exact ⟨hL_delta, hR_delta⟩

private lemma card_fimmelCode_expand {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hm_half : n < 2 * m) (hmn : m ≤ n - 1)
    (hmul : ∀ j ∈ Finset.Icc 1 (n - 1 - m), (L (m + j)).card * (R (m + j)).card = 0) :
    (fimmelCode n L R).card =
      (∑ j ∈ Finset.Icc 1 (n - 1 - m),
        (deltaL R (m + j) * (R (n - m - j)).card + deltaR L (m + j) * (L (n - m - j)).card) *
          (∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc l m,
            pCoeff L R m j l * (L k).card * (R (m + l - k)).card)) +
      ∑ k ∈ Finset.Icc (n - m) m, (L k).card * (R (n - k)).card := by
  have hn3 := hLR.1
  rw [card_fimmelCode hLR]
  have hsplit1 : ∑ k ∈ Finset.Icc 1 (n - 1), (L k).card * (R (n - k)).card =
      (∑ k ∈ Finset.Icc 1 m, (L k).card * (R (n - k)).card) +
      (∑ k ∈ Finset.Icc (m + 1) (n - 1), (L k).card * (R (n - k)).card) :=
    sum_Icc_split _ (by omega) hmn
  have hsplit2 : ∑ k ∈ Finset.Icc 1 m, (L k).card * (R (n - k)).card =
      (∑ k ∈ Finset.Icc 1 (n - m - 1), (L k).card * (R (n - k)).card) +
      (∑ k ∈ Finset.Icc (n - m) m, (L k).card * (R (n - k)).card) := by
    by_cases hnm1 : n - m = 1
    · rw [hnm1]; simp
    · have hs := sum_Icc_split (fun k ↦ (L k).card * (R (n - k)).card)
        (by omega : 1 ≤ n - m - 1) (by omega : n - m - 1 ≤ m)
      rwa [Nat.sub_add_cancel (show 1 ≤ n - m by omega)] at hs
  have hreflect : ∑ k ∈ Finset.Icc 1 (n - m - 1), (L k).card * (R (n - k)).card =
      ∑ k ∈ Finset.Icc (m + 1) (n - 1), (R k).card * (L (n - k)).card := by
    refine Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_Icc.mp hk₁ with ⟨_, hkm₁⟩
      rcases Finset.mem_Icc.mp hk₂ with ⟨_, hkm₂⟩
      omega
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      rw [Nat.mul_comm, show n - (n - k) = k by omega]
  have hshift :
      (∑ k ∈ Finset.Icc (m + 1) (n - 1), (L k).card * (R (n - k)).card) +
      (∑ k ∈ Finset.Icc (m + 1) (n - 1), (R k).card * (L (n - k)).card) =
      ∑ j ∈ Finset.Icc 1 (n - 1 - m),
        ((L (m + j)).card * (R (n - m - j)).card + (R (m + j)).card * (L (n - m - j)).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun k _ ↦ k - m)
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_Icc.mp hk₁ with ⟨hk1, _⟩
      rcases Finset.mem_Icc.mp hk₂ with ⟨hk2, _⟩
      omega
    · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      exact ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      rw [show m + (k - m) = k by omega, show n - m - (k - m) = n - k by omega]
  rw [hsplit1, hsplit2, hreflect]
  have hrearr :
      ((∑ k ∈ Finset.Icc (m + 1) (n - 1), (R k).card * (L (n - k)).card) +
       (∑ k ∈ Finset.Icc (n - m) m, (L k).card * (R (n - k)).card)) +
      (∑ k ∈ Finset.Icc (m + 1) (n - 1), (L k).card * (R (n - k)).card) =
      ((∑ k ∈ Finset.Icc (m + 1) (n - 1), (L k).card * (R (n - k)).card) +
       (∑ k ∈ Finset.Icc (m + 1) (n - 1), (R k).card * (L (n - k)).card)) +
      (∑ k ∈ Finset.Icc (n - m) m, (L k).card * (R (n - k)).card) := by ring
  rw [hrearr, hshift]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hLj, hRj⟩ := card_upper_half_of_mul_eq_zero hLR hm_half (by omega) hmul j hj
  rw [hLj, hRj]
  ring

private lemma card_fimmelCode_sub_of_eq_lt {n m : ℕ} {L R L' R' : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hLR' : IsFimmelPartitionSeq n L' R')
    (hm_half : n < 2 * m) (hmn : m ≤ n - 1)
    (hprev : ∀ k ∈ Finset.Icc 1 (m - 1), L' k = L k ∧ R' k = R k)
    (habove : ∀ j ∈ Finset.Icc 1 (n - 1 - m),
      (L (m + j)).card * (R (m + j)).card = 0 ∧
      deltaL R' (m + j) = deltaL R (m + j) ∧
      deltaR L' (m + j) = deltaR L (m + j)) :
    (∀ j ∈ Finset.Icc 1 (n - 1 - m), (L' (m + j)).card * (R' (m + j)).card = 0) ∧
    ((fimmelCode n L' R').card : ℤ) - (fimmelCode n L R).card =
      (((L' m).card : ℤ) - (L m).card) * condC n L R m := by
  have hn3 := hLR.1
  have hmul' : ∀ j ∈ Finset.Icc 1 (n - 1 - m), (L' (m + j)).card * (R' (m + j)).card = 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    obtain ⟨hmul0, hdL, hdR⟩ := habove j hj
    have hne := left_union_right_nonempty hLR (k := m + j) (by omega) (by omega)
    have hpos : 0 < (L (m + j)).card + (R (m + j)).card := by
      rw [← Finset.card_union_of_disjoint (disjoint_left_right hLR (by omega) (by omega))]
      exact Finset.card_pos.mpr hne
    rcases Nat.mul_eq_zero.mp hmul0 with hL0 | hR0
    · have hLe : L (m + j) = ∅ := Finset.card_eq_zero.mp hL0
      have hdR1 : deltaR L' (m + j) = 1 := by rw [hdR]; simp [deltaR, hLe]
      have hL'e : L' (m + j) = ∅ := by
        simp only [deltaR] at hdR1; split_ifs at hdR1 with h; exact h
      simp [hL'e]
    · have hRe : R (m + j) = ∅ := Finset.card_eq_zero.mp hR0
      have hdL1 : deltaL R' (m + j) = 1 := by rw [hdL]; simp [deltaL, hRe]
      have hR'e : R' (m + j) = ∅ := by
        simp only [deltaL] at hdL1; split_ifs at hdL1 with h; exact h
      simp [hR'e]
  have hp_eq : ∀ j ≤ n - 1 - m, ∀ l, 1 ≤ l → pCoeff L' R' m j l = pCoeff L R m j l := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        intro hj_hi l hl1
        by_cases hlj : l < j
        · rw [pCoeff_of_lt L' R' m hlj, pCoeff_of_lt L R m hlj]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rcases Finset.mem_Icc.mp hr with ⟨hlr, hrj⟩
          rw [ih r (by omega) (by omega) l hl1]
          obtain ⟨_, hdL, hdR⟩ := habove r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hjr : j - r ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [hdL, hdR, (hprev (j - r) hjr).1, (hprev (j - r) hjr).2]
        · by_cases hjeq : j = l
          · subst hjeq; simp
          · unfold pCoeff; simp [hlj, hjeq]
  have hsum_m : ((L' m).card : ℤ) + (R' m).card = (L m).card + (R m).card := by
    have hm_lo : 2 ≤ m := by omega
    have hamb_eq : fimmelAmbient L' R' m = fimmelAmbient L R m := by
      simp only [fimmelAmbient_def, show m ≠ 1 by omega, ↓reduceIte]
      refine Finset.biUnion_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      rw [(hprev j (Finset.mem_Icc.mpr ⟨hj1, hjm⟩)).1,
        (hprev (m - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
    have h1 : (L' m).card + (R' m).card = (fimmelAmbient L' R' m).card := by
      rw [← Finset.card_union_of_disjoint (hLR'.2.2 m (Finset.mem_Icc.mpr ⟨hm_lo, hmn⟩)).2,
        (hLR'.2.2 m (Finset.mem_Icc.mpr ⟨hm_lo, hmn⟩)).1]
      simp [fimmelAmbient_def, show m ≠ 1 by omega]
    have h2 : (L m).card + (R m).card = (fimmelAmbient L R m).card := by
      rw [← Finset.card_union_of_disjoint (hLR.2.2 m (Finset.mem_Icc.mpr ⟨hm_lo, hmn⟩)).2,
        (hLR.2.2 m (Finset.mem_Icc.mpr ⟨hm_lo, hmn⟩)).1]
      simp [fimmelAmbient_def, show m ≠ 1 by omega]
    exact_mod_cast h1.trans (hamb_eq ▸ h2.symm)
  have hR_diff : ((R' m).card : ℤ) - (R m).card = -(((L' m).card : ℤ) - (L m).card) := by
    linarith
  have hexp := card_fimmelCode_expand hLR hm_half hmn (fun j hj ↦ (habove j hj).1)
  have hexp' := card_fimmelCode_expand hLR' hm_half hmn hmul'
  refine ⟨hmul', ?_⟩
  rw [hexp', hexp, condC]
  push_cast
  have hpart1 :
      (∑ j ∈ Finset.Icc 1 (n - 1 - m),
        ((deltaL R' (m + j) : ℤ) * (R' (n - m - j)).card +
         (deltaR L' (m + j) : ℤ) * (L' (n - m - j)).card) *
        ∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc l m,
          (pCoeff L' R' m j l : ℤ) * (L' k).card * (R' (m + l - k)).card) -
      (∑ j ∈ Finset.Icc 1 (n - 1 - m),
        ((deltaL R (m + j) : ℤ) * (R (n - m - j)).card +
         (deltaR L (m + j) : ℤ) * (L (n - m - j)).card) *
        ∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc l m,
          (pCoeff L R m j l : ℤ) * (L k).card * (R (m + l - k)).card) =
      (((L' m).card : ℤ) - (L m).card) *
        ∑ j ∈ Finset.Icc 1 (n - 1 - m),
          ((deltaL R (m + j) : ℤ) * (R (n - m - j)).card +
           (deltaR L (m + j) : ℤ) * (L (n - m - j)).card) *
          ∑ l ∈ Finset.Icc 1 j, (pCoeff L R m j l : ℤ) * (((R l).card : ℤ) - ((L l).card : ℤ)) := by
    rw [← Finset.sum_sub_distrib, mul_sum_finset]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    obtain ⟨_, hdL, hdR⟩ := habove j hj
    have hnmj : n - m - j ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hdL, hdR, (hprev (n - m - j) hnmj).1, (hprev (n - m - j) hnmj).2,
      ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (((L' m).card : ℤ) - (L m).card),
      mul_assoc]
    congr 1
    rw [mul_sum_finset]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlj⟩
    rw [hp_eq j hjn l hl1, ← Finset.sum_sub_distrib]
    have hlm : l < m := by omega
    have hl_mem : l ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨hl1, by omega⟩
    rw [sum_Icc_top_of_pos _ hl1 (by omega : l ≤ m)]
    have hinner_eq :
        ∑ k ∈ Finset.Icc l (m - 1),
          ((pCoeff L R m j l : ℤ) * (L' k).card * (R' (m + l - k)).card -
           (pCoeff L R m j l : ℤ) * (L k).card * (R (m + l - k)).card) =
        (pCoeff L R m j l : ℤ) * (L l).card * ((R' m).card - (R m).card) := by
      rw [sum_Icc_bot_of_le _ (by omega : l ≤ m - 1)]
      have hrest0 :
          ∑ k ∈ Finset.Icc (l + 1) (m - 1),
            ((pCoeff L R m j l : ℤ) * (L' k).card * (R' (m + l - k)).card -
             (pCoeff L R m j l : ℤ) * (L k).card * (R (m + l - k)).card) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨hkl, hkm⟩
        have hk_mem : k ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, hkm⟩
        have hmlk_mem : m + l - k ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [(hprev k hk_mem).1, (hprev (m + l - k) hmlk_mem).2, sub_self]
      rw [hrest0, add_zero, show m + l - l = m by omega, (hprev l hl_mem).1]
      ring
    rw [hinner_eq, show m + l - m = l by omega, (hprev l hl_mem).2, hR_diff]
    ring
  have hpart2 :
      (∑ k ∈ Finset.Icc (n - m) m, ((L' k).card : ℤ) * (R' (n - k)).card) -
      (∑ k ∈ Finset.Icc (n - m) m, ((L k).card : ℤ) * (R (n - k)).card) =
      (((L' m).card : ℤ) - (L m).card) * (((R (n - m)).card : ℤ) - (L (n - m)).card) := by
    rw [← Finset.sum_sub_distrib,
      sum_Icc_top_of_pos _ (by omega : 1 ≤ n - m) (by omega : n - m ≤ m),
      sum_Icc_bot_of_le _ (by omega : n - m ≤ m - 1)]
    have hmid0 :
        ∑ k ∈ Finset.Icc (n - m + 1) (m - 1),
          (((L' k).card : ℤ) * (R' (n - k)).card - ((L k).card : ℤ) * (R (n - k)).card) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      have hk_mem : k ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, hkm⟩
      have hnk_mem : n - k ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [(hprev k hk_mem).1, (hprev (n - k) hnk_mem).2, sub_self]
    have hnm_mem : n - m ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hRm_eq : ((R' m).card : ℤ) = (R m).card - (((L' m).card : ℤ) - (L m).card) := by
      linarith
    rw [hmid0, add_zero, show n - (n - m) = m by omega,
      (hprev (n - m) hnm_mem).1, (hprev (n - m) hnm_mem).2, hRm_eq]
    ring
  have hcast_sum : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      ((∑ x ∈ s, f x : ℕ) : ℤ) = ∑ x ∈ s, (f x : ℤ) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [hcast_sum, Nat.cast_mul, Nat.cast_add, mul_add]
  linarith

private def buildOrientedAbove (L R : ℕ → Finset (List α)) (m : ℕ)
    (Lm Rm : Finset (List α)) (goLeft : ℕ → Bool) : ℕ → Finset (List α) × Finset (List α)
  | 0 => if 0 < m then (L 0, R 0) else if 0 = m then (Lm, Rm) else (∅, ∅)
  | k + 1 =>
      if k + 1 < m then (L (k + 1), R (k + 1))
      else if k + 1 = m then (Lm, Rm)
      else
        let amb : Finset (List α) :=
          if k = 0 then List.wordsOfLength α 1
          else (Finset.Icc 1 k).attach.biUnion fun ⟨j, hj⟩ ↦
            have : j < k + 1 := by simp only [Finset.mem_Icc] at hj; omega
            have : k + 1 - j < k + 1 := by simp only [Finset.mem_Icc] at hj; omega
            wordConcat (buildOrientedAbove L R m Lm Rm goLeft j).1
              (buildOrientedAbove L R m Lm Rm goLeft (k + 1 - j)).2
        if goLeft (k + 1) then (amb, ∅) else (∅, amb)

private lemma buildOrientedAbove_eq (L R : ℕ → Finset (List α)) (m : ℕ)
    (Lm Rm : Finset (List α)) (goLeft : ℕ → Bool) (k : ℕ) :
    buildOrientedAbove L R m Lm Rm goLeft k =
      if k < m then (L k, R k)
      else if k = m then (Lm, Rm)
      else
        let amb := fimmelAmbient
          (fun j ↦ (buildOrientedAbove L R m Lm Rm goLeft j).1)
          (fun j ↦ (buildOrientedAbove L R m Lm Rm goLeft j).2) k
        if goLeft k then (amb, ∅) else (∅, amb) := by
  cases k with
  | zero => simp [buildOrientedAbove, fimmelAmbient_def]
  | succ k =>
      simp only [buildOrientedAbove, fimmelAmbient_def, Nat.add_sub_cancel]
      by_cases h0 : k = 0
      · subst h0; simp
      · have hne1 : k + 1 ≠ 1 := by omega
        simp only [h0, hne1, ↓reduceIte]
        have hamb : ((Finset.Icc 1 k).attach.biUnion fun ⟨j, hj⟩ ↦
            have : j < k + 1 := by simp only [Finset.mem_Icc] at hj; omega
            have : k + 1 - j < k + 1 := by simp only [Finset.mem_Icc] at hj; omega
            wordConcat (buildOrientedAbove L R m Lm Rm goLeft j).1
              (buildOrientedAbove L R m Lm Rm goLeft (k + 1 - j)).2) =
            (Finset.Icc 1 k).biUnion fun j ↦
              wordConcat (buildOrientedAbove L R m Lm Rm goLeft j).1
                (buildOrientedAbove L R m Lm Rm goLeft (k + 1 - j)).2 := by
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, exists_prop]
        rw [hamb]

private lemma buildOrientedAbove_spec {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hm2 : 2 ≤ m) (hmn : m ≤ n - 1)
    {Lm Rm : Finset (List α)}
    (hm_part : Lm ∪ Rm = fimmelAmbient L R m ∧ Disjoint Lm Rm)
    (goLeft : ℕ → Bool) :
    let L' := fun k ↦ (buildOrientedAbove L R m Lm Rm goLeft k).1
    let R' := fun k ↦ (buildOrientedAbove L R m Lm Rm goLeft k).2
    IsFimmelPartitionSeq n L' R' ∧
    (∀ k < m, L' k = L k ∧ R' k = R k) ∧
    (L' m = Lm ∧ R' m = Rm) ∧
    (∀ k ∈ Finset.Icc (m + 1) (n - 1),
      deltaL R' k = (if goLeft k then 1 else 0) ∧
      deltaR L' k = (if goLeft k then 0 else 1)) := by
  have hn3 := hLR.1
  let L' := fun k ↦ (buildOrientedAbove L R m Lm Rm goLeft k).1
  let R' := fun k ↦ (buildOrientedAbove L R m Lm Rm goLeft k).2
  have hlt_eq : ∀ k < m, L' k = L k ∧ R' k = R k := by
    intro k hk
    dsimp only [L', R']
    rw [buildOrientedAbove_eq, ite_eq_left hk]
    exact ⟨rfl, rfl⟩
  have hm_eq : L' m = Lm ∧ R' m = Rm := by
    dsimp only [L', R']
    rw [buildOrientedAbove_eq, ite_eq_right (Nat.lt_irrefl m), ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  have hgt_eq : ∀ k > m,
      L' k = (if goLeft k then fimmelAmbient L' R' k else ∅) ∧
      R' k = (if goLeft k then ∅ else fimmelAmbient L' R' k) := by
    intro k hk
    dsimp only [L', R']
    rw [buildOrientedAbove_eq, ite_eq_right (by omega : ¬ k < m),
      ite_eq_right (by omega : k ≠ m)]
    by_cases hg : goLeft k = true <;> simp [hg]
  have hLR' : IsFimmelPartitionSeq n L' R' := by
    refine ⟨hn3, ?_, ?_⟩
    · have h1 := hlt_eq 1 (by omega)
      rw [h1.1, h1.2]
      exact hLR.2.1
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
      rcases lt_trichotomy k m with hlt | heq | hgt
      · have hk_eq := hlt_eq k hlt
        rw [hk_eq.1, hk_eq.2]
        have hbi : (Finset.Icc 1 (k - 1)).biUnion (fun j ↦ wordConcat (L' j) (R' (k - j))) =
            (Finset.Icc 1 (k - 1)).biUnion (fun j ↦ wordConcat (L j) (R (k - j))) := by
          refine Finset.biUnion_congr rfl fun j hj ↦ ?_
          rcases Finset.mem_Icc.mp hj with ⟨_, hjk⟩
          rw [(hlt_eq j (by omega)).1, (hlt_eq (k - j) (by omega)).2]
        rw [hbi]
        exact hLR.2.2 k hk
      · subst heq
        rw [hm_eq.1, hm_eq.2]
        have hbi : (Finset.Icc 1 (k - 1)).biUnion (fun j ↦ wordConcat (L' j) (R' (k - j))) =
            fimmelAmbient L R k := by
          simp only [fimmelAmbient_def, show k ≠ 1 by omega, ↓reduceIte]
          refine Finset.biUnion_congr rfl fun j hj ↦ ?_
          rcases Finset.mem_Icc.mp hj with ⟨_, hjk⟩
          rw [(hlt_eq j (by omega)).1, (hlt_eq (k - j) (by omega)).2]
        rw [hbi]
        exact hm_part
      · obtain ⟨hLk, hRk⟩ := hgt_eq k hgt
        rw [hLk, hRk]
        by_cases hg : goLeft k = true
        · simp [hg, fimmelAmbient_def, show k ≠ 1 by omega]
        · simp [hg, fimmelAmbient_def, show k ≠ 1 by omega]
  refine ⟨hLR', hlt_eq, hm_eq, fun k hk ↦ ?_⟩
  rcases Finset.mem_Icc.mp hk with ⟨hkm, hkn⟩
  obtain ⟨hLk, hRk⟩ := hgt_eq k (by omega)
  have hamb_ne : fimmelAmbient L' R' k ≠ ∅ := by
    have hne := left_union_right_nonempty hLR' (k := k) (by omega) hkn
    rw [(hLR'.2.2 k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)).1] at hne
    simpa [fimmelAmbient_def, show k ≠ 1 by omega] using Finset.nonempty_iff_ne_empty.mp hne
  change deltaL R' k = (if goLeft k then 1 else 0) ∧
    deltaR L' k = (if goLeft k then 0 else 1)
  simp only [deltaL, deltaR, hLk, hRk]
  cases hg : goLeft k
  · simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff]
    exact ⟨fun h ↦ absurd h hamb_ne, trivial⟩
  · simp only [↓reduceIte, ite_eq_right_iff]
    exact ⟨trivial, fun h ↦ absurd h hamb_ne⟩

/-- Theorem 4 (`\label{theorem:maximum}`, Part 1, `lines 708–791`): over any finite alphabet `α`
with `2 ≤ Fintype.card α` and length `3 ≤ n`, there exists a maximum non-overlapping code
`C = fimmelCode n L R` satisfying `|L_i| |R_i| = 0` for all `i > n / 2`. -/
theorem exists_maximum_upper_half_zero {n : ℕ} (hq : 2 ≤ Fintype.card α) (hn : 3 ≤ n) :
    ∃ L R : ℕ → Finset (List α),
      IsFimmelPartitionSeq n L R ∧
      IsMaximumNonOverlappingCode n (fimmelCode n L R) ∧
      ∀ i ∈ Finset.Icc 1 (n - 1), n < 2 * i → (L i).card * (R i).card = 0 := by
  let upperIdx := (Finset.Icc 1 (n - 1)).filter (fun i ↦ n < 2 * i)
  suffices h : ∀ d : ℕ, ∀ L R : ℕ → Finset (List α),
      IsFimmelPartitionSeq n L R →
      IsMaximumNonOverlappingCode n (fimmelCode n L R) →
      (upperIdx.filter (fun i ↦ (L i).card * (R i).card ≠ 0)).card ≤ d →
      ∃ L' R' : ℕ → Finset (List α),
        IsFimmelPartitionSeq n L' R' ∧
        IsMaximumNonOverlappingCode n (fimmelCode n L' R') ∧
        ∀ i ∈ Finset.Icc 1 (n - 1), n < 2 * i → (L' i).card * (R' i).card = 0 by
    have e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    obtain ⟨C₀, hC₀max⟩ := exists_isMaximumNonOverlappingCode (Fintype.card α) n
    let C := mapCodeEquiv e.symm C₀
    have hCno : IsNonOverlappingCode n C :=
      (isNonOverlappingCode_mapCodeEquiv_iff e.symm).mpr hC₀max.1
    have hCmax : IsMaximumNonOverlappingCode n C := by
      refine ⟨hCno, fun Y hY ↦ ?_⟩
      have hle := hC₀max.2 (mapCodeEquiv e Y) ((isNonOverlappingCode_mapCodeEquiv_iff e).mpr hY)
      rw [card_mapCodeEquiv] at hle
      simpa [C, card_mapCodeEquiv] using hle
    obtain ⟨L, R, hLR, hCeq⟩ := IsMaximalNonOverlappingCode.inFimmelClass hn hq hCmax.isMaximal
    rw [← hCeq] at hCmax
    exact h upperIdx.card L R hLR hCmax (Finset.card_filter_le _ _)
  intro d
  induction d with
  | zero =>
      intro L R hLR hmax hd
      refine ⟨L, R, hLR, hmax, fun i hi hhalf ↦ ?_⟩
      by_contra hne
      have hmem : i ∈ upperIdx.filter (fun j ↦ (L j).card * (R j).card ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi, hhalf⟩, hne⟩
      have hpos : 0 < (upperIdx.filter (fun j ↦ (L j).card * (R j).card ≠ 0)).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
  | succ d ih =>
      intro L R hLR hmax hd
      let bad := upperIdx.filter (fun i ↦ (L i).card * (R i).card ≠ 0)
      by_cases hbad_empty : bad = ∅
      · have hzero_le : (upperIdx.filter (fun i ↦ (L i).card * (R i).card ≠ 0)).card ≤ d := by
          change bad.card ≤ d
          rw [hbad_empty, Finset.card_empty]
          exact Nat.zero_le d
        exact ih L R hLR hmax hzero_le
      · have hbad_ne : bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad_empty
        let m := bad.max' hbad_ne
        have hm_mem : m ∈ bad := Finset.max'_mem bad hbad_ne
        rcases Finset.mem_filter.mp hm_mem with ⟨hm_up, hm_nz⟩
        rcases Finset.mem_filter.mp hm_up with ⟨hm_icc, hm_half⟩
        rcases Finset.mem_Icc.mp hm_icc with ⟨_, hmn⟩
        have hm2 : 2 ≤ m := by omega
        have habove0 : ∀ j ∈ Finset.Icc 1 (n - 1 - m), (L (m + j)).card * (R (m + j)).card = 0 := by
          intro j hj
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
          by_contra hmj_nz
          have hmj_bad : m + j ∈ bad := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, hmj_nz⟩
          have hle := Finset.le_max' bad (m + j) hmj_bad
          omega
        let amb := fimmelAmbient L R m
        have hamb_eq : L m ∪ R m = amb := by
          simpa [amb, fimmelAmbient_def, show m ≠ 1 by omega] using
            (hLR.2.2 m (Finset.mem_Icc.mpr ⟨hm2, hmn⟩)).1
        have hamb_card : (L m).card + (R m).card = amb.card := by
          rw [← Finset.card_union_of_disjoint
            (hLR.2.2 m (Finset.mem_Icc.mpr ⟨hm2, hmn⟩)).2, hamb_eq]
        have hLm_pos : 0 < (L m).card := (Nat.mul_ne_zero_iff.mp hm_nz).1 |> Nat.pos_of_ne_zero
        have hRm_pos : 0 < (R m).card := (Nat.mul_ne_zero_iff.mp hm_nz).2 |> Nat.pos_of_ne_zero
        let cm := condC n L R m
        let Lm := if cm ≤ 0 then ∅ else amb
        let Rm := if cm ≤ 0 then amb else ∅
        have hm_part : Lm ∪ Rm = amb ∧ Disjoint Lm Rm := by
          by_cases hcm : cm ≤ 0 <;> simp [Lm, Rm, hcm]
        let goLeft := fun k ↦ decide (R k = ∅)
        obtain ⟨hLR', hlt_eq, hm_eq, horient⟩ :=
          buildOrientedAbove_spec hLR hm2 hmn hm_part goLeft
        set L' := fun k ↦ (buildOrientedAbove L R m Lm Rm goLeft k).1
        set R' := fun k ↦ (buildOrientedAbove L R m Lm Rm goLeft k).2
        have habove' : ∀ j ∈ Finset.Icc 1 (n - 1 - m),
            (L (m + j)).card * (R (m + j)).card = 0 ∧
            deltaL R' (m + j) = deltaL R (m + j) ∧
            deltaR L' (m + j) = deltaR L (m + j) := by
          intro j hj
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
          have hor := horient (m + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hne := left_union_right_nonempty hLR (k := m + j) (by omega) (by omega)
          have hpos : 0 < (L (m + j)).card + (R (m + j)).card := by
            rw [← Finset.card_union_of_disjoint (disjoint_left_right hLR (by omega) (by omega))]
            exact Finset.card_pos.mpr hne
          refine ⟨habove0 j hj, ?_, ?_⟩
          · rw [hor.1]; simp only [goLeft, deltaL]
            by_cases hR0 : R (m + j) = ∅ <;> simp [hR0]
          · rw [hor.2]; simp only [goLeft, deltaR]
            rcases Nat.mul_eq_zero.mp (habove0 j hj) with hL0 | hR0
            · have hLe : L (m + j) = ∅ := Finset.card_eq_zero.mp hL0
              have hRne : R (m + j) ≠ ∅ := fun h ↦ by
                simp [hLe, h, Finset.card_empty] at hpos
              simp [hLe, hRne]
            · have hRe : R (m + j) = ∅ := Finset.card_eq_zero.mp hR0
              have hLne : L (m + j) ≠ ∅ := fun h ↦ by
                simp [hRe, h, Finset.card_empty] at hpos
              simp [hRe, hLne]
        obtain ⟨hmul', hdiff⟩ := card_fimmelCode_sub_of_eq_lt hLR hLR' hm_half hmn
          (fun k hk ↦ hlt_eq k (by rcases Finset.mem_Icc.mp hk with ⟨_, hkm⟩; omega)) habove'
        have hcm_eq_zero : cm = 0 := by
          have hle_card : ((fimmelCode n L' R').card : ℤ) ≤ (fimmelCode n L R).card :=
            Int.ofNat_le.mpr (hmax.2 _ (isNonOverlappingCode_fimmelCode hLR'))
          by_cases hcm_le : cm ≤ 0
          · have hL'm0 : (L' m).card = 0 := by simp [hm_eq.1, Lm, hcm_le]
            rw [hL'm0, Nat.cast_zero, zero_sub] at hdiff
            have hprod_nonpos : (-((L m).card : ℤ)) * cm ≤ 0 := by linarith
            have : cm ≥ 0 := by nlinarith
            omega
          · have hL'm_amb : (L' m).card = amb.card := by simp [hm_eq.1, Lm, hcm_le]
            rw [hL'm_amb] at hdiff
            have hgt0 : 0 < ((amb.card : ℤ) - (L m).card) * cm := by
              have : (0 : ℤ) < (amb.card : ℤ) - (L m).card := by omega
              have : (0 : ℤ) < cm := by omega
              positivity
            linarith
        have hcard_eq : (fimmelCode n L' R').card = (fimmelCode n L R).card := by
          have hcm' : condC n L R m = 0 := hcm_eq_zero
          rw [hcm', mul_zero] at hdiff
          have hcard_z : ((fimmelCode n L' R').card : ℤ) = (fimmelCode n L R).card := by linarith
          exact Int.ofNat.inj hcard_z
        have hmax' : IsMaximumNonOverlappingCode n (fimmelCode n L' R') :=
          ⟨isNonOverlappingCode_fimmelCode hLR', fun Y hY ↦ hcard_eq ▸ hmax.2 Y hY⟩
        let bad' := upperIdx.filter (fun i ↦ (L' i).card * (R' i).card ≠ 0)
        have hbad'_ssub : bad' ⊂ bad := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
          · rcases Finset.mem_filter.mp hk with ⟨hk_up, hk_nz⟩
            rcases Finset.mem_filter.mp hk_up with ⟨hk_icc, hk_half⟩
            rcases Finset.mem_Icc.mp hk_icc with ⟨_, hkn⟩
            rcases lt_trichotomy k m with hlt | rfl | hgt
            · obtain ⟨hL_eq, hR_eq⟩ := hlt_eq k hlt
              exact Finset.mem_filter.mpr ⟨hk_up, by simpa [hL_eq, hR_eq] using hk_nz⟩
            · exfalso
              have hLm0 : (L' m).card * (R' m).card = 0 := by
                by_cases hcm : cm ≤ 0 <;> simp [hm_eq.1, hm_eq.2, Lm, Rm, hcm]
              exact hk_nz hLm0
            · exfalso
              have h0 := hmul' (k - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              rw [show m + (k - m) = k by omega] at h0
              exact hk_nz h0
          · have hm_in_bad' : m ∈ bad' := heq ▸ hm_mem
            have hLm0 : (L' m).card * (R' m).card = 0 := by
              by_cases hcm : cm ≤ 0 <;> simp [hm_eq.1, hm_eq.2, Lm, Rm, hcm]
            exact (Finset.mem_filter.mp hm_in_bad').2 hLm0
        have hcard_lt : bad'.card < bad.card := Finset.card_lt_card hbad'_ssub
        change bad.card ≤ d + 1 at hd
        have hd' : (upperIdx.filter (fun i ↦ (L' i).card * (R' i).card ≠ 0)).card ≤ d := by
          change bad'.card ≤ d
          omega
        exact ih L' R' hLR' hmax' hd'

private lemma condC_nonneg_of_right_empty_above {n i : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximumNonOverlappingCode n (fimmelCode n L R))
    (hzero : ∀ k ∈ Finset.Icc (i + 1) (n - 1), (L k).card * (R k).card = 0)
    (hi : i ∈ Finset.Icc 1 (n - 1)) (hi_half : n < 2 * i) (hRi : R i = ∅) :
    0 ≤ condC n L R i := by
  rcases Finset.mem_Icc.mp hi with ⟨_, hin⟩
  have hi2 : 2 ≤ i := by omega
  let amb := fimmelAmbient L R i
  have hamb_eq : L i ∪ R i = amb := by
    simpa [amb, fimmelAmbient_def, show i ≠ 1 by omega] using
      (hLR.2.2 i (Finset.mem_Icc.mpr ⟨hi2, hin⟩)).1
  have hLi_pos : 0 < (L i).card := by
    have hne := left_union_right_nonempty hLR (k := i) (by omega) hin
    rw [hRi, Finset.union_empty] at hne
    exact Finset.card_pos.mpr hne
  let goLeft := fun k ↦ decide (R k = ∅)
  obtain ⟨hLR', hlt_eq, hm_eq, horient⟩ :=
    buildOrientedAbove_spec hLR hi2 hin ⟨Finset.empty_union _, Finset.disjoint_empty_left _⟩ goLeft
  set L' := fun k ↦ (buildOrientedAbove L R i ∅ amb goLeft k).1
  set R' := fun k ↦ (buildOrientedAbove L R i ∅ amb goLeft k).2
  have habove' : ∀ j ∈ Finset.Icc 1 (n - 1 - i),
      (L (i + j)).card * (R (i + j)).card = 0 ∧
      deltaL R' (i + j) = deltaL R (i + j) ∧
      deltaR L' (i + j) = deltaR L (i + j) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    have hmul0 := hzero (i + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hor := horient (i + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hne := left_union_right_nonempty hLR (k := i + j) (by omega) (by omega)
    have hpos : 0 < (L (i + j)).card + (R (i + j)).card := by
      rw [← Finset.card_union_of_disjoint (disjoint_left_right hLR (by omega) (by omega))]
      exact Finset.card_pos.mpr hne
    refine ⟨hmul0, ?_, ?_⟩
    · rw [hor.1]; simp only [goLeft, deltaL]
      by_cases hR0 : R (i + j) = ∅ <;> simp [hR0]
    · rw [hor.2]; simp only [goLeft, deltaR]
      rcases Nat.mul_eq_zero.mp hmul0 with hL0 | hR0
      · have hLe : L (i + j) = ∅ := Finset.card_eq_zero.mp hL0
        have hRne : R (i + j) ≠ ∅ := fun h ↦ by simp [hLe, h, Finset.card_empty] at hpos
        simp [hLe, hRne]
      · have hRe : R (i + j) = ∅ := Finset.card_eq_zero.mp hR0
        have hLne : L (i + j) ≠ ∅ := fun h ↦ by simp [hRe, h, Finset.card_empty] at hpos
        simp [hRe, hLne]
  obtain ⟨_, hdiff⟩ := card_fimmelCode_sub_of_eq_lt hLR hLR' hi_half hin
    (fun k hk ↦ hlt_eq k (by rcases Finset.mem_Icc.mp hk with ⟨_, hki⟩; omega)) habove'
  have hL'0 : (L' i).card = 0 := by simp [hm_eq.1]
  rw [hL'0, Nat.cast_zero, zero_sub] at hdiff
  have hle_card : ((fimmelCode n L' R').card : ℤ) ≤ (fimmelCode n L R).card :=
    Int.ofNat_le.mpr (hmax.2 _ (isNonOverlappingCode_fimmelCode hLR'))
  have : (-((L i).card : ℤ)) * condC n L R i ≤ 0 := by linarith
  have : (0 : ℤ) < (L i).card := by exact_mod_cast hLi_pos
  nlinarith

/-- Theorem 4 (`\label{theorem:maximum}`, Part 2(i), `line 712`): for any maximum code
`C = fimmelCode n L R` satisfying `|L_k| |R_k| = 0` for all `k > n / 2`, if `i > n / 2` and
`R_i = ∅`, then `c_i ≥ 0`. -/
theorem condC_nonneg_of_right_empty {n i : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximumNonOverlappingCode n (fimmelCode n L R))
    (hzero : ∀ k ∈ Finset.Icc 1 (n - 1), n < 2 * k → (L k).card * (R k).card = 0)
    (hi : i ∈ Finset.Icc 1 (n - 1)) (hi_half : n < 2 * i) (hRi : R i = ∅) :
    0 ≤ condC n L R i :=
  condC_nonneg_of_right_empty_above hLR hmax
    (fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
      exact hzero k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
    hi hi_half hRi

private lemma condC_nonpos_of_left_empty_above {n i : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximumNonOverlappingCode n (fimmelCode n L R))
    (hzero : ∀ k ∈ Finset.Icc (i + 1) (n - 1), (L k).card * (R k).card = 0)
    (hi : i ∈ Finset.Icc 1 (n - 1)) (hi_half : n < 2 * i) (hLi : L i = ∅) :
    condC n L R i ≤ 0 := by
  rcases Finset.mem_Icc.mp hi with ⟨_, hin⟩
  have hi2 : 2 ≤ i := by omega
  let amb := fimmelAmbient L R i
  have hamb_eq : L i ∪ R i = amb := by
    simpa [amb, fimmelAmbient_def, show i ≠ 1 by omega] using
      (hLR.2.2 i (Finset.mem_Icc.mpr ⟨hi2, hin⟩)).1
  have hRi_eq_amb : R i = amb := by
    rw [← hamb_eq, hLi, Finset.empty_union]
  have hRi_pos : 0 < (R i).card := by
    have hne := left_union_right_nonempty hLR (k := i) (by omega) hin
    rw [hLi, Finset.empty_union] at hne
    exact Finset.card_pos.mpr hne
  let goLeft := fun k ↦ decide (R k = ∅)
  obtain ⟨hLR', hlt_eq, hm_eq, horient⟩ :=
    buildOrientedAbove_spec hLR hi2 hin ⟨Finset.union_empty _, Finset.disjoint_empty_right _⟩ goLeft
  set L' := fun k ↦ (buildOrientedAbove L R i amb ∅ goLeft k).1
  set R' := fun k ↦ (buildOrientedAbove L R i amb ∅ goLeft k).2
  have habove' : ∀ j ∈ Finset.Icc 1 (n - 1 - i),
      (L (i + j)).card * (R (i + j)).card = 0 ∧
      deltaL R' (i + j) = deltaL R (i + j) ∧
      deltaR L' (i + j) = deltaR L (i + j) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    have hmul0 := hzero (i + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hor := horient (i + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hne := left_union_right_nonempty hLR (k := i + j) (by omega) (by omega)
    have hpos : 0 < (L (i + j)).card + (R (i + j)).card := by
      rw [← Finset.card_union_of_disjoint (disjoint_left_right hLR (by omega) (by omega))]
      exact Finset.card_pos.mpr hne
    refine ⟨hmul0, ?_, ?_⟩
    · rw [hor.1]; simp only [goLeft, deltaL]
      by_cases hR0 : R (i + j) = ∅ <;> simp [hR0]
    · rw [hor.2]; simp only [goLeft, deltaR]
      rcases Nat.mul_eq_zero.mp hmul0 with hL0 | hR0
      · have hLe : L (i + j) = ∅ := Finset.card_eq_zero.mp hL0
        have hRne : R (i + j) ≠ ∅ := fun h ↦ by simp [hLe, h, Finset.card_empty] at hpos
        simp [hLe, hRne]
      · have hRe : R (i + j) = ∅ := Finset.card_eq_zero.mp hR0
        have hLne : L (i + j) ≠ ∅ := fun h ↦ by simp [hRe, h, Finset.card_empty] at hpos
        simp [hRe, hLne]
  obtain ⟨_, hdiff⟩ := card_fimmelCode_sub_of_eq_lt hLR hLR' hi_half hin
    (fun k hk ↦ hlt_eq k (by rcases Finset.mem_Icc.mp hk with ⟨_, hki⟩; omega)) habove'
  have hL'amb : (L' i).card = (R i).card := by simp [hm_eq.1, hRi_eq_amb, amb]
  have hLi0 : (L i).card = 0 := by simp [hLi]
  rw [hL'amb, hLi0, Nat.cast_zero, sub_zero] at hdiff
  have hle_card : ((fimmelCode n L' R').card : ℤ) ≤ (fimmelCode n L R).card :=
    Int.ofNat_le.mpr (hmax.2 _ (isNonOverlappingCode_fimmelCode hLR'))
  have : ((R i).card : ℤ) * condC n L R i ≤ 0 := by linarith
  have : (0 : ℤ) < (R i).card := by exact_mod_cast hRi_pos
  nlinarith

/-- Theorem 4 (`\label{theorem:maximum}`, Part 2(ii), `line 713`): for any maximum code
`C = fimmelCode n L R` satisfying `|L_k| |R_k| = 0` for all `k > n / 2`, if `i > n / 2` and
`L_i = ∅`, then `c_i ≤ 0`. -/
theorem condC_nonpos_of_left_empty {n i : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximumNonOverlappingCode n (fimmelCode n L R))
    (hzero : ∀ k ∈ Finset.Icc 1 (n - 1), n < 2 * k → (L k).card * (R k).card = 0)
    (hi : i ∈ Finset.Icc 1 (n - 1)) (hi_half : n < 2 * i) (hLi : L i = ∅) :
    condC n L R i ≤ 0 :=
  condC_nonpos_of_left_empty_above hLR hmax
    (fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
      exact hzero k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
    hi hi_half hLi

omit [Fintype α] in
private lemma condC_congr {n s : ℕ} {L R L' R' : ℕ → Finset (List α)}
    (hsn : s < n)
    (hlow : ∀ k ∈ Finset.Icc 1 (n - s), L' k = L k ∧ R' k = R k)
    (habove : ∀ k ∈ Finset.Icc (s + 1) (n - 1),
      deltaL R' k = deltaL R k ∧ deltaR L' k = deltaR L k) :
    condC n L' R' s = condC n L R s := by
  have hp_eq : ∀ j ≤ n - 1 - s, ∀ l, 1 ≤ l → pCoeff L' R' s j l = pCoeff L R s j l := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        intro hj_hi l hl1
        by_cases hlj : l < j
        · rw [pCoeff_of_lt L' R' s hlj, pCoeff_of_lt L R s hlj]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rcases Finset.mem_Icc.mp hr with ⟨hlr, hrj⟩
          rw [ih r (by omega) (by omega) l hl1]
          obtain ⟨hdL, hdR⟩ := habove (s + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hjr : j - r ∈ Finset.Icc 1 (n - s) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [hdL, hdR, (hlow (j - r) hjr).1, (hlow (j - r) hjr).2]
        · by_cases hjeq : j = l
          · subst hjeq; simp
          · unfold pCoeff; simp [hlj, hjeq]
  simp only [condC]
  have hns : n - s ∈ Finset.Icc 1 (n - s) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [(hlow (n - s) hns).1, (hlow (n - s) hns).2]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  obtain ⟨hdL, hdR⟩ := habove (s + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hnsj : n - s - j ∈ Finset.Icc 1 (n - s) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hdL, hdR, (hlow (n - s - j) hnsj).1, (hlow (n - s - j) hnsj).2]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl1, hlj⟩
  have hl_mem : l ∈ Finset.Icc 1 (n - s) := Finset.mem_Icc.mpr ⟨hl1, by omega⟩
  rw [hp_eq j hjn l hl1, (hlow l hl_mem).1, (hlow l hl_mem).2]

private lemma eq_below_of_left_eq {n m : ℕ} {L R Lhat Rhat : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hLRhat : IsFimmelPartitionSeq n Lhat Rhat)
    (hmn : m ≤ n - 1) (hprevL : ∀ i ∈ Finset.Icc 1 (m - 1), Lhat i = L i) :
    ∀ i ∈ Finset.Icc 1 (m - 1), Lhat i = L i ∧ Rhat i = R i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
      have hLi : Lhat i = L i := hprevL i hi
      refine ⟨hLi, ?_⟩
      have hunion : Lhat i ∪ Rhat i = L i ∪ R i := by
        rcases eq_or_lt_of_le hi1 with rfl | hi2
        · rw [hLRhat.2.1.1, hLR.2.1.1]
        · rw [(hLRhat.2.2 i (Finset.mem_Icc.mpr ⟨hi2, by omega⟩)).1,
            (hLR.2.2 i (Finset.mem_Icc.mpr ⟨hi2, by omega⟩)).1]
          refine Finset.biUnion_congr rfl fun j hj ↦ ?_
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
          have hj_eq := ih j (by omega) (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
          have hij_eq := ih (i - j) (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [hj_eq.1, hij_eq.2]
      have hdisj_hat := disjoint_left_right hLRhat hi1 (by omega)
      have hdisj := disjoint_left_right hLR hi1 (by omega)
      have hsdiff : (Lhat i ∪ Rhat i) \ Lhat i = (L i ∪ R i) \ L i := by rw [hunion, hLi]
      rwa [Finset.union_sdiff_cancel_left hdisj_hat,
        Finset.union_sdiff_cancel_left hdisj] at hsdiff

/-- Corollary 4 (`\label{cor:1}`, `lines 796–810`): if `C = fimmelCode n L R` is a maximum
non-overlapping code satisfying `|L_k| |R_k| = 0` for `k > m` and `c_m = 0` for some `m > n / 2`,
then any partition sequence `(Lhat, Rhat)` agreeing with `L` below `m`, partitioning
`⋃_{i < m} (L_i R_{m-i})` at level `m`, and oriented above `m` according to `c_i ≥ 0` vs `c_i < 0`
generates a maximum non-overlapping code. -/
theorem isMaximumNonOverlappingCode_of_condC_eq_zero {n m : ℕ}
    {L R Lhat Rhat : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximumNonOverlappingCode n (fimmelCode n L R))
    (hzero : ∀ k ∈ Finset.Icc (m + 1) (n - 1), (L k).card * (R k).card = 0)
    (hm : m ∈ Finset.Icc 1 (n - 1)) (hm_half : n < 2 * m) (hcm : condC n L R m = 0)
    (hLRhat : IsFimmelPartitionSeq n Lhat Rhat)
    (hprev : ∀ i ∈ Finset.Icc 1 (m - 1), Lhat i = L i)
    (habove_hat : ∀ i ∈ Finset.Icc (m + 1) (n - 1),
      (0 ≤ condC n L R i → Rhat i = ∅) ∧
      (condC n L R i < 0 → Lhat i = ∅)) :
    IsMaximumNonOverlappingCode n (fimmelCode n Lhat Rhat) := by
  have hn3 := hLR.1
  rcases Finset.mem_Icc.mp hm with ⟨_, hmn⟩
  have hprev_full := eq_below_of_left_eq hLR hLRhat hmn hprev
  let goLeft := fun k ↦ decide (R k = ∅)
  let Lu (u : ℕ) := fun k ↦ (buildOrientedAbove Lhat Rhat u (Lhat u) (Rhat u) goLeft k).1
  let Ru (u : ℕ) := fun k ↦ (buildOrientedAbove Lhat Rhat u (Lhat u) (Rhat u) goLeft k).2
  have hu_spec : ∀ u ∈ Finset.Icc m (n - 1),
      IsFimmelPartitionSeq n (Lu u) (Ru u) ∧
      (∀ k ≤ u, Lu u k = Lhat k ∧ Ru u k = Rhat k) ∧
      (∀ k ∈ Finset.Icc (u + 1) (n - 1),
        (Lu u k).card * (Ru u k).card = 0 ∧
        deltaL (Ru u) k = deltaL R k ∧
        deltaR (Lu u) k = deltaR L k) := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hum, hun⟩
    have hu2 : 2 ≤ u := by omega
    have hu_part : Lhat u ∪ Rhat u = fimmelAmbient Lhat Rhat u ∧ Disjoint (Lhat u) (Rhat u) := by
      simpa [fimmelAmbient_def, show u ≠ 1 by omega] using
        hLRhat.2.2 u (Finset.mem_Icc.mpr ⟨hu2, hun⟩)
    obtain ⟨hLR_u, hlt_u, heq_u, horient_u⟩ :=
      buildOrientedAbove_spec hLRhat hu2 hun hu_part goLeft
    refine ⟨hLR_u, fun k hku ↦ ?_, fun k hk ↦ ?_⟩
    · rcases lt_or_eq_of_le hku with hlt | rfl
      · exact hlt_u k hlt
      · exact heq_u
    · rcases Finset.mem_Icc.mp hk with ⟨huk, hkn⟩
      have hmul0 := hzero k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)
      have hor := horient_u k hk
      have hne := left_union_right_nonempty hLR (k := k) (by omega) hkn
      have hpos : 0 < (L k).card + (R k).card := by
        rw [← Finset.card_union_of_disjoint (disjoint_left_right hLR (by omega) hkn)]
        exact Finset.card_pos.mpr hne
      have hdL : deltaL (Ru u) k = deltaL R k := by
        rw [hor.1]; simp only [goLeft, deltaL]
        by_cases hR0 : R k = ∅ <;> simp [hR0]
      have hdR : deltaR (Lu u) k = deltaR L k := by
        rw [hor.2]; simp only [goLeft, deltaR]
        rcases Nat.mul_eq_zero.mp hmul0 with hL0 | hR0
        · have hLe : L k = ∅ := Finset.card_eq_zero.mp hL0
          have hRne : R k ≠ ∅ := fun h ↦ by simp [hLe, h, Finset.card_empty] at hpos
          simp [hLe, hRne]
        · have hRe : R k = ∅ := Finset.card_eq_zero.mp hR0
          have hLne : L k ≠ ∅ := fun h ↦ by simp [hRe, h, Finset.card_empty] at hpos
          simp [hRe, hLne]
      have hmul_u : (Lu u k).card * (Ru u k).card = 0 := by
        rcases Nat.mul_eq_zero.mp hmul0 with hL0 | hR0
        · have hLe : L k = ∅ := Finset.card_eq_zero.mp hL0
          have hdR1 : deltaR (Lu u) k = 1 := by rw [hdR]; simp [deltaR, hLe]
          have hLu_e : Lu u k = ∅ := by
            simp only [deltaR] at hdR1; split_ifs at hdR1 with h; exact h
          simp [hLu_e]
        · have hRe : R k = ∅ := Finset.card_eq_zero.mp hR0
          have hdL1 : deltaL (Ru u) k = 1 := by rw [hdL]; simp [deltaL, hRe]
          have hRu_e : Ru u k = ∅ := by
            simp only [deltaL] at hdL1; split_ifs at hdL1 with h; exact h
          simp [hRu_e]
      exact ⟨hmul_u, hdL, hdR⟩
  have hstep_card : ∀ t ≤ n - 1 - m,
      (fimmelCode n (Lu (m + t)) (Ru (m + t))).card = (fimmelCode n L R).card := by
    intro t
    induction t with
    | zero =>
        intro _
        simp only [Nat.add_zero]
        obtain ⟨hLR_m, hle_m, habove_m⟩ := hu_spec m (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)
        obtain ⟨_, hdiff⟩ := card_fimmelCode_sub_of_eq_lt hLR hLR_m hm_half hmn
          (fun k hk ↦ by
            rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
            have hm_k := hle_m k (by omega)
            have hp_k := hprev_full k hk
            exact ⟨hm_k.1.trans hp_k.1, hm_k.2.trans hp_k.2⟩)
          (fun j hj ↦ by
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
            have hab := habove_m (m + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            exact ⟨hzero (m + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hab.2.1, hab.2.2⟩)
        rw [hcm, mul_zero] at hdiff
        omega
    | succ t ih =>
        intro ht
        set u := m + t
        set s := m + (t + 1)
        have hu_mem : u ∈ Finset.Icc m (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hs_mem : s ∈ Finset.Icc m (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hs_hi : s ∈ Finset.Icc (m + 1) (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hs_icc : s ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨hLR_u, hle_u, habove_u⟩ := hu_spec u hu_mem
        obtain ⟨hLR_s, hle_s, habove_s⟩ := hu_spec s hs_mem
        obtain ⟨_, hdiff⟩ := card_fimmelCode_sub_of_eq_lt (m := s) hLR_u hLR_s (by omega) (by omega)
          (fun k hk ↦ by
            rcases Finset.mem_Icc.mp hk with ⟨_, hks⟩
            have hu_k := hle_u k (by omega)
            have hs_k := hle_s k (by omega)
            exact ⟨hs_k.1.trans hu_k.1.symm, hs_k.2.trans hu_k.2.symm⟩)
          (fun j hj ↦ by
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
            have hab_u := habove_u (s + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hab_s := habove_s (s + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            exact ⟨hab_u.1, hab_s.2.1.trans hab_u.2.1.symm, hab_s.2.2.trans hab_u.2.2.symm⟩)
        have hcond_eq : condC n (Lu u) (Ru u) s = condC n L R s :=
          condC_congr (by omega)
            (fun k hk ↦ by
              rcases Finset.mem_Icc.mp hk with ⟨hk1, hks⟩
              have hu_k := hle_u k (by omega)
              have hp_k := hprev_full k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
              exact ⟨hu_k.1.trans hp_k.1, hu_k.2.trans hp_k.2⟩)
            (fun k hk ↦ by
              rcases Finset.mem_Icc.mp hk with ⟨hks, hkn⟩
              exact (habove_u k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)).2)
        rw [hcond_eq] at hdiff
        have hprod_zero : (((Lu s s).card : ℤ) - (Lu u s).card) * condC n L R s = 0 := by
          have hab_us := habove_u s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hmul_s := hzero s hs_hi
          rcases lt_trichotomy (condC n L R s) 0 with hlt0 | heq0 | hgt0
          · have hR_ne : R s ≠ ∅ := fun hRs ↦ by
              have hnn := condC_nonneg_of_right_empty_above hLR hmax
                (fun k hk ↦ by
                  rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩
                  exact hzero k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩))
                hs_icc (by omega) hRs
              linarith
            have hLs0 : L s = ∅ := by
              rcases Nat.mul_eq_zero.mp hmul_s with hL0 | hR0
              · exact Finset.card_eq_zero.mp hL0
              · exact absurd (Finset.card_eq_zero.mp hR0) hR_ne
            have hdR1 : deltaR (Lu u) s = 1 := by rw [hab_us.2.2]; simp [deltaR, hLs0]
            have hLu_e : Lu u s = ∅ := by
              simp only [deltaR] at hdR1; split_ifs at hdR1 with h; exact h
            have hLs_e : Lu s s = ∅ :=
              (hle_s s le_rfl).1.trans ((habove_hat s hs_hi).2 hlt0)
            simp [hLu_e, hLs_e]
          · rw [heq0, mul_zero]
          · have hL_ne : L s ≠ ∅ := fun hLs ↦ by
              have hnp := condC_nonpos_of_left_empty_above hLR hmax
                (fun k hk ↦ by
                  rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩
                  exact hzero k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩))
                hs_icc (by omega) hLs
              linarith
            have hRs0 : R s = ∅ := by
              rcases Nat.mul_eq_zero.mp hmul_s with hL0 | hR0
              · exact absurd (Finset.card_eq_zero.mp hL0) hL_ne
              · exact Finset.card_eq_zero.mp hR0
            have hdL1 : deltaL (Ru u) s = 1 := by rw [hab_us.2.1]; simp [deltaL, hRs0]
            have hRu_e : Ru u s = ∅ := by
              simp only [deltaL] at hdL1; split_ifs at hdL1 with h; exact h
            have hRs_e : Ru s s = ∅ :=
              (hle_s s le_rfl).2.trans ((habove_hat s hs_hi).1 (le_of_lt hgt0))
            have hunion_eq : Lu s s ∪ Ru s s = Lu u s ∪ Ru u s := by
              rw [(hLR_s.2.2 s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1,
                (hLR_u.2.2 s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1]
              refine Finset.biUnion_congr rfl fun j hj ↦ ?_
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjs⟩
              rw [(hle_s j (by omega)).1, (hle_u j (by omega)).1,
                (hle_s (s - j) (by omega)).2, (hle_u (s - j) (by omega)).2]
            rw [hRs_e, hRu_e, Finset.union_empty, Finset.union_empty] at hunion_eq
            simp [hunion_eq]
        rw [hprod_zero] at hdiff
        have h_eq_su : (fimmelCode n (Lu s) (Ru s)).card = (fimmelCode n (Lu u) (Ru u)).card := by
          omega
        exact h_eq_su.trans (ih (by omega))
  have htop_card := hstep_card (n - 1 - m) le_rfl
  rw [show m + (n - 1 - m) = n - 1 by omega] at htop_card
  obtain ⟨_, hle_top, _⟩ := hu_spec (n - 1) (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)
  have hcode_eq : fimmelCode n Lhat Rhat = fimmelCode n (Lu (n - 1)) (Ru (n - 1)) := by
    rw [fimmelCode_def, fimmelCode_def]
    refine Finset.biUnion_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    rw [(hle_top k hkn).1, (hle_top (n - k) (by omega)).2]
  have hcard_eq : (fimmelCode n Lhat Rhat).card = (fimmelCode n L R).card := by
    rw [hcode_eq, htop_card]
  exact ⟨isNonOverlappingCode_fimmelCode hLRhat, fun Y hY ↦ hcard_eq ▸ hmax.2 Y hY⟩

end CoefficientsAndUpperHalf

end Papers.arxiv_2307_12593
