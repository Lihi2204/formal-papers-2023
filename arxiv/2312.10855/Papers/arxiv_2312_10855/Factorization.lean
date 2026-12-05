module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Barrese, "Weighted File Placements
   on Singleton Boards", arXiv:2312.10855, https://arxiv.org/abs/2312.10855. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10855.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Factorization Theorems for Rook, $m$-Level Rook, and Weighted File Polynomials

Formalization of Sections 2.1, 2.2, 3.1, and 3.2 of Kenneth Barrese, *Weighted File Placements on
Singleton Boards* (`arXiv:2312.10855v1`), under standard Lean axioms.

## Main declarations

- **Goldman--Joichi--White factorization (Theorem 1)**: `rookPolyGJW_eq_prod`,
  `eval_rookPolyGJW_eq_prod`, `rookPolyGJW_exFerrersFig2Left`, and
  `rookEquiv_iff_multiset_eq`.
- **Briggs--Remmel singleton board factorization (Theorem 2)**:
  `mLevelRookPoly_eq_prod_of_isSingletonBoard`
  and `eval_mLevelRookPoly_eq_prod_of_isSingletonBoard`.
- **Zone factorization for all Ferrers boards (Theorem 3)**: `mLevelRookPoly_eq_zone_prod`,
  `mLevelRookPoly_eq_zone_prod_existsUnique`, and `eval_mLevelRookPoly_eq_zone_prod`.
- **Level-number factorization for all Ferrers boards (Theorem 4)**: `mLevelRookPoly_eq_level_prod`,
  `eval_mLevelRookPoly_eq_level_prod`, `not_mLevelRookPoly_eq_level_prod_of_colHeight_gt`, and
  `multiset_zone_shifts_eq_level_shifts`.
- **Weighted file placement factorization (Theorem 5)**: `weightedFileNumber_recurrence`,
  `weightedFilePoly_eq_prod`, and `eval_weightedFilePoly_eq_prod`.
- **Singleton agreement and non-$m$-level cancellation (Corollary 6)**:
  `weightedFilePoly_eq_mLevelRookPoly_of_isSingletonBoard`,
  `weightedFileNumber_eq_mLevelRookNumber_of_isSingletonBoard`,
  `sum_mWeight_nonMLevelKFilePlacements_eq_zero`,
  `sum_mWeight_nonMLevelFilePlacements_eq_zero`, and `exBoardFig3_nonMLevel_sum_ne_zero`.

## Source correspondence

Source file: `main.tex` (lines 171--305):

- Section 2.1 (`\label{gjw}`, Theorem 1): `rookPolyGJW_eq_prod`, `eval_rookPolyGJW_eq_prod`,
  `rookPolyGJW_exFerrersFig2Left`, `rookEquiv_iff_multiset_eq`.
- Section 2.2 (`\label{br factor}`, Theorem 2): `mLevelRookPoly_eq_prod_of_isSingletonBoard`,
  `eval_mLevelRookPoly_eq_prod_of_isSingletonBoard`.
- Section 2.2 (`\label{zone factor}`, Theorem 3): `mLevelRookPoly_eq_zone_prod`,
  `mLevelRookPoly_eq_zone_prod_existsUnique`, `eval_mLevelRookPoly_eq_zone_prod`.
- Section 2.2 (`\label{level factor}`, Theorem 4): `mLevelRookPoly_eq_level_prod`,
  `eval_mLevelRookPoly_eq_level_prod`, `not_mLevelRookPoly_eq_level_prod_of_colHeight_gt`,
  `multiset_zone_shifts_eq_level_shifts`.
- Section 3.1 (`\label{file factor}`, Theorem 5): `weightedFileNumber_recurrence`,
  `weightedFilePoly_eq_prod`, `eval_weightedFilePoly_eq_prod`.
- Section 3.2 (`\label{singFile}`, Corollary 6):
  `weightedFilePoly_eq_mLevelRookPoly_of_isSingletonBoard`,
  `weightedFileNumber_eq_mLevelRookNumber_of_isSingletonBoard`,
  `sum_mWeight_nonMLevelKFilePlacements_eq_zero`,
  `sum_mWeight_nonMLevelFilePlacements_eq_zero`.
-/

@[expose] public section

open scoped Nat Polynomial

namespace Papers.arxiv_2312_10855

/-! ### Section 1: Algebraic Basis Identities and Weighted File Factorization -/

/-- General step identity converting a recurrence `a (k + 1) = b (k + 1) + (c - m * k) * b k`
into polynomial multiplication by `(X + c - m * n)` in the $m$-falling factorial basis. -/
private theorem sum_mFallingFactorialPoly_recurrence {R : Type*} [CommRing R] {n m : ℕ}
    {a b : ℕ → R} (c : R) (h0 : a 0 = b 0) (hn : b (n + 1) = 0)
    (hrec : ∀ k ≤ n, a (k + 1) = b (k + 1) + (c - ((m * k : ℕ) : R)) * b k) :
    (∑ k ∈ Finset.range (n + 2), Polynomial.C (a k) * mFallingFactorialPoly R (n + 1 - k) m) =
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * mFallingFactorialPoly R (n - k) m) *
        (Polynomial.X + Polynomial.C c - Polynomial.C ((m * n : ℕ) : R)) := by
  have hmul :
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * mFallingFactorialPoly R (n - k) m) *
        (Polynomial.X + Polynomial.C c - Polynomial.C ((m * n : ℕ) : R)) =
        (∑ k ∈ Finset.range (n + 1),
            Polynomial.C (b k) * mFallingFactorialPoly R (n + 1 - k) m) +
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((c - ((m * k : ℕ) : R)) * b k) * mFallingFactorialPoly R (n - k) m := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, mul_comm (mFallingFactorialPoly R (n - k) m),
      X_add_sub_mul_mFallingFactorialPoly R c m hkn, show n - k + 1 = n + 1 - k by omega,
      mul_add, ← mul_assoc, ← Polynomial.C_mul, mul_comm (b k)]
  have hLHS :
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (a k) * mFallingFactorialPoly R (n + 1 - k) m) =
        Polynomial.C (a 0) * mFallingFactorialPoly R (n + 1) m +
          (∑ k ∈ Finset.range n, Polynomial.C (a (k + 1)) * mFallingFactorialPoly R (n - k) m) +
            Polynomial.C (a (n + 1)) * mFallingFactorialPoly R 0 m := by
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_self]; ring
  have hRHS1 :
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * mFallingFactorialPoly R (n + 1 - k) m) =
        Polynomial.C (b 0) * mFallingFactorialPoly R (n + 1) m +
          ∑ k ∈ Finset.range n, Polynomial.C (b (k + 1)) * mFallingFactorialPoly R (n - k) m := by
    rw [Finset.sum_range_succ' _ n]; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; ring
  have hRHS2 :
      (∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((c - ((m * k : ℕ) : R)) * b k) * mFallingFactorialPoly R (n - k) m) =
        (∑ k ∈ Finset.range n,
            Polynomial.C ((c - ((m * k : ℕ) : R)) * b k) * mFallingFactorialPoly R (n - k) m) +
          Polynomial.C ((c - ((m * n : ℕ) : R)) * b n) * mFallingFactorialPoly R 0 m := by
    rw [Finset.sum_range_succ _ n, Nat.sub_self]
  have hmid :
      (∑ k ∈ Finset.range n, Polynomial.C (a (k + 1)) * mFallingFactorialPoly R (n - k) m) =
        (∑ k ∈ Finset.range n, Polynomial.C (b (k + 1)) * mFallingFactorialPoly R (n - k) m) +
          ∑ k ∈ Finset.range n,
            Polynomial.C ((c - ((m * k : ℕ) : R)) * b k) * mFallingFactorialPoly R (n - k) m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← add_mul, ← Polynomial.C_add, ← hrec k (le_of_lt (Finset.mem_range.mp hk))]
  have hlast : a (n + 1) = (c - ((m * n : ℕ) : R)) * b n := by
    rw [hrec n le_rfl, hn, zero_add]
  rw [hmul, hLHS, hRHS1, hRHS2, hmid, h0, hlast]; ring

/-- Additive shift identity in the $m$-falling factorial basis: if `a 0 = b 0` and
`a (k + 1) = b (k + 1) + r * d k` for all `k ≤ n`, then the `(n + 1)`-level sum for `a` equals
the `(n + 1)`-level sum for `b` plus `C r` times the `n`-level sum for `d`. -/
private theorem sum_mFallingFactorialPoly_add_mul {R : Type*} [CommRing R] {n m : ℕ}
    {a b d : ℕ → R} (r : R) (h0 : a 0 = b 0)
    (hrec : ∀ k ≤ n, a (k + 1) = b (k + 1) + r * d k) :
    (∑ k ∈ Finset.range (n + 2), Polynomial.C (a k) * mFallingFactorialPoly R (n + 1 - k) m) =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (b k) * mFallingFactorialPoly R (n + 1 - k) m) +
      Polynomial.C r *
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (d k) * mFallingFactorialPoly R (n - k) m := by
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1), Finset.mul_sum]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, h0]
  have htail :
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (a (k + 1)) * mFallingFactorialPoly R (n - k) m) =
        (∑ k ∈ Finset.range (n + 1), Polynomial.C (b (k + 1)) * mFallingFactorialPoly R (n - k) m) +
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C r * (Polynomial.C (d k) * mFallingFactorialPoly R (n - k) m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hrec k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Polynomial.C_add, add_mul,
      ← mul_assoc, ← Polynomial.C_mul]
  rw [htail]; ring

/-- On a Ferrers board `B`, every cell of any subset `F' ⊆ B.init.cells` has row index strictly
smaller than the last column height `B.colHeight (Fin.last n)`. -/
private theorem row_lt_last_colHeight_of_subset_init {n : ℕ} (B : FerrersBoard (n + 1))
    {F' : Finset (ℕ × ℕ)} (hF' : F' ⊆ B.init.cells) {c : ℕ × ℕ} (hc : c ∈ F') :
    c.1 < B.colHeight (Fin.last n) := by
  obtain ⟨hc2, hc1⟩ := (B.init.mem_cells).mp (hF' hc)
  have hle : B.init.colHeight ⟨c.2, hc2⟩ ≤ B.colHeight (Fin.last n) := by
    simpa [FerrersBoard.colHeight_init] using B.mono (Fin.le_last (⟨c.2, hc2⟩ : Fin n).castSucc)
  exact lt_of_lt_of_le hc1 hle

/-- Sum of `rowCount F' r` over `r < B.colHeight (Fin.last n)` equals `F'.card` for any
`F' ⊆ B.init.cells`. -/
private theorem sum_rowCount_range_last_colHeight {n : ℕ} (B : FerrersBoard (n + 1))
    {F' : Finset (ℕ × ℕ)} (hF' : F' ⊆ B.init.cells) :
    ∑ r ∈ Finset.range (B.colHeight (Fin.last n)), rowCount F' r = F'.card := by
  have hmaps : ∀ c ∈ F', c.1 ∈ Finset.range (B.colHeight (Fin.last n)) := fun c hc ↦
    Finset.mem_range.mpr (row_lt_last_colHeight_of_subset_init B hF' hc)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [rowCount_def]

/-- Recurrence for the $m$-weighted file placement numbers upon appending the last column of
height $b = B.colHeight (Fin.last n)$:
$f_{k + 1, m}(B) = f_{k + 1, m}(B.\mathrm{init}) + (b - mk) f_{k, m}(B.\mathrm{init})$. -/
theorem weightedFileNumber_recurrence {n : ℕ} (B : FerrersBoard (n + 1)) (m k : ℕ) :
    weightedFileNumber B.cells m (k + 1) =
      weightedFileNumber B.init.cells m (k + 1) +
        ((B.colHeight (Fin.last n) : ℤ) - (m : ℤ) * (k : ℤ)) *
          weightedFileNumber B.init.cells m k := by
  classical
  rw [weightedFileNumber_def, ← Finset.sum_filter_add_sum_filter_not
    (kFilePlacements B.cells (k + 1)) (fun F ↦ ∀ c ∈ F, c.2 ≠ n)]
  have hno :
      (kFilePlacements B.cells (k + 1)).filter (fun F ↦ ∀ c ∈ F, c.2 ≠ n) =
        kFilePlacements B.init.cells (k + 1) := by
    ext F; simp only [Finset.mem_filter, mem_kFilePlacements, isFilePlacement_iff]
    constructor
    · rintro ⟨⟨⟨hsub, hcol⟩, hcard⟩, hnot⟩
      refine ⟨⟨fun c hc ↦ ?_, hcol⟩, hcard⟩
      rcases Finset.mem_union.mp (B.cells_eq_init_union_lastCol ▸ hsub hc) with h | h
      · exact h
      · obtain ⟨r, _, hcn⟩ := Finset.mem_image.mp h
        exact absurd (congrArg Prod.snd hcn).symm (hnot c hc)
    · rintro ⟨⟨hsub, hcol⟩, hcard⟩
      refine ⟨⟨⟨fun c hc ↦ B.cells_eq_init_union_lastCol ▸ Finset.mem_union_left _ (hsub hc),
        hcol⟩, hcard⟩, fun c hc hc2 ↦ (Nat.lt_irrefl n) (hc2 ▸ ((B.init.mem_cells).mp (hsub hc)).1)⟩
  let b := B.colHeight (Fin.last n)
  have hpart :
      (kFilePlacements B.cells (k + 1)).filter (fun F ↦ ¬ ∀ c ∈ F, c.2 ≠ n) =
        (Finset.range b).biUnion fun r ↦
          (kFilePlacements B.init.cells k).image (insert (r, n)) := by
    ext F
    simp only [Finset.mem_filter, not_forall, not_not, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, mem_kFilePlacements, isFilePlacement_iff]
    constructor
    · rintro ⟨⟨⟨hsub, hcol⟩, hcard⟩, c₀, hc₀, hc₀2⟩
      have hrb : c₀.1 < b := by
        obtain ⟨hc₀_col, hc₀_row⟩ := (B.mem_cells).mp (hsub hc₀)
        simpa [b, (Fin.ext hc₀2 : (⟨c₀.2, hc₀_col⟩ : Fin (n + 1)) = Fin.last n)] using hc₀_row
      refine ⟨c₀.1, hrb, F.erase c₀, ⟨⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ ↦
        hcol c₁ (Finset.mem_of_mem_erase hc₁) c₂ (Finset.mem_of_mem_erase hc₂)⟩,
        by rw [Finset.card_erase_of_mem hc₀, hcard, Nat.add_sub_cancel]⟩,
        by rw [(Prod.ext rfl hc₀2.symm : (c₀.1, n) = c₀), Finset.insert_erase hc₀]⟩
      obtain ⟨hne, hcF⟩ := Finset.mem_erase.mp hc
      rcases Finset.mem_union.mp (B.cells_eq_init_union_lastCol ▸ hsub hcF) with h | h
      · exact h
      · obtain ⟨_, _, hcn⟩ := Finset.mem_image.mp h
        exact absurd ((congrArg Prod.snd hcn).symm.trans hc₀2.symm) (hcol c hcF c₀ hc₀ hne)
    · rintro ⟨r, hrb, F', ⟨⟨hsub, hcol⟩, hcard⟩, rfl⟩
      have hrn : (r, n) ∉ F' := fun h ↦ (Nat.lt_irrefl n) ((B.init.mem_cells).mp (hsub h)).1
      refine ⟨⟨⟨fun c hc ↦ (Finset.mem_insert.mp hc).elim
          (fun h ↦ h ▸ (B.mem_cells_mk r (Fin.last n)).mpr hrb)
          (fun h ↦ B.cells_eq_init_union_lastCol ▸ Finset.mem_union_left _ (hsub h)),
        fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩, by rw [Finset.card_insert_of_notMem hrn, hcard]⟩,
        (r, n), Finset.mem_insert_self _ _, rfl⟩
      rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hc₂ with rfl | h2
      · exact (hne rfl).elim
      · have := ((B.init.mem_cells).mp (hsub h2)).1; omega
      · have := ((B.init.mem_cells).mp (hsub h1)).1; omega
      · exact hcol c₁ h1 c₂ h2 hne
  have hdisj : Set.PairwiseDisjoint (Finset.range b : Set ℕ) fun r ↦
      (kFilePlacements B.init.cells k).image (insert (r, n)) := by
    intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun F h₁ h₂ ↦ ?_
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨F₂, _, heq⟩ := Finset.mem_image.mp h₂
    rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self (r₂, n) F₂) with h | h
    · exact hne (Prod.mk.inj h).1.symm
    · exact (Nat.lt_irrefl n) ((B.init.mem_cells).mp ((mem_kFilePlacements.mp hF₁).1.1 h)).1
  have hsum_eq :
      ∑ r ∈ Finset.range b,
          ∑ F ∈ (kFilePlacements B.init.cells k).image (insert (r, n)), mWeight m F =
        ∑ r ∈ Finset.range b, ∑ F' ∈ kFilePlacements B.init.cells k,
          mWeight m (insert (r, n) F') :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_image fun F₁ hF₁ F₂ hF₂ heq ↦ by
      have h1 : (r, n) ∉ F₁ := fun h ↦
        (Nat.lt_irrefl n) ((B.init.mem_cells).mp ((mem_kFilePlacements.mp hF₁).1.1 h)).1
      have h2 : (r, n) ∉ F₂ := fun h ↦
        (Nat.lt_irrefl n) ((B.init.mem_cells).mp ((mem_kFilePlacements.mp hF₂).1.1 h)).1
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun S : Finset (ℕ × ℕ) ↦ S.erase (r, n)) heq
  rw [hno, ← weightedFileNumber_def, hpart, Finset.sum_biUnion hdisj, hsum_eq, Finset.sum_comm]
  congr 1
  calc
    ∑ F' ∈ kFilePlacements B.init.cells k, ∑ r ∈ Finset.range b, mWeight m (insert (r, n) F')
      = ∑ F' ∈ kFilePlacements B.init.cells k,
          ∑ r ∈ Finset.range b, mWeight m F' * (1 - (m : ℤ) * (rowCount F' r : ℤ)) :=
        Finset.sum_congr rfl fun F' hF' ↦ Finset.sum_congr rfl fun r _ ↦
          mWeight_insert_of_notMem m (fun hrn ↦
            (Nat.lt_irrefl n) ((B.init.mem_cells).mp ((mem_kFilePlacements.mp hF').1.1 hrn)).1)
    _ = ∑ F' ∈ kFilePlacements B.init.cells k,
          mWeight m F' * ((b : ℤ) - (m : ℤ) * (k : ℤ)) :=
        Finset.sum_congr rfl fun F' hF' ↦ by
          obtain ⟨hfile, hcard⟩ := mem_kFilePlacements.mp hF'
          have hsum_rows : (∑ r ∈ Finset.range b, (rowCount F' r : ℤ)) = (k : ℤ) := by
            exact_mod_cast (sum_rowCount_range_last_colHeight B hfile.1).trans hcard
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_rows]
    _ = ((b : ℤ) - (m : ℤ) * (k : ℤ)) * weightedFileNumber B.init.cells m k := by
        rw [← Finset.sum_mul, weightedFileNumber_def, mul_comm]

/-- Factorization theorem for the $m$-weighted file placement polynomial over $\mathbb{Z}$. -/
private theorem weightedFilePoly_int_eq_prod {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    weightedFilePoly ℤ B m =
      ∏ i : Fin n,
        (Polynomial.X + Polynomial.C (B.colHeight i : ℤ) - Polynomial.C ((i.1 * m : ℕ) : ℤ)) := by
  induction n with
  | zero =>
    rw [B.eq_empty, weightedFilePoly_empty, Fin.prod_univ_zero]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hinit := ih B.init
    simp only [FerrersBoard.colHeight_init, Fin.val_castSucc, Fin.val_last] at hinit ⊢
    rw [← hinit, weightedFilePoly_def, weightedFilePoly_def]
    have hrec := sum_mFallingFactorialPoly_recurrence (R := ℤ) (n := n) (m := m)
      (a := weightedFileNumber B.cells m) (b := weightedFileNumber B.init.cells m)
      (c := (B.colHeight (Fin.last n) : ℤ))
      (by simp) (weightedFileNumber_eq_zero_of_gt_cols B.init m (Nat.lt_succ_self n))
      (fun k _ ↦ weightedFileNumber_recurrence B m k)
    simpa [Nat.mul_comm n m] using hrec

/-- **Barrese--Loehr--Remmel--Sagan Weighted File Placement Factorization**:
For any Ferrers board $B = (b_0, \dots, b_{n - 1})$, any $m \in \mathbb{N}$, and any commutative
ring $R$,
$$\sum_{k = 0}^n f_{k, m}(B) X\downarrow_{n - k, m} = \prod_{i = 0}^{n - 1} (X + b_i - i m).$$ -/
theorem weightedFilePoly_eq_prod (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    weightedFilePoly R B m =
      ∏ i : Fin n,
        (Polynomial.X + Polynomial.C (B.colHeight i : R) - Polynomial.C ((i.1 * m : ℕ) : R)) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (weightedFilePoly_int_eq_prod B m)
  simpa [Polynomial.map_prod] using h

/-- Evaluation form of the weighted file placement factorization at any $x \in R$:
$$\sum_{k = 0}^n f_{k, m}(B) x\downarrow_{n - k, m} = \prod_{i = 0}^{n - 1} (x + b_i - i m).$$ -/
theorem eval_weightedFilePoly_eq_prod {R : Type*} [CommRing R] {n : ℕ} (B : FerrersBoard n)
    (m : ℕ) (x : R) :
    (∑ k ∈ Finset.range (n + 1),
        (weightedFileNumber B.cells m k : R) * mFallingFactorial x (n - k) m) =
      ∏ i : Fin n, (x + (B.colHeight i : R) - ((i.1 * m : ℕ) : R)) := by
  have h := congrArg (Polynomial.evalRingHom x) (weightedFilePoly_eq_prod R B m)
  rw [weightedFilePoly_def, map_sum, map_prod] at h
  simpa using h

/-! ### Section 2: Zone Factorization of the $m$-Level Rook Polynomial -/

/-- Set of rows `< b` whose $m$-level does not appear among the cells of `F'`. -/
private def availRows (b m : ℕ) (F' : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range b).filter fun r ↦ r / m ∉ F'.image (cellLevel m)

/-- When $b = q m$, `availRows b m F'` for an $m$-level placement `F'` of size $k$ with all rows
$< b$ has cardinality $b - m k$. -/
private theorem card_availRows_of_dvd {n q m k : ℕ} (hm : 1 ≤ m) (B : FerrersBoard (n + 1))
    (hb : B.colHeight (Fin.last n) = q * m) {F' : Finset (ℕ × ℕ)}
    (hF' : F' ∈ (mLevelRookPlacements B.init.cells m).filter fun F ↦ F.card = k) :
    (availRows (B.colHeight (Fin.last n)) m F').card = B.colHeight (Fin.last n) - m * k := by
  classical
  obtain ⟨hml_mem, hcard⟩ := Finset.mem_filter.mp hF'
  have hml := mem_mLevelRookPlacements.mp hml_mem
  let used := F'.image (cellLevel m)
  have hm0 : 0 < m := by omega
  have hused_sub : used ⊆ Finset.range q := fun l hl ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm0).mpr
      (hb ▸ row_lt_last_colHeight_of_subset_init B hml.1 hc))
  have hused_card : used.card = k := by
    rw [← hcard]
    exact Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ heq ↦ by_contra fun hne ↦
      (hml.2 c₁ hc₁ c₂ hc₂ hne).1 heq
  have hbij : (availRows (B.colHeight (Fin.last n)) m F').card =
      ((Finset.range q \ used) ×ˢ Finset.range m).card := by
    refine Finset.card_nbij' (fun r ↦ (r / m, r % m)) (fun p ↦ p.1 * m + p.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, availRows, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image, cellLevel_def] at hr
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_range, used,
        Finset.mem_image, cellLevel_def]
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hm0).mpr (hb ▸ hr.1), hr.2⟩, Nat.mod_lt r hm0⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_range, used,
        Finset.mem_image, cellLevel_def] at hp
      simp only [Finset.mem_coe, availRows, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image, cellLevel_def]
      have hdiv : (p.1 * m + p.2) / m = p.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt hp.2,
          zero_add]
      have hlt : p.1 * m + p.2 < B.colHeight (Fin.last n) := by
        rw [hb]; calc p.1 * m + p.2 < p.1 * m + m := Nat.add_lt_add_left hp.2 _
          _ = (p.1 + 1) * m := (Nat.succ_mul p.1 m).symm
          _ ≤ q * m := Nat.mul_le_mul_right m hp.1.1
      exact ⟨hlt, hdiv.symm ▸ hp.1.2⟩
    · intro r _; dsimp; rw [mul_comm (r / m) m, Nat.div_add_mod]
    · intro p hp
      have htm := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      ext <;> dsimp
      · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt htm,
          zero_add]
      · rw [mul_comm p.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt htm]
  rw [hbij, Finset.card_product, Finset.card_sdiff_of_subset hused_sub, Finset.card_range,
    Finset.card_range, hused_card, hb, Nat.sub_mul, Nat.mul_comm m k]

/-- When `B.colHeight (Fin.last n) = q * m`, `mLevelRookNumber B.init.cells m k = 0` for `q < k`. -/
private theorem mLevelRookNumber_init_eq_zero_of_lt {n q m k : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard (n + 1)) (hb : B.colHeight (Fin.last n) = q * m) (hqk : q < k) :
    mLevelRookNumber B.init.cells m k = 0 := by
  rw [mLevelRookNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F' hF' hcard
  have hml := mem_mLevelRookPlacements.mp hF'
  have himg_sub : F'.image (cellLevel m) ⊆ Finset.range q := fun l hl ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
      (hb ▸ row_lt_last_colHeight_of_subset_init B hml.1 hc))
  have himg_card : (F'.image (cellLevel m)).card = k := by
    rw [← hcard]
    exact Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ heq ↦ by_contra fun hne ↦
      (hml.2 c₁ hc₁ c₂ hc₂ hne).1 heq
  have hle : k ≤ q := by simpa [himg_card] using Finset.card_le_card himg_sub
  omega

/-- Recurrence for `mLevelRookNumber` when the last column height is an exact multiple `q * m`. -/
private theorem mLevelRookNumber_recurrence_of_dvd {n q m : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard (n + 1)) (hb : B.colHeight (Fin.last n) = q * m) (k : ℕ) :
    (mLevelRookNumber B.cells m (k + 1) : ℤ) =
      (mLevelRookNumber B.init.cells m (k + 1) : ℤ) +
        ((B.colHeight (Fin.last n) : ℤ) - (m : ℤ) * (k : ℤ)) *
          (mLevelRookNumber B.init.cells m k : ℤ) := by
  classical
  let b := B.colHeight (Fin.last n)
  let S := (mLevelRookPlacements B.cells m).filter fun F ↦ F.card = k + 1
  have hsplit : S.card = (S.filter fun F ↦ ∀ c ∈ F, c.2 ≠ n).card +
      (S.filter fun F ↦ ¬ ∀ c ∈ F, c.2 ≠ n).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun F ↦ ∀ c ∈ F, c.2 ≠ n)).symm
  have hno : S.filter (fun F ↦ ∀ c ∈ F, c.2 ≠ n) =
      (mLevelRookPlacements B.init.cells m).filter fun F ↦ F.card = k + 1 := by
    ext F; simp only [S, Finset.mem_filter, mem_mLevelRookPlacements, isMLevelRookPlacement_iff]
    constructor
    · rintro ⟨⟨⟨hsub, hml⟩, hcard⟩, hnot⟩
      refine ⟨⟨fun c hc ↦ ?_, hml⟩, hcard⟩
      rcases Finset.mem_union.mp (B.cells_eq_init_union_lastCol ▸ hsub hc) with h | h
      · exact h
      · obtain ⟨_, _, hcn⟩ := Finset.mem_image.mp h
        exact absurd (congrArg Prod.snd hcn).symm (hnot c hc)
    · rintro ⟨⟨hsub, hml⟩, hcard⟩
      refine ⟨⟨⟨fun c hc ↦ B.cells_eq_init_union_lastCol ▸ Finset.mem_union_left _ (hsub hc),
        hml⟩, hcard⟩, fun c hc hc2 ↦ (Nat.lt_irrefl n) (hc2 ▸ ((B.init.mem_cells).mp (hsub hc)).1)⟩
  let T₀ := (mLevelRookPlacements B.init.cells m).filter fun F' ↦ F'.card = k
  have hyes : S.filter (fun F ↦ ¬ ∀ c ∈ F, c.2 ≠ n) =
      T₀.biUnion fun F' ↦ (availRows b m F').image fun r ↦ insert (r, n) F' := by
    ext F; simp only [S, T₀, availRows, Finset.mem_filter, not_forall, not_not, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_range, mem_mLevelRookPlacements, isMLevelRookPlacement_iff]
    constructor
    · rintro ⟨⟨⟨hsub, hml⟩, hcard⟩, c₀, hc₀, hc₀2⟩
      have hrb : c₀.1 < b := by
        obtain ⟨hc₀_col, hc₀_row⟩ := (B.mem_cells).mp (hsub hc₀)
        simpa [b, (Fin.ext hc₀2 : (⟨c₀.2, hc₀_col⟩ : Fin (n + 1)) = Fin.last n)] using hc₀_row
      refine ⟨F.erase c₀, ⟨⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ ↦ hml c₁
        (Finset.mem_of_mem_erase hc₁) c₂ (Finset.mem_of_mem_erase hc₂)⟩,
        by rw [Finset.card_erase_of_mem hc₀, hcard, Nat.add_sub_cancel]⟩,
        c₀.1, ⟨hrb, fun ⟨d, hd, hlev⟩ ↦ (hml d (Finset.mem_of_mem_erase hd) c₀ hc₀
          (Finset.ne_of_mem_erase hd)).1 (by simpa [cellLevel_def] using hlev)⟩,
        by rw [(Prod.ext rfl hc₀2.symm : (c₀.1, n) = c₀), Finset.insert_erase hc₀]⟩
      obtain ⟨hne, hcF⟩ := Finset.mem_erase.mp hc
      rcases Finset.mem_union.mp (B.cells_eq_init_union_lastCol ▸ hsub hcF) with h | h
      · exact h
      · obtain ⟨_, _, hcn⟩ := Finset.mem_image.mp h
        exact absurd ((congrArg Prod.snd hcn).symm.trans hc₀2.symm) (hml c hcF c₀ hc₀ hne).2
    · rintro ⟨F', ⟨⟨hsub, hml⟩, hcard⟩, r, ⟨hrb, hrnot⟩, rfl⟩
      have hrn : (r, n) ∉ F' := fun h ↦ (Nat.lt_irrefl n) ((B.init.mem_cells).mp (hsub h)).1
      refine ⟨⟨⟨fun c hc ↦ (Finset.mem_insert.mp hc).elim
          (fun h ↦ h ▸ (B.mem_cells_mk r (Fin.last n)).mpr hrb)
          (fun h ↦ B.cells_eq_init_union_lastCol ▸ Finset.mem_union_left _ (hsub h)),
        fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩,
        by rw [Finset.card_insert_of_notMem hrn, hcard]⟩, (r, n), Finset.mem_insert_self _ _, rfl⟩
      rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hc₂ with rfl | h2
      · exact (hne rfl).elim
      · have := ((B.init.mem_cells).mp (hsub h2)).1
        exact ⟨fun hlev ↦ hrnot ⟨c₂, h2, hlev.symm⟩, by omega⟩
      · have := ((B.init.mem_cells).mp (hsub h1)).1
        exact ⟨fun hlev ↦ hrnot ⟨c₁, h1, hlev⟩, by omega⟩
      · exact hml c₁ h1 c₂ h2 hne
  have hdisj : Set.PairwiseDisjoint (T₀ : Set (Finset (ℕ × ℕ)))
      fun F' ↦ (availRows b m F').image fun r ↦ insert (r, n) F' := by
    intro F₁ hF₁ F₂ hF₂ hne; refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
    have hfilt_eq : ∀ r F' (hF' : F' ∈ T₀), (insert (r, n) F').filter (fun c ↦ c.2 ≠ n) = F' := by
      intro r F' hF'
      ext c; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨h, hc2⟩ ↦ h.elim (fun h ↦ absurd (congrArg Prod.snd h) hc2) id, fun hc ↦ ?_⟩
      have hsub := (mem_mLevelRookPlacements.mp (Finset.mem_filter.mp hF').1).1
      exact ⟨Or.inr hc, ne_of_lt ((B.init.mem_cells).mp (hsub hc)).1⟩
    have hfilt := congrArg (fun G : Finset (ℕ × ℕ) ↦ G.filter fun c ↦ c.2 ≠ n) heq
    rw [hfilt_eq r₁ F₁ hF₁, hfilt_eq r₂ F₂ hF₂] at hfilt
    exact hne hfilt.symm
  have hyes_card : (S.filter fun F ↦ ¬ ∀ c ∈ F, c.2 ≠ n).card =
      (b - m * k) * mLevelRookNumber B.init.cells m k := by
    rw [hyes, Finset.card_biUnion hdisj]
    have hterm :
        ∑ F' ∈ T₀, ((availRows b m F').image fun r ↦ insert (r, n) F').card =
          ∑ _F' ∈ T₀, (b - m * k) := by
      refine Finset.sum_congr rfl fun F' hF' ↦ ?_
      have hsub := (mem_mLevelRookPlacements.mp (Finset.mem_filter.mp hF').1).1
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ heq ↦ by
        have h1 : (r₁, n) ∉ F' := fun hr ↦
          (Nat.lt_irrefl n) ((B.init.mem_cells).mp (hsub hr)).1
        rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self (r₁, n) F') with h | h
        · exact (Prod.mk.inj h).1
        · exact False.elim (h1 h))]
      exact card_availRows_of_dvd hm B hb hF'
    rw [hterm, Finset.sum_const, smul_eq_mul, mul_comm, mLevelRookNumber_def]
  have hnat : mLevelRookNumber B.cells m (k + 1) =
      mLevelRookNumber B.init.cells m (k + 1) +
        (b - m * k) * mLevelRookNumber B.init.cells m k := by
    rw [mLevelRookNumber_def]; change S.card = _; rw [hsplit, hno, hyes_card]; rfl
  have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
  push_cast at hcast; rw [hcast]
  rcases le_or_gt (m * k) b with hle | hlt
  · rw [Nat.cast_sub hle, Nat.cast_mul]
  · have hqk : q < k := by
      dsimp [b] at hlt; rw [hb, mul_comm q m] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    simp [mLevelRookNumber_init_eq_zero_of_lt hm B hb hqk]

/-- Step A: multiplying `mLevelRookPoly` when appending a last column of height `q * m`. -/
private theorem mLevelRookPoly_int_eq_init_mul_of_dvd {n q m : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard (n + 1)) (hb : B.colHeight (Fin.last n) = q * m) :
    mLevelRookPoly ℤ B m =
      mLevelRookPoly ℤ B.init m *
        (Polynomial.X + Polynomial.C (B.colHeight (Fin.last n) : ℤ) -
          Polynomial.C ((n * m : ℕ) : ℤ)) := by
  rw [mLevelRookPoly_def, mLevelRookPoly_def]
  have hrec := sum_mFallingFactorialPoly_recurrence (R := ℤ) (n := n) (m := m)
    (a := fun k ↦ (mLevelRookNumber B.cells m k : ℤ))
    (b := fun k ↦ (mLevelRookNumber B.init.cells m k : ℤ))
    (c := (B.colHeight (Fin.last n) : ℤ))
    (by simp) (by simp [mLevelRookNumber_eq_zero_of_gt_cols B.init m (Nat.lt_succ_self n)])
    (fun k _ ↦ mLevelRookNumber_recurrence_of_dvd hm B hb k)
  simpa [Nat.mul_comm n m] using hrec

/-- Deleting column `c₀` from an `(n + 1)`-column Ferrers board yields an `n`-column Ferrers
board. -/
private def deleteCol {n : ℕ} (B : FerrersBoard (n + 1)) (c₀ : Fin (n + 1)) : FerrersBoard n where
  colHeight i := B.colHeight (c₀.succAbove i)
  mono _ _ hij := B.mono (Fin.strictMono_succAbove c₀ |>.monotone hij)

/-- If all columns at or right of `c₀` have the same height as `c₀`, then `deleteCol B c₀`
coincides with `B.init`. -/
private theorem deleteCol_eq_init {n : ℕ} (B : FerrersBoard (n + 1)) (c₀ : Fin (n + 1))
    (hconst : ∀ j : Fin (n + 1), c₀ ≤ j → B.colHeight j = B.colHeight c₀) :
    deleteCol B c₀ = B.init := by
  ext i
  change B.colHeight (c₀.succAbove i) = B.colHeight i.castSucc
  rcases lt_or_ge i.castSucc c₀ with hlt | hge
  · rw [Fin.succAbove_of_castSucc_lt c₀ i hlt]
  · rw [Fin.succAbove_of_le_castSucc c₀ i hge]
    have h1 : c₀ ≤ i.succ := le_trans hge (Fin.le_of_lt Fin.castSucc_lt_succ)
    rw [hconst i.succ h1, hconst i.castSucc hge]

/-- General column-reindexing invariance for `mLevelRookNumber` along a row-preserving map
`f : ℕ × ℕ → ℕ × ℕ` that is injective on `S₁`, preserves `cellLevel m`, and preserves column
equality. -/
private theorem mLevelRookNumber_image_eq {S₁ : Finset (ℕ × ℕ)} (m k : ℕ) (f : ℕ × ℕ → ℕ × ℕ)
    (hf_inj : Set.InjOn f (S₁ : Set (ℕ × ℕ)))
    (hf_lev : ∀ c ∈ S₁, cellLevel m (f c) = cellLevel m c)
    (hf_col : ∀ c₁ ∈ S₁, ∀ c₂ ∈ S₁, (f c₁).2 = (f c₂).2 ↔ c₁.2 = c₂.2) :
    mLevelRookNumber (S₁.image f) m k = mLevelRookNumber S₁ m k := by
  classical
  have himg_inv : ∀ G, G ⊆ S₁.image f → (S₁.filter fun c ↦ f c ∈ G).image f = G := fun G hG ↦ by
    ext d; simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, h⟩, hfx⟩ ↦ hfx ▸ h, fun hd ↦
      let ⟨c, hcS, hfc⟩ := Finset.mem_image.mp (hG hd); ⟨c, ⟨hcS, hfc.symm ▸ hd⟩, hfc⟩⟩
  rw [mLevelRookNumber_def, mLevelRookNumber_def]
  refine Finset.card_bij (fun G _ ↦ S₁.filter fun c ↦ f c ∈ G) ?_ ?_ ?_
  · intro G hG
    obtain ⟨hmlG, hcard⟩ := Finset.mem_filter.mp hG
    have hml := mem_mLevelRookPlacements.mp hmlG
    refine Finset.mem_filter.mpr ⟨mem_mLevelRookPlacements.mpr ⟨Finset.filter_subset _ _,
      fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩, ?_⟩
    · obtain ⟨hc₁S, hfc₁G⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨hc₂S, hfc₂G⟩ := Finset.mem_filter.mp hc₂
      have hpair := hml.2 (f c₁) hfc₁G (f c₂) hfc₂G (fun heq ↦ hne (hf_inj hc₁S hc₂S heq))
      exact ⟨by rw [← hf_lev c₁ hc₁S, ← hf_lev c₂ hc₂S]; exact hpair.1,
        fun heq ↦ hpair.2 ((hf_col c₁ hc₁S c₂ hc₂S).mpr heq)⟩
    · rw [← Finset.card_image_of_injOn (hf_inj.mono (Finset.filter_subset _ _)),
        himg_inv G hml.1, hcard]
  · intro G₁ hG₁ G₂ hG₂ heq
    rw [← himg_inv G₁ (mem_mLevelRookPlacements.mp (Finset.mem_filter.mp hG₁).1).1,
      ← himg_inv G₂ (mem_mLevelRookPlacements.mp (Finset.mem_filter.mp hG₂).1).1, heq]
  · intro F hF
    obtain ⟨hmlF, hcard⟩ := Finset.mem_filter.mp hF
    have hml := mem_mLevelRookPlacements.mp hmlF
    refine ⟨F.image f, Finset.mem_filter.mpr ⟨mem_mLevelRookPlacements.mpr
      ⟨Finset.image_subset_image hml.1, fun d₁ hd₁ d₂ hd₂ hdne ↦ ?_⟩,
      by rw [Finset.card_image_of_injOn (hf_inj.mono hml.1), hcard]⟩, ?_⟩
    · obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hd₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hd₂
      have hpair := hml.2 c₁ hc₁ c₂ hc₂ (fun h ↦ hdne (congrArg f h))
      rw [hf_lev c₁ (hml.1 hc₁), hf_lev c₂ (hml.1 hc₂)]
      exact ⟨hpair.1, fun heq ↦ hpair.2 ((hf_col c₁ (hml.1 hc₁) c₂ (hml.1 hc₂)).mp heq)⟩
    · ext c; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨hcS, c', hc'F, heq⟩ ↦ (hf_inj (hml.1 hc'F) hcS heq) ▸ hc'F,
        fun hcF ↦ ⟨hml.1 hcF, c, hcF, rfl⟩⟩

/-- Step B: deleting column `c₀` from `B.cells` leaves the same `mLevelRookNumber` as
`(deleteCol B c₀).cells`. -/
private theorem mLevelRookNumber_filter_col_ne {n : ℕ} (B : FerrersBoard (n + 1)) (c₀ : Fin (n + 1))
    (m k : ℕ) :
    mLevelRookNumber (B.cells.filter fun c ↦ c.2 ≠ c₀.1) m k =
      mLevelRookNumber (deleteCol B c₀).cells m k := by
  let shift : ℕ → ℕ := fun j ↦ if j < c₀.1 then j else j + 1
  have hshift_inj : Function.Injective shift := fun a b h ↦ by
    dsimp [shift] at h; split_ifs at h with ha hb <;> omega
  let f : ℕ × ℕ → ℕ × ℕ := fun c ↦ (c.1, shift c.2)
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦
    Prod.ext (Prod.mk.inj h).1 (hshift_inj (Prod.mk.inj h).2)
  have himg : ((deleteCol B c₀).cells).image f = B.cells.filter fun c ↦ c.2 ≠ c₀.1 := by
    ext ⟨r, j⟩
    simp only [Finset.mem_image, Finset.mem_filter, FerrersBoard.mem_cells, f, shift,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨r', j'⟩, ⟨hj', hr'⟩, rfl, rfl⟩
      have hsucc : (c₀.succAbove ⟨j', hj'⟩).1 = if j' < c₀.1 then j' else j' + 1 := by
        by_cases hlt : j' < c₀.1
        · have hcast : (⟨j', hj'⟩ : Fin n).castSucc < c₀ := hlt
          rw [Fin.succAbove_of_castSucc_lt c₀ _ hcast]; simp [hlt]
        · have hge : c₀ ≤ (⟨j', hj'⟩ : Fin n).castSucc := le_of_not_gt hlt
          rw [Fin.succAbove_of_le_castSucc c₀ _ hge]; simp [hlt]
      have hne : (c₀.succAbove ⟨j', hj'⟩).1 ≠ c₀.1 :=
        Fin.val_ne_of_ne (Fin.succAbove_ne c₀ ⟨j', hj'⟩)
      have hj_lt : (if j' < c₀.1 then j' else j' + 1) < n + 1 := by
        rw [← hsucc]; exact (c₀.succAbove ⟨j', hj'⟩).isLt
      have hfin : (⟨if j' < c₀.1 then j' else j' + 1, hj_lt⟩ : Fin (n + 1)) =
          c₀.succAbove ⟨j', hj'⟩ := Fin.ext hsucc.symm
      exact ⟨⟨hj_lt, by simpa [deleteCol, hfin] using hr'⟩, by simpa [hsucc] using hne⟩
    · rintro ⟨⟨hj, hr⟩, hne⟩
      by_cases hlt : j < c₀.1
      · have hj' : j < n := lt_of_lt_of_le hlt (Nat.le_of_lt_succ c₀.isLt)
        have hcast : (⟨j, hj'⟩ : Fin n).castSucc < c₀ := hlt
        have hcol : B.colHeight (c₀.succAbove ⟨j, hj'⟩) = B.colHeight ⟨j, hj⟩ := by
          rw [Fin.succAbove_of_castSucc_lt c₀ _ hcast]; rfl
        exact ⟨(r, j), ⟨hj', by simpa [deleteCol, hcol] using hr⟩, rfl, by simp [hlt]⟩
      · have hj1 : j - 1 < n := by omega
        have hge : c₀ ≤ (⟨j - 1, hj1⟩ : Fin n).castSucc := by change c₀.1 ≤ j - 1; omega
        have hsucc : c₀.succAbove ⟨j - 1, hj1⟩ = ⟨j, hj⟩ := by
          rw [Fin.succAbove_of_le_castSucc c₀ _ hge]; exact Fin.ext (by simp; omega)
        have hnot : ¬ j - 1 < c₀.1 := by omega
        exact ⟨(r, j - 1), ⟨hj1, by simpa [deleteCol, hsucc] using hr⟩, rfl,
          by simp [hnot]; omega⟩
  rw [← himg]
  exact mLevelRookNumber_image_eq m k f (fun _ _ _ _ h ↦ hf_inj h)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ hshift_inj.eq_iff)

/-- Truncate the last zone of `B : FerrersBoard (n + 1)` down to
`mFloor (B.colHeight (Fin.last n)) m`, leaving all earlier zones unchanged. -/
private def floorLastZone {n : ℕ} (B : FerrersBoard (n + 1)) (m : ℕ) : FerrersBoard (n + 1) where
  colHeight i :=
    if mFloor (B.colHeight i) m = mFloor (B.colHeight (Fin.last n)) m then
      mFloor (B.colHeight (Fin.last n)) m
    else
      B.colHeight i
  mono i j hij := by
    dsimp
    have hfl_ij : mFloor (B.colHeight i) m ≤ mFloor (B.colHeight j) m := B.mono_mFloor m hij
    have hfl_in : mFloor (B.colHeight i) m ≤ mFloor (B.colHeight (Fin.last n)) m :=
      B.mono_mFloor m (Fin.le_last i)
    have hfl_jn : mFloor (B.colHeight j) m ≤ mFloor (B.colHeight (Fin.last n)) m :=
      B.mono_mFloor m (Fin.le_last j)
    split_ifs with hi hj hj
    · exact le_rfl
    · exfalso; exact hj (le_antisymm hfl_jn (hi ▸ hfl_ij))
    · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · exfalso; apply hi; simp [mFloor_def]
      · have hq : B.colHeight i / m < B.colHeight (Fin.last n) / m := by
          have hlt := lt_of_le_of_ne hfl_in hi; rw [mFloor_def, mFloor_def] at hlt
          exact Nat.lt_of_mul_lt_mul_right hlt
        exact le_of_lt (lt_of_lt_of_le
          (show B.colHeight i < (B.colHeight i / m + 1) * m by
            rw [Nat.succ_mul, ← mFloor_def]; exact lt_mFloor_add_of_pos _ hmpos)
          (by rw [mFloor_def]; exact Nat.mul_le_mul_right m hq))
    · exact B.mono hij

private theorem floorLastZone_colHeight_last {n : ℕ} (B : FerrersBoard (n + 1)) (m : ℕ) :
    (floorLastZone B m).colHeight (Fin.last n) = mFloor (B.colHeight (Fin.last n)) m := by
  simp [floorLastZone]

private theorem floorLastZone_cells_subset {n : ℕ} (B : FerrersBoard (n + 1)) (m : ℕ) :
    (floorLastZone B m).cells ⊆ B.cells := fun c hc ↦ by
  obtain ⟨hc2, hc1⟩ := ((floorLastZone B m).mem_cells).mp hc
  refine (B.mem_cells).mpr ⟨hc2, ?_⟩
  change c.1 < (floorLastZone B m).colHeight ⟨c.2, hc2⟩ at hc1
  dsimp [floorLastZone] at hc1
  split_ifs at hc1 with heq
  · exact lt_of_lt_of_le hc1 (heq ▸ mFloor_le (B.colHeight ⟨c.2, hc2⟩) m)
  · exact hc1

private theorem card_sdiff_floorLastZone {n : ℕ} (B : FerrersBoard (n + 1)) (m : ℕ) :
    (B.cells \ (floorLastZone B m).cells).card = B.zoneRemainderAt m (Fin.last n) := by
  have hpart :
      B.cells \ (floorLastZone B m).cells =
        (Finset.univ.filter fun i : Fin (n + 1) ↦
            mFloor (B.colHeight i) m = mFloor (B.colHeight (Fin.last n)) m).biUnion
          fun i ↦ (Finset.range (B.colRemainder m i)).image
            fun r ↦ (mFloor (B.colHeight i) m + r, i.1) := by
    ext ⟨row, col⟩
    simp only [Finset.mem_sdiff, FerrersBoard.mem_cells, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hcol, hrow⟩, hnot⟩
      have hle : mFloor (B.colHeight ⟨col, hcol⟩) m ≤ row := by
        by_contra hlt; push Not at hlt; apply hnot; refine ⟨hcol, ?_⟩
        dsimp [floorLastZone]; split_ifs with h <;> [exact h ▸ hlt; exact hrow]
      have heq : mFloor (B.colHeight ⟨col, hcol⟩) m = mFloor (B.colHeight (Fin.last n)) m := by
        by_contra hne; apply hnot; refine ⟨hcol, ?_⟩
        dsimp [floorLastZone]; split_ifs with h <;> [exact absurd h hne; exact hrow]
      exact ⟨⟨col, hcol⟩, heq, row - mFloor (B.colHeight ⟨col, hcol⟩) m,
        by rw [FerrersBoard.colRemainder_def]; omega, by omega, rfl⟩
    · rintro ⟨i, heq, r, hr, rfl, rfl⟩
      have hsum := B.mFloor_add_colRemainder m i
      refine ⟨⟨i.isLt, by change mFloor (B.colHeight i) m + r < B.colHeight i; omega⟩, ?_⟩
      rintro ⟨hcol, hlt⟩
      have hfin : (⟨i.1, hcol⟩ : Fin (n + 1)) = i := Fin.ext rfl
      change mFloor (B.colHeight i) m + r < (floorLastZone B m).colHeight ⟨i.1, hcol⟩ at hlt
      rw [hfin] at hlt; simp only [floorLastZone, heq, ↓reduceIte] at hlt; rw [← heq] at hlt; omega
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.filter fun i : Fin (n + 1) ↦
        mFloor (B.colHeight i) m = mFloor (B.colHeight (Fin.last n)) m) : Set (Fin (n + 1)))
      fun i ↦ (Finset.range (B.colRemainder m i)).image
        fun r ↦ (mFloor (B.colHeight i) m + r, i.1) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun c h₁ h₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h₂
      exact hij (Fin.ext (Prod.mk.inj heq).2.symm)
  rw [hpart, Finset.card_biUnion hdisj, FerrersBoard.zoneRemainderAt_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Nat.add_left_cancel (Prod.mk.inj h).1),
      Finset.card_range]

/-- General single-level decomposition for `mLevelRookNumber`: if `A₀` avoids level `q` and every
cell of `R` lies in level `q`, then `(k + 1)`-placements on `A₀ ∪ R` split into those inside
`A₀` plus choosing one cell `c ∈ R` and a `k`-placement on `A₀` avoiding column `c.2`. -/
private theorem mLevelRookNumber_union_singleLevel (A₀ R : Finset (ℕ × ℕ)) (m q k : ℕ)
    (hA₀ : ∀ d ∈ A₀, cellLevel m d ≠ q) (hR : ∀ c ∈ R, cellLevel m c = q) :
    mLevelRookNumber (A₀ ∪ R) m (k + 1) =
      mLevelRookNumber A₀ m (k + 1) +
        ∑ c ∈ R, mLevelRookNumber (A₀.filter fun d ↦ d.2 ≠ c.2) m k := by
  classical
  let S := (mLevelRookPlacements (A₀ ∪ R) m).filter fun F ↦ F.card = k + 1
  have hsplit : S.card = (S.filter fun F ↦ F ⊆ A₀).card +
      (S.filter fun F ↦ ¬ F ⊆ A₀).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun F ↦ F ⊆ A₀)).symm
  have hsub_eq : S.filter (fun F ↦ F ⊆ A₀) =
      (mLevelRookPlacements A₀ m).filter fun F ↦ F.card = k + 1 := by
    ext F; simp only [S, Finset.mem_filter, mem_mLevelRookPlacements, isMLevelRookPlacement_iff]
    exact ⟨fun ⟨⟨⟨_, hml⟩, hcard⟩, hF⟩ ↦ ⟨⟨hF, hml⟩, hcard⟩,
      fun ⟨⟨hF, hml⟩, hcard⟩ ↦ ⟨⟨⟨hF.trans Finset.subset_union_left, hml⟩, hcard⟩, hF⟩⟩
  have hyes : S.filter (fun F ↦ ¬ F ⊆ A₀) =
      R.biUnion fun c ↦
        ((mLevelRookPlacements (A₀.filter fun d ↦ d.2 ≠ c.2) m).filter
          fun F' ↦ F'.card = k).image (insert c) := by
    ext F; simp only [S, Finset.mem_filter, Finset.not_subset, Finset.mem_biUnion,
      Finset.mem_image, mem_mLevelRookPlacements, isMLevelRookPlacement_iff]
    constructor
    · rintro ⟨⟨⟨hsub, hml⟩, hcard⟩, c, hcF, hcnot⟩
      have hcR : c ∈ R := (Finset.mem_union.mp (hsub hcF)).elim (fun h ↦ absurd h hcnot) id
      refine ⟨c, hcR, F.erase c, ⟨⟨fun d hd ↦ ?_, fun d₁ hd₁ d₂ hd₂ ↦ hml d₁
        (Finset.mem_of_mem_erase hd₁) d₂ (Finset.mem_of_mem_erase hd₂)⟩,
        by rw [Finset.card_erase_of_mem hcF, hcard, Nat.add_sub_cancel]⟩,
        Finset.insert_erase hcF⟩
      obtain ⟨hne, hdF⟩ := Finset.mem_erase.mp hd
      have hdA : d ∈ A₀ := (Finset.mem_union.mp (hsub hdF)).elim id
        fun h ↦ absurd ((hR d h).trans (hR c hcR).symm) (hml d hdF c hcF hne).1
      exact Finset.mem_filter.mpr ⟨hdA, (hml d hdF c hcF hne).2⟩
    · rintro ⟨c, hcR, F', ⟨⟨hsub, hml⟩, hcard⟩, rfl⟩
      have hcnot : c ∉ A₀ := fun hcA ↦ hA₀ c hcA (hR c hcR)
      have hc_notF' : c ∉ F' := fun hcF' ↦ hcnot (Finset.mem_filter.mp (hsub hcF')).1
      refine ⟨⟨⟨fun d hd ↦ (Finset.mem_insert.mp hd).elim
          (fun h ↦ h ▸ Finset.mem_union_right _ hcR)
          (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mp (hsub h)).1),
        fun d₁ hd₁ d₂ hd₂ hne ↦ ?_⟩,
        by rw [Finset.card_insert_of_notMem hc_notF', hcard]⟩,
        c, Finset.mem_insert_self _ _, hcnot⟩
      rcases Finset.mem_insert.mp hd₁ with hc1 | h1 <;>
        rcases Finset.mem_insert.mp hd₂ with hc2 | h2
      · exact (hne (hc1.trans hc2.symm)).elim
      · have hd := Finset.mem_filter.mp (hsub h2)
        exact ⟨fun heq ↦ hA₀ d₂ hd.1 (heq.symm.trans (hc1 ▸ hR c hcR)), hc1 ▸ hd.2.symm⟩
      · have hd := Finset.mem_filter.mp (hsub h1)
        exact ⟨fun heq ↦ hA₀ d₁ hd.1 (heq.trans (hc2 ▸ hR c hcR)), hc2 ▸ hd.2⟩
      · exact hml d₁ h1 d₂ h2 hne
  have hdisj : Set.PairwiseDisjoint (R : Set (ℕ × ℕ)) fun c ↦
      ((mLevelRookPlacements (A₀.filter fun d ↦ d.2 ≠ c.2) m).filter
        fun F' ↦ F'.card = k).image (insert c) := by
    intro c₁ hc₁ c₂ hc₂ hne; refine Finset.disjoint_left.mpr fun F hF₁ hF₂ ↦ ?_
    obtain ⟨F₁, hF₁mem, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨F₂, _, heq⟩ := Finset.mem_image.mp hF₂
    rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self c₂ F₂) with h | h
    · exact hne h.symm
    · exact hA₀ c₂ (Finset.mem_filter.mp
        ((mem_mLevelRookPlacements.mp (Finset.mem_filter.mp hF₁mem).1).1 h)).1 (hR c₂ hc₂)
  have hyes_card : (S.filter fun F ↦ ¬ F ⊆ A₀).card =
      ∑ c ∈ R, mLevelRookNumber (A₀.filter fun d ↦ d.2 ≠ c.2) m k := by
    rw [hyes, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun c hcR ↦ Finset.card_image_of_injOn fun F₁ hF₁ F₂ hF₂ heq ↦ ?_
    have hcnot : c ∉ A₀ := fun hcA ↦ hA₀ c hcA (hR c hcR)
    have h1 : c ∉ F₁ := fun hc ↦ hcnot (Finset.mem_filter.mp
      ((mem_mLevelRookPlacements.mp (Finset.mem_filter.mp hF₁).1).1 hc)).1
    have h2 : c ∉ F₂ := fun hc ↦ hcnot (Finset.mem_filter.mp
      ((mem_mLevelRookPlacements.mp (Finset.mem_filter.mp hF₂).1).1 hc)).1
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
      congrArg (fun G : Finset (ℕ × ℕ) ↦ G.erase c) heq
  change S.card = _; rw [hsplit, hsub_eq, hyes_card]; rfl

/-- Double-counting identity rewriting `∑ c ∈ R, mLevelRookNumber (A₀.filter (·.2 ≠ c.2)) m k` as
a sum over `k`-placements on `A₀` of the number of cells of `R` avoiding their occupied columns. -/
private theorem sum_mLevelRookNumber_filter_col_ne (A₀ R : Finset (ℕ × ℕ)) (m k : ℕ) :
    (∑ c ∈ R, mLevelRookNumber (A₀.filter fun d ↦ d.2 ≠ c.2) m k) =
      ∑ F' ∈ (mLevelRookPlacements A₀ m).filter (fun F ↦ F.card = k),
        (R.filter fun c ↦ ∀ d ∈ F', d.2 ≠ c.2).card := by
  let T₀ := (mLevelRookPlacements A₀ m).filter fun F ↦ F.card = k
  have hterm : ∀ c ∈ R,
      mLevelRookNumber (A₀.filter fun d ↦ d.2 ≠ c.2) m k =
        (T₀.filter fun F' ↦ ∀ d ∈ F', d.2 ≠ c.2).card := fun c _ ↦ by
    rw [mLevelRookNumber_def]; congr 1; ext F'
    simp only [T₀, Finset.mem_filter, mem_mLevelRookPlacements, isMLevelRookPlacement_iff,
      Finset.subset_iff, forall_and]
    tauto
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Step C: `mLevelRookNumber` recurrence linking `B`, `floorLastZone B m`, and
`(floorLastZone B m).init`. -/
private theorem mLevelRookNumber_eq_floorLastZone_add {n m : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard (n + 1)) (k : ℕ) :
    mLevelRookNumber B.cells m (k + 1) =
      mLevelRookNumber (floorLastZone B m).cells m (k + 1) +
        B.zoneRemainderAt m (Fin.last n) *
          mLevelRookNumber (floorLastZone B m).init.cells m k := by
  let Bfl := floorLastZone B m
  let Rtop := B.cells \ Bfl.cells
  let q := B.colHeight (Fin.last n) / m
  have hqm : mFloor (B.colHeight (Fin.last n)) m = q * m := mFloor_def _ _
  have hBfl_lt : ∀ d ∈ Bfl.cells, cellLevel m d ≠ q := fun d hd ↦ by
    obtain ⟨hd2, hd1⟩ := (Bfl.mem_cells).mp hd
    have hle : Bfl.colHeight ⟨d.2, hd2⟩ ≤ q * m := by
      simpa [Bfl, floorLastZone_colHeight_last, hqm] using Bfl.mono (Fin.le_last ⟨d.2, hd2⟩)
    exact ne_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (lt_of_lt_of_le hd1 hle))
  have hRtop_lev : ∀ c ∈ Rtop, cellLevel m c = q := fun c hc ↦ by
    obtain ⟨hcB, hcnot⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨hc2, hc1⟩ := (B.mem_cells).mp hcB
    have hc_ge : q * m ≤ c.1 := by
      by_contra hlt
      push Not at hlt
      apply hcnot
      refine (Bfl.mem_cells).mpr ⟨hc2, ?_⟩
      dsimp [Bfl, floorLastZone]
      split_ifs
      · simpa [hqm] using hlt
      · exact hc1
    have hc_lt : c.1 < (q + 1) * m := by
      have hle : B.colHeight ⟨c.2, hc2⟩ ≤ B.colHeight (Fin.last n) := B.mono (Fin.le_last _)
      have hlt_fl := lt_mFloor_add_of_pos (B.colHeight (Fin.last n)) hm
      rw [Nat.succ_mul, ← hqm]
      omega
    exact (cellLevel_eq_iff hm).mpr ⟨hc_ge, hc_lt⟩
  have hunion : B.cells = Bfl.cells ∪ Rtop :=
    (Finset.union_sdiff_of_subset (floorLastZone_cells_subset B m)).symm
  rw [hunion, mLevelRookNumber_union_singleLevel Bfl.cells Rtop m q k hBfl_lt hRtop_lev]
  congr 1
  have hterm :
      ∑ c ∈ Rtop, mLevelRookNumber (Bfl.cells.filter fun d ↦ d.2 ≠ c.2) m k =
        ∑ _c ∈ Rtop, mLevelRookNumber Bfl.init.cells m k := by
    refine Finset.sum_congr rfl fun c hcR ↦ ?_
    have hc2 : c.2 < n + 1 := (B.mem_cells.mp (Finset.mem_sdiff.mp hcR).1).1
    let c₀ : Fin (n + 1) := ⟨c.2, hc2⟩
    have hc₀_fl : mFloor (B.colHeight c₀) m = mFloor (B.colHeight (Fin.last n)) m := by
      by_contra hne
      apply (Finset.mem_sdiff.mp hcR).2
      refine (Bfl.mem_cells).mpr ⟨hc2, ?_⟩
      have hc1 := (B.mem_cells.mp (Finset.mem_sdiff.mp hcR).1).2
      change c.1 < Bfl.colHeight c₀
      dsimp [Bfl, floorLastZone]
      split_ifs
      exact hc1
    have hconst : ∀ j : Fin (n + 1), c₀ ≤ j → Bfl.colHeight j = Bfl.colHeight c₀ := by
      intro j hj
      have hmj : mFloor (B.colHeight j) m = mFloor (B.colHeight (Fin.last n)) m :=
        le_antisymm (B.mono_mFloor m (Fin.le_last j)) (hc₀_fl ▸ B.mono_mFloor m hj)
      simp [Bfl, floorLastZone, hmj, hc₀_fl]
    have hdel := mLevelRookNumber_filter_col_ne Bfl c₀ m k
    rwa [deleteCol_eq_init Bfl c₀ hconst] at hdel
  rw [hterm, Finset.sum_const, smul_eq_mul, card_sdiff_floorLastZone]

/-- `mFloor` of `floorLastZone B m` at any column agrees with `mFloor` of `B` when $1 \le m$. -/
private theorem mFloor_floorLastZone {n m : ℕ} (hm : 1 ≤ m) (B : FerrersBoard (n + 1))
    (i : Fin (n + 1)) :
    mFloor ((floorLastZone B m).colHeight i) m = mFloor (B.colHeight i) m := by
  dsimp [floorLastZone]; split_ifs with heq
  · rw [← heq, mFloor_def, mFloor_def, Nat.mul_div_cancel _ (by omega : 0 < m)]
  · rfl

/-- When $1 \le m$, each column factor of `(floorLastZone B m).init` equals the corresponding
prefix column factor of `B`. -/
private theorem zoneFactor_floorLastZone_init {n m : ℕ} (hm : 1 ≤ m) (B : FerrersBoard (n + 1))
    (i : Fin n) :
    (if (floorLastZone B m).init.IsZoneEnd m i then
        Polynomial.X + Polynomial.C (mFloor ((floorLastZone B m).init.colHeight i) m : ℤ) -
          Polynomial.C ((i.1 * m : ℕ) : ℤ) +
          Polynomial.C ((floorLastZone B m).init.zoneRemainderAt m i : ℤ)
      else
        Polynomial.X + Polynomial.C (mFloor ((floorLastZone B m).init.colHeight i) m : ℤ) -
          Polynomial.C ((i.1 * m : ℕ) : ℤ)) =
      (if B.IsZoneEnd m i.castSucc then
          Polynomial.X + Polynomial.C (mFloor (B.colHeight i.castSucc) m : ℤ) -
            Polynomial.C ((i.castSucc.1 * m : ℕ) : ℤ) +
            Polynomial.C (B.zoneRemainderAt m i.castSucc : ℤ)
        else
          Polynomial.X + Polynomial.C (mFloor (B.colHeight i.castSucc) m : ℤ) -
            Polynomial.C ((i.castSucc.1 * m : ℕ) : ℤ)) := by
  let Bfl := floorLastZone B m
  have hmfl : ∀ k : Fin n, mFloor (Bfl.init.colHeight k) m = mFloor (B.colHeight k.castSucc) m :=
    fun k ↦ by simpa [Bfl, FerrersBoard.colHeight_init] using mFloor_floorLastZone hm B k.castSucc
  rw [hmfl i, Fin.val_castSucc]
  by_cases hlast : mFloor (B.colHeight i.castSucc) m = mFloor (B.colHeight (Fin.last n)) m
  · have hnot : ¬ B.IsZoneEnd m i.castSucc := fun hend ↦ by
      have hi1 : i.castSucc.1 + 1 < n + 1 := Nat.succ_lt_succ i.isLt
      exact hend hi1 (le_antisymm
        (B.mono_mFloor m (show i.castSucc ≤ ⟨i.castSucc.1 + 1, hi1⟩ from Nat.le_succ _))
        (hlast ▸ B.mono_mFloor m (Fin.le_last ⟨i.castSucc.1 + 1, hi1⟩)))
    have hrem : (floorLastZone B m).init.zoneRemainderAt m i = 0 := by
      rw [FerrersBoard.zoneRemainderAt_def]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_eq := (Finset.mem_filter.mp hk).2; rw [hmfl k, hmfl i, hlast] at hk_eq
      have hcol : (floorLastZone B m).init.colHeight k = mFloor (B.colHeight (Fin.last n)) m := by
        simp [FerrersBoard.colHeight_init, floorLastZone, hk_eq]
      rw [FerrersBoard.colRemainder_def, show mFloor ((floorLastZone B m).init.colHeight k) m =
        mFloor (B.colHeight k.castSucc) m from hmfl k, hk_eq, hcol, Nat.sub_self]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]; split_ifs <;> simp [hrem]
  · have hend_iff : (floorLastZone B m).init.IsZoneEnd m i ↔ B.IsZoneEnd m i.castSucc := by
      constructor
      · intro hend hi1 heq
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi1) with hlt | heq_n
        · exact hend hlt ((hmfl i).trans (heq.trans (hmfl ⟨i.1 + 1, hlt⟩).symm))
        · exact hlast (((Fin.ext heq_n : ⟨i.castSucc.1 + 1, hi1⟩ = Fin.last n) ▸ heq))
      · intro hend hi1 heq
        exact hend (Nat.lt_succ_of_lt hi1) ((hmfl i).symm.trans (heq.trans (hmfl ⟨i.1 + 1, hi1⟩)))
    have hrem_eq :
        (floorLastZone B m).init.zoneRemainderAt m i = B.zoneRemainderAt m i.castSucc := by
      rw [FerrersBoard.zoneRemainderAt_def, FerrersBoard.zoneRemainderAt_def]
      refine Finset.sum_nbij' (fun k : Fin n ↦ k.castSucc)
        (fun k : Fin (n + 1) ↦ if h : k.1 < n then ⟨k.1, h⟩ else i) ?_ ?_ ?_ ?_ ?_
      · intro k hk; have hkeq := (Finset.mem_filter.mp hk).2; rw [hmfl k, hmfl i] at hkeq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeq⟩
      · intro k hk; have hkeq := (Finset.mem_filter.mp hk).2
        have hkn : k.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦
          hlast (((Fin.ext h : k = Fin.last n) ▸ hkeq).symm)
        simp only [hkn, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hmfl ⟨k.1, hkn⟩, hmfl i]; exact hkeq
      · intro k _; simp [k.isLt]
      · intro k hk; have hkeq := (Finset.mem_filter.mp hk).2
        have hkn : k.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦
          hlast (((Fin.ext h : k = Fin.last n) ▸ hkeq).symm)
        exact Fin.ext (by simp [hkn])
      · intro k hk; have hkeq := (Finset.mem_filter.mp hk).2; rw [hmfl k, hmfl i] at hkeq
        have hcol_ne : mFloor (B.colHeight k.castSucc) m ≠ mFloor (B.colHeight (Fin.last n)) m :=
          hkeq.symm ▸ hlast
        have hcol_eq : (floorLastZone B m).init.colHeight k = B.colHeight k.castSucc := by
          simp [FerrersBoard.colHeight_init, floorLastZone, hcol_ne]
        rw [FerrersBoard.colRemainder_def, FerrersBoard.colRemainder_def, hcol_eq]
    simp only [hend_iff, hrem_eq]

/-- Zone factorization over $\mathbb{Z}$ for $m \ge 1$. -/
private theorem mLevelRookPoly_int_eq_zone_prod {n m : ℕ} (hm : 1 ≤ m) (B : FerrersBoard n) :
    mLevelRookPoly ℤ B m =
      ∏ i : Fin n,
        if B.IsZoneEnd m i then
          Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : ℤ) -
            Polynomial.C ((i.1 * m : ℕ) : ℤ) + Polynomial.C (B.zoneRemainderAt m i : ℤ)
        else
          Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : ℤ) -
            Polynomial.C ((i.1 * m : ℕ) : ℤ) := by
  induction n with
  | zero =>
    rw [B.eq_empty, mLevelRookPoly_empty, Fin.prod_univ_zero]
  | succ n ih =>
    let Bfl := floorLastZone B m
    have hpoly_add :
        mLevelRookPoly ℤ B m =
          mLevelRookPoly ℤ Bfl m +
            Polynomial.C (B.zoneRemainderAt m (Fin.last n) : ℤ) * mLevelRookPoly ℤ Bfl.init m := by
      rw [mLevelRookPoly_def, mLevelRookPoly_def, mLevelRookPoly_def]
      exact sum_mFallingFactorialPoly_add_mul (R := ℤ) (n := n) (m := m)
        (r := (B.zoneRemainderAt m (Fin.last n) : ℤ))
        (by simp) (fun k _ ↦ by
          have h := congrArg (Nat.cast : ℕ → ℤ) (mLevelRookNumber_eq_floorLastZone_add hm B k)
          push_cast at h; exact h)
    have hBfl_last : Bfl.colHeight (Fin.last n) = (B.colHeight (Fin.last n) / m) * m := by
      rw [floorLastZone_colHeight_last, mFloor_def]
    have hBfl_mul := mLevelRookPoly_int_eq_init_mul_of_dvd hm Bfl hBfl_last
    have hih :
        mLevelRookPoly ℤ Bfl.init m =
          ∏ i : Fin n,
            if B.IsZoneEnd m i.castSucc then
              Polynomial.X + Polynomial.C (mFloor (B.colHeight i.castSucc) m : ℤ) -
                Polynomial.C ((i.castSucc.1 * m : ℕ) : ℤ) +
                Polynomial.C (B.zoneRemainderAt m i.castSucc : ℤ)
            else
              Polynomial.X + Polynomial.C (mFloor (B.colHeight i.castSucc) m : ℤ) -
                Polynomial.C ((i.castSucc.1 * m : ℕ) : ℤ) := by
      rw [ih Bfl.init]
      exact Finset.prod_congr rfl fun i _ ↦ zoneFactor_floorLastZone_init hm B i
    have hlast_end : B.IsZoneEnd m (Fin.last n) := fun hi ↦ by simp at hi
    rw [Fin.prod_univ_castSucc, ← hih, hpoly_add, hBfl_mul, floorLastZone_colHeight_last]
    simp only [hlast_end, ↓reduceIte, Fin.val_last]
    ring

/-- **Barrese--Loehr--Remmel--Sagan Zone Factorization**:
For any Ferrers board $B = (b_0, \dots, b_{n - 1})$, any $m \ge 1$, and any commutative ring $R$,
$$p_m(B, X) = \prod_{i = 0}^{n - 1} \begin{cases} X + \lfloor b_i \rfloor_m - i m + \rho_{z(i)} &
\text{if $i$ is the last index of its zone $z(i)$,} \\ X + \lfloor b_i \rfloor_m - i m &
\text{otherwise.} \end{cases}$$ -/
theorem mLevelRookPoly_eq_zone_prod (R : Type*) [CommRing R] {n m : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard n) :
    mLevelRookPoly R B m =
      ∏ i : Fin n,
        if B.IsZoneEnd m i then
          Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : R) -
            Polynomial.C ((i.1 * m : ℕ) : R) + Polynomial.C (B.zoneRemainderAt m i : R)
        else
          Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : R) -
            Polynomial.C ((i.1 * m : ℕ) : R) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (mLevelRookPoly_int_eq_zone_prod hm B)
  rw [map_mLevelRookPoly, Polynomial.map_prod] at h
  refine h.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  split_ifs <;> simp

/-- Zone-interval formulation of the zone factorization via `FerrersBoard.IsZone` and
`FerrersBoard.existsUnique_zone_containing`: each column $i$ picks out its unique zone $[s, t]$,
testing $i = t$ and using $\sum_{k = s}^t \rho_k$ as the zone remainder. -/
theorem mLevelRookPoly_eq_zone_prod_existsUnique (R : Type*) [CommRing R] {n m : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard n) :
    mLevelRookPoly R B m =
      ∏ i : Fin n,
        let z := B.existsUnique_zone_containing m i
        let s := z.choose
        let t := z.choose_spec.choose
        let rem := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s ≤ k.1 ∧ k.1 ≤ t),
          B.colRemainder m k
        if i.1 = t then
          Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : R) -
            Polynomial.C ((i.1 * m : ℕ) : R) + Polynomial.C (rem : R)
        else
          Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : R) -
            Polynomial.C ((i.1 * m : ℕ) : R) := by
  rw [mLevelRookPoly_eq_zone_prod R hm B]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only
  have hspec := (B.existsUnique_zone_containing m i).choose_spec.choose_spec
  have hpair := B.isZoneEnd_iff_and_zoneRemainderAt_eq hspec.1 hspec.2.1 hspec.2.2.1
  simp only [hpair.1, hpair.2]

/-- Evaluation form of the zone factorization at any $x \in R$. -/
theorem eval_mLevelRookPoly_eq_zone_prod {R : Type*} [CommRing R] {n m : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard n) (x : R) :
    (∑ k ∈ Finset.range (n + 1),
        (mLevelRookNumber B.cells m k : R) * mFallingFactorial x (n - k) m) =
      ∏ i : Fin n,
        if B.IsZoneEnd m i then
          x + (mFloor (B.colHeight i) m : R) - ((i.1 * m : ℕ) : R) + (B.zoneRemainderAt m i : R)
        else
          x + (mFloor (B.colHeight i) m : R) - ((i.1 * m : ℕ) : R) := by
  have h := congrArg (Polynomial.evalRingHom x) (mLevelRookPoly_eq_zone_prod R hm B)
  rw [mLevelRookPoly_def, map_sum, map_prod] at h
  exact (Finset.sum_congr rfl fun k _ ↦ by simp).symm.trans
    (h.trans (Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp))

/-! ### Section 3: Briggs--Remmel and Goldman--Joichi--White Factorizations -/

/-- On an $m$-singleton board with $m \ge 1$, the zone factor at every column $i$ simplifies to
`X + b_i - i * m`. -/
private theorem zoneFactor_eq_of_isSingletonBoard {R : Type*} [CommRing R] {n m : ℕ}
    {B : FerrersBoard n} (hB : B.IsSingletonBoard m) (i : Fin n) :
    (if B.IsZoneEnd m i then
        Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : R) -
          Polynomial.C ((i.1 * m : ℕ) : R) + Polynomial.C (B.zoneRemainderAt m i : R)
      else
        Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : R) -
          Polynomial.C ((i.1 * m : ℕ) : R)) =
      Polynomial.X + Polynomial.C (B.colHeight i : R) - Polynomial.C ((i.1 * m : ℕ) : R) := by
  have hlt_zero : ∀ k : Fin n, k < i →
      mFloor (B.colHeight k) m = mFloor (B.colHeight i) m → B.colRemainder m k = 0 := by
    intro k hki hfl; by_contra hne
    have hk1 : k.1 + 1 < n := Nat.lt_of_le_of_lt hki i.isLt
    have hlt := hB k hk1 (by rwa [← B.colRemainder_def m k])
    have hle : mFloor (B.colHeight ⟨k.1 + 1, hk1⟩) m ≤ mFloor (B.colHeight i) m :=
      B.mono_mFloor m (show ⟨k.1 + 1, hk1⟩ ≤ i from hki)
    omega
  have hzone_le : ∀ k : Fin n, B.IsZoneEnd m i →
      mFloor (B.colHeight k) m = mFloor (B.colHeight i) m → k ≤ i := by
    intro k hend hfl; by_contra hgt; push Not at hgt
    have hi1 : i.1 + 1 < n := Nat.lt_of_le_of_lt hgt k.isLt
    have h1 : mFloor (B.colHeight i) m ≤ mFloor (B.colHeight ⟨i.1 + 1, hi1⟩) m :=
      B.mono_mFloor m (show i ≤ ⟨i.1 + 1, hi1⟩ from Nat.le_succ i.1)
    have h2 : mFloor (B.colHeight ⟨i.1 + 1, hi1⟩) m ≤ mFloor (B.colHeight k) m :=
      B.mono_mFloor m (show ⟨i.1 + 1, hi1⟩ ≤ k from hgt)
    exact hend hi1 (le_antisymm h1 (hfl ▸ h2))
  by_cases hrem : B.colRemainder m i = 0
  · have hfl : mFloor (B.colHeight i) m = B.colHeight i := by
      have h := B.mFloor_add_colRemainder m i; omega
    split_ifs with hend
    · have hzr : B.zoneRemainderAt m i = 0 := by
        rw [FerrersBoard.zoneRemainderAt_def]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases lt_or_eq_of_le (hzone_le k hend (Finset.mem_filter.mp hk).2) with hlt | rfl
        · exact hlt_zero k hlt (Finset.mem_filter.mp hk).2
        · exact hrem
      simp [hfl, hzr]
    · simp [hfl]
  · have hend : B.IsZoneEnd m i := B.isZoneEnd_of_colRemainder_ne_zero hB hrem
    have hzr : B.zoneRemainderAt m i = B.colRemainder m i := by
      rw [FerrersBoard.zoneRemainderAt_def]
      refine Finset.sum_eq_single i (fun k hk hki ↦ ?_) (fun hnot ↦ ?_)
      · exact hlt_zero k (lt_of_le_of_ne (hzone_le k hend (Finset.mem_filter.mp hk).2) hki)
          (Finset.mem_filter.mp hk).2
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    have hsum := B.mFloor_add_colRemainder m i
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hend h), hzr]
    calc
      Polynomial.X + Polynomial.C (mFloor (B.colHeight i) m : R) -
          Polynomial.C ((i.1 * m : ℕ) : R) + Polynomial.C (B.colRemainder m i : R)
        = Polynomial.X + (Polynomial.C (mFloor (B.colHeight i) m : R) +
            Polynomial.C (B.colRemainder m i : R)) - Polynomial.C ((i.1 * m : ℕ) : R) := by ring
      _ = Polynomial.X + Polynomial.C (B.colHeight i : R) - Polynomial.C ((i.1 * m : ℕ) : R) := by
            rw [← Polynomial.C_add, ← Nat.cast_add, hsum]

/-- **Briggs--Remmel Singleton Board Factorization**:
For any $m$-singleton Ferrers board $B = (b_0, \dots, b_{n - 1})$ with $m \ge 1$ and any
commutative ring $R$,
$$\sum_{k = 0}^n r_{k, m}(B) X\downarrow_{n - k, m} = \prod_{i = 0}^{n - 1} (X + b_i - i m).$$ -/
theorem mLevelRookPoly_eq_prod_of_isSingletonBoard (R : Type*) [CommRing R] {n m : ℕ}
    (hm : 1 ≤ m) {B : FerrersBoard n} (hB : B.IsSingletonBoard m) :
    mLevelRookPoly R B m =
      ∏ i : Fin n,
        (Polynomial.X + Polynomial.C (B.colHeight i : R) - Polynomial.C ((i.1 * m : ℕ) : R)) := by
  rw [mLevelRookPoly_eq_zone_prod R hm B]
  exact Finset.prod_congr rfl fun i _ ↦ zoneFactor_eq_of_isSingletonBoard hB i

/-- Evaluation form of the Briggs--Remmel singleton board factorization at any $x \in R$. -/
theorem eval_mLevelRookPoly_eq_prod_of_isSingletonBoard {R : Type*} [CommRing R] {n m : ℕ}
    (hm : 1 ≤ m) {B : FerrersBoard n} (hB : B.IsSingletonBoard m) (x : R) :
    (∑ k ∈ Finset.range (n + 1),
        (mLevelRookNumber B.cells m k : R) * mFallingFactorial x (n - k) m) =
      ∏ i : Fin n, (x + (B.colHeight i : R) - ((i.1 * m : ℕ) : R)) := by
  have h := congrArg (Polynomial.evalRingHom x)
    (mLevelRookPoly_eq_prod_of_isSingletonBoard R hm hB)
  rw [mLevelRookPoly_def, map_sum, map_prod] at h
  exact (Finset.sum_congr rfl fun k _ ↦ by simp).symm.trans
    (h.trans (Finset.prod_congr rfl fun i _ ↦ by simp))

/-- **Goldman--Joichi--White Factorization Theorem**:
For any Ferrers board $B = (b_0, \dots, b_{n - 1})$ and any commutative ring $R$,
$$\sum_{k = 0}^n r_k(B) X\downarrow_{n - k} = \prod_{i = 0}^{n - 1} (X + b_i - i).$$ -/
theorem rookPolyGJW_eq_prod (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) :
    rookPolyGJW R B =
      ∏ i : Fin n,
        (Polynomial.X + Polynomial.C (B.colHeight i : R) - Polynomial.C (i.1 : R)) := by
  rw [← mLevelRookPoly_one_eq_rookPolyGJW]
  simpa using mLevelRookPoly_eq_prod_of_isSingletonBoard R le_rfl (B.isSingletonBoard_one)

/-- Evaluation form of the Goldman--Joichi--White factorization at any $x \in R$. -/
theorem eval_rookPolyGJW_eq_prod {R : Type*} [CommRing R] {n : ℕ} (B : FerrersBoard n) (x : R) :
    (∑ k ∈ Finset.range (n + 1),
        (rookNumber B.cells k : R) * (fallingFactorialPoly R (n - k)).eval x) =
      ∏ i : Fin n, (x + (B.colHeight i : R) - (i.1 : R)) := by
  have h := congrArg (Polynomial.evalRingHom x) (rookPolyGJW_eq_prod R B)
  rw [rookPolyGJW_def, map_sum, map_prod] at h
  exact (Finset.sum_congr rfl fun k _ ↦ by simp).symm.trans
    (h.trans (Finset.prod_congr rfl fun i _ ↦ by simp))

/-- Explicit evaluation of `rookPolyGJW` on `exFerrersFig2Left = (1, 1, 2, 4)`:
$(X + 1) \cdot X \cdot X \cdot (X + 1) = X^4 + 2 X^3 + X^2$. -/
theorem rookPolyGJW_exFerrersFig2Left :
    rookPolyGJW ℤ exFerrersFig2Left =
      Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
  have h0 : exFerrersFig2Left.colHeight 0 = 1 := by decide
  have h1 : exFerrersFig2Left.colHeight 1 = 1 := by decide
  have h2 : exFerrersFig2Left.colHeight 2 = 2 := by decide
  have h3 : exFerrersFig2Left.colHeight 3 = 4 := by decide
  rw [rookPolyGJW_eq_prod, Fin.prod_univ_four]
  simp [h0, h1, h2, h3]; ring

/-- Equality of two products $\prod_{i \in s} (X + f(i))$ and $\prod_{i \in s} (X + g(i))$ over
$\mathbb{Z}$ implies equality of the multisets of shifts $\{f(i) : i \in s\}$ and
$\{g(i) : i \in s\}$. -/
private theorem multiset_map_eq_of_prod_X_add_C_eq {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∏ i ∈ s, (Polynomial.X + Polynomial.C (f i)) =
      ∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))) :
    s.val.map f = s.val.map g := by
  have hprod : ∀ hfn : ι → ℤ,
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (hfn i))) =
        ((s.val.map fun i ↦ -hfn i).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    intro hfn
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1; ext a
    simp [sub_neg_eq_add]
  rw [hprod f, hprod g] at h
  have hroots := congrArg Polynomial.roots h
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have hneg := congrArg (Multiset.map Neg.neg) hroots
  simpa [Multiset.map_map, Function.comp_def] using hneg

/-- **Goldman--Joichi--White Rook Equivalence Criterion**: two $n$-column Ferrers boards are
rook-equivalent if and only if they have the same multiset of shifted column heights
$\{b_i - i : 0 \le i < n\}$. -/
theorem rookEquiv_iff_multiset_eq {n : ℕ} (B₁ B₂ : FerrersBoard n) :
    RookEquiv B₁.cells B₂.cells ↔
      (Finset.univ.val.map fun i : Fin n ↦ (B₁.colHeight i : ℤ) - i.1) =
        (Finset.univ.val.map fun i : Fin n ↦ (B₂.colHeight i : ℤ) - i.1) := by
  rw [rookEquiv_iff_rookPolyGJW_eq, rookPolyGJW_eq_prod ℤ B₁, rookPolyGJW_eq_prod ℤ B₂]
  simp_rw [add_sub_assoc, ← Polynomial.C_sub]
  constructor
  · exact multiset_map_eq_of_prod_X_add_C_eq Finset.univ _ _
  · intro h
    have hm := congrArg
      (fun ms : Multiset ℤ ↦ (ms.map fun a ↦ Polynomial.X + Polynomial.C a).prod) h
    simpa [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def] using hm

/-! ### Section 4: Level-Number Factorization of the $m$-Level Rook Polynomial -/

/-- Cells of `B` lying in the top `s` levels `n - s, ..., n - 1` (among levels `0, ..., n - 1`). -/
private def topLevelsCells {n : ℕ} (B : FerrersBoard n) (m s : ℕ) : Finset (ℕ × ℕ) :=
  B.cells.filter fun c ↦ n - s ≤ cellLevel m c

private theorem topLevelsCells_zero {n m : ℕ} (hm : 1 ≤ m) {B : FerrersBoard n}
    (hB : ∀ i : Fin n, B.colHeight i ≤ m * n) : topLevelsCells B m 0 = ∅ := by
  rw [topLevelsCells, Finset.filter_eq_empty_iff]
  intro c hc
  obtain ⟨hc2, hc1⟩ := (B.mem_cells).mp hc
  have hlt : c.1 < n * m := lt_of_lt_of_le hc1 (by simpa [Nat.mul_comm] using hB ⟨c.2, hc2⟩)
  have hlev : cellLevel m c < n := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hlt
  omega

private theorem topLevelsCells_succ {n m s : ℕ} (hs : s < n) (B : FerrersBoard n) :
    topLevelsCells B m (s + 1) =
      topLevelsCells B m s ∪ B.cells.filter fun c ↦ cellLevel m c = n - 1 - s := by
  have h1 : n - (s + 1) = n - 1 - s := by omega
  have h2 : n - s = n - 1 - s + 1 := by omega
  ext c; simp only [topLevelsCells, Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨hc, hle⟩ ↦ ?_, ?_⟩
  · by_cases heq : cellLevel m c = n - 1 - s
    · exact Or.inr ⟨hc, heq⟩
    · exact Or.inl ⟨hc, by omega⟩
  · rintro (⟨hc, hle⟩ | ⟨hc, heq⟩) <;> exact ⟨hc, by omega⟩

private theorem mLevelRookNumber_topLevelsCells_succ_eq_zero {n m s : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard n} (hB : ∀ i : Fin n, B.colHeight i ≤ m * n) (hs : s ≤ n) :
    mLevelRookNumber (topLevelsCells B m s) m (s + 1) = 0 := by
  rw [mLevelRookNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF hcard
  have hml := mem_mLevelRookPlacements.mp hF
  have himg_sub : F.image (cellLevel m) ⊆ Finset.Ico (n - s) n := fun l hl ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hcB, hc_ge⟩ := Finset.mem_filter.mp (hml.1 hc)
    obtain ⟨hc2, hc1⟩ := (B.mem_cells).mp hcB
    exact Finset.mem_Ico.mpr ⟨hc_ge, (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
      (lt_of_lt_of_le hc1 (by simpa [Nat.mul_comm] using hB ⟨c.2, hc2⟩))⟩
  have himg_card : (F.image (cellLevel m)).card = s + 1 := by
    rw [← hcard]
    exact Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h ↦ by_contra fun hne ↦
      (hml.2 c₁ hc₁ c₂ hc₂ hne).1 h
  have hle := Finset.card_le_card himg_sub; rw [himg_card, Nat.card_Ico] at hle; omega

private theorem topLevelRookNumber_recurrence {n m s : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard n} (hs : s < n) (k : ℕ) :
    (mLevelRookNumber (topLevelsCells B m (s + 1)) m (k + 1) : ℤ) =
      (mLevelRookNumber (topLevelsCells B m s) m (k + 1) : ℤ) +
        ((B.levelNumber m ⟨s, hs⟩ : ℤ) - (m : ℤ) * (k : ℤ)) *
          (mLevelRookNumber (topLevelsCells B m s) m k : ℤ) := by
  let A₀ := topLevelsCells B m s
  let L := B.cells.filter fun c ↦ cellLevel m c = n - 1 - s
  have hA₀ : ∀ d ∈ A₀, cellLevel m d ≠ n - 1 - s := fun d hd ↦ by
    have := (Finset.mem_filter.mp hd).2; omega
  have hL : ∀ c ∈ L, cellLevel m c = n - 1 - s := fun c hc ↦ (Finset.mem_filter.mp hc).2
  have hL_card : L.card = B.levelNumber m ⟨s, hs⟩ := by rw [FerrersBoard.levelNumber_def]
  have hcard_avail : ∀ F' ∈ (mLevelRookPlacements A₀ m).filter fun F ↦ F.card = k,
      (L.filter fun c ↦ ∀ d ∈ F', d.2 ≠ c.2).card + m * k = B.levelNumber m ⟨s, hs⟩ := by
    intro F' hF'
    obtain ⟨hmlF, hcard⟩ := Finset.mem_filter.mp hF'
    have hml := mem_mLevelRookPlacements.mp hmlF
    have hsplit : L.card = (L.filter fun c ↦ ∀ d ∈ F', d.2 ≠ c.2).card +
        (L.filter fun c ↦ ¬ ∀ d ∈ F', d.2 ≠ c.2).card :=
      (Finset.card_filter_add_card_filter_not (s := L) (fun c ↦ ∀ d ∈ F', d.2 ≠ c.2)).symm
    have hbi : L.filter (fun c ↦ ¬ ∀ d ∈ F', d.2 ≠ c.2) =
        F'.biUnion fun d ↦ B.cells.filter fun c ↦ cellLevel m c = n - 1 - s ∧ c.2 = d.2 := by
      ext c; simp only [L, Finset.mem_filter, not_forall, not_not, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨hcB, hcL⟩, d, hd, hdc⟩ ↦ ⟨d, hd, hcB, hcL, hdc.symm⟩,
        fun ⟨d, hd, hcB, hcL, hdc⟩ ↦ ⟨⟨hcB, hcL⟩, d, hd, hdc.symm⟩⟩
    have hdisj : Set.PairwiseDisjoint (F' : Set (ℕ × ℕ))
        fun d ↦ B.cells.filter fun c ↦ cellLevel m c = n - 1 - s ∧ c.2 = d.2 := by
      intro d₁ hd₁ d₂ hd₂ hne
      refine Finset.disjoint_left.mpr fun c h1 h2 ↦ (hml.2 d₁ hd₁ d₂ hd₂ hne).2 ?_
      exact (Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2
    have hbi_card : (L.filter fun c ↦ ¬ ∀ d ∈ F', d.2 ≠ c.2).card = m * k := by
      rw [hbi, Finset.card_biUnion hdisj]
      have hterm : ∀ d ∈ F',
          (B.cells.filter fun c ↦ cellLevel m c = n - 1 - s ∧ c.2 = d.2).card = m := by
        intro d hd
        obtain ⟨hdB, hd_ge⟩ := Finset.mem_filter.mp (hml.1 hd)
        obtain ⟨hd2, hd1⟩ := (B.mem_cells).mp hdB
        rw [B.card_cells_level_col hm (n - 1 - s) ⟨d.2, hd2⟩]
        have hdm : (n - s) * m ≤ B.colHeight ⟨d.2, hd2⟩ := le_trans
          (Nat.mul_le_mul_right m hd_ge) (le_trans (Nat.div_mul_le_self d.1 m) (le_of_lt hd1))
        have hmle : m ≤ B.colHeight ⟨d.2, hd2⟩ - (n - 1 - s) * m := by
          rw [← show n - 1 - s + 1 = n - s by omega, Nat.succ_mul] at hdm; omega
        exact min_eq_left hmle
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard, Nat.mul_comm]
    omega
  have hrec := mLevelRookNumber_union_singleLevel A₀ L m (n - 1 - s) k hA₀ hL
  rw [← topLevelsCells_succ hs B, sum_mLevelRookNumber_filter_col_ne] at hrec
  rcases eq_or_ne ((mLevelRookPlacements A₀ m).filter fun F ↦ F.card = k) ∅ with hempty | hne
  · have hz : mLevelRookNumber A₀ m k = 0 := by rw [mLevelRookNumber_def, hempty, Finset.card_empty]
    have hzero :
        (∑ F' ∈ (mLevelRookPlacements (topLevelsCells B m s) m).filter fun F ↦ F.card = k,
          (L.filter fun c ↦ ∀ d ∈ F', d.2 ≠ c.2).card) = 0 := by
      dsimp only [A₀] at hempty; rw [hempty, Finset.sum_empty]
    rw [hzero, add_zero] at hrec; dsimp only [A₀] at hrec hz; simp [hrec, hz]
  · obtain ⟨F₀, hF₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hle : m * k ≤ B.levelNumber m ⟨s, hs⟩ := by have := hcard_avail F₀ hF₀; omega
    have hsum :
        (∑ F' ∈ (mLevelRookPlacements A₀ m).filter fun F ↦ F.card = k,
            (L.filter fun c ↦ ∀ d ∈ F', d.2 ≠ c.2).card) =
          (B.levelNumber m ⟨s, hs⟩ - m * k) * mLevelRookNumber A₀ m k := by
      have hterm : ∀ F' ∈ (mLevelRookPlacements A₀ m).filter fun F ↦ F.card = k,
          (L.filter fun c ↦ ∀ d ∈ F', d.2 ≠ c.2).card = B.levelNumber m ⟨s, hs⟩ - m * k := by
        intro F' hF'; have := hcard_avail F' hF'; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, mLevelRookNumber_def]
    dsimp only [A₀] at hrec hsum; rw [hsum] at hrec
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hrec
    push_cast at hcast; rwa [Nat.cast_sub hle, Nat.cast_mul] at hcast

/-- Level-number factorization over $\mathbb{Z}$ for boards with all columns $\le m n$. -/
private theorem mLevelRookPoly_int_eq_level_prod {n m : ℕ} (hm : 1 ≤ m) {B : FerrersBoard n}
    (hB : ∀ i : Fin n, B.colHeight i ≤ m * n) :
    mLevelRookPoly ℤ B m =
      ∏ j : Fin n,
        (Polynomial.X + Polynomial.C (B.levelNumber m j : ℤ) -
          Polynomial.C ((j.1 * m : ℕ) : ℤ)) := by
  let P : ℕ → ℤ[X] := fun s ↦ ∑ k ∈ Finset.range (s + 1),
    Polynomial.C (mLevelRookNumber (topLevelsCells B m s) m k : ℤ) *
      mFallingFactorialPoly ℤ (s - k) m
  have hind : ∀ s (hs : s ≤ n), P s = ∏ j : Fin s,
      (Polynomial.X + Polynomial.C (B.levelNumber m ⟨j.1, lt_of_lt_of_le j.isLt hs⟩ : ℤ) -
        Polynomial.C ((j.1 * m : ℕ) : ℤ)) := by
    intro s; induction s with
    | zero => intro _; simp [P, topLevelsCells_zero hm hB]
    | succ s ih =>
      intro hsn; have hs : s < n := hsn; rw [Fin.prod_univ_castSucc]
      have hih : P s = ∏ i : Fin s,
          (Polynomial.X +
            Polynomial.C (B.levelNumber m ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.isLt hsn⟩ : ℤ) -
            Polynomial.C ((i.castSucc.1 * m : ℕ) : ℤ)) := by
        simpa [Fin.val_castSucc] using ih (le_of_lt hs)
      rw [← hih]
      simpa [P, Nat.mul_comm s m] using sum_mFallingFactorialPoly_recurrence (R := ℤ) (n := s)
        (m := m) (a := fun k ↦ (mLevelRookNumber (topLevelsCells B m (s + 1)) m k : ℤ))
        (b := fun k ↦ (mLevelRookNumber (topLevelsCells B m s) m k : ℤ))
        (c := (B.levelNumber m ⟨s, hs⟩ : ℤ)) (by simp)
        (by simp [mLevelRookNumber_topLevelsCells_succ_eq_zero hm hB (le_of_lt hs)])
        (fun k _ ↦ topLevelRookNumber_recurrence hm hs k)
  simpa [P, mLevelRookPoly_def, topLevelsCells] using hind n le_rfl

/-- **Barrese--Loehr--Remmel--Sagan Level-Number Factorization**:
For any Ferrers board $B = (b_0, \dots, b_{n - 1})$ with all columns $b_i \le m n$, any $m \ge 1$,
and any commutative ring $R$,
$$p_m(B, X) = \prod_{j = 0}^{n - 1} (X + l_j(B) - j m).$$ -/
theorem mLevelRookPoly_eq_level_prod (R : Type*) [CommRing R] {n m : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard n) (hB : ∀ i : Fin n, B.colHeight i ≤ m * n) :
    mLevelRookPoly R B m =
      ∏ j : Fin n,
        (Polynomial.X + Polynomial.C (B.levelNumber m j : R) -
          Polynomial.C ((j.1 * m : ℕ) : R)) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (mLevelRookPoly_int_eq_level_prod hm hB)
  simpa [Polynomial.map_prod] using h

/-- Evaluation form of the level-number factorization at any $x \in R$. -/
theorem eval_mLevelRookPoly_eq_level_prod {R : Type*} [CommRing R] {n m : ℕ} (hm : 1 ≤ m)
    (B : FerrersBoard n) (hB : ∀ i : Fin n, B.colHeight i ≤ m * n) (x : R) :
    (∑ k ∈ Finset.range (n + 1),
        (mLevelRookNumber B.cells m k : R) * mFallingFactorial x (n - k) m) =
      ∏ j : Fin n, (x + (B.levelNumber m j : R) - ((j.1 * m : ℕ) : R)) := by
  have h := congrArg (Polynomial.evalRingHom x) (mLevelRookPoly_eq_level_prod R hm B hB)
  rw [mLevelRookPoly_def, map_sum, map_prod] at h
  exact (Finset.sum_congr rfl fun k _ ↦ by simp).symm.trans
    (h.trans (Finset.prod_congr rfl fun j _ ↦ by simp))

/-- Sharpness witness for `mLevelRookPoly_eq_level_prod`: when some column height exceeds $m n$,
the level-number product formula can fail (`n = 1`, `m = 1`, `b₀ = 2`). -/
theorem not_mLevelRookPoly_eq_level_prod_of_colHeight_gt :
    ∃ (n m : ℕ) (_ : 1 ≤ m) (B : FerrersBoard n),
      mLevelRookPoly ℤ B m ≠
        ∏ j : Fin n,
          (Polynomial.X + Polynomial.C (B.levelNumber m j : ℤ) -
            Polynomial.C ((j.1 * m : ℕ) : ℤ)) := by
  let B : FerrersBoard 1 := ⟨![2], fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  refine ⟨1, 1, le_rfl, B, ?_⟩
  have h1 : mLevelRookPoly ℤ B 1 = Polynomial.X + 2 := by
    rw [mLevelRookPoly_eq_zone_prod ℤ (le_rfl : 1 ≤ 1) B, Fin.prod_univ_one]
    simp [B, FerrersBoard.zoneRemainderAt_def, FerrersBoard.colRemainder_def, mFloor_def]
  have h2 :
      (∏ j : Fin 1, (Polynomial.X + Polynomial.C (B.levelNumber 1 j : ℤ) -
        Polynomial.C ((j.1 * 1 : ℕ) : ℤ))) = Polynomial.X + 1 := by
    rw [Fin.prod_univ_one]
    have hl : B.levelNumber 1 0 = 1 := by decide
    simp [hl]
  rw [h1, h2]
  intro heq; have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) heq; norm_num at hc

/-- Matching multisets of zone shifts and level-number shifts for any Ferrers board with
`∀ i, B.colHeight i ≤ m * n`. -/
theorem multiset_zone_shifts_eq_level_shifts {n m : ℕ} (hm : 1 ≤ m) (B : FerrersBoard n)
    (hB : ∀ i : Fin n, B.colHeight i ≤ m * n) :
    (Finset.univ.val.map fun i : Fin n ↦
        if B.IsZoneEnd m i then
          (mFloor (B.colHeight i) m : ℤ) - (i.1 * m : ℕ) + B.zoneRemainderAt m i
        else
          (mFloor (B.colHeight i) m : ℤ) - (i.1 * m : ℕ)) =
      Finset.univ.val.map fun j : Fin n ↦ (B.levelNumber m j : ℤ) - (j.1 * m : ℕ) := by
  have hz := mLevelRookPoly_eq_zone_prod ℤ hm B
  have hl := mLevelRookPoly_eq_level_prod ℤ hm B hB
  have hlhs :
      (∏ i : Fin n,
          (Polynomial.X +
            Polynomial.C
              (if B.IsZoneEnd m i then
                (mFloor (B.colHeight i) m : ℤ) - (i.1 * m : ℕ) + B.zoneRemainderAt m i
              else
                (mFloor (B.colHeight i) m : ℤ) - (i.1 * m : ℕ)))) = mLevelRookPoly ℤ B m := by
    rw [hz]; exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp [add_sub_assoc, add_assoc]
  have hrhs :
      mLevelRookPoly ℤ B m =
        ∏ j : Fin n, (Polynomial.X + Polynomial.C ((B.levelNumber m j : ℤ) - (j.1 * m : ℕ))) := by
    rw [hl]; simp_rw [add_sub_assoc, ← Polynomial.C_sub]
  exact multiset_map_eq_of_prod_X_add_C_eq Finset.univ _ _ (hlhs.trans hrhs)

/-! ### Section 5: Singleton Agreement and Non-$m$-Level Weight Cancellation -/

/-- **Weighted-File / $m$-Level Polynomial Equality on Singleton Boards**:
For any $m$-singleton Ferrers board $B$ with $m \ge 1$ and any commutative ring $R$,
$$\sum_{k = 0}^n f_{k, m}(B) X\downarrow_{n - k, m} =
\sum_{k = 0}^n r_{k, m}(B) X\downarrow_{n - k, m}.$$ -/
theorem weightedFilePoly_eq_mLevelRookPoly_of_isSingletonBoard (R : Type*) [CommRing R] {n m : ℕ}
    (hm : 1 ≤ m) {B : FerrersBoard n} (hB : B.IsSingletonBoard m) :
    weightedFilePoly R B m = mLevelRookPoly R B m := by
  rw [weightedFilePoly_eq_prod R B m, mLevelRookPoly_eq_prod_of_isSingletonBoard R hm hB]

/-- **Number-level Agreement on Singleton Boards**:
For every $m$-singleton Ferrers board $B$ with $m \ge 1$ and every $k \in \mathbb{N}$,
$f_{k, m}(B) = r_{k, m}(B)$. -/
theorem weightedFileNumber_eq_mLevelRookNumber_of_isSingletonBoard {n m : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard n} (hB : B.IsSingletonBoard m) (k : ℕ) :
    weightedFileNumber B.cells m k = (mLevelRookNumber B.cells m k : ℤ) := by
  rcases le_or_gt k n with hkn | hkn
  · have h := weightedFilePoly_eq_mLevelRookPoly_of_isSingletonBoard ℤ hm hB
    rw [weightedFilePoly_def, mLevelRookPoly_def] at h
    exact eq_of_sum_mFallingFactorialPoly_eq h k hkn
  · rw [weightedFileNumber_eq_zero_of_gt_cols B m hkn, mLevelRookNumber_eq_zero_of_gt_cols B m hkn,
      Nat.cast_zero]

/-- **Non-$m$-Level Weight Cancellation for Fixed $k$**:
For every $m$-singleton Ferrers board $B$ with $m \ge 1$ and every $k \in \mathbb{N}$, the signed
sum of $m$-weights of all non-$m$-level $k$-file placements vanishes:
$$\sum_{F \in \mathcal{F}'_k(B, m)} w_m(F) = 0.$$ -/
theorem sum_mWeight_nonMLevelKFilePlacements_eq_zero {n m : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard n} (hB : B.IsSingletonBoard m) (k : ℕ) :
    ∑ F ∈ nonMLevelKFilePlacements B.cells m k, mWeight m F = 0 := by
  have h1 := weightedFileNumber_eq_mLevelRookNumber_of_isSingletonBoard hm hB k
  have h2 := weightedFileNumber_eq_mLevelRookNumber_add_nonMLevel B.cells m k
  omega

/-- **Total Non-$m$-Level Weight Cancellation**:
For every $m$-singleton Ferrers board $B$ with $m \ge 1$,
$$\sum_{F \in \mathcal{F}'(B, m)} w_m(F) = 0.$$ -/
theorem sum_mWeight_nonMLevelFilePlacements_eq_zero {n m : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard n} (hB : B.IsSingletonBoard m) :
    ∑ F ∈ nonMLevelFilePlacements B.cells m, mWeight m F = 0 := by
  have hmaps : ∀ F ∈ nonMLevelFilePlacements B.cells m, F.card ∈ Finset.range (n + 1) := by
    intro F hF; have hfile := (mem_nonMLevelFilePlacements.mp hF).1
    have hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := fun c₁ hc₁ c₂ hc₂ h2 ↦
      by_contra fun hne ↦ hfile.2 c₁ hc₁ c₂ hc₂ hne h2
    have hsub : F.image Prod.snd ⊆ Finset.range n := fun j hj ↦ by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr ((B.mem_cells).mp (hfile.1 hc)).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← nonMLevelKFilePlacements_eq_filter_card]
  exact sum_mWeight_nonMLevelKFilePlacements_eq_zero hm hB k

/-- Concrete witness that non-$m$-level weight cancellation can fail on a non-singleton board:
on `exBoardFig3` with column heights $(1, 2, 2, 3)$ and $m = 3$,
$\sum_{F \in \mathcal{F}'_2(B, 3)} w_3(F) \ne 0$. -/
theorem exBoardFig3_nonMLevel_sum_ne_zero :
    ∑ F ∈ nonMLevelKFilePlacements exBoardFig3.cells 3 2, mWeight 3 F ≠ 0 := by
  decide

end Papers.arxiv_2312_10855


