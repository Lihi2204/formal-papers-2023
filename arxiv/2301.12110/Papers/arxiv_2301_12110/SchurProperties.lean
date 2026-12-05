module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.RibbonWeights
public import Papers.arxiv_2301_12110.YangBaxter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Relations, Branching, Supersymmetry, Factorization, and Duality

This module formalizes the functional relations for the infinite row transfer operators
`infOpA` and `infOpAHat` (Section 4.1, Proposition `lem:operatorrelationsforinfa`), basic
evaluations, branching rules, and the combinatorial ribbon-chain expansion (Section 5.1,
Examples, Lemma `lem:branching`, Corollary), supersymmetry (Section 5.2, Proposition
`lem:supersymmetry`), $t$-factorization (Section 5.2, Proposition), and duality (Section 5.3,
Theorem `lem:duality`) from Slava Naprienko, *Free fermionic Schur functions* (`arXiv:2301.12110`).

## Formalization Notes

- In Section 5.1 (line 1668), $s_{(1,1)/(1,1);a,b}(x, y)$ has denominator $1 + b_1 y$ in the
  second factor instead of $1 - b_1 x$; `ffSchur_example_self` proves the exact identity with
  $1 - b_1 x$.
- In Section 5.2 (line 1863), the $t$-factorization proposition writes
  $s_{\lambda/\mu;a,b}(t/y)$ instead of $s_{\lambda/\nu;a,b}(t/y)$ in the summand;
  `ffSchur_split_t` formalizes the corrected identity with $s_{\lambda/\nu;a,b}(t/y)$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Private window-stabilization and matrix-product helpers -/

section Helpers

variable {K : Type*} [Field K]

private lemma colLen_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) (j : ℕ) :
    μ.colLen j ≤ lam.colLen j :=
  not_lt.mp fun hlt ↦
    absurd (h (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
      (by rw [YoungDiagram.mem_iff_lt_colLen]; omega)

private lemma rowLen_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) (i : ℕ) :
    μ.rowLen i ≤ lam.rowLen i :=
  not_lt.mp fun hlt ↦
    absurd (h (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
      (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)

private lemma windowBound_subdiagram_le {N M : ℕ} {c : ℤ} {μ ν lam : YoungDiagram}
    (hN : windowNegBound c μ lam ≤ N) (hM : windowPosBound c μ lam ≤ M) (hν : ν ≤ lam) :
    windowNegBound c ⊥ lam ≤ N ∧ windowPosBound c ⊥ lam ≤ M ∧ windowNegBound c μ ν ≤ N ∧
      windowPosBound c μ ν ≤ M ∧ windowNegBound c ν lam ≤ N ∧ windowPosBound c ν lam ≤ M := by
  have := colLen_le_of_le hν 0; have := rowLen_le_of_le hν 0
  simp only [windowNegBound_def, windowPosBound_def, YoungDiagram.colLen_bot,
    YoungDiagram.rowLen_bot, Nat.zero_max] at hN hM ⊢; omega

private lemma windowState_inj_charge {N M : ℕ} {c : ℤ} {μ lam : YoungDiagram}
    (hN : windowNegBound c μ lam ≤ N) (hM : windowPosBound c μ lam ≤ M)
    (heq : windowState N M c μ = windowState N M c lam) : μ = lam := by
  have hb := windowBounds_ineq c μ lam
  refine (alphaSet_inj (c₁ := c) (c₂ := c).mp (Set.ext fun q ↦ ?_)).2
  by_cases hlow : q ≤ -(N : ℤ) + 1
  · exact iff_of_true (mem_alphaSet_of_le (by omega)) (mem_alphaSet_of_le (by omega))
  · by_cases hhigh : (M : ℤ) < q
    · exact iff_of_false (notMem_alphaSet_of_gt (by omega)) (notMem_alphaSet_of_gt (by omega))
    · have hk := congrFun heq ⟨(q + (N : ℤ) - 1).toNat, by omega⟩
      rw [Bool.eq_iff_iff, windowState_eq_true_iff, windowState_eq_true_iff] at hk
      convert hk using 2 <;> (dsimp only; omega)

private lemma card_filter_windowState_eq_charge {N M : ℕ} {c : ℤ} {ν : YoungDiagram}
    (hlow : (ν.colLen 0 : ℤ) ≤ (N : ℤ) + c) (hhigh : (ν.rowLen 0 : ℤ) + c ≤ (M : ℤ)) :
    ((Finset.univ.filter (fun k : Fin (N + M) ↦ windowState N M c ν k = true)).card : ℤ) =
      (N : ℤ) + c := by
  classical
  have himg : (Finset.Icc (-(N : ℤ) + 1) M).filter (· ∈ alphaSet c ν) =
      (Finset.range ((N : ℤ) + c).toNat).image (fun i : ℕ ↦ (ν.rowLen i : ℤ) - (i : ℤ) + c) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, mem_alphaSet_iff, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun ⟨⟨_, _⟩, i, hi⟩ ↦ ⟨i, by_contra fun hge ↦ by
        rw [ν.rowLen_eq_zero_of_colLen_le (by omega)] at hi; omega, hi⟩, fun ⟨i, _, hi⟩ ↦
      have := ν.rowLen_anti 0 i (Nat.zero_le i); ⟨⟨by omega, by omega⟩, i, hi⟩⟩
  have hcard : (Finset.univ.filter (fun k : Fin (N + M) ↦ windowState N M c ν k = true)).card =
      ((Finset.Icc (-(N : ℤ) + 1) M).filter (· ∈ alphaSet c ν)).card :=
    Finset.card_bij (fun (k : Fin (N + M)) _ ↦ (k : ℤ) - (N : ℤ) + 1)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        windowState_eq_true_iff.mp (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) fun q hq ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        exact ⟨⟨(q + (N : ℤ) - 1).toNat, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          windowState_eq_true_iff.mpr (by dsimp only; convert hq.2 using 1; omega)⟩,
          by dsimp only; omega⟩
  rw [hcard, himg, Finset.card_image_of_injective _
    (fun i j h ↦ by have := ν.rowLen_anti i j; have := ν.rowLen_anti j i; omega),
    Finset.card_range, Int.toNat_of_nonneg (by omega)]

private lemma exists_subdiagram_of_isRowAdmissible_charge {N M : ℕ} {c : ℤ} {lam : YoungDiagram}
    (hN : windowNegBound c ⊥ lam ≤ N) (hM : windowPosBound c ⊥ lam ≤ M)
    {v : ColState (N + M)} (hadm : IsRowAdmissible v (windowState N M c lam)) :
    ∃ ν ∈ lam.subdiagrams, v = windowState N M c ν := by
  have hb := windowBounds_ineq c ⊥ lam
  let S : Set ℤ :=
    {q : ℤ | (∃ k : Fin (N + M), (k : ℤ) - (N : ℤ) + 1 = q ∧ v k = true) ∨ q ≤ -(N : ℤ)}
  have hmaya : Abacus.IsMayaSet S := Abacus.isMayaSet_iff.mpr ⟨⟨-(N : ℤ), fun _ h ↦ Or.inr h⟩,
    ⟨M, fun _ hq ↦ hq.elim (fun ⟨k, _, _⟩ ↦ by have := k.isLt; omega) (fun _ ↦ by omega)⟩⟩
  obtain ⟨⟨c', ν⟩, hcν, _⟩ := hmaya.existsUnique_shiftedBetaSet; dsimp only at hcν
  have hv_eq : v = windowState N M c' ν := funext fun k ↦ by
    rw [Bool.eq_iff_iff, windowState_eq_true_iff, alphaSet_def, hcν]
    exact ⟨fun hv ↦ Or.inl ⟨k, rfl, hv⟩,
      fun h ↦ h.elim (fun ⟨k', _, hv⟩ ↦ (Fin.ext (by omega) : k' = k) ▸ hv) (fun _ ↦ by omega)⟩
  have hlow_ν : (ν.colLen 0 : ℤ) ≤ (N : ℤ) + c' := by_contra fun hlt ↦
    (mem_betaSetCompl_compl_iff.mp (mem_betaSetCompl_iff.mpr ⟨0, by simp⟩) :
      1 - (ν.colLen 0 : ℤ) + c' ∉ alphaSet c' ν)
      (by rw [alphaSet_def, hcν]; exact Or.inr (by omega))
  have hrow_ν : (ν.rowLen 0 : ℤ) + c' ≤ (M : ℤ) := by_contra fun hlt ↦ by
    have hmem : (ν.rowLen 0 : ℤ) + c' ∈ S := by
      rw [← hcν, ← alphaSet_def]; exact mem_alphaSet_iff.mpr ⟨0, by simp⟩
    rcases hmem with ⟨k, _, _⟩ | _ <;> omega
  have hc_eq : c' = c := by
    have := card_filter_windowState_eq_charge hlow_ν hrow_ν
    have := card_filter_windowState_eq_charge (c := c) (ν := lam) (N := N) (M := M)
      (by omega) (by omega)
    have hsum : ∀ u : ColState (N + M), (∑ j : Fin (N + M), ((u j).toNat : ℤ)) =
        ((Finset.univ.filter (fun k : Fin (N + M) ↦ u k = true)).card : ℤ) := fun u ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by cases u j <;> simp
    have hdiff := (isRowAdmissible_iff _ _).mp hadm |>.2
    simp only [horizDiff_def, Fin.val_last, Fin.is_lt, Finset.filter_true, Finset.sum_sub_distrib,
      hsum, hv_eq] at hdiff; omega
  subst hc_eq; rw [hv_eq] at hadm
  exact ⟨ν, YoungDiagram.mem_subdiagrams.mpr
    ((isRowAdmissible_windowState_iff_of_le hlow_ν (by omega) hrow_ν (by omega)).mp hadm).1, hv_eq⟩

private lemma sum_windowState_subdiagrams_charge {N M : ℕ} {c : ℤ} {lam : YoungDiagram}
    (hN : windowNegBound c ⊥ lam ≤ N) (hM : windowPosBound c ⊥ lam ≤ M) (g : ColState (N + M) → K)
    (hzero : ∀ mid : ColState (N + M), ¬ IsRowAdmissible mid (windowState N M c lam) → g mid = 0) :
    (∑ mid : ColState (N + M), g mid) = ∑ ν ∈ lam.subdiagrams, g (windowState N M c ν) := by
  classical
  refine (Finset.sum_subset (Finset.subset_univ (lam.subdiagrams.image (windowState N M c)))
    fun mid _ hnot ↦ ?_).symm.trans (Finset.sum_image fun ν₁ hν₁ ν₂ hν₂ heq ↦ ?_)
  · by_contra hne; obtain ⟨ν, hν, rfl⟩ := exists_subdiagram_of_isRowAdmissible_charge hN hM
      (by_contra fun hna ↦ hne (hzero mid hna))
    exact hnot (Finset.mem_image.mpr ⟨ν, hν, rfl⟩)
  · rw [Finset.mem_coe, YoungDiagram.mem_subdiagrams] at hν₁ hν₂
    have := colLen_le_of_le hν₁ 0; have := colLen_le_of_le hν₂ 0
    have := rowLen_le_of_le hν₁ 0; have := rowLen_le_of_le hν₂ 0
    simp only [windowNegBound_def, windowPosBound_def, YoungDiagram.colLen_bot,
      YoungDiagram.rowLen_bot, Nat.zero_max] at hN hM
    exact windowState_inj_charge (by simp [windowNegBound_def]; omega)
      (by simp [windowPosBound_def]; omega) heq

private lemma dualShiftedPowNat_neg_mul_eq_prod_window {R : Type*} [CommRing R] (d : ℤ → R)
    (t : R) (n m : ℕ) :
    dualShiftedPowNat (-t) (dualSeq d) n * dualShiftedPowNat t d m =
      ∏ k : Fin (n + m), (1 - windowSeq n m d k * t) := by
  simp only [windowSeq_apply]
  rw [prod_window_eq_prod_Icc n m (fun q ↦ 1 - d q * t)]
  have hsp : Finset.Icc (-(n : ℤ) + 1) m = Finset.Icc (-(n : ℤ) + 1) 0 ∪ Finset.Icc 1 m := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsp, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]
  congr 1
  · rw [dualShiftedPowNat_dualSeq]
    refine Finset.prod_bij (fun (i : ℕ) _ ↦ -(i : ℤ))
      (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨(-q).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hq; omega),
        by rw [Finset.mem_Icc] at hq; omega⟩) fun _ _ ↦ by ring
  · rw [dualShiftedPowNat_def]
    exact Finset.prod_bij (fun (i : ℕ) _ ↦ (i : ℤ) + 1)
      (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨(q - 1).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hq; omega),
        by rw [Finset.mem_Icc] at hq; omega⟩) fun _ _ ↦ rfl

private lemma dualShiftedPowNat_neg_mul_ne_zero (d : ℤ → K) (t : K) {n m : ℕ}
    (ht_neg : ∀ k < n, 1 - d (-(k : ℤ)) * t ≠ 0)
    (ht_pos : ∀ k < m, 1 - d ((k : ℤ) + 1) * t ≠ 0) :
    dualShiftedPowNat (-t) (dualSeq d) n * dualShiftedPowNat t d m ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [dualShiftedPowNat_dualSeq, Finset.prod_ne_zero_iff]
    intro k hk; simpa only [mul_neg, ← sub_eq_add_neg] using ht_neg k (Finset.mem_range.mp hk)
  · rw [dualShiftedPowNat_def, Finset.prod_ne_zero_iff]
    intro k hk; exact ht_pos k (Finset.mem_range.mp hk)

private lemma list_prod_perm_of_commute {M : Type*} [Monoid M] {l₁ l₂ : List M}
    (hp : l₁.Perm l₂) (hcomm : ∀ a ∈ l₁, ∀ b ∈ l₁, a * b = b * a) :
    l₁.prod = l₂.prod := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.prod_cons]
    rw [ih fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)]
  | swap x y l =>
    simp only [List.prod_cons, ← mul_assoc]
    rw [hcomm y (List.mem_cons_self ..) x (List.mem_cons_of_mem y (List.mem_cons_self ..))]
  | trans hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hcomm).trans
      (ih₂ fun a ha b hb ↦ hcomm a (hp₁.mem_iff.mpr ha) b (hp₁.mem_iff.mpr hb))

private lemma list_prod_ofFn_perm_of_commute {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M)
    (σ : Equiv.Perm (Fin n)) (hcomm : ∀ i j : Fin n, f i * f j = f j * f i) :
    (List.ofFn (f ∘ σ)).prod = (List.ofFn f).prod := by
  have hperm_fin : ((List.finRange n).map σ).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
      (List.nodup_finRange n)).mpr fun i ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  have hperm : (List.ofFn (f ∘ σ)).Perm (List.ofFn f) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
    exact hperm_fin.map f
  refine list_prod_perm_of_commute hperm fun a ha b hb ↦ ?_
  rw [List.mem_ofFn] at ha hb
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  exact hcomm (σ i) (σ j)

private lemma list_prod_opA_perm_x {R : Type*} [CommRing R] {m n : ℕ} (a b : Fin m → R)
    (x y : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun k : Fin n ↦ opA a b (x (σ k)) (y k)).prod =
      (List.ofFn fun k : Fin n ↦ opA a b (x k) (y k)).prod := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => rfl
  | swap_mul f i j hne ih =>
    rw [show (fun k : Fin n ↦ opA a b (x ((Equiv.swap i j * f) k)) (y k)) =
        (fun k : Fin n ↦ opA a b ((x ∘ Equiv.swap i j) (f k)) (y k)) by rfl, ih]
    simp only [Function.comp_apply]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by have := i.isLt; have := j.isLt; omega⟩
    let i0 : Fin (d + 2) := ⟨0, by omega⟩
    let i1 : Fin (d + 2) := ⟨1, by omega⟩
    let τ₁ : Equiv.Perm (Fin (d + 2)) := Equiv.swap i0 i
    let j' : Fin (d + 2) := τ₁.symm j
    have hj'0 : j' ≠ i0 := fun h ↦ hne (by
      have := congrArg τ₁ h; simp [j', τ₁] at this; exact this.symm)
    let τ₂ : Equiv.Perm (Fin (d + 2)) := Equiv.swap i1 j'
    let τ : Equiv.Perm (Fin (d + 2)) := τ₂.trans τ₁
    have hτ0 : τ i0 = i := by
      have h01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
      simp [τ, τ₂, τ₁, Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm]
    have hτ1 : τ i1 = j := by simp [τ, τ₂, j']
    have hcomm1 : ∀ p q : Fin (d + 2),
        opA a b (x (Equiv.swap i j p)) (y p) * opA a b (x (Equiv.swap i j q)) (y q) =
          opA a b (x (Equiv.swap i j q)) (y q) * opA a b (x (Equiv.swap i j p)) (y p) :=
      fun _ _ ↦ opA_comm a b _ _ _ _
    have hcomm2 : ∀ p q : Fin (d + 2),
        opA a b (x p) (y p) * opA a b (x q) (y q) = opA a b (x q) (y q) * opA a b (x p) (y p) :=
      fun _ _ ↦ opA_comm a b _ _ _ _
    rw [← list_prod_ofFn_perm_of_commute (fun k ↦ opA a b (x (Equiv.swap i j k)) (y k)) τ hcomm1,
      ← list_prod_ofFn_perm_of_commute (fun k ↦ opA a b (x k) (y k)) τ hcomm2]
    simp only [Function.comp_apply, List.ofFn_succ, List.prod_cons, ← mul_assoc]
    have h0 : (0 : Fin (d + 2)) = i0 := rfl
    have h1 : (0 : Fin (d + 1)).succ = i1 := rfl
    rw [h0, h1, hτ0, hτ1, Equiv.swap_apply_left, Equiv.swap_apply_right, opA_symm_x]
    congr 1; congr 1; congr 1; funext k
    have hki : τ k.succ.succ ≠ i := fun h ↦ by
      have := τ.injective (h.trans hτ0.symm); exact Fin.succ_ne_zero _ this
    have hkj : τ k.succ.succ ≠ j := fun h ↦ by
      have := congrArg Fin.val (τ.injective (h.trans hτ1.symm))
      simp [i1] at this
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

private lemma list_prod_opA_perm_y {R : Type*} [CommRing R] {m n : ℕ} (a b : Fin m → R)
    (x y : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun k : Fin n ↦ opA a b (x k) (y (σ k))).prod =
      (List.ofFn fun k : Fin n ↦ opA a b (x k) (y k)).prod := by
  have hcomm : ∀ p q : Fin n,
      opA a b (x p) (y (σ p)) * opA a b (x q) (y (σ q)) =
        opA a b (x q) (y (σ q)) * opA a b (x p) (y (σ p)) := fun _ _ ↦ opA_comm a b _ _ _ _
  rw [← list_prod_ofFn_perm_of_commute (fun k ↦ opA a b (x k) (y (σ k))) σ.symm hcomm]
  have hcomp : ((fun k : Fin n ↦ opA a b (x k) (y (σ k))) ∘ σ.symm) =
      fun k : Fin n ↦ opA a b (x (σ.symm k)) (y k) := funext fun k ↦ by simp
  rw [hcomp]
  exact list_prod_opA_perm_x a b x y σ.symm

end Helpers

/-! ### Section 4.1: Functional relations for $\mathcal{A}$ and $\widehat{\mathcal{A}}$
(`lem:operatorrelationsforinfa`) -/

section InfiniteOperatorRelations

variable {K : Type*} [Field K]

/-- **Proposition `lem:operatorrelationsforinfa` (1)** (cancellation for $\mathcal{A}$):
$\langle \mu; c \mid \mathcal{A}_{a,b}(t, -t) \mid \lambda; c \rangle = \delta_{\mu,\lambda}$. -/
theorem infOpA_cancel (a b : ℤ → K) (t : K) (c : ℤ) (μ lam : YoungDiagram)
    (ht_neg : ∀ k < windowNegBound c μ lam, 1 - b (-(k : ℤ)) * t ≠ 0)
    (ht_pos : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * t ≠ 0) :
    infOpA a b t (-t) c μ lam = by classical exact if μ = lam then 1 else 0 := by
  classical
  rw [infOpA_def, finNormOpA_def]
  by_cases h : μ = lam
  · subst h
    rw [ite_eq_left rfl, opA_cancel_eq, ← dualShiftedPowNat_neg_mul_eq_prod_window]
    exact div_self (dualShiftedPowNat_neg_mul_ne_zero b t ht_neg ht_pos)
  · rw [ite_eq_right h,
      opA_cancel_ne _ _ _ (fun heq ↦ h (windowState_inj_charge le_rfl le_rfl heq)), zero_div]

/-- **Proposition `lem:operatorrelationsforinfa` (1)** (cancellation for $\widehat{\mathcal{A}}$):
$\langle \lambda; c \mid \widehat{\mathcal{A}}_{a,b}(t, -t) \mid \mu; c \rangle =
\delta_{\lambda,\mu}$. -/
theorem infOpAHat_cancel (a b : ℤ → K) (t : K) (c : ℤ) (lam μ : YoungDiagram)
    (ht_neg : ∀ k < windowNegBound c μ lam, 1 - a (-(k : ℤ)) * t ≠ 0)
    (ht_pos : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * t ≠ 0) :
    infOpAHat a b t (-t) c lam μ = by classical exact if lam = μ then 1 else 0 := by
  classical
  rw [infOpAHat_def, finNormOpAHat_def]
  by_cases h : lam = μ
  · subst h
    rw [ite_eq_left rfl, dualOpA_cancel_eq, ← dualShiftedPowNat_neg_mul_eq_prod_window]
    exact div_self (dualShiftedPowNat_neg_mul_ne_zero a t ht_neg ht_pos)
  · have hne : windowState (windowNegBound c μ lam) (windowPosBound c μ lam) c lam ≠
        windowState (windowNegBound c μ lam) (windowPosBound c μ lam) c μ :=
      fun heq ↦ h (windowState_inj_charge le_rfl le_rfl heq.symm).symm
    rw [ite_eq_right h, dualOpA_cancel_ne _ _ _ hne, zero_div]

private lemma infOpA_two_step_eq_finNorm (a b : ℤ → K) (x₁ y₁ x₂ y₂ : K) (c : ℤ)
    (μ lam : YoungDiagram)
    (hy₁ : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y₁ ≠ 0)
    (hx₁ : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x₁ ≠ 0)
    (hy₂ : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y₂ ≠ 0)
    (hx₂ : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x₂ ≠ 0) :
    (∑ ν ∈ lam.subdiagrams, infOpA a b x₁ y₁ c μ ν * infOpA a b x₂ y₂ c ν lam) =
      (opA (windowSeq (windowNegBound c μ lam) (windowPosBound c μ lam) a)
          (windowSeq (windowNegBound c μ lam) (windowPosBound c μ lam) b) x₁ y₁ *
        opA (windowSeq (windowNegBound c μ lam) (windowPosBound c μ lam) a)
          (windowSeq (windowNegBound c μ lam) (windowPosBound c μ lam) b) x₂ y₂)
        (windowState (windowNegBound c μ lam) (windowPosBound c μ lam) c μ)
        (windowState (windowNegBound c μ lam) (windowPosBound c μ lam) c lam) /
        ((dualShiftedPowNat y₁ (dualSeq b) (windowNegBound c μ lam) *
            dualShiftedPowNat y₂ (dualSeq b) (windowNegBound c μ lam)) *
          (dualShiftedPowNat x₁ b (windowPosBound c μ lam) *
            dualShiftedPowNat x₂ b (windowPosBound c μ lam))) := by
  set N := windowNegBound c μ lam; set M := windowPosBound c μ lam
  have hb_lam := windowBound_subdiagram_le (N := N) (M := M) le_rfl le_rfl le_rfl
  rw [Matrix.mul_apply, sum_windowState_subdiagrams_charge hb_lam.1 hb_lam.2.1 _ fun mid hnot ↦ by
    have h0 : opA (windowSeq N M a) (windowSeq N M b) x₂ y₂ mid (windowState N M c lam) = 0 := by
      rw [opA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    rw [h0, mul_zero], div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hb := windowBound_subdiagram_le (N := N) (M := M) le_rfl le_rfl
    (YoungDiagram.mem_subdiagrams.mp hν)
  rw [infOpA_eq_finNormOpA a b x₁ y₁ c μ ν hb.2.2.1 hb.2.2.2.1 (fun k _ ↦ hy₁ k) (fun k _ ↦ hx₁ k),
    infOpA_eq_finNormOpA a b x₂ y₂ c ν lam hb.2.2.2.2.1 hb.2.2.2.2.2
      (fun k _ ↦ hy₂ k) (fun k _ ↦ hx₂ k),
    finNormOpA_def, finNormOpA_def]
  ring

private lemma infOpAHat_two_step_eq_finNorm (a b : ℤ → K) (x₁ y₁ x₂ y₂ : K) (c : ℤ)
    (lam μ : YoungDiagram)
    (hy₁ : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y₁ ≠ 0)
    (hx₁ : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x₁ ≠ 0)
    (hy₂ : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y₂ ≠ 0)
    (hx₂ : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x₂ ≠ 0) :
    (∑ ν ∈ lam.subdiagrams, infOpAHat a b x₁ y₁ c lam ν * infOpAHat a b x₂ y₂ c ν μ) =
      (dualOpA (windowSeq (windowNegBound c μ lam) (windowPosBound c μ lam) a)
          (windowSeq (windowNegBound c μ lam) (windowPosBound c μ lam) b) x₁ y₁ *
        dualOpA (windowSeq (windowNegBound c μ lam) (windowPosBound c μ lam) a)
          (windowSeq (windowNegBound c μ lam) (windowPosBound c μ lam) b) x₂ y₂)
        (windowState (windowNegBound c μ lam) (windowPosBound c μ lam) c lam)
        (windowState (windowNegBound c μ lam) (windowPosBound c μ lam) c μ) /
        ((dualShiftedPowNat y₁ (dualSeq a) (windowNegBound c μ lam) *
            dualShiftedPowNat y₂ (dualSeq a) (windowNegBound c μ lam)) *
          (dualShiftedPowNat x₁ a (windowPosBound c μ lam) *
            dualShiftedPowNat x₂ a (windowPosBound c μ lam))) := by
  set N := windowNegBound c μ lam; set M := windowPosBound c μ lam
  have hb_lam := windowBound_subdiagram_le (N := N) (M := M) le_rfl le_rfl le_rfl
  rw [Matrix.mul_apply, sum_windowState_subdiagrams_charge hb_lam.1 hb_lam.2.1 _ fun mid hnot ↦ by
    have h0 : dualOpA (windowSeq N M a) (windowSeq N M b) x₁ y₁
        (windowState N M c lam) mid = 0 := by
      rw [dualOpA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    rw [h0, zero_mul], div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hb := windowBound_subdiagram_le (N := N) (M := M) le_rfl le_rfl
    (YoungDiagram.mem_subdiagrams.mp hν)
  rw [infOpAHat_eq_finNormOpAHat a b x₁ y₁ c lam ν hb.2.2.2.2.1 hb.2.2.2.2.2
      (fun k _ ↦ hy₁ k) (fun k _ ↦ hx₁ k),
    infOpAHat_eq_finNormOpAHat a b x₂ y₂ c ν μ hb.2.2.1 hb.2.2.2.1
      (fun k _ ↦ hy₂ k) (fun k _ ↦ hx₂ k),
    finNormOpAHat_def, finNormOpAHat_def]
  ring

/-- **Proposition `lem:operatorrelationsforinfa` (2)** ($\mathcal{A}$, symmetry in $x$). -/
theorem infOpA_two_step_symm_x (a b : ℤ → K) (x₁ y₁ x₂ y₂ : K) (c : ℤ) (μ lam : YoungDiagram)
    (hy₁ : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y₁ ≠ 0)
    (hx₁ : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x₁ ≠ 0)
    (hy₂ : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y₂ ≠ 0)
    (hx₂ : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x₂ ≠ 0) :
    (∑ ν ∈ lam.subdiagrams, infOpA a b x₁ y₁ c μ ν * infOpA a b x₂ y₂ c ν lam) =
      ∑ ν ∈ lam.subdiagrams, infOpA a b x₂ y₁ c μ ν * infOpA a b x₁ y₂ c ν lam := by
  rw [infOpA_two_step_eq_finNorm a b x₁ y₁ x₂ y₂ c μ lam hy₁ hx₁ hy₂ hx₂,
    infOpA_two_step_eq_finNorm a b x₂ y₁ x₁ y₂ c μ lam hy₁ hx₂ hy₂ hx₁,
    opA_symm_x, mul_comm (dualShiftedPowNat x₁ b _)]

/-- **Proposition `lem:operatorrelationsforinfa` (2)** ($\mathcal{A}$, symmetry in $y$). -/
theorem infOpA_two_step_symm_y (a b : ℤ → K) (x₁ y₁ x₂ y₂ : K) (c : ℤ) (μ lam : YoungDiagram)
    (hy₁ : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y₁ ≠ 0)
    (hx₁ : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x₁ ≠ 0)
    (hy₂ : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y₂ ≠ 0)
    (hx₂ : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x₂ ≠ 0) :
    (∑ ν ∈ lam.subdiagrams, infOpA a b x₁ y₁ c μ ν * infOpA a b x₂ y₂ c ν lam) =
      ∑ ν ∈ lam.subdiagrams, infOpA a b x₁ y₂ c μ ν * infOpA a b x₂ y₁ c ν lam := by
  rw [infOpA_two_step_eq_finNorm a b x₁ y₁ x₂ y₂ c μ lam hy₁ hx₁ hy₂ hx₂,
    infOpA_two_step_eq_finNorm a b x₁ y₂ x₂ y₁ c μ lam hy₂ hx₁ hy₁ hx₂,
    opA_symm_y, mul_comm (dualShiftedPowNat y₁ (dualSeq b) _)]

/-- **Proposition `lem:operatorrelationsforinfa` (2)** ($\mathcal{A}$, commutativity). -/
theorem infOpA_two_step_comm (a b : ℤ → K) (x₁ y₁ x₂ y₂ : K) (c : ℤ) (μ lam : YoungDiagram)
    (hy₁ : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y₁ ≠ 0)
    (hx₁ : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x₁ ≠ 0)
    (hy₂ : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y₂ ≠ 0)
    (hx₂ : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x₂ ≠ 0) :
    (∑ ν ∈ lam.subdiagrams, infOpA a b x₁ y₁ c μ ν * infOpA a b x₂ y₂ c ν lam) =
      ∑ ν ∈ lam.subdiagrams, infOpA a b x₂ y₂ c μ ν * infOpA a b x₁ y₁ c ν lam :=
  (infOpA_two_step_symm_x a b x₁ y₁ x₂ y₂ c μ lam hy₁ hx₁ hy₂ hx₂).trans
    (infOpA_two_step_symm_y a b x₂ y₁ x₁ y₂ c μ lam hy₁ hx₂ hy₂ hx₁)

/-- **Proposition `lem:operatorrelationsforinfa` (2)** ($\widehat{\mathcal{A}}$, symmetry in $x$).
-/
theorem infOpAHat_two_step_symm_x (a b : ℤ → K) (x₁ y₁ x₂ y₂ : K) (c : ℤ) (lam μ : YoungDiagram)
    (hy₁ : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y₁ ≠ 0)
    (hx₁ : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x₁ ≠ 0)
    (hy₂ : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y₂ ≠ 0)
    (hx₂ : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x₂ ≠ 0) :
    (∑ ν ∈ lam.subdiagrams, infOpAHat a b x₁ y₁ c lam ν * infOpAHat a b x₂ y₂ c ν μ) =
      ∑ ν ∈ lam.subdiagrams, infOpAHat a b x₂ y₁ c lam ν * infOpAHat a b x₁ y₂ c ν μ := by
  rw [infOpAHat_two_step_eq_finNorm a b x₁ y₁ x₂ y₂ c lam μ hy₁ hx₁ hy₂ hx₂,
    infOpAHat_two_step_eq_finNorm a b x₂ y₁ x₁ y₂ c lam μ hy₁ hx₂ hy₂ hx₁,
    dualOpA_symm_x, mul_comm (dualShiftedPowNat x₁ a _)]

/-- **Proposition `lem:operatorrelationsforinfa` (2)** ($\widehat{\mathcal{A}}$, symmetry in $y$).
-/
theorem infOpAHat_two_step_symm_y (a b : ℤ → K) (x₁ y₁ x₂ y₂ : K) (c : ℤ) (lam μ : YoungDiagram)
    (hy₁ : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y₁ ≠ 0)
    (hx₁ : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x₁ ≠ 0)
    (hy₂ : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y₂ ≠ 0)
    (hx₂ : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x₂ ≠ 0) :
    (∑ ν ∈ lam.subdiagrams, infOpAHat a b x₁ y₁ c lam ν * infOpAHat a b x₂ y₂ c ν μ) =
      ∑ ν ∈ lam.subdiagrams, infOpAHat a b x₁ y₂ c lam ν * infOpAHat a b x₂ y₁ c ν μ := by
  rw [infOpAHat_two_step_eq_finNorm a b x₁ y₁ x₂ y₂ c lam μ hy₁ hx₁ hy₂ hx₂,
    infOpAHat_two_step_eq_finNorm a b x₁ y₂ x₂ y₁ c lam μ hy₂ hx₁ hy₁ hx₂,
    dualOpA_symm_y, mul_comm (dualShiftedPowNat y₁ (dualSeq a) _)]

/-- **Proposition `lem:operatorrelationsforinfa` (2)** ($\widehat{\mathcal{A}}$, commutativity). -/
theorem infOpAHat_two_step_comm (a b : ℤ → K) (x₁ y₁ x₂ y₂ : K) (c : ℤ) (lam μ : YoungDiagram)
    (hy₁ : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y₁ ≠ 0)
    (hx₁ : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x₁ ≠ 0)
    (hy₂ : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y₂ ≠ 0)
    (hx₂ : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x₂ ≠ 0) :
    (∑ ν ∈ lam.subdiagrams, infOpAHat a b x₁ y₁ c lam ν * infOpAHat a b x₂ y₂ c ν μ) =
      ∑ ν ∈ lam.subdiagrams, infOpAHat a b x₂ y₂ c lam ν * infOpAHat a b x₁ y₁ c ν μ :=
  (infOpAHat_two_step_symm_x a b x₁ y₁ x₂ y₂ c lam μ hy₁ hx₁ hy₂ hx₂).trans
    (infOpAHat_two_step_symm_y a b x₂ y₁ x₁ y₂ c lam μ hy₁ hx₂ hy₂ hx₁)

end InfiniteOperatorRelations

/-! ### Section 5.1: Diagonal evaluations, single-variable ribbons, branching, and ribbon chains -/

section BranchingAndRibbons

variable {K : Type*} [Field K]

/-- Reindexing congruence for `ffSchur` along an equality of arities. -/
theorem ffSchur_congr (a b : ℤ → K) {m n : ℕ} (h : m = n) (x y : Fin m → K)
    (μ lam : YoungDiagram) :
    ffSchur a b x y μ lam =
      ffSchur a b (x ∘ finCongr h.symm) (y ∘ finCongr h.symm) μ lam := by
  subst h; rfl

/-- Reindexing congruence for `dualFFSchur` along an equality of arities. -/
theorem dualFFSchur_congr (a b : ℤ → K) {m n : ℕ} (h : m = n) (x y : Fin m → K)
    (μ lam : YoungDiagram) :
    dualFFSchur a b x y μ lam =
      dualFFSchur a b (x ∘ finCongr h.symm) (y ∘ finCongr h.symm) μ lam := by
  subst h; rfl

/-- Product expression for $s_{\lambda/\lambda;a,b}(x/y)$ in terms of single-row diagonal values.
-/
theorem ffSchur_self_eq_prod_infOpA (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (lam : YoungDiagram) :
    ffSchur a b x y lam lam = ∏ i : Fin n, infOpA a b (x i) (y i) 0 lam lam := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ffSchur_succ, Fin.prod_univ_castSucc,
      Finset.sum_eq_single lam
        (fun ν hν hne ↦ by
          have hnot : ¬ lam ≤ ν := fun hle ↦
            hne (le_antisymm (YoungDiagram.mem_subdiagrams.mp hν) hle)
          rw [ffSchur_eq_zero_of_not_le _ _ _ _ hnot, zero_mul])
        (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) h), ih]
    rfl

/-- **Example (Section 5.1, L1640)**: explicit product formula for $s_{\lambda/\lambda;a,b}(x/y)$.
-/
theorem ffSchur_self (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (lam : YoungDiagram)
    {N : ℕ} (hN : max (lam.colLen 0) (lam.rowLen 0) + 1 ≤ N)
    (hy : ∀ (i : Fin n) (k : ℕ), k < N → 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < N → 1 - b ((k : ℤ) + 1) * x i ≠ 0) :
    ffSchur a b x y lam lam =
      ∏ i : Fin n, ∏ k ∈ Finset.range N,
        ((1 - b ((k : ℤ) + 1 - (lam.colLen k : ℤ)) * x i) / (1 - b ((k : ℤ) + 1) * x i)) *
          ((1 + b ((lam.rowLen k : ℤ) - (k : ℤ)) * y i) / (1 + b (-(k : ℤ)) * y i)) := by
  rw [ffSchur_self_eq_prod_infOpA]
  exact Finset.prod_congr rfl fun i _ ↦ infOpA_diag_zero a b (x i) (y i) lam hN (hy i) (hx i)

/-- **Example (Section 5.1, L1645)**: empty-diagram evaluation $s_{\emptyset/\emptyset;a,b}(x/y)
= 1$. -/
theorem ffSchur_bot_bot (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (hy0 : ∀ i : Fin n, 1 + b 0 * y i ≠ 0) (hx1 : ∀ i : Fin n, 1 - b 1 * x i ≠ 0) :
    ffSchur a b x y ⊥ ⊥ = 1 := by
  rw [ffSchur_self_eq_prod_infOpA]
  exact Finset.prod_eq_one fun i _ ↦ infOpA_bot_bot a b (x i) (y i) (hy0 i) (hx1 i)

/-- Product expression for $\widehat{s}_{\lambda/\lambda;a,b}(x/y)$ in terms of single-row dual
diagonal values. -/
theorem dualFFSchur_self_eq_prod_infOpAHat (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (lam : YoungDiagram) :
    dualFFSchur a b x y lam lam = ∏ i : Fin n, infOpAHat a b (x i) (y i) 0 lam lam := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dualFFSchur_succ, Fin.prod_univ_succ,
      Finset.sum_eq_single lam
        (fun ν hν hne ↦ by
          have hnot : ¬ lam ≤ ν := fun hle ↦
            hne (le_antisymm (YoungDiagram.mem_subdiagrams.mp hν) hle)
          rw [dualFFSchur_eq_zero_of_not_le _ _ _ _ hnot, mul_zero])
        (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) h), ih]
    rfl

/-- Empty-diagram evaluation $\widehat{s}_{\emptyset/\emptyset;a,b}(x/y) = 1$. -/
theorem dualFFSchur_bot_bot (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (hy0 : ∀ i : Fin n, 1 + a 0 * y i ≠ 0) (hx1 : ∀ i : Fin n, 1 - a 1 * x i ≠ 0) :
    dualFFSchur a b x y ⊥ ⊥ = 1 := by
  rw [dualFFSchur_self_eq_prod_infOpAHat]
  exact Finset.prod_eq_one fun i _ ↦ infOpAHat_bot_bot a b (x i) (y i) (hy0 i) (hx1 i)

/-- **Example (Section 5.1, L1648)**: single-variable $s_{\lambda/\mu;a,b}(x/y)$ vanishes when
$\lambda / \mu$ contains a $2 \times 2$ block. -/
theorem ffSchur_one_eq_zero_of_not_noTwoByTwo (a b : ℤ → K) (x y : K) {μ lam : YoungDiagram}
    (h : ¬ HasNoTwoByTwo μ lam) : ffSchur a b ![x] ![y] μ lam = 0 := by
  classical
  rw [ffSchur_one]
  split_ifs with hle
  · exact infOpA_eq_zero_of_not_le_or_twoByTwo a b x y 0 fun h' ↦ h h'.2
  · rfl

/-- **Example (Section 5.1, eq. `eq:onerow`)**: single-variable ribbon product formula
$s_{\lambda/\mu;a,b}(x/y) = s_{\mu/\mu;a,b}(x/y) \prod_{r \in R(\lambda/\mu)}
\mathrm{wt}_{a,b}(r; x, y)$. -/
theorem ffSchur_one_eq_self_mul_prod_ribbonWeight (a b : ℤ → K) (x y : K)
    {μ lam : YoungDiagram} (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam)
    (hy : ∀ k < windowNegBound 0 μ lam, 1 + b (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k < windowPosBound 0 μ lam, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hdiag : ffSchur a b ![x] ![y] μ μ ≠ 0) :
    ffSchur a b ![x] ![y] μ lam =
      ffSchur a b ![x] ![y] μ μ * ∏ r ∈ ribbons μ lam, ribbonWeight a b x y r := by
  classical
  simp only [ffSchur_one, Matrix.cons_val_zero, le_rfl, ↓reduceIte, hle] at hdiag ⊢
  have h := infOpA_div_diag_eq_prod_ribbonWeight a b x y 0 hle hno hy hx hdiag
  rw [shiftSeq_zero, shiftSeq_zero, div_eq_iff hdiag] at h
  rw [h, mul_comm]

/-- **Lemma `lem:branching`** (general splitting for `ffSchur`):
$s_{\lambda/\mu;a,b}(x_1, x_2 / y_1, y_2) =
\sum_{\nu \subseteq \lambda} s_{\nu/\mu;a,b}(x_1/y_1) s_{\lambda/\nu;a,b}(x_2/y_2)$. -/
theorem ffSchur_append (a b : ℤ → K) {m n : ℕ} (x₁ y₁ : Fin m → K) (x₂ y₂ : Fin n → K)
    (μ lam : YoungDiagram) :
    ffSchur a b (Fin.append x₁ x₂) (Fin.append y₁ y₂) μ lam =
      ∑ ν ∈ lam.subdiagrams, ffSchur a b x₁ y₁ μ ν * ffSchur a b x₂ y₂ ν lam := by
  induction n generalizing lam with
  | zero =>
    classical
    have hx : Fin.append x₁ x₂ = x₁ := funext fun i ↦ by
      have hi : i = Fin.castAdd 0 i := Fin.ext rfl
      conv_lhs => rw [hi]
      simp only [Fin.append_left]
    have hy : Fin.append y₁ y₂ = y₁ := funext fun i ↦ by
      have hi : i = Fin.castAdd 0 i := Fin.ext rfl
      conv_lhs => rw [hi]
      simp only [Fin.append_left]
    rw [hx, hy]
    simp only [ffSchur_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single lam (fun _ _ h ↦ ite_eq_right h)
      (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) h), ite_eq_left rfl]
  | succ n ih =>
    have hx_cast : Fin.append x₁ x₂ ∘ Fin.castSucc = Fin.append x₁ (x₂ ∘ Fin.castSucc) :=
      funext fun i ↦ by
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp only [Function.comp_apply, Fin.castSucc_castAdd, Fin.append_left]
        · have h : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
          simp only [Function.comp_apply, h, Fin.append_right]
    have hy_cast : Fin.append y₁ y₂ ∘ Fin.castSucc = Fin.append y₁ (y₂ ∘ Fin.castSucc) :=
      funext fun i ↦ by
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp only [Function.comp_apply, Fin.castSucc_castAdd, Fin.append_left]
        · have h : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
          simp only [Function.comp_apply, h, Fin.append_right]
    have hx_last : Fin.append x₁ x₂ (Fin.last (m + n)) = x₂ (Fin.last n) := by
      have h : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := Fin.ext (by simp)
      rw [h, Fin.append_right]
    have hy_last : Fin.append y₁ y₂ (Fin.last (m + n)) = y₂ (Fin.last n) := by
      have h : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := Fin.ext (by simp)
      rw [h, Fin.append_right]
    rw [ffSchur_succ, hx_cast, hy_cast]
    have hlast_eq : ∀ ρ : YoungDiagram,
        infOpA a b (Fin.append x₁ x₂ (Fin.last (m.add n)))
            (Fin.append y₁ y₂ (Fin.last (m.add n))) 0 ρ lam =
          infOpA a b (x₂ (Fin.last n)) (y₂ (Fin.last n)) 0 ρ lam := fun ρ ↦ by
      change infOpA a b (Fin.append x₁ x₂ (Fin.last (m + n)))
          (Fin.append y₁ y₂ (Fin.last (m + n))) 0 ρ lam = _
      rw [hx_last, hy_last]
    simp_rw [hlast_eq]
    calc
      ∑ ρ ∈ lam.subdiagrams,
          ffSchur a b (Fin.append x₁ (x₂ ∘ Fin.castSucc))
            (Fin.append y₁ (y₂ ∘ Fin.castSucc)) μ ρ *
          infOpA a b (x₂ (Fin.last n)) (y₂ (Fin.last n)) 0 ρ lam
        = ∑ ρ ∈ lam.subdiagrams, ∑ ν ∈ lam.subdiagrams,
            ffSchur a b x₁ y₁ μ ν *
              (ffSchur a b (x₂ ∘ Fin.castSucc) (y₂ ∘ Fin.castSucc) ν ρ *
                infOpA a b (x₂ (Fin.last n)) (y₂ (Fin.last n)) 0 ρ lam) := by
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          rw [ih (x₂ ∘ Fin.castSucc) (y₂ ∘ Fin.castSucc) ρ, Finset.sum_mul]
          have hmul : ∑ ν ∈ ρ.subdiagrams,
              ffSchur a b x₁ y₁ μ ν *
                ffSchur a b (x₂ ∘ Fin.castSucc) (y₂ ∘ Fin.castSucc) ν ρ *
                infOpA a b (x₂ (Fin.last n)) (y₂ (Fin.last n)) 0 ρ lam =
              ∑ ν ∈ ρ.subdiagrams, ffSchur a b x₁ y₁ μ ν *
                (ffSchur a b (x₂ ∘ Fin.castSucc) (y₂ ∘ Fin.castSucc) ν ρ *
                  infOpA a b (x₂ (Fin.last n)) (y₂ (Fin.last n)) 0 ρ lam) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hmul]
          refine Finset.sum_subset (fun ν hν ↦ YoungDiagram.mem_subdiagrams.mpr
              ((YoungDiagram.mem_subdiagrams.mp hν).trans (YoungDiagram.mem_subdiagrams.mp hρ)))
            fun ν _ hnot ↦ ?_
          rw [ffSchur_eq_zero_of_not_le (μ := ν) (lam := ρ) _ _ _ _
            (by simpa [YoungDiagram.mem_subdiagrams] using hnot), zero_mul, mul_zero]
      _ = ∑ ν ∈ lam.subdiagrams, ffSchur a b x₁ y₁ μ ν * ffSchur a b x₂ y₂ ν lam := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [← Finset.mul_sum, ffSchur_succ]

/-- **Lemma `lem:branching`** (single-row snoc form):
$s_{\lambda/\mu;a,b}(x, x_n / y, y_n) =
\sum_{\nu \subseteq \lambda} s_{\nu/\mu;a,b}(x/y) s_{\lambda/\nu;a,b}(x_n/y_n)$. -/
theorem ffSchur_snoc (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (xn yn : K)
    (μ lam : YoungDiagram) :
    ffSchur a b (Fin.snoc x xn) (Fin.snoc y yn) μ lam =
      ∑ ν ∈ lam.subdiagrams, ffSchur a b x y μ ν * ffSchur a b ![xn] ![yn] ν lam := by
  classical
  rw [ffSchur_succ]
  have hx : Fin.snoc x xn ∘ Fin.castSucc = x := funext fun i ↦ by simp
  have hy : Fin.snoc y yn ∘ Fin.castSucc = y := funext fun i ↦ by simp
  rw [hx, hy, Fin.snoc_last, Fin.snoc_last]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [ffSchur_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
    ite_eq_left (YoungDiagram.mem_subdiagrams.mp hν)]

/-- **Branching rule for `dualFFSchur`**:
$\widehat{s}_{\lambda/\mu;a,b}(x_1, x_2 / y_1, y_2) =
\sum_{\nu \subseteq \lambda} \widehat{s}_{\lambda/\nu;a,b}(x_1/y_1)
\widehat{s}_{\nu/\mu;a,b}(x_2/y_2)$. -/
theorem dualFFSchur_append (a b : ℤ → K) {m n : ℕ} (x₁ y₁ : Fin m → K) (x₂ y₂ : Fin n → K)
    (μ lam : YoungDiagram) :
    dualFFSchur a b (Fin.append x₁ x₂) (Fin.append y₁ y₂) μ lam =
      ∑ ν ∈ lam.subdiagrams, dualFFSchur a b x₁ y₁ ν lam * dualFFSchur a b x₂ y₂ μ ν := by
  induction m generalizing lam with
  | zero =>
    classical
    rw [dualFFSchur_congr a b (Nat.zero_add n)]
    have hx : Fin.append x₁ x₂ ∘ finCongr (Nat.zero_add n).symm = x₂ := funext fun i ↦ by
      have h : finCongr (Nat.zero_add n).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
      simp only [Function.comp_apply, h, Fin.append_right]
    have hy : Fin.append y₁ y₂ ∘ finCongr (Nat.zero_add n).symm = y₂ := funext fun i ↦ by
      have h : finCongr (Nat.zero_add n).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
      simp only [Function.comp_apply, h, Fin.append_right]
    rw [hx, hy]
    simp only [dualFFSchur_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single lam (fun _ _ h ↦ ite_eq_right h)
      (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) h), ite_eq_left rfl]
  | succ m ih =>
    rw [dualFFSchur_congr a b (Nat.succ_add m n), dualFFSchur_succ]
    have h0x : (Fin.append x₁ x₂ ∘ finCongr (Nat.succ_add m n).symm) 0 = x₁ 0 := by
      have h : finCongr (Nat.succ_add m n).symm 0 = Fin.castAdd n (0 : Fin (m + 1)) :=
        Fin.ext rfl
      simp only [Function.comp_apply, h, Fin.append_left]
    have h0y : (Fin.append y₁ y₂ ∘ finCongr (Nat.succ_add m n).symm) 0 = y₁ 0 := by
      have h : finCongr (Nat.succ_add m n).symm 0 = Fin.castAdd n (0 : Fin (m + 1)) :=
        Fin.ext rfl
      simp only [Function.comp_apply, h, Fin.append_left]
    have hsx : (Fin.append x₁ x₂ ∘ finCongr (Nat.succ_add m n).symm) ∘ Fin.succ =
        Fin.append (x₁ ∘ Fin.succ) x₂ := funext fun i ↦ by
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · have h : finCongr (Nat.succ_add m n).symm (Fin.castAdd n j).succ =
            Fin.castAdd n j.succ := Fin.ext rfl
        simp only [Function.comp_apply, h, Fin.append_left]
      · have h : finCongr (Nat.succ_add m n).symm (Fin.natAdd m j).succ =
            Fin.natAdd (m + 1) j := Fin.ext (by simp; omega)
        simp only [Function.comp_apply, h, Fin.append_right]
    have hsy : (Fin.append y₁ y₂ ∘ finCongr (Nat.succ_add m n).symm) ∘ Fin.succ =
        Fin.append (y₁ ∘ Fin.succ) y₂ := funext fun i ↦ by
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · have h : finCongr (Nat.succ_add m n).symm (Fin.castAdd n j).succ =
            Fin.castAdd n j.succ := Fin.ext rfl
        simp only [Function.comp_apply, h, Fin.append_left]
      · have h : finCongr (Nat.succ_add m n).symm (Fin.natAdd m j).succ =
            Fin.natAdd (m + 1) j := Fin.ext (by simp; omega)
        simp only [Function.comp_apply, h, Fin.append_right]
    rw [h0x, h0y, hsx, hsy]
    calc
      ∑ ρ ∈ lam.subdiagrams, infOpAHat a b (x₁ 0) (y₁ 0) 0 lam ρ *
          dualFFSchur a b (Fin.append (x₁ ∘ Fin.succ) x₂) (Fin.append (y₁ ∘ Fin.succ) y₂) μ ρ
        = ∑ ρ ∈ lam.subdiagrams, ∑ ν ∈ lam.subdiagrams,
            (infOpAHat a b (x₁ 0) (y₁ 0) 0 lam ρ *
              dualFFSchur a b (x₁ ∘ Fin.succ) (y₁ ∘ Fin.succ) ν ρ) *
            dualFFSchur a b x₂ y₂ μ ν := by
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          rw [ih (x₁ ∘ Fin.succ) (y₁ ∘ Fin.succ) ρ, Finset.mul_sum]
          have hmul : ∑ ν ∈ ρ.subdiagrams,
              infOpAHat a b (x₁ 0) (y₁ 0) 0 lam ρ *
                (dualFFSchur a b (x₁ ∘ Fin.succ) (y₁ ∘ Fin.succ) ν ρ *
                  dualFFSchur a b x₂ y₂ μ ν) =
              ∑ ν ∈ ρ.subdiagrams,
                (infOpAHat a b (x₁ 0) (y₁ 0) 0 lam ρ *
                  dualFFSchur a b (x₁ ∘ Fin.succ) (y₁ ∘ Fin.succ) ν ρ) *
                dualFFSchur a b x₂ y₂ μ ν :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hmul]
          refine Finset.sum_subset (fun ν hν ↦ YoungDiagram.mem_subdiagrams.mpr
              ((YoungDiagram.mem_subdiagrams.mp hν).trans (YoungDiagram.mem_subdiagrams.mp hρ)))
            fun ν _ hnot ↦ ?_
          rw [dualFFSchur_eq_zero_of_not_le _ _ _ _
            (by simpa [YoungDiagram.mem_subdiagrams] using hnot), mul_zero, zero_mul]
      _ = ∑ ν ∈ lam.subdiagrams, dualFFSchur a b x₁ y₁ ν lam * dualFFSchur a b x₂ y₂ μ ν := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [← Finset.sum_mul, dualFFSchur_succ]

/-- Single-row snoc branching for `dualFFSchur`. -/
theorem dualFFSchur_snoc (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (xn yn : K)
    (μ lam : YoungDiagram) :
    dualFFSchur a b (Fin.snoc x xn) (Fin.snoc y yn) μ lam =
      ∑ ν ∈ lam.subdiagrams, dualFFSchur a b x y ν lam * dualFFSchur a b ![xn] ![yn] μ ν := by
  have hx : Fin.snoc x xn = Fin.append x ![xn] := funext fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
      rw [Fin.snoc_last, h, Fin.append_right]; rfl
    · have h : j.castSucc = Fin.castAdd 1 j := Fin.ext rfl
      rw [Fin.snoc_castSucc, h, Fin.append_left]
  have hy : Fin.snoc y yn = Fin.append y ![yn] := funext fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
      rw [Fin.snoc_last, h, Fin.append_right]; rfl
    · have h : j.castSucc = Fin.castAdd 1 j := Fin.ext rfl
      rw [Fin.snoc_castSucc, h, Fin.append_left]
  rw [hx, hy, dualFFSchur_append]

/-- The finite set of $n$-step ribbon chains $\mu = \nu_0 \subseteq \nu_1 \subseteq \dots
\subseteq \nu_n = \lambda$ with no $2 \times 2$ block in any consecutive skew shape
$\nu_{k+1} / \nu_k$. -/
noncomputable def ribbonChains (n : ℕ) (μ lam : YoungDiagram) :
    Finset (Fin (n + 1) → YoungDiagram) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (n + 1) ↦ lam.subdiagrams).filter fun ν ↦
    ν 0 = μ ∧ ν (Fin.last n) = lam ∧
      ∀ k : Fin n, ν k.castSucc ≤ ν k.succ ∧ HasNoTwoByTwo (ν k.castSucc) (ν k.succ)

/-- Membership characterization for `ribbonChains`. -/
theorem mem_ribbonChains_iff {n : ℕ} {μ lam : YoungDiagram} {ν : Fin (n + 1) → YoungDiagram} :
    ν ∈ ribbonChains n μ lam ↔
      ν 0 = μ ∧ ν (Fin.last n) = lam ∧
        ∀ k : Fin n, ν k.castSucc ≤ ν k.succ ∧ HasNoTwoByTwo (ν k.castSucc) (ν k.succ) := by
  classical
  simp only [ribbonChains, Finset.mem_filter, Fintype.mem_piFinset, YoungDiagram.mem_subdiagrams,
    and_iff_right_iff_imp]
  rintro ⟨_, hlast, hstep⟩ i
  have hmono : ∀ a b : Fin (n + 1), a ≤ b → ν a ≤ ν b := fun a b hab ↦ by
    induction hb : b.1 - a.1 generalizing a with
    | zero =>
      have : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
      subst this; exact le_rfl
    | succ d ih =>
      have ha_lt : a.1 < n := by have := Fin.le_def.mp hab; have := b.isLt; omega
      let a' : Fin n := ⟨a.1, ha_lt⟩
      have ha_eq : a = a'.castSucc := Fin.ext rfl
      rw [ha_eq]
      exact (hstep a').1.trans (ih a'.succ (Fin.le_def.mpr (by
        have := Fin.le_def.mp hab; dsimp [a']; omega)) (by dsimp [a']; omega))
  exact (hmono i (Fin.last n) (Fin.le_last i)).trans (le_of_eq hlast)

/-- **Corollary (Combinatorial ribbon formula, Section 5.1, L1700)**:
$s_{\lambda/\mu;a,b}(x/y) = \sum_{\mu = \nu_0 \subseteq \dots \subseteq \nu_n = \lambda}
\prod_{k=1}^n s_{\nu_k/\nu_{k-1};a,b}(x_k/y_k)$, where each $\nu_k / \nu_{k-1}$ contains no
$2 \times 2$ block. -/
theorem ffSchur_eq_sum_ribbonChains (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (μ lam : YoungDiagram) :
    ffSchur a b x y μ lam =
      ∑ ν ∈ ribbonChains n μ lam,
        ∏ k : Fin n, ffSchur a b ![x k] ![y k] (ν k.castSucc) (ν k.succ) := by
  classical
  induction n generalizing lam with
  | zero =>
    simp only [ffSchur_zero, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    by_cases h : μ = lam
    · subst h
      have hcard : ribbonChains 0 μ μ = {fun _ ↦ μ} := by
        ext ν
        simp only [mem_ribbonChains_iff, Finset.mem_singleton, Fin.eq_zero]
        refine ⟨fun ⟨h0, _, _⟩ ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h0,
          fun h ↦ by subst h; exact ⟨rfl, rfl, fun k ↦ Fin.elim0 k⟩⟩
      rw [hcard, Finset.card_singleton, Nat.cast_one, ite_eq_left rfl]
    · have hemp : ribbonChains 0 μ lam = ∅ := by
        ext ν; simp only [mem_ribbonChains_iff, Finset.notMem_empty, iff_false]
        rintro ⟨h0, hlast, _⟩; exact h (h0.symm.trans hlast)
      rw [hemp, Finset.card_empty, Nat.cast_zero, ite_eq_right h]
  | succ n ih =>
    rw [ffSchur_succ]
    let validRho : Finset YoungDiagram := lam.subdiagrams.filter (fun ρ ↦ HasNoTwoByTwo ρ lam)
    have hstep1 : (∑ ρ ∈ lam.subdiagrams,
          ffSchur a b (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) μ ρ *
            infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ lam) =
        ∑ ρ ∈ validRho,
          (∑ ν' ∈ ribbonChains n μ ρ,
            ∏ k : Fin n, ffSchur a b ![x k.castSucc] ![y k.castSucc] (ν' k.castSucc) (ν' k.succ)) *
          ffSchur a b ![x (Fin.last n)] ![y (Fin.last n)] ρ lam := by
      have hsub : validRho ⊆ lam.subdiagrams := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        have hle := YoungDiagram.mem_subdiagrams.mp (Finset.mem_filter.mp hρ).1
        rw [ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) ρ, ffSchur_one, Matrix.cons_val_zero,
          Matrix.cons_val_zero, ite_eq_left hle]; rfl
      · intro ρ hρ hnot
        have hno : ¬ HasNoTwoByTwo ρ lam := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hρ, h⟩)
        rw [infOpA_eq_zero_of_not_le_or_twoByTwo a b _ _ 0 (fun h' ↦ hno h'.2), mul_zero]
    rw [hstep1]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_sigma (s := validRho) (t := fun ρ ↦ ribbonChains n μ ρ)
      (f := fun p ↦
        (∏ k : Fin n, ffSchur a b ![x k.castSucc] ![y k.castSucc] (p.2 k.castSucc) (p.2 k.succ)) *
          ffSchur a b ![x (Fin.last n)] ![y (Fin.last n)] p.1 lam)]
    refine Finset.sum_bij (fun (p : Σ _ : YoungDiagram, Fin (n + 1) → YoungDiagram) _ ↦
        Fin.snoc p.2 lam) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun ν hν ↦ ?_)
      fun p hp ↦ ?_
    · rw [Finset.mem_sigma] at hp
      obtain ⟨hρ_sub, hρ_no⟩ := Finset.mem_filter.mp hp.1
      obtain ⟨h0, hlast, hst⟩ := mem_ribbonChains_iff.mp hp.2
      rw [mem_ribbonChains_iff]
      refine ⟨by simpa [Fin.snoc_zero] using h0, by simp, fun k ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast]
        exact ⟨YoungDiagram.mem_subdiagrams.mp hρ_sub, hρ_no⟩
      · have h1 : j.castSucc.castSucc = j.castSucc.castSucc := rfl
        have h2 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hst j
    · rw [Finset.mem_sigma] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := funext fun i ↦ by
        have := congrFun heq i.castSucc; simpa only [Fin.snoc_castSucc] using this
      have h1 : p₁.1 = p₂.1 := by
        have hp1 := (mem_ribbonChains_iff.mp hp₁.2).2.1
        have hp2 := (mem_ribbonChains_iff.mp hp₂.2).2.1
        rw [← hp1, ← hp2, h2]
      exact Sigma.ext h1 (heq_of_eq h2)
    · obtain ⟨h0, hlast, hst⟩ := mem_ribbonChains_iff.mp hν
      let ρ := ν (Fin.last n).castSucc
      have hρ_last := hst (Fin.last n)
      rw [Fin.succ_last, hlast] at hρ_last
      refine ⟨⟨ρ, ν ∘ Fin.castSucc⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨YoungDiagram.mem_subdiagrams.mpr hρ_last.1, hρ_last.2⟩,
        mem_ribbonChains_iff.mpr ⟨h0, rfl, fun k ↦ hst k.castSucc⟩⟩, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hlast]
      · simp
    · rw [Finset.mem_sigma] at hp
      have hlast := (mem_ribbonChains_iff.mp hp.2).2.1
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, hlast]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
      rw [hk, Fin.snoc_castSucc]

end BranchingAndRibbons

/-! ### Section 5.2–5.3: Supersymmetry (`lem:supersymmetry`), $t$-factorization, and Duality
(`lem:duality`) -/

section SupersymmetryAndDuality

variable {K : Type*} [Field K]

/-- **Proposition `lem:supersymmetry` ($x$-symmetry)**: $s_{\lambda/\mu;a,b}(x/y)$ is symmetric
in the $x$-variables. -/
theorem ffSchur_perm_x (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (σ : Equiv.Perm (Fin n))
    (μ lam : YoungDiagram)
    (hy : ∀ (i : Fin n) (k : ℕ), k < windowNegBound 0 μ lam → 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < windowPosBound 0 μ lam → 1 - b ((k : ℤ) + 1) * x i ≠ 0) :
    ffSchur a b (x ∘ σ) y μ lam = ffSchur a b x y μ lam := by
  set N := windowNegBound 0 μ lam; set M := windowPosBound 0 μ lam
  rw [ffSchur_eq_finNormGrid a b (x ∘ σ) y le_rfl le_rfl hy (fun i k hk ↦ hx (σ i) k hk),
    ffSchur_eq_finNormGrid a b x y le_rfl le_rfl hy hx, finNormGridA_def, finNormGridA_def,
    gridPartitionFn_eq_prod_rowTransferOp, gridPartitionFn_eq_prod_rowTransferOp]
  have hnum : (List.ofFn fun i : Fin n ↦
      rowTransferOp (fun k ↦ vertexWeight ((x ∘ σ) i) (y i) (windowSeq N M a k)
        (windowSeq N M b k)) false false).prod =
      (List.ofFn fun i : Fin n ↦
      rowTransferOp (fun k ↦ vertexWeight (x i) (y i) (windowSeq N M a k)
        (windowSeq N M b k)) false false).prod := by
    simpa only [opA_def, opM_def, Function.comp_apply] using
      list_prod_opA_perm_x (windowSeq N M a) (windowSeq N M b) x y σ
  have hden : (∏ i : Fin n, dualShiftedPowNat (y i) (dualSeq b) N *
        dualShiftedPowNat ((x ∘ σ) i) b M) =
      ∏ i : Fin n, dualShiftedPowNat (y i) (dualSeq b) N * dualShiftedPowNat (x i) b M := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp σ fun i ↦ dualShiftedPowNat (x i) b M
  rw [hnum, hden]

/-- **Proposition `lem:supersymmetry` ($y$-symmetry)**: $s_{\lambda/\mu;a,b}(x/y)$ is symmetric
in the $y$-variables. -/
theorem ffSchur_perm_y (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (σ : Equiv.Perm (Fin n))
    (μ lam : YoungDiagram)
    (hy : ∀ (i : Fin n) (k : ℕ), k < windowNegBound 0 μ lam → 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < windowPosBound 0 μ lam → 1 - b ((k : ℤ) + 1) * x i ≠ 0) :
    ffSchur a b x (y ∘ σ) μ lam = ffSchur a b x y μ lam := by
  set N := windowNegBound 0 μ lam; set M := windowPosBound 0 μ lam
  rw [ffSchur_eq_finNormGrid a b x (y ∘ σ) le_rfl le_rfl (fun i k hk ↦ hy (σ i) k hk) hx,
    ffSchur_eq_finNormGrid a b x y le_rfl le_rfl hy hx, finNormGridA_def, finNormGridA_def,
    gridPartitionFn_eq_prod_rowTransferOp, gridPartitionFn_eq_prod_rowTransferOp]
  have hnum : (List.ofFn fun i : Fin n ↦
      rowTransferOp (fun k ↦ vertexWeight (x i) ((y ∘ σ) i) (windowSeq N M a k)
        (windowSeq N M b k)) false false).prod =
      (List.ofFn fun i : Fin n ↦
      rowTransferOp (fun k ↦ vertexWeight (x i) (y i) (windowSeq N M a k)
        (windowSeq N M b k)) false false).prod := by
    simpa only [opA_def, opM_def, Function.comp_apply] using
      list_prod_opA_perm_y (windowSeq N M a) (windowSeq N M b) x y σ
  have hden : (∏ i : Fin n, dualShiftedPowNat ((y ∘ σ) i) (dualSeq b) N *
        dualShiftedPowNat (x i) b M) =
      ∏ i : Fin n, dualShiftedPowNat (y i) (dualSeq b) N * dualShiftedPowNat (x i) b M := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp σ fun i ↦ dualShiftedPowNat (y i) (dualSeq b) N
  rw [hnum, hden]

/-- **Proposition `lem:supersymmetry` (cancellation)**:
$s_{\lambda/\mu;a,b}(x, t / y, -t) = s_{\lambda/\mu;a,b}(x/y)$. -/
theorem ffSchur_snoc_cancel (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (t : K)
    (μ lam : YoungDiagram)
    (ht_neg : ∀ k < windowNegBound 0 μ lam, 1 - b (-(k : ℤ)) * t ≠ 0)
    (ht_pos : ∀ k < windowPosBound 0 μ lam, 1 - b ((k : ℤ) + 1) * t ≠ 0) :
    ffSchur a b (Fin.snoc x t) (Fin.snoc y (-t)) μ lam = ffSchur a b x y μ lam := by
  classical
  rw [ffSchur_snoc]
  have hterm : ∀ ν ∈ lam.subdiagrams, ffSchur a b ![t] ![-t] ν lam = if ν = lam then 1 else 0 := by
    intro ν hν
    have hb := windowBound_subdiagram_le (N := windowNegBound 0 μ lam) (M := windowPosBound 0 μ lam)
      le_rfl le_rfl (YoungDiagram.mem_subdiagrams.mp hν)
    rw [ffSchur_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
      ite_eq_left (YoungDiagram.mem_subdiagrams.mp hν)]
    exact infOpA_cancel a b t 0 ν lam (fun k hk ↦ ht_neg k (lt_of_lt_of_le hk hb.2.2.2.2.1))
      (fun k hk ↦ ht_pos k (lt_of_lt_of_le hk hb.2.2.2.2.2))
  rw [Finset.sum_congr rfl fun ν hν ↦ by rw [hterm ν hν, mul_ite, mul_one, mul_zero],
    Finset.sum_eq_single lam (fun _ _ h ↦ ite_eq_right h)
      (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) h), ite_eq_left rfl]

/-- Unconditional order-reversed duality between `dualFFSchur` and `ffSchur`:
$\widehat{s}_{\lambda/\mu;a,b}(x/y) = s_{\lambda'/\mu';b',a'}(y^{\mathrm{rev}}/x^{\mathrm{rev}})$.
-/
theorem dualFFSchur_eq_ffSchur_transpose_rev (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (μ lam : YoungDiagram) :
    dualFFSchur a b x y μ lam =
      ffSchur (dualSeq b) (dualSeq a) (y ∘ Fin.rev) (x ∘ Fin.rev) μ.transpose lam.transpose := by
  classical
  induction n generalizing lam with
  | zero =>
    simp only [dualFFSchur_zero, ffSchur_zero]
    by_cases h : μ = lam
    · subst h; simp
    · have h' : μ.transpose ≠ lam.transpose := fun heq ↦
        h (by simpa [YoungDiagram.transpose_transpose] using congrArg YoungDiagram.transpose heq)
      simp [h, h']
  | succ n ih =>
    rw [dualFFSchur_succ, ffSchur_succ]
    have hlast_y : (y ∘ Fin.rev) (Fin.last n) = y 0 := by simp [Fin.rev_last]
    have hlast_x : (x ∘ Fin.rev) (Fin.last n) = x 0 := by simp [Fin.rev_last]
    have hcast_y : (y ∘ Fin.rev) ∘ Fin.castSucc = (y ∘ Fin.succ) ∘ Fin.rev := funext fun i ↦ by
      simp [Fin.rev_castSucc]
    have hcast_x : (x ∘ Fin.rev) ∘ Fin.castSucc = (x ∘ Fin.succ) ∘ Fin.rev := funext fun i ↦ by
      simp [Fin.rev_castSucc]
    rw [hlast_y, hlast_x, hcast_y, hcast_x]
    have htr : ∀ {a b : YoungDiagram}, a ≤ b → a.transpose ≤ b.transpose :=
      fun h _ hm ↦ YoungDiagram.mem_transpose.mpr (h (YoungDiagram.mem_transpose.mp hm))
    refine Finset.sum_bij (fun ν _ ↦ ν.transpose)
      (fun ν hν ↦ YoungDiagram.mem_subdiagrams.mpr (htr (YoungDiagram.mem_subdiagrams.mp hν)))
      (fun ν₁ _ ν₂ _ h ↦ by
        simpa [YoungDiagram.transpose_transpose] using congrArg YoungDiagram.transpose h)
      (fun ν' hν' ↦ ⟨ν'.transpose, YoungDiagram.mem_subdiagrams.mpr
        (by simpa [YoungDiagram.transpose_transpose] using
          htr (YoungDiagram.mem_subdiagrams.mp hν')),
        ν'.transpose_transpose⟩)
      fun ν _ ↦ by rw [ih (x ∘ Fin.succ) (y ∘ Fin.succ) ν, infOpAHat_duality, mul_comm]

/-- **Theorem `lem:duality` (Section 5.3)**:
$\widehat{s}_{\lambda/\mu;a,b}(x/y) = s_{\lambda'/\mu';b',a'}(y/x)$. -/
theorem dualFFSchur_eq_ffSchur_transpose (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (μ lam : YoungDiagram)
    (hy : ∀ (i : Fin n) (k : ℕ), k < windowNegBound 0 μ lam → 1 + a (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < windowPosBound 0 μ lam → 1 - a ((k : ℤ) + 1) * x i ≠ 0) :
    dualFFSchur a b x y μ lam =
      ffSchur (dualSeq b) (dualSeq a) y x μ.transpose lam.transpose := by
  have hneg : windowNegBound 0 μ.transpose lam.transpose = windowPosBound 0 μ lam := by
    simp [windowNegBound_def, windowPosBound_def]
  have hpos : windowPosBound 0 μ.transpose lam.transpose = windowNegBound 0 μ lam := by
    simp [windowNegBound_def, windowPosBound_def]
  have hy' : ∀ (i : Fin n) (k : ℕ), k < windowNegBound 0 μ.transpose lam.transpose →
      1 + dualSeq a (-(k : ℤ)) * x i ≠ 0 := fun i k hk ↦ by
    rw [hneg] at hk
    simpa [dualSeq_apply, neg_mul, ← sub_eq_add_neg] using hx i k hk
  have hx' : ∀ (i : Fin n) (k : ℕ), k < windowPosBound 0 μ.transpose lam.transpose →
      1 - dualSeq a ((k : ℤ) + 1) * y i ≠ 0 := fun i k hk ↦ by
    rw [hpos] at hk
    simpa [dualSeq_apply, neg_mul, sub_neg_eq_add] using hy i k hk
  rw [dualFFSchur_eq_ffSchur_transpose_rev]
  have hrev_x : x ∘ Fin.rev = x ∘ Fin.revPerm := rfl
  have hrev_y : y ∘ Fin.rev = y ∘ Fin.revPerm := rfl
  rw [hrev_x, hrev_y,
    ffSchur_perm_x (dualSeq b) (dualSeq a) y (x ∘ Fin.revPerm) Fin.revPerm _ _
      (fun i k hk ↦ hy' (Fin.revPerm i) k hk) hx',
    ffSchur_perm_y (dualSeq b) (dualSeq a) y x Fin.revPerm _ _ hy' hx']

/-- Dual $x$-symmetry for `dualFFSchur`. -/
theorem dualFFSchur_perm_x (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (σ : Equiv.Perm (Fin n))
    (μ lam : YoungDiagram)
    (hy : ∀ (i : Fin n) (k : ℕ), k < windowNegBound 0 μ lam → 1 + a (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < windowPosBound 0 μ lam → 1 - a ((k : ℤ) + 1) * x i ≠ 0) :
    dualFFSchur a b (x ∘ σ) y μ lam = dualFFSchur a b x y μ lam := by
  have hneg : windowNegBound 0 μ.transpose lam.transpose = windowPosBound 0 μ lam := by
    simp [windowNegBound_def, windowPosBound_def]
  have hpos : windowPosBound 0 μ.transpose lam.transpose = windowNegBound 0 μ lam := by
    simp [windowNegBound_def, windowPosBound_def]
  rw [dualFFSchur_eq_ffSchur_transpose a b (x ∘ σ) y μ lam hy (fun i k hk ↦ hx (σ i) k hk),
    dualFFSchur_eq_ffSchur_transpose a b x y μ lam hy hx]
  exact ffSchur_perm_y (dualSeq b) (dualSeq a) y x σ μ.transpose lam.transpose
    (fun i k hk ↦ by
      rw [hneg] at hk; simpa [dualSeq_apply, neg_mul, ← sub_eq_add_neg] using hx i k hk)
    (fun i k hk ↦ by
      rw [hpos] at hk; simpa [dualSeq_apply, neg_mul, sub_neg_eq_add] using hy i k hk)

/-- Dual $y$-symmetry for `dualFFSchur`. -/
theorem dualFFSchur_perm_y (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (σ : Equiv.Perm (Fin n))
    (μ lam : YoungDiagram)
    (hy : ∀ (i : Fin n) (k : ℕ), k < windowNegBound 0 μ lam → 1 + a (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < windowPosBound 0 μ lam → 1 - a ((k : ℤ) + 1) * x i ≠ 0) :
    dualFFSchur a b x (y ∘ σ) μ lam = dualFFSchur a b x y μ lam := by
  have hneg : windowNegBound 0 μ.transpose lam.transpose = windowPosBound 0 μ lam := by
    simp [windowNegBound_def, windowPosBound_def]
  have hpos : windowPosBound 0 μ.transpose lam.transpose = windowNegBound 0 μ lam := by
    simp [windowNegBound_def, windowPosBound_def]
  rw [dualFFSchur_eq_ffSchur_transpose a b x (y ∘ σ) μ lam (fun i k hk ↦ hy (σ i) k hk) hx,
    dualFFSchur_eq_ffSchur_transpose a b x y μ lam hy hx]
  exact ffSchur_perm_x (dualSeq b) (dualSeq a) y x σ μ.transpose lam.transpose
    (fun i k hk ↦ by
      rw [hneg] at hk; simpa [dualSeq_apply, neg_mul, ← sub_eq_add_neg] using hx i k hk)
    (fun i k hk ↦ by
      rw [hpos] at hk; simpa [dualSeq_apply, neg_mul, sub_neg_eq_add] using hy i k hk)

/-- Dual cancellation property:
$\widehat{s}_{\lambda/\mu;a,b}(x, t / y, -t) = \widehat{s}_{\lambda/\mu;a,b}(x/y)$. -/
theorem dualFFSchur_snoc_cancel (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (t : K)
    (μ lam : YoungDiagram)
    (ht_neg : ∀ k < windowNegBound 0 μ lam, 1 - a (-(k : ℤ)) * t ≠ 0)
    (ht_pos : ∀ k < windowPosBound 0 μ lam, 1 - a ((k : ℤ) + 1) * t ≠ 0) :
    dualFFSchur a b (Fin.snoc x t) (Fin.snoc y (-t)) μ lam = dualFFSchur a b x y μ lam := by
  classical
  by_cases hle : μ ≤ lam
  · rw [dualFFSchur_snoc]
    have hterm : ∀ ν ∈ lam.subdiagrams,
        dualFFSchur a b ![t] ![-t] μ ν = if ν = μ then 1 else 0 := by
      intro ν hν
      rw [dualFFSchur_one, Matrix.cons_val_zero, Matrix.cons_val_zero]
      by_cases hμν : μ ≤ ν
      · rw [ite_eq_left hμν]
        have hb := windowBound_subdiagram_le (N := windowNegBound 0 μ lam)
          (M := windowPosBound 0 μ lam) le_rfl le_rfl (YoungDiagram.mem_subdiagrams.mp hν)
        exact infOpAHat_cancel a b t 0 ν μ (fun k hk ↦ ht_neg k (lt_of_lt_of_le hk hb.2.2.1))
          (fun k hk ↦ ht_pos k (lt_of_lt_of_le hk hb.2.2.2.1))
      · rw [ite_eq_right hμν, ite_eq_right (fun h : ν = μ ↦ hμν (h ▸ le_rfl))]
    rw [Finset.sum_congr rfl fun ν hν ↦ by rw [hterm ν hν, mul_ite, mul_one, mul_zero],
      Finset.sum_eq_single μ (fun _ _ h ↦ ite_eq_right h)
        (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr hle) h), ite_eq_left rfl]
  · rw [dualFFSchur_eq_zero_of_not_le _ _ _ _ hle, dualFFSchur_eq_zero_of_not_le _ _ _ _ hle]

/-- **Single-operator $t$-factorization** (Section 5.2, L1850):
$\mathcal{A}_{a,b}(x, y) = \mathcal{A}_{a,b}(x, -t) \mathcal{A}_{a,b}(t, y)$. -/
theorem infOpA_split_t (a b : ℤ → K) (x y t : K) (c : ℤ) (μ lam : YoungDiagram)
    (hy : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (ht_neg : ∀ k < windowNegBound c μ lam, 1 - b (-(k : ℤ)) * t ≠ 0)
    (ht_pos : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * t ≠ 0) :
    infOpA a b x y c μ lam =
      ∑ ν ∈ lam.subdiagrams, infOpA a b x (-t) c μ ν * infOpA a b t y c ν lam := by
  classical
  have h1 : infOpA a b x y c μ lam =
      ∑ ν ∈ lam.subdiagrams, infOpA a b x y c μ ν * infOpA a b t (-t) c ν lam := by
    have hterm : ∀ ν ∈ lam.subdiagrams, infOpA a b t (-t) c ν lam = if ν = lam then 1 else 0 := by
      intro ν hν
      have hb := windowBound_subdiagram_le (N := windowNegBound c μ lam)
        (M := windowPosBound c μ lam) le_rfl le_rfl (YoungDiagram.mem_subdiagrams.mp hν)
      exact infOpA_cancel a b t c ν lam (fun k hk ↦ ht_neg k (lt_of_lt_of_le hk hb.2.2.2.2.1))
        (fun k hk ↦ ht_pos k (lt_of_lt_of_le hk hb.2.2.2.2.2))
    rw [Finset.sum_congr rfl fun ν hν ↦ by rw [hterm ν hν, mul_ite, mul_one, mul_zero],
      Finset.sum_eq_single lam (fun _ _ h ↦ ite_eq_right h)
        (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) h), ite_eq_left rfl]
  rw [h1]
  exact infOpA_two_step_symm_y a b x y t (-t) c μ lam hy hx
    (fun k hk ↦ by simpa only [mul_neg, ← sub_eq_add_neg] using ht_neg k hk) ht_pos

/-- **Proposition ($t$-factorization, Section 5.2, L1860)** (with L1863 typo
$s_{\lambda/\mu} \to s_{\lambda/\nu}$ corrected):
$s_{\lambda/\mu;a,b}(x/y) = \sum_{\nu \subseteq \lambda}
s_{\nu/\mu;a,b}(x/{-t}) s_{\lambda/\nu;a,b}(t/y)$. -/
theorem ffSchur_split_t (a b : ℤ → K) {n : ℕ} (x y t : Fin n → K) (μ lam : YoungDiagram)
    (hy : ∀ (i : Fin n) (k : ℕ), k < windowNegBound 0 μ lam → 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < windowPosBound 0 μ lam → 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (ht_neg : ∀ (i : Fin n) (k : ℕ), k < windowNegBound 0 μ lam → 1 - b (-(k : ℤ)) * t i ≠ 0)
    (ht_pos : ∀ (i : Fin n) (k : ℕ), k < windowPosBound 0 μ lam → 1 - b ((k : ℤ) + 1) * t i ≠ 0) :
    ffSchur a b x y μ lam =
      ∑ ν ∈ lam.subdiagrams, ffSchur a b x (fun i ↦ -t i) μ ν * ffSchur a b t y ν lam := by
  have hcancel_n : ∀ {m : ℕ} (u : Fin m → K) (ν : YoungDiagram), ν ≤ lam →
      (∀ (i : Fin m) (k : ℕ), k < windowNegBound 0 μ lam → 1 - b (-(k : ℤ)) * u i ≠ 0) →
      (∀ (i : Fin m) (k : ℕ), k < windowPosBound 0 μ lam → 1 - b ((k : ℤ) + 1) * u i ≠ 0) →
      ffSchur a b u (fun i ↦ -u i) ν lam = by classical exact if ν = lam then 1 else 0 := by
    intro m u ν hν hu_neg hu_pos
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : ffSchur a b u (fun i ↦ -u i) ν lam =
          ffSchur a b (Fin.snoc (u ∘ Fin.castSucc) (u (Fin.last m)))
            (Fin.snoc (fun i : Fin m ↦ -u i.castSucc) (-u (Fin.last m))) ν lam := by
        congr 1 <;>
          exact funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      have hb := windowBound_subdiagram_le (N := windowNegBound 0 μ lam)
        (M := windowPosBound 0 μ lam) le_rfl le_rfl hν
      rw [h1, ffSchur_snoc_cancel a b _ _ (u (Fin.last m)) ν lam
        (fun k hk ↦ hu_neg (Fin.last m) k (lt_of_lt_of_le hk hb.2.2.2.2.1))
        (fun k hk ↦ hu_pos (Fin.last m) k (lt_of_lt_of_le hk hb.2.2.2.2.2))]
      exact ih (u ∘ Fin.castSucc) (fun i k hk ↦ hu_neg i.castSucc k hk)
        (fun i k hk ↦ hu_pos i.castSucc k hk)
  have hstep1 : ffSchur a b x y μ lam =
      ffSchur a b (Fin.append x t) (Fin.append y (fun i ↦ -t i)) μ lam := by
    classical
    rw [ffSchur_append]
    rw [Finset.sum_congr rfl fun ν hν ↦ by
        rw [hcancel_n t ν (YoungDiagram.mem_subdiagrams.mp hν) ht_neg ht_pos,
          mul_ite, mul_one, mul_zero],
      Finset.sum_eq_single lam (fun _ _ h ↦ ite_eq_right h)
        (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) h), ite_eq_left rfl]
  let swapHalf : Equiv.Perm (Fin (n + n)) :=
    { toFun := fun i ↦ Fin.addCases (fun j ↦ Fin.natAdd n j) (fun j ↦ Fin.castAdd n j) i
      invFun := fun i ↦ Fin.addCases (fun j ↦ Fin.natAdd n j) (fun j ↦ Fin.castAdd n j) i
      left_inv := fun i ↦ Fin.addCases
        (fun j ↦ by simp only [Fin.addCases_left, Fin.addCases_right])
        (fun j ↦ by simp only [Fin.addCases_right, Fin.addCases_left]) i
      right_inv := fun i ↦ Fin.addCases
        (fun j ↦ by simp only [Fin.addCases_left, Fin.addCases_right])
        (fun j ↦ by simp only [Fin.addCases_right, Fin.addCases_left]) i }
  have hswap : Fin.append y (fun i ↦ -t i) ∘ swapHalf = Fin.append (fun i ↦ -t i) y :=
    funext fun i ↦ Fin.addCases
      (fun j ↦ by simp only [Function.comp_apply, swapHalf, Equiv.coe_fn_mk, Fin.addCases_left,
        Fin.append_left, Fin.append_right])
      (fun j ↦ by simp only [Function.comp_apply, swapHalf, Equiv.coe_fn_mk, Fin.addCases_right,
        Fin.append_left, Fin.append_right]) i
  rw [hstep1, ← ffSchur_append, ← hswap]
  exact (ffSchur_perm_y a b (Fin.append x t) (Fin.append y (fun i ↦ -t i)) swapHalf μ lam
    (fun i k hk ↦ Fin.addCases
      (fun j ↦ by rw [Fin.append_left]; exact hy j k hk)
      (fun j ↦ by rw [Fin.append_right]; simpa only [mul_neg, ← sub_eq_add_neg] using ht_neg j k hk)
      i)
    (fun i k hk ↦ Fin.addCases
      (fun j ↦ by rw [Fin.append_left]; exact hx j k hk)
      (fun j ↦ by rw [Fin.append_right]; exact ht_pos j k hk) i)).symm

end SupersymmetryAndDuality

/-! ### Section 5.1: Concrete example `(4, 2, 2) / (1, 1)` (L1656–1678) -/

section ConcreteExample

variable {K : Type*} [Field K]

private lemma rowLen_ofRowLens_eq (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      YoungDiagram.rowLen_ofRowLens (hw := hw) ⟨i, hi⟩
  · have h0 : (YoungDiagram.ofRowLens w hw).rowLen i = 0 :=
      Nat.eq_zero_of_le_zero (not_lt.mp fun h ↦ by
        have hm := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
        exact hi hm.1)
    rw [h0, List.getD_eq_default w 0 (not_lt.mp hi)]

private lemma skewCells_example_422_11 :
    skewCells (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [4, 2, 2] (by decide)) =
      {(0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 1)} := by
  ext ⟨i, j⟩
  simp only [mem_skewCells_iff, YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLens_eq,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases i with _ | _ | _ | i <;> simp <;> omega

private lemma ribbons_example_422_11 :
    ribbons (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [4, 2, 2] (by decide)) =
      {skewCells (YoungDiagram.ofRowLens [1, 1] (by decide))
        (YoungDiagram.ofRowLens [4, 2, 2] (by decide))} := by
  set μ := YoungDiagram.ofRowLens [1, 1] (by decide)
  set lam := YoungDiagram.ofRowLens [4, 2, 2] (by decide)
  have hC : (skewCells μ lam).image cellContent = {-2, -1, 0, 1, 2, 3} := by
    rw [skewCells_example_422_11]
    simp only [Finset.image_insert, Finset.image_singleton, cellContent_apply]
    decide
  have hst : ((skewCells μ lam).image cellContent).filter
      (fun k ↦ k - 1 ∉ (skewCells μ lam).image cellContent) = {-2} := by
    rw [hC]; decide
  have hK : maxContigContent ((skewCells μ lam).image cellContent) (-2) = 3 := by
    have hspec := maxContigContent_spec (C := (skewCells μ lam).image cellContent) (k := -2)
      (by rw [hC]; decide)
    have hIcc : Finset.Icc (-2 : ℤ) 3 ⊆ (skewCells μ lam).image cellContent := by
      rw [hC]; decide
    have h4 : (4 : ℤ) ∉ (skewCells μ lam).image cellContent := by rw [hC]; decide
    have hle : maxContigContent ((skewCells μ lam).image cellContent) (-2) ≤ 3 := by
      by_contra hgt
      have hmem : (4 : ℤ) ∈ Finset.Icc (-2)
          (maxContigContent ((skewCells μ lam).image cellContent) (-2)) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact h4 (hspec.2.1 hmem)
    have hge : 3 ≤ maxContigContent ((skewCells μ lam).image cellContent) (-2) := by
      by_contra hlt
      exact hspec.2.2 (hIcc (Finset.mem_Icc.mpr ⟨by have := hspec.1; omega, by omega⟩))
    omega
  rw [ribbons_def]; dsimp only; rw [hst, Finset.image_singleton, hK]
  congr 1; rw [skewCells_example_422_11]
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [cellContent_apply] <;> omega

/-- **Example (Section 5.1, L1668, corrected denominator $1 - b_1 x$)**:
$s_{(1,1)/(1,1);a,b}(x, y) = \frac{1 - b_{-1} x}{1 + b_{-1} y} \frac{1 + b_1 y}{1 - b_1 x}$. -/
theorem ffSchur_example_self (a b : ℤ → K) (x y : K)
    (hy : ∀ k : ℕ, k < 3 → 1 + b (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k : ℕ, k < 3 → 1 - b ((k : ℤ) + 1) * x ≠ 0) :
    ffSchur a b ![x] ![y] (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [1, 1] (by decide)) =
      ((1 - b (-1) * x) / (1 + b (-1) * y)) * ((1 + b 1 * y) / (1 - b 1 * x)) := by
  set μ := YoungDiagram.ofRowLens [1, 1] (by decide)
  have hr : ∀ i : ℕ, μ.rowLen i = [1, 1].getD i 0 := rowLen_ofRowLens_eq [1, 1] (by decide)
  have hc0 : μ.colLen 0 = 2 := by
    refine le_antisymm (not_lt.mp ?_) (YoungDiagram.mem_iff_lt_colLen.mp ?_)
    · intro h; have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
      rw [hr] at this; simp at this
    · rw [YoungDiagram.mem_iff_lt_rowLen, hr]; simp
  have hc1 : μ.colLen 1 = 0 := Nat.eq_zero_of_le_zero (not_lt.mp fun h ↦ by
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
    rw [hr] at this; simp at this)
  have hc2 : μ.colLen 2 = 0 := Nat.eq_zero_of_le_zero (not_lt.mp fun h ↦ by
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
    rw [hr] at this; simp at this)
  have hN : max (μ.colLen 0) (μ.rowLen 0) + 1 ≤ 3 := by rw [hc0, hr]; simp
  rw [ffSchur_one, Matrix.cons_val_zero, Matrix.cons_val_zero, ite_eq_left le_rfl,
    infOpA_diag_zero a b x y μ hN hy hx, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hc0, hc1, hc2, hr,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  have hy0 : 1 + y * b 0 ≠ 0 := by rw [mul_comm]; simpa using hy 0 (by omega)
  have hy1 : 1 + b (-1) * y ≠ 0 := by simpa using hy 1 (by omega)
  have hy2 : 1 + y * b (-2) ≠ 0 := by rw [mul_comm]; simpa using hy 2 (by omega)
  have hx1 : 1 - x * b 1 ≠ 0 := by rw [mul_comm]; simpa using hx 0 (by omega)
  have hx2 : 1 - x * b 2 ≠ 0 := by rw [mul_comm]; simpa using hx 1 (by omega)
  have hx3 : 1 - x * b 3 ≠ 0 := by rw [mul_comm]; simpa using hx 2 (by omega)
  norm_num; field_simp

/-- **Example (Section 5.1, L1672)**: explicit ribbon weight of $(4, 2, 2) / (1, 1)$. -/
theorem ribbonWeight_example_422_11 (a b : ℤ → K) (x y : K) :
    ribbonWeight a b x y (skewCells (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [4, 2, 2] (by decide))) =
      (((1 - a (-2) * b (-2)) * (x + y)) / ((1 + b (-2) * y) * (1 - b 4 * x))) *
        ((x - a (-1)) / (1 - b (-1) * x)) * ((y + a 0) / (1 + b 0 * y)) *
        ((y + a 1) / (1 + b 1 * y)) * ((x - a 2) / (1 - b 2 * x)) *
        ((x - a 3) / (1 - b 3 * x)) := by
  rw [skewCells_example_422_11, ribbonWeight_def]
  set r : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 1)}
  have hne : r.Nonempty := ⟨(0, 1), by simp [r]⟩
  rw [dite_eq_left hne]
  have hinf : r.inf' hne cellContent = -2 := by
    refine le_antisymm ((Finset.inf'_le cellContent (by simp [r] : (2, 0) ∈ r)).trans
      (by simp only [cellContent_apply]; decide)) ?_
    refine Finset.le_inf' hne cellContent fun p hp ↦ ?_
    simp only [r, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cellContent_apply] <;> decide
  have hsup : r.sup' hne cellContent = 3 := by
    refine le_antisymm ?_ ((by simp only [cellContent_apply]; decide :
        (3 : ℤ) ≤ cellContent (0, 3)).trans
      (Finset.le_sup' cellContent (by simp [r] : (0, 3) ∈ r)))
    refine Finset.sup'_le hne cellContent fun p hp ↦ ?_
    simp only [r, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cellContent_apply] <;> decide
  dsimp only; rw [hinf, hsup]
  have hprod : (∏ p ∈ r, if hasLeftNeighbor r p then (x - a (cellContent p)) /
        (1 - b (cellContent p) * x)
      else if hasBottomNeighbor r p then (y + a (cellContent p)) /
        (1 + b (cellContent p) * y)
      else 1) =
      ((y + a 1) / (1 + b 1 * y)) * ((x - a 2) / (1 - b 2 * x)) *
        ((x - a 3) / (1 - b 3 * x)) * ((y + a 0) / (1 + b 0 * y)) *
        1 * ((x - a (-1)) / (1 - b (-1) * x)) := by
    have hL : ∀ p ∈ r, hasLeftNeighbor r p ↔ p ∈ ({(0, 2), (0, 3), (2, 1)} : Finset (ℕ × ℕ)) := by
      intro p hp
      simp only [r, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hasLeftNeighbor_iff, r]
    have hB : ∀ p ∈ r, hasBottomNeighbor r p ↔ p ∈ ({(0, 1), (1, 1)} : Finset (ℕ × ℕ)) := by
      intro p hp
      simp only [r, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hasBottomNeighbor_iff, r]
    calc
      (∏ p ∈ r, if hasLeftNeighbor r p then (x - a (cellContent p)) / (1 - b (cellContent p) * x)
        else if hasBottomNeighbor r p then (y + a (cellContent p)) / (1 + b (cellContent p) * y)
        else 1)
        = ∏ p ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 1)} : Finset (ℕ × ℕ)),
            if p ∈ ({(0, 2), (0, 3), (2, 1)} : Finset (ℕ × ℕ)) then
              (x - a (cellContent p)) / (1 - b (cellContent p) * x)
            else if p ∈ ({(0, 1), (1, 1)} : Finset (ℕ × ℕ)) then
              (y + a (cellContent p)) / (1 + b (cellContent p) * y)
            else 1 :=
          Finset.prod_congr rfl fun p hp ↦ by simp only [hL p hp, hB p hp]
      _ = _ := by
          simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Finset.prod_singleton, ↓reduceIte, cellContent_apply, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat, Nat.reduceEqDiff, and_false, false_and, or_self, not_false_eq_true,
            or_true, true_or, and_self]
          norm_num; ring
  rw [hprod]; norm_num; ring

/-- **Example (Section 5.1, L1666–1672)**: single-variable evaluation of
$s_{(4,2,2)/(1,1);a,b}(x/y)$. -/
theorem ffSchur_example_422_11 (a b : ℤ → K) (x y : K)
    (hy : ∀ k : ℕ, k < 4 → 1 + b (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k : ℕ, k < 5 → 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hdiag : ffSchur a b ![x] ![y] (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [1, 1] (by decide)) ≠ 0) :
    ffSchur a b ![x] ![y] (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [4, 2, 2] (by decide)) =
      (((1 - b (-1) * x) / (1 + b (-1) * y)) * ((1 + b 1 * y) / (1 - b 1 * x))) *
        ((((1 - a (-2) * b (-2)) * (x + y)) / ((1 + b (-2) * y) * (1 - b 4 * x))) *
          ((x - a (-1)) / (1 - b (-1) * x)) * ((y + a 0) / (1 + b 0 * y)) *
          ((y + a 1) / (1 + b 1 * y)) * ((x - a 2) / (1 - b 2 * x)) *
          ((x - a 3) / (1 - b 3 * x))) := by
  set μ := YoungDiagram.ofRowLens [1, 1] (by decide)
  set lam := YoungDiagram.ofRowLens [4, 2, 2] (by decide)
  have hle : μ ≤ lam := fun ⟨i, j⟩ h ↦ by
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLens_eq] at h ⊢
    rcases i with _ | _ | i <;> simp at h ⊢ <;> omega
  have hno : HasNoTwoByTwo μ lam := hasNoTwoByTwo_iff_injOn_cellContent.mpr fun p hp q hq hc ↦ by
    have hsk : skewCells μ lam = {(0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 1)} :=
      skewCells_example_422_11
    rw [Finset.mem_coe, hsk] at hp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [cellContent_apply] at hc <;> first | rfl | omega
  have hneg : windowNegBound 0 μ lam ≤ 4 := by
    have hcμ : μ.colLen 0 ≤ 2 := not_lt.mp fun h ↦ by
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
      rw [rowLen_ofRowLens_eq] at this; simp at this
    have hcl : lam.colLen 0 ≤ 3 := not_lt.mp fun h ↦ by
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
      rw [rowLen_ofRowLens_eq] at this; simp at this
    simp [windowNegBound_def]; omega
  have hpos : windowPosBound 0 μ lam ≤ 5 := by
    have hrμ : μ.rowLen 0 = 1 := by rw [rowLen_ofRowLens_eq]; rfl
    have hrl : lam.rowLen 0 = 4 := by rw [rowLen_ofRowLens_eq]; rfl
    simp [windowPosBound_def, hrμ, hrl]
  rw [ffSchur_one_eq_self_mul_prod_ribbonWeight a b x y hle hno
      (fun k hk ↦ hy k (lt_of_lt_of_le hk hneg)) (fun k hk ↦ hx k (lt_of_lt_of_le hk hpos)) hdiag,
    ffSchur_example_self a b x y (fun k hk ↦ hy k (by omega)) (fun k hk ↦ hx k (by omega)),
    ribbons_example_422_11, Finset.prod_singleton, ribbonWeight_example_422_11]

/-- **Example (Section 5.1, L1677)**: $b = 0$ specialization of $s_{(4,2,2)/(1,1);a,0}(x/y)$,
matching Section 4 of [OlRV03]. -/
theorem ffSchur_example_422_11_b_zero (a : ℤ → K) (x y : K) :
    ffSchur a (fun _ ↦ 0) ![x] ![y] (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [4, 2, 2] (by decide)) =
      (x + y) * (x - a (-1)) * (y + a 0) * (y + a 1) * (x - a 2) * (x - a 3) := by
  have hself : ffSchur a (fun _ ↦ 0) ![x] ![y] (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [1, 1] (by decide)) = 1 := by
    rw [ffSchur_example_self a (fun _ ↦ 0) x y (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)]
    simp
  rw [ffSchur_example_422_11 a (fun _ ↦ 0) x y (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (by rw [hself]; exact one_ne_zero)]
  simp only [zero_mul, sub_zero, add_zero, div_one, mul_zero, one_mul]

end ConcreteExample

end Papers.arxiv_2301_12110
