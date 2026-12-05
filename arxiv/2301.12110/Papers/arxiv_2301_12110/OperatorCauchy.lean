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
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator Cauchy Identity

This module formalizes Section 4.1 (`thm:operatorcauchy` and the multi-variable iterated operator
Cauchy identity) from Slava Naprienko, *Free fermionic Schur functions* (`arXiv:2301.12110`).

## Main declarations

- `rectDiagram`, `boxDiagrams`: rectangular bounding diagrams and the finite box of partitions
  with `lam.colLen 0 ≤ N` and `lam.rowLen 0 ≤ M`.
- `cauchyFactor`: the rational Cauchy kernel
  $\frac{1 + yz}{1 - xz} \frac{1 + xw}{1 - yw}$.
- `operator_cauchy_box`, `operator_cauchy_tsum`: **Theorem `thm:operatorcauchy`** (single-variable
  operator Cauchy identity, both as a finite-box sum and as an unconditional `tsum`).
- `operator_cauchy_iterated_box`, `operator_cauchy_iterated_tsum`: multi-variable iterated
  operator Cauchy identity for $n$ pairs $(x_i, y_i)$ and $m$ pairs $(z_j, w_j)$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Rectangular box of Young diagrams and finite-window stabilization -/

section BoxDiagrams

/-- The $N \times M$ rectangular Young diagram with cells `[0, N) × [0, M)`. -/
def rectDiagram (N M : ℕ) : YoungDiagram where
  cells := Finset.range N ×ˢ Finset.range M
  isLowerSet := by
    intro ⟨i, j⟩ ⟨i', j'⟩ hle hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨lt_of_le_of_lt hle.1 hmem.1, lt_of_le_of_lt hle.2 hmem.2⟩

@[simp]
theorem mem_rectDiagram_iff {N M : ℕ} {p : ℕ × ℕ} :
    p ∈ rectDiagram N M ↔ p.1 < N ∧ p.2 < M := by
  change p ∈ Finset.range N ×ˢ Finset.range M ↔ p.1 < N ∧ p.2 < M
  simp

/-- Finite set of all Young diagrams fitting inside an $N \times M$ rectangle. -/
noncomputable def boxDiagrams (N M : ℕ) : Finset YoungDiagram :=
  (rectDiagram N M).subdiagrams

theorem boxDiagrams_def (N M : ℕ) :
    boxDiagrams N M = (rectDiagram N M).subdiagrams := by rfl

@[simp]
theorem mem_boxDiagrams_iff {N M : ℕ} {lam : YoungDiagram} :
    lam ∈ boxDiagrams N M ↔ lam.colLen 0 ≤ N ∧ lam.rowLen 0 ≤ M := by
  rw [boxDiagrams_def, YoungDiagram.mem_subdiagrams]
  constructor
  · intro hle
    refine ⟨not_lt.mp fun hlt ↦ ?_, not_lt.mp fun hlt ↦ ?_⟩
    · have hmem := mem_rectDiagram_iff.mp (hle (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
      exact Nat.lt_irrefl N hmem.1
    · have hmem := mem_rectDiagram_iff.mp (hle (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
      exact Nat.lt_irrefl M hmem.2
  · rintro ⟨hN, hM⟩ ⟨i, j⟩ hp
    rw [mem_rectDiagram_iff]
    exact ⟨lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
        (lam.up_left_mem le_rfl (Nat.zero_le j) hp)) hN,
      lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp
        (lam.up_left_mem (Nat.zero_le i) le_rfl hp)) hM⟩

theorem boxDiagrams_mono {N₁ N₂ M₁ M₂ : ℕ} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    boxDiagrams N₁ M₁ ⊆ boxDiagrams N₂ M₂ := fun _ h ↦ by
  rw [mem_boxDiagrams_iff] at h ⊢; omega

theorem subdiagrams_subset_boxDiagrams {N M : ℕ} {lam : YoungDiagram}
    (hlam : lam ∈ boxDiagrams N M) : lam.subdiagrams ⊆ boxDiagrams N M := fun ν hν ↦ by
  rw [boxDiagrams_def, YoungDiagram.mem_subdiagrams] at hlam ⊢
  exact (YoungDiagram.mem_subdiagrams.mp hν).trans hlam

private lemma colLen_le_of_le' {μ lam : YoungDiagram} (h : μ ≤ lam) (j : ℕ) :
    μ.colLen j ≤ lam.colLen j :=
  not_lt.mp fun hlt ↦
    absurd (h (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
      (by rw [YoungDiagram.mem_iff_lt_colLen]; omega)

private lemma rowLen_le_of_le' {μ lam : YoungDiagram} (h : μ ≤ lam) (i : ℕ) :
    μ.rowLen i ≤ lam.rowLen i :=
  not_lt.mp fun hlt ↦
    absurd (h (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
      (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)

/-- Splitting an $(m + 1)$-column row transfer operator at column `0`. -/
private lemma rowTransferOp_succ' {m : ℕ} {R : Type*} [CommRing R]
    (wt : Fin (m + 1) → Bool → Bool → Bool → Bool → R) (l r : Bool) (v w : ColState (m + 1)) :
    rowTransferOp wt l r v w =
      ∑ mid : Bool,
        wt 0 l (v 0) (w 0) mid *
          rowTransferOp (fun k ↦ wt k.succ) mid r (v ∘ Fin.succ) (w ∘ Fin.succ) := by
  simp only [rowTransferOp_apply, Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  let e : {h : Fin (m + 2) → Bool // h 0 = l ∧ h (Fin.last (m + 1)) = r} ≃
      Σ mid : Bool, {h : Fin (m + 1) → Bool // h 0 = mid ∧ h (Fin.last m) = r} :=
    { toFun := fun h ↦ ⟨h.1 (0 : Fin (m + 1)).succ, ⟨fun i ↦ h.1 i.succ, rfl, h.2.2⟩⟩
      invFun := fun p ↦ ⟨Fin.cons l p.2.1, ⟨rfl, by simp [p.2.2.2]⟩⟩
      left_inv := fun h ↦ Subtype.ext (funext fun i ↦ Fin.cases h.2.1.symm (fun _ ↦ rfl) i)
      right_inv := fun ⟨mid, ⟨h', h0, _⟩⟩ ↦ by
        have hmid : (Fin.cons l h' : Fin (m + 2) → Bool) (0 : Fin (m + 1)).succ = mid := h0
        refine Sigma.ext hmid ?_
        subst hmid; simp }
  refine Fintype.sum_equiv e _ _ fun h ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Fin.castSucc_zero, Fin.succ_castSucc]
  rw [h.2.1]

private lemma rowTransferOp_cast {m₁ m₂ : ℕ} {R : Type*} [CommRing R] (h : m₁ = m₂)
    (wt : Fin m₁ → Bool → Bool → Bool → Bool → R) (l r : Bool) (v w : ColState m₁) :
    rowTransferOp wt l r v w =
      rowTransferOp (fun k ↦ wt ((finCongr h).symm k)) l r
        (v ∘ (finCongr h).symm) (w ∘ (finCongr h).symm) := by
  subst h; rfl

private lemma windowState_castSucc_right {N M : ℕ} {μ : YoungDiagram} :
    windowState N (M + 1) 0 μ ∘ Fin.castSucc = windowState N M 0 μ := by
  funext k
  rw [Function.comp_apply, Bool.eq_iff_iff, windowState_eq_true_iff, windowState_eq_true_iff]
  rfl

private lemma windowState_succ_left {N M : ℕ} {μ : YoungDiagram} :
    (windowState (N + 1) M 0 μ ∘ (finCongr (Nat.succ_add N M)).symm) ∘ Fin.succ =
      windowState N M 0 μ := by
  funext k
  rw [Function.comp_apply, Function.comp_apply, Bool.eq_iff_iff, windowState_eq_true_iff,
    windowState_eq_true_iff]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  exact iff_of_eq (congrArg (· ∈ alphaSet 0 μ) (by ring))

private lemma windowSeq_succ_left {R : Type*} {N M : ℕ} {a : ℤ → R} (k : Fin (N + M)) :
    windowSeq (N + 1) M a ((finCongr (Nat.succ_add N M)).symm k.succ) = windowSeq N M a k := by
  rw [windowSeq_apply, windowSeq_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1; ring

private lemma finNorm_succ_right_core {K : Type*} [Field K] (d : ℤ → K) (x y : K)
    (wt : ℤ → Bool → Bool → Bool → Bool → K)
    (hffff : ∀ p, wt p false false false false = 1 - d p * x)
    (htfff : ∀ p, wt p true false false false = 0)
    {N M : ℕ} {top bot : YoungDiagram} (htop : top.rowLen 0 ≤ M) (hbot : bot.rowLen 0 ≤ M)
    (hx : 1 - d ((M : ℤ) + 1) * x ≠ 0) :
    rowTransferOp (fun k : Fin (N + (M + 1)) ↦ wt ((k : ℤ) - (N : ℤ) + 1)) false false
        (windowState N (M + 1) 0 top) (windowState N (M + 1) 0 bot) /
        (dualShiftedPowNat y (dualSeq d) N * dualShiftedPowNat x d (M + 1)) =
      rowTransferOp (fun k : Fin (N + M) ↦ wt ((k : ℤ) - (N : ℤ) + 1)) false false
        (windowState N M 0 top) (windowState N M 0 bot) /
        (dualShiftedPowNat y (dualSeq d) N * dualShiftedPowNat x d M) := by
  rw [rowTransferOp_succ (m := N + M), Fintype.sum_bool]
  have hcol : (((Fin.last (N + M) : Fin (N + M + 1)) : ℕ) : ℤ) - (N : ℤ) + 1 = (M : ℤ) + 1 := by
    simp only [Fin.val_last, Nat.cast_add]; ring
  have hv : windowState N (M + 1) 0 top (Fin.last (N + M)) = false :=
    windowState_eq_false_iff.mpr (notMem_alphaSet_of_gt (by rw [hcol]; omega))
  have hw : windowState N (M + 1) 0 bot (Fin.last (N + M)) = false :=
    windowState_eq_false_iff.mpr (notMem_alphaSet_of_gt (by rw [hcol]; omega))
  rw [hv, hw, hcol, htfff, hffff, mul_zero, zero_add, windowState_castSucc_right,
    windowState_castSucc_right, dualShiftedPowNat_succ, ← mul_assoc, mul_div_mul_right _ _ hx]
  rfl

private lemma finNorm_succ_left_core {K : Type*} [Field K] (d : ℤ → K) (x y : K)
    (wt : ℤ → Bool → Bool → Bool → Bool → K)
    (hfttf : ∀ p, wt p false true true false = 1 + d p * y)
    (hfttt : ∀ p, wt p false true true true = 0)
    {N M : ℕ} {top bot : YoungDiagram} (htop : top.colLen 0 ≤ N) (hbot : bot.colLen 0 ≤ N)
    (hy : 1 + d (-(N : ℤ)) * y ≠ 0) :
    rowTransferOp (fun k : Fin ((N + 1) + M) ↦ wt ((k : ℤ) - ((N + 1 : ℕ) : ℤ) + 1)) false false
        (windowState (N + 1) M 0 top) (windowState (N + 1) M 0 bot) /
        (dualShiftedPowNat y (dualSeq d) (N + 1) * dualShiftedPowNat x d M) =
      rowTransferOp (fun k : Fin (N + M) ↦ wt ((k : ℤ) - (N : ℤ) + 1)) false false
        (windowState N M 0 top) (windowState N M 0 bot) /
        (dualShiftedPowNat y (dualSeq d) N * dualShiftedPowNat x d M) := by
  rw [rowTransferOp_cast (Nat.succ_add N M), rowTransferOp_succ', Fintype.sum_bool]
  have hcol : (((((finCongr (Nat.succ_add N M)).symm 0 : Fin ((N + 1) + M)) : ℕ) : ℤ) -
      ((N + 1 : ℕ) : ℤ) + 1) = -(N : ℤ) := by
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one]; ring
  have hv : (windowState (N + 1) M 0 top ∘ (finCongr (Nat.succ_add N M)).symm) 0 = true :=
    windowState_eq_true_iff.mpr (mem_alphaSet_of_le (by rw [hcol]; omega))
  have hw : (windowState (N + 1) M 0 bot ∘ (finCongr (Nat.succ_add N M)).symm) 0 = true :=
    windowState_eq_true_iff.mpr (mem_alphaSet_of_le (by rw [hcol]; omega))
  rw [hv, hw, hcol, hfttt, hfttf, zero_mul, zero_add, windowState_succ_left, windowState_succ_left]
  have hseq : (fun k : Fin (N + M) ↦
      wt (((((finCongr (Nat.succ_add N M)).symm k.succ : Fin ((N + 1) + M)) : ℕ) : ℤ) -
        ((N + 1 : ℕ) : ℤ) + 1)) = fun k : Fin (N + M) ↦ wt ((k : ℤ) - (N : ℤ) + 1) := by
    funext k
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.cast_add,
      Nat.cast_one]
    congr 1; ring
  rw [hseq, dualShiftedPowNat_succ, dualSeq_apply,
    show -((N : ℤ) + 1) + 1 = -(N : ℤ) by ring, neg_mul, sub_neg_eq_add,
    show dualShiftedPowNat y (dualSeq d) N * (1 + d (-(N : ℤ)) * y) *
        dualShiftedPowNat x d M =
      (1 + d (-(N : ℤ)) * y) * (dualShiftedPowNat y (dualSeq d) N *
        dualShiftedPowNat x d M) by ring,
    mul_div_mul_left _ _ hy]

/-- On a box `N × M` containing both `μ` and `lam`, `finNormOpA` equals `infOpA`. -/
theorem finNormOpA_eq_infOpA_of_box {K : Type*} [Field K] (a b : ℤ → K) (x y : K)
    {N M : ℕ} {μ lam : YoungDiagram} (hμ : μ ∈ boxDiagrams N M) (hlam : lam ∈ boxDiagrams N M)
    (hy : ∀ k ≤ N, 1 + b (-(k : ℤ)) * y ≠ 0) (hx : ∀ k ≤ M, 1 - b ((k : ℤ) + 1) * x ≠ 0) :
    finNormOpA a b x y N M 0 μ lam = infOpA a b x y 0 μ lam := by
  rw [mem_boxDiagrams_iff] at hμ hlam
  have hL : finNormOpA a b x y (N + 1) M 0 μ lam = finNormOpA a b x y N M 0 μ lam := by
    simpa only [finNormOpA_def, opA_def, opM_def, windowSeq_apply] using
      finNorm_succ_left_core b x y (fun p ↦ vertexWeight x y (a p) (b p))
        (fun _ ↦ vertexWeight_fttf _ _ _ _)
        (fun _ ↦ vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)) hμ.1 hlam.1 (hy N le_rfl)
  have hR : finNormOpA a b x y (N + 1) (M + 1) 0 μ lam = finNormOpA a b x y (N + 1) M 0 μ lam := by
    simpa only [finNormOpA_def, opA_def, opM_def, windowSeq_apply] using
      finNorm_succ_right_core b x y (fun p ↦ vertexWeight x y (a p) (b p))
        (fun _ ↦ vertexWeight_ffff _ _ _ _)
        (fun _ ↦ vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)) hμ.2 hlam.2 (hx M le_rfl)
  rw [← hL, ← hR]
  refine (infOpA_eq_finNormOpA a b x y 0 μ lam ?_ ?_ (fun k _ hk ↦ hy k (by omega))
    (fun k _ hk ↦ hx k (by omega))).symm
  · simp only [windowNegBound_def, Int.natAbs_zero, add_zero]; omega
  · simp only [windowPosBound_def, Int.natAbs_zero, add_zero]; omega

/-- On a box `N × M` containing both `lam` and `μ`, `finNormOpAHat` equals `infOpAHat`. -/
theorem finNormOpAHat_eq_infOpAHat_of_box {K : Type*} [Field K] (a b : ℤ → K) (x y : K)
    {N M : ℕ} {lam μ : YoungDiagram} (hlam : lam ∈ boxDiagrams N M) (hμ : μ ∈ boxDiagrams N M)
    (hy : ∀ k ≤ N, 1 + a (-(k : ℤ)) * y ≠ 0) (hx : ∀ k ≤ M, 1 - a ((k : ℤ) + 1) * x ≠ 0) :
    finNormOpAHat a b x y N M 0 lam μ = infOpAHat a b x y 0 lam μ := by
  rw [mem_boxDiagrams_iff] at hlam hμ
  have hL : finNormOpAHat a b x y (N + 1) M 0 lam μ = finNormOpAHat a b x y N M 0 lam μ := by
    simpa only [finNormOpAHat_def, dualOpA_def, dualOpM_def, windowSeq_apply] using
      finNorm_succ_left_core a x y (fun p ↦ dualVertexWeight x y (a p) (b p))
        (fun _ ↦ dualVertexWeight_fttf _ _ _ _)
        (fun _ ↦ dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)) hlam.1 hμ.1 (hy N le_rfl)
  have hR : finNormOpAHat a b x y (N + 1) (M + 1) 0 lam μ =
      finNormOpAHat a b x y (N + 1) M 0 lam μ := by
    simpa only [finNormOpAHat_def, dualOpA_def, dualOpM_def, windowSeq_apply] using
      finNorm_succ_right_core a x y (fun p ↦ dualVertexWeight x y (a p) (b p))
        (fun _ ↦ dualVertexWeight_ffff _ _ _ _)
        (fun _ ↦ dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)) hlam.2 hμ.2 (hx M le_rfl)
  rw [← hL, ← hR]
  refine (infOpAHat_eq_finNormOpAHat a b x y 0 lam μ ?_ ?_ (fun k _ hk ↦ hy k (by omega))
    (fun k _ hk ↦ hx k (by omega))).symm
  · simp only [windowNegBound_def, Int.natAbs_zero, add_zero]; omega
  · simp only [windowPosBound_def, Int.natAbs_zero, add_zero]; omega

private lemma windowState_inj_on_box {N M : ℕ} {μ lam : YoungDiagram}
    (hμ : μ ∈ boxDiagrams N M) (hlam : lam ∈ boxDiagrams N M)
    (heq : windowState N M 0 μ = windowState N M 0 lam) : μ = lam := by
  rw [mem_boxDiagrams_iff] at hμ hlam
  refine (alphaSet_inj (c₁ := 0) (c₂ := 0).mp (Set.ext fun q ↦ ?_)).2
  by_cases hlow : q ≤ -(N : ℤ)
  · exact iff_of_true (mem_alphaSet_of_le (by omega)) (mem_alphaSet_of_le (by omega))
  · by_cases hhigh : (M : ℤ) < q
    · exact iff_of_false (notMem_alphaSet_of_gt (by omega)) (notMem_alphaSet_of_gt (by omega))
    · have hk := congrFun heq ⟨(q + (N : ℤ) - 1).toNat, by omega⟩
      rw [Bool.eq_iff_iff, windowState_eq_true_iff, windowState_eq_true_iff] at hk
      convert hk using 2 <;> (dsimp only; omega)

private lemma card_filter_windowState_eq' {N M : ℕ} {c : ℤ} {ν : YoungDiagram}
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

private lemma exists_box_of_card_true {N M : ℕ} {v : ColState (N + M)}
    (hcard : ((Finset.univ.filter (fun k : Fin (N + M) ↦ v k = true)).card : ℤ) = N) :
    ∃ lam ∈ boxDiagrams N M, v = windowState N M 0 lam := by
  let S : Set ℤ :=
    {q : ℤ | (∃ k : Fin (N + M), (k : ℤ) - (N : ℤ) + 1 = q ∧ v k = true) ∨ q ≤ -(N : ℤ)}
  have hmaya : Abacus.IsMayaSet S := Abacus.isMayaSet_iff.mpr ⟨⟨-(N : ℤ), fun _ h ↦ Or.inr h⟩,
    ⟨M, fun _ hq ↦ hq.elim (fun ⟨k, _, _⟩ ↦ by have := k.isLt; omega) (fun _ ↦ by omega)⟩⟩
  obtain ⟨⟨c, lam⟩, hclam, _⟩ := hmaya.existsUnique_shiftedBetaSet; dsimp only at hclam
  have hv_eq : v = windowState N M c lam := funext fun k ↦ by
    rw [Bool.eq_iff_iff, windowState_eq_true_iff, alphaSet_def, hclam]
    exact ⟨fun hv ↦ Or.inl ⟨k, rfl, hv⟩,
      fun h ↦ h.elim (fun ⟨k', _, hv⟩ ↦ (Fin.ext (by omega) : k' = k) ▸ hv) (fun _ ↦ by omega)⟩
  have hlow : (lam.colLen 0 : ℤ) ≤ (N : ℤ) + c := by_contra fun hlt ↦
    (mem_betaSetCompl_compl_iff.mp (mem_betaSetCompl_iff.mpr ⟨0, by simp⟩) :
      1 - (lam.colLen 0 : ℤ) + c ∉ alphaSet c lam)
      (by rw [alphaSet_def, hclam]; exact Or.inr (by omega))
  have hhigh : (lam.rowLen 0 : ℤ) + c ≤ (M : ℤ) := by_contra fun hlt ↦ by
    have hmem : (lam.rowLen 0 : ℤ) + c ∈ S := by
      rw [← hclam, ← alphaSet_def]; exact mem_alphaSet_iff.mpr ⟨0, by simp⟩
    rcases hmem with ⟨k, _, _⟩ | _ <;> omega
  have hc_zero : c = 0 := by
    have := card_filter_windowState_eq' hlow hhigh
    rw [← hv_eq, hcard] at this; omega
  subst hc_zero
  exact ⟨lam, mem_boxDiagrams_iff.mpr ⟨by omega, by omega⟩, hv_eq⟩

private lemma card_true_eq_of_isRowAdmissible {m : ℕ} {v w : ColState m}
    (hadm : IsRowAdmissible v w) :
    ((Finset.univ.filter (fun k : Fin m ↦ v k = true)).card : ℤ) =
      ((Finset.univ.filter (fun k : Fin m ↦ w k = true)).card : ℤ) := by
  have hsum : ∀ u : ColState m, (∑ j : Fin m, ((u j).toNat : ℤ)) =
      ((Finset.univ.filter (fun k : Fin m ↦ u k = true)).card : ℤ) := fun u ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by cases u j <;> simp
  have hdiff := (isRowAdmissible_iff _ _).mp hadm |>.2
  simp only [horizDiff_def, Fin.val_last, Fin.is_lt, Finset.filter_true, Finset.sum_sub_distrib,
    hsum] at hdiff
  omega

private lemma sum_colState_eq_boxDiagrams {K : Type*} [AddCommMonoid K] {N M : ℕ}
    {μ : YoungDiagram} (hμ : μ ∈ boxDiagrams N M) (g : ColState (N + M) → K)
    (hzero : ∀ mid : ColState (N + M), ¬ IsRowAdmissible (windowState N M 0 μ) mid → g mid = 0) :
    (∑ mid : ColState (N + M), g mid) = ∑ lam ∈ boxDiagrams N M, g (windowState N M 0 lam) := by
  classical
  refine (Finset.sum_subset (Finset.subset_univ ((boxDiagrams N M).image (windowState N M 0)))
    fun mid _ hnot ↦ ?_).symm.trans (Finset.sum_image fun l₁ hl₁ l₂ hl₂ heq ↦
      windowState_inj_on_box hl₁ hl₂ heq)
  by_contra hne
  have hadm : IsRowAdmissible (windowState N M 0 μ) mid :=
    by_contra fun hna ↦ hne (hzero mid hna)
  rw [mem_boxDiagrams_iff] at hμ
  have hμcard := card_filter_windowState_eq' (c := 0) (ν := μ) (N := N) (M := M)
    (by omega) (by omega)
  have hmidcard := (card_true_eq_of_isRowAdmissible hadm).symm.trans
    (by simpa only [add_zero] using hμcard)
  obtain ⟨lam, hlam, rfl⟩ := exists_box_of_card_true hmidcard
  exact hnot (Finset.mem_image.mpr ⟨lam, hlam, rfl⟩)

private lemma sum_colState_eq_inf_subdiagrams {K : Type*} [AddCommMonoid K] {N M : ℕ}
    {μ ν : YoungDiagram} (hμ : μ ∈ boxDiagrams N M) (hν : ν ∈ boxDiagrams N M)
    (g : ColState (N + M) → K)
    (hzero : ∀ mid : ColState (N + M),
      ¬ (IsRowAdmissible mid (windowState N M 0 μ) ∧ IsRowAdmissible mid (windowState N M 0 ν)) →
      g mid = 0) :
    (∑ mid : ColState (N + M), g mid) =
      ∑ ρ ∈ (μ ⊓ ν).subdiagrams, g (windowState N M 0 ρ) := by
  classical
  have hsub : (μ ⊓ ν).subdiagrams ⊆ boxDiagrams N M := fun ρ hρ ↦
    subdiagrams_subset_boxDiagrams hμ
      (YoungDiagram.mem_subdiagrams.mpr ((YoungDiagram.mem_subdiagrams.mp hρ).trans inf_le_left))
  refine (Finset.sum_subset
    (Finset.subset_univ ((μ ⊓ ν).subdiagrams.image (windowState N M 0)))
    fun mid _ hnot ↦ ?_).symm.trans (Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq ↦
      windowState_inj_on_box (hsub hr₁) (hsub hr₂) heq)
  by_contra hne
  have hadm : IsRowAdmissible mid (windowState N M 0 μ) ∧
      IsRowAdmissible mid (windowState N M 0 ν) := by_contra fun hna ↦ hne (hzero mid hna)
  rw [mem_boxDiagrams_iff] at hμ hν
  have hμcard := card_filter_windowState_eq' (c := 0) (ν := μ) (N := N) (M := M)
    (by omega) (by omega)
  have hmidcard := (card_true_eq_of_isRowAdmissible hadm.1).trans
    (by simpa only [add_zero] using hμcard)
  obtain ⟨ρ, hρ, rfl⟩ := exists_box_of_card_true hmidcard
  rw [mem_boxDiagrams_iff] at hρ
  have hρμ := ((isRowAdmissible_windowState_iff_of_le (c := 0) (by omega) (by omega)
    (by omega) (by omega)).mp hadm.1).1
  have hρν := ((isRowAdmissible_windowState_iff_of_le (c := 0) (by omega) (by omega)
    (by omega) (by omega)).mp hadm.2).1
  exact hnot (Finset.mem_image.mpr ⟨ρ, YoungDiagram.mem_subdiagrams.mpr (le_inf hρμ hρν), rfl⟩)

end BoxDiagrams

/-! ### Boundary-column vanishing and forced vanishing outside a box -/

section BoundaryVanishing

private lemma opM_right_true_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    (a b : Fin (m + 1) → R) (x y : R) (l : Bool) {v w : ColState (m + 1)}
    (hv : v (Fin.last m) = false) (hx : x = a (Fin.last m)) :
    opM a b x y l true v w = 0 := by
  rw [opM_def, rowTransferOp_succ, Fintype.sum_bool]
  have hwt : ∀ mid : Bool, vertexWeight x y (a (Fin.last m)) (b (Fin.last m)) mid
      (v (Fin.last m)) (w (Fin.last m)) true = 0 := fun mid ↦ by
    rw [hv]; cases mid <;> cases w (Fin.last m)
    · exact vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · exact vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · rw [vertexWeight_tfft, hx, sub_self]
    · exact vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
  rw [hwt true, hwt false, mul_zero, mul_zero, add_zero]

private lemma dualOpM_right_true_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    (a b : Fin (m + 1) → R) (z w : R) (l : Bool) {v u : ColState (m + 1)}
    (hu : u (Fin.last m) = false) (hz : z = b (Fin.last m)) :
    dualOpM a b z w l true v u = 0 := by
  rw [dualOpM_def, rowTransferOp_succ, Fintype.sum_bool]
  have hwt : ∀ mid : Bool, dualVertexWeight z w (a (Fin.last m)) (b (Fin.last m)) mid
      (v (Fin.last m)) (u (Fin.last m)) true = 0 := fun mid ↦ by
    rw [hu]; cases mid <;> cases v (Fin.last m)
    · exact dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · exact dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · rw [dualVertexWeight_tfft, hz, sub_self]
    · exact dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
  rw [hwt true, hwt false, mul_zero, mul_zero, add_zero]

private lemma opM_left_true_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    (a b : Fin (m + 1) → R) (x y : R) (r : Bool) {v w : ColState (m + 1)}
    (hv : v 0 = true) (hy : y + a 0 = 0) :
    opM a b x y true r v w = 0 := by
  rw [opM_def, rowTransferOp_succ', Fintype.sum_bool]
  have hwt : ∀ mid : Bool, vertexWeight x y (a 0) (b 0) true (v 0) (w 0) mid = 0 := fun mid ↦ by
    rw [hv]; cases mid <;> cases w 0
    · exact vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · exact vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · exact vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · rw [vertexWeight_tttt, hy]
  rw [hwt true, hwt false, zero_mul, zero_mul, add_zero]

private lemma dualOpM_left_true_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    (a b : Fin (m + 1) → R) (z w : R) (r : Bool) {v u : ColState (m + 1)}
    (hu : u 0 = true) (hw : w + b 0 = 0) :
    dualOpM a b z w true r v u = 0 := by
  rw [dualOpM_def, rowTransferOp_succ', Fintype.sum_bool]
  have hwt : ∀ mid : Bool, dualVertexWeight z w (a 0) (b 0) true (v 0) (u 0) mid = 0 := fun mid ↦ by
    rw [hu]; cases mid <;> cases v 0
    · exact dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · exact dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · exact dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide)
    · rw [dualVertexWeight_tttt, hw]
  rw [hwt true, hwt false, zero_mul, zero_mul, add_zero]

/-- If `μ.rowLen 0 < M < lam.rowLen 0` and `x = a M`, then `infOpA a b x y 0 μ lam = 0`. -/
theorem infOpA_eq_zero_of_gt_rowLen {K : Type*} [Field K] (a b : ℤ → K) (x y : K)
    {M : ℕ} {μ lam : YoungDiagram} (hμ : μ.rowLen 0 < M) (hlam : M < lam.rowLen 0)
    (hx : x = a M) : infOpA a b x y 0 μ lam = 0 := by
  classical
  by_cases hadm : μ ≤ lam ∧ HasNoTwoByTwo μ lam
  · obtain ⟨hle, hno⟩ := hadm
    rw [infOpA_def, finNormOpA_def, opA_eq_ite_forcedHoriz,
      ite_eq_left_iff.mpr fun h ↦ absurd ((isRowAdmissible_windowState_iff le_rfl le_rfl).mpr
        ⟨hle, hno⟩) h]
    set n := windowNegBound 0 μ lam; set m := windowPosBound 0 μ lam
    have hb := windowBounds_ineq 0 μ lam
    let k : Fin (n + m) := ⟨n + M - 1, by omega⟩
    have hk_col : ((k : ℕ) : ℤ) - (n : ℤ) + 1 = (M : ℤ) := by dsimp [k]; omega
    have hp1 : (0, M - 1) ∈ skewCells μ lam := by
      rw [mem_skewCells_iff, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hp2 : (0, M) ∈ skewCells μ lam := by
      rw [mem_skewCells_iff, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hc1 : cellContent (0, M - 1) = (M : ℤ) - 1 := by simp only [cellContent_apply]; omega
    have hc2 : cellContent (0, M) = (M : ℤ) := by simp only [cellContent_apply]; omega
    have hadj := skew_step_adj hle hno hp1 hp2 (by rw [hc1, hc2]; ring)
    have hnot_α : (M : ℤ) ∉ alphaSet 0 lam ∧ (M : ℤ) ∉ alphaSet 0 μ := by
      rcases hadj with ⟨_, h1, h2⟩ | ⟨⟨h1, _⟩, _⟩
      · rw [hc2] at h1 h2; exact ⟨h1, h2⟩
      · omega
    have hC1 : (M : ℤ) - 1 ∈ (skewCells μ lam).image cellContent :=
      Finset.mem_image.mpr ⟨(0, M - 1), hp1, hc1⟩
    have hC2 : (M : ℤ) ∈ (skewCells μ lam).image cellContent :=
      Finset.mem_image.mpr ⟨(0, M), hp2, hc2⟩
    have hfk := forcedHoriz_windowState_eq (n := n) (m := m) 0 le_rfl hle hno k
    rw [Finset.prod_eq_zero (Finset.mem_univ k), zero_div]
    rw [hfk.1, hfk.2.1, hfk.2.2.1, hfk.2.2.2]
    simp only [hk_col, sub_zero, hC1, hC2, hnot_α.1, hnot_α.2, decide_true, decide_false,
      windowSeq_apply, vertexWeight_tfft, hx, sub_self]
  · exact infOpA_eq_zero_of_not_le_or_twoByTwo a b x y 0 hadm

/-- If `μ.colLen 0 < N < lam.colLen 0` and `y = dualSeq a N`, then `infOpA a b x y 0 μ lam = 0`. -/
theorem infOpA_eq_zero_of_gt_colLen {K : Type*} [Field K] (a b : ℤ → K) (x y : K)
    {N : ℕ} {μ lam : YoungDiagram} (hμ : μ.colLen 0 < N) (hlam : N < lam.colLen 0)
    (hy : y = dualSeq a N) : infOpA a b x y 0 μ lam = 0 := by
  classical
  by_cases hadm : μ ≤ lam ∧ HasNoTwoByTwo μ lam
  · obtain ⟨hle, hno⟩ := hadm
    rw [infOpA_def, finNormOpA_def, opA_eq_ite_forcedHoriz,
      ite_eq_left_iff.mpr fun h ↦ absurd ((isRowAdmissible_windowState_iff le_rfl le_rfl).mpr
        ⟨hle, hno⟩) h]
    set n := windowNegBound 0 μ lam; set m := windowPosBound 0 μ lam
    have hb := windowBounds_ineq 0 μ lam
    let k : Fin (n + m) := ⟨n - N, by omega⟩
    have hk_col : ((k : ℕ) : ℤ) - (n : ℤ) + 1 = 1 - (N : ℤ) := by dsimp [k]; omega
    have hp1 : (N, 0) ∈ skewCells μ lam := by
      rw [mem_skewCells_iff, YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
      omega
    have hp2 : (N - 1, 0) ∈ skewCells μ lam := by
      rw [mem_skewCells_iff, YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
      omega
    have hc1 : cellContent (N, 0) = -(N : ℤ) := by simp only [cellContent_apply]; omega
    have hc2 : cellContent (N - 1, 0) = 1 - (N : ℤ) := by simp only [cellContent_apply]; omega
    have hadj := skew_step_adj hle hno hp1 hp2 (by rw [hc1, hc2]; ring)
    have hmem_α : 1 - (N : ℤ) ∈ alphaSet 0 lam ∧ 1 - (N : ℤ) ∈ alphaSet 0 μ := by
      rcases hadj with ⟨⟨h1, _⟩, _⟩ | ⟨_, h1, h2⟩
      · omega
      · rw [hc2] at h1 h2; exact ⟨h1, h2⟩
    have hC1 : 1 - (N : ℤ) - 1 ∈ (skewCells μ lam).image cellContent :=
      Finset.mem_image.mpr ⟨(N, 0), hp1, by rw [hc1]; ring⟩
    have hC2 : 1 - (N : ℤ) ∈ (skewCells μ lam).image cellContent :=
      Finset.mem_image.mpr ⟨(N - 1, 0), hp2, hc2⟩
    have hfk := forcedHoriz_windowState_eq (n := n) (m := m) 0 le_rfl hle hno k
    rw [Finset.prod_eq_zero (Finset.mem_univ k), zero_div]
    rw [hfk.1, hfk.2.1, hfk.2.2.1, hfk.2.2.2]
    simp only [hk_col, sub_zero, hC1, hC2, hmem_α.1, hmem_α.2, decide_true, windowSeq_apply,
      vertexWeight_tttt, hy, dualSeq_apply, show -(N : ℤ) + 1 = 1 - (N : ℤ) by ring, neg_add_cancel]
  · exact infOpA_eq_zero_of_not_le_or_twoByTwo a b x y 0 hadm

/-- If `ν.rowLen 0 < M < lam.rowLen 0` and `z = b M`, then `infOpAHat a b z w 0 lam ν = 0`. -/
theorem infOpAHat_eq_zero_of_gt_rowLen {K : Type*} [Field K] (a b : ℤ → K) (z w : K)
    {M : ℕ} {lam ν : YoungDiagram} (hν : ν.rowLen 0 < M) (hlam : M < lam.rowLen 0)
    (hz : z = b M) : infOpAHat a b z w 0 lam ν = 0 := by
  rw [infOpAHat_duality]
  exact infOpA_eq_zero_of_gt_colLen (dualSeq b) (dualSeq a) w z
    (by simpa [YoungDiagram.colLen_transpose] using hν)
    (by simpa [YoungDiagram.colLen_transpose] using hlam)
    (by simpa [dualSeq_dualSeq] using hz)

/-- If `ν.colLen 0 < N < lam.colLen 0` and `w = dualSeq b N`, then
`infOpAHat a b z w 0 lam ν = 0`. -/
theorem infOpAHat_eq_zero_of_gt_colLen {K : Type*} [Field K] (a b : ℤ → K) (z w : K)
    {N : ℕ} {lam ν : YoungDiagram} (hν : ν.colLen 0 < N) (hlam : N < lam.colLen 0)
    (hw : w = dualSeq b N) : infOpAHat a b z w 0 lam ν = 0 := by
  rw [infOpAHat_duality]
  exact infOpA_eq_zero_of_gt_rowLen (dualSeq b) (dualSeq a) w z
    (by simpa [YoungDiagram.rowLen_transpose] using hν)
    (by simpa [YoungDiagram.rowLen_transpose] using hlam) hw

end BoundaryVanishing

/-! ### Section 4.1: Single-variable Operator Cauchy Identity (`thm:operatorcauchy`) -/

section SingleOperatorCauchy

variable {K : Type*} [Field K]

/-- The rational Cauchy factor $\frac{1 + yz}{1 - xz} \frac{1 + xw}{1 - yw}$. -/
def cauchyFactor (x y z w : K) : K :=
  ((1 + y * z) / (1 - x * z)) * ((1 + x * w) / (1 - y * w))

theorem cauchyFactor_def (x y z w : K) :
    cauchyFactor x y z w = ((1 + y * z) / (1 - x * z)) * ((1 + x * w) / (1 - y * w)) := by rfl

/-- **Asymmetric single-variable Operator Cauchy Identity** (finite-box form): works whenever
`μ, ν ∈ boxDiagrams N M` and on each side (`N` and `M`) at least one of the two operators vanishes
at the boundary column. -/
theorem operator_cauchy_box_asym (a b : ℤ → K) (x y z w : K) {N M : ℕ}
    {μ ν : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hμ : μ ∈ boxDiagrams N M) (hν : ν ∈ boxDiagrams N M)
    (hL : (μ.colLen 0 < N ∧ y = dualSeq a N) ∨ (ν.colLen 0 < N ∧ w = dualSeq b N))
    (hR : (μ.rowLen 0 < M ∧ x = a M) ∨ (ν.rowLen 0 < M ∧ z = b M))
    (hxz : 1 - x * z ≠ 0) (hyw : 1 - y * w ≠ 0)
    (hy : ∀ k ≤ N, 1 + b (-(k : ℤ)) * y ≠ 0) (hx : ∀ k ≤ M, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hw : ∀ k ≤ N, 1 + a (-(k : ℤ)) * w ≠ 0) (hz : ∀ k ≤ M, 1 - a ((k : ℤ) + 1) * z ≠ 0) :
    (∑ lam ∈ boxDiagrams N M, infOpA a b x y 0 μ lam * infOpAHat a b z w 0 lam ν) =
      cauchyFactor x y z w *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          infOpAHat a b z w 0 μ ρ * infOpA a b x y 0 ρ ν := by
  obtain ⟨k, hk⟩ : ∃ k, N + M = k + 1 := ⟨N + M - 1, by omega⟩
  let aW : Fin (N + M) → K := windowSeq N M a
  let bW : Fin (N + M) → K := windowSeq N M b
  let v := windowState N M 0 μ; let u := windowState N M 0 ν
  have hB : ∀ l₁ l₂ : Bool, (opM aW bW x y l₁ true * dualOpM aW bW z w l₂ true) v u = 0 := by
    intro l₁ l₂; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun mid _ ↦ ?_
    have hcol : ((((finCongr hk).symm (Fin.last k) : Fin (N + M)) : ℕ) : ℤ) - (N : ℤ) + 1 =
        (M : ℤ) := by
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last]; omega
    rcases hR with ⟨hμR, rfl⟩ | ⟨hνR, rfl⟩
    · have h0 : opM (aW ∘ (finCongr hk).symm) (bW ∘ (finCongr hk).symm) (a M) y l₁ true
          (v ∘ (finCongr hk).symm) (mid ∘ (finCongr hk).symm) = 0 :=
        opM_right_true_eq_zero _ _ _ _ l₁
          (windowState_eq_false_iff.mpr (notMem_alphaSet_of_gt (by rw [hcol]; omega)))
          (by simp only [Function.comp_apply, aW, windowSeq_apply, hcol])
      have heq : opM aW bW (a M) y l₁ true v mid =
          opM (aW ∘ (finCongr hk).symm) (bW ∘ (finCongr hk).symm) (a M) y l₁ true
            (v ∘ (finCongr hk).symm) (mid ∘ (finCongr hk).symm) := by
        rw [opM_def, opM_def, rowTransferOp_cast hk]; rfl
      rw [heq, h0, zero_mul]
    · have h0 : dualOpM (aW ∘ (finCongr hk).symm) (bW ∘ (finCongr hk).symm) (b M) w l₂ true
          (mid ∘ (finCongr hk).symm) (u ∘ (finCongr hk).symm) = 0 :=
        dualOpM_right_true_eq_zero _ _ _ _ l₂
          (windowState_eq_false_iff.mpr (notMem_alphaSet_of_gt (by rw [hcol]; omega)))
          (by simp only [Function.comp_apply, bW, windowSeq_apply, hcol])
      have heq : dualOpM aW bW (b M) w l₂ true mid u =
          dualOpM (aW ∘ (finCongr hk).symm) (bW ∘ (finCongr hk).symm) (b M) w l₂ true
            (mid ∘ (finCongr hk).symm) (u ∘ (finCongr hk).symm) := by
        rw [dualOpM_def, dualOpM_def, rowTransferOp_cast hk]; rfl
      rw [heq, h0, mul_zero]
  have hC : ∀ r₁ r₂ : Bool, (opM aW bW x y true r₁ * dualOpM aW bW z w true r₂) v u = 0 := by
    intro r₁ r₂; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun mid _ ↦ ?_
    have hcol : ((((finCongr hk).symm 0 : Fin (N + M)) : ℕ) : ℤ) - (N : ℤ) + 1 =
        -(N : ℤ) + 1 := by simp [finCongr_symm]
    rcases hL with ⟨hμL, rfl⟩ | ⟨hνL, rfl⟩
    · have h0 : opM (aW ∘ (finCongr hk).symm) (bW ∘ (finCongr hk).symm) x (dualSeq a N) true r₁
          (v ∘ (finCongr hk).symm) (mid ∘ (finCongr hk).symm) = 0 :=
        opM_left_true_eq_zero _ _ _ _ r₁
          (windowState_eq_true_iff.mpr (mem_alphaSet_of_le (by rw [hcol]; omega)))
          (by simp only [Function.comp_apply, aW, windowSeq_apply, hcol, dualSeq_apply,
                neg_add_cancel])
      have heq : opM aW bW x (dualSeq a N) true r₁ v mid =
          opM (aW ∘ (finCongr hk).symm) (bW ∘ (finCongr hk).symm) x (dualSeq a N) true r₁
            (v ∘ (finCongr hk).symm) (mid ∘ (finCongr hk).symm) := by
        rw [opM_def, opM_def, rowTransferOp_cast hk]; rfl
      rw [heq, h0, zero_mul]
    · have h0 : dualOpM (aW ∘ (finCongr hk).symm) (bW ∘ (finCongr hk).symm) z (dualSeq b N) true r₂
          (mid ∘ (finCongr hk).symm) (u ∘ (finCongr hk).symm) = 0 :=
        dualOpM_left_true_eq_zero _ _ _ _ r₂
          (windowState_eq_true_iff.mpr (mem_alphaSet_of_le (by rw [hcol]; omega)))
          (by simp only [Function.comp_apply, bW, windowSeq_apply, hcol, dualSeq_apply,
                neg_add_cancel])
      have heq : dualOpM aW bW z (dualSeq b N) true r₂ mid u =
          dualOpM (aW ∘ (finCongr hk).symm) (bW ∘ (finCongr hk).symm) z (dualSeq b N) true r₂
            (mid ∘ (finCongr hk).symm) (u ∘ (finCongr hk).symm) := by
        rw [dualOpM_def, dualOpM_def, rowTransferOp_cast hk]; rfl
      rw [heq, h0, mul_zero]
  have hfin := congrFun (congrFun (finite_operator_cauchy aW bW x y z w) v) u
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    opB_def, dualOpB_def, opC_def, dualOpC_def, opD_def, dualOpD_def,
    hB false false, hC false false, hB true true, mul_zero, add_zero] at hfin
  have hcomm : ((1 - x * z) * (1 - y * w)) * (opA aW bW x y * dualOpA aW bW z w) v u =
      ((1 + y * z) * (1 + x * w)) * (dualOpA aW bW z w * opA aW bW x y) v u := by
    linear_combination -hfin
  set D₁ := dualShiftedPowNat y (dualSeq b) N * dualShiftedPowNat x b M
  set D₂ := dualShiftedPowNat w (dualSeq a) N * dualShiftedPowNat z a M
  have hLHS : (opA aW bW x y * dualOpA aW bW z w) v u / (D₁ * D₂) =
      ∑ lam ∈ boxDiagrams N M, infOpA a b x y 0 μ lam * infOpAHat a b z w 0 lam ν := by
    rw [Matrix.mul_apply, sum_colState_eq_boxDiagrams hμ _ fun mid hna ↦ by
      rw [opA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun h ↦ absurd h hna, zero_mul],
      Finset.sum_div]
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    rw [← finNormOpA_eq_infOpA_of_box a b x y hμ hlam hy hx,
      ← finNormOpAHat_eq_infOpAHat_of_box a b z w hlam hν hw hz,
      finNormOpA_def, finNormOpAHat_def, div_mul_div_comm]
  have hRHS : (dualOpA aW bW z w * opA aW bW x y) v u / (D₁ * D₂) =
      ∑ ρ ∈ (μ ⊓ ν).subdiagrams, infOpAHat a b z w 0 μ ρ * infOpA a b x y 0 ρ ν := by
    rw [Matrix.mul_apply, sum_colState_eq_inf_subdiagrams hμ hν _ fun mid hna ↦ by
      by_cases h1 : IsRowAdmissible mid v
      · have h2 : ¬ IsRowAdmissible mid u := fun h2 ↦ hna ⟨h1, h2⟩
        rw [opA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
      · rw [dualOpA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul],
      Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hρ_box : ρ ∈ boxDiagrams N M := subdiagrams_subset_boxDiagrams hμ
      (YoungDiagram.mem_subdiagrams.mpr ((YoungDiagram.mem_subdiagrams.mp hρ).trans inf_le_left))
    rw [← finNormOpAHat_eq_infOpAHat_of_box a b z w hμ hρ_box hw hz,
      ← finNormOpA_eq_infOpA_of_box a b x y hρ_box hν hy hx,
      finNormOpAHat_def, finNormOpA_def, div_mul_div_comm, mul_comm D₂ D₁]
  rw [← hLHS, ← hRHS, cauchyFactor_def]
  have hdiv := congrArg (· / (D₁ * D₂)) hcomm
  rw [mul_div_assoc, mul_div_assoc] at hdiv
  rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hxz hyw), mul_comm]
  exact hdiv

/-- **Theorem `thm:operatorcauchy`** (Section 4.1, finite-box symmetric form): under the boundary
vanishing conditions `(y - a'_N)(w - b'_N) = 0` and `(x - a_M)(z - b_M) = 0` for
`N ≥ windowNegBound 0 μ ν` and `M ≥ windowPosBound 0 μ ν`, the infinite operators $\mathcal{A}$ and
$\widehat{\mathcal{A}}$ satisfy the Operator Cauchy Identity. -/
theorem operator_cauchy_box (a b : ℤ → K) (x y z w : K) {N M : ℕ}
    {μ ν : YoungDiagram} (hN : windowNegBound 0 μ ν ≤ N) (hM : windowPosBound 0 μ ν ≤ M)
    (hL : (y - dualSeq a N) * (w - dualSeq b N) = 0) (hR : (x - a M) * (z - b M) = 0)
    (hxz : 1 - x * z ≠ 0) (hyw : 1 - y * w ≠ 0)
    (hy : ∀ k ≤ N, 1 + b (-(k : ℤ)) * y ≠ 0) (hx : ∀ k ≤ M, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hw : ∀ k ≤ N, 1 + a (-(k : ℤ)) * w ≠ 0) (hz : ∀ k ≤ M, 1 - a ((k : ℤ) + 1) * z ≠ 0) :
    (∑ lam ∈ boxDiagrams N M, infOpA a b x y 0 μ lam * infOpAHat a b z w 0 lam ν) =
      cauchyFactor x y z w *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          infOpAHat a b z w 0 μ ρ * infOpA a b x y 0 ρ ν := by
  have hb := windowBounds_ineq 0 μ ν
  have h1N : 1 ≤ N := (one_le_windowNegBound 0 μ ν).trans hN
  have h1M : 1 ≤ M := (one_le_windowPosBound 0 μ ν).trans hM
  have hμ : μ ∈ boxDiagrams N M := mem_boxDiagrams_iff.mpr ⟨by omega, by omega⟩
  have hν : ν ∈ boxDiagrams N M := mem_boxDiagrams_iff.mpr ⟨by omega, by omega⟩
  have hL' : (μ.colLen 0 < N ∧ y = dualSeq a N) ∨ (ν.colLen 0 < N ∧ w = dualSeq b N) :=
    (mul_eq_zero.mp hL).imp (fun h ↦ ⟨by omega, sub_eq_zero.mp h⟩)
      (fun h ↦ ⟨by omega, sub_eq_zero.mp h⟩)
  have hR' : (μ.rowLen 0 < M ∧ x = a M) ∨ (ν.rowLen 0 < M ∧ z = b M) :=
    (mul_eq_zero.mp hR).imp (fun h ↦ ⟨by omega, sub_eq_zero.mp h⟩)
      (fun h ↦ ⟨by omega, sub_eq_zero.mp h⟩)
  exact operator_cauchy_box_asym a b x y z w h1N h1M hμ hν hL' hR' hxz hyw hy hx hw hz

/-- Under the asymmetric boundary conditions, every `lam ∉ boxDiagrams N M` contributes zero to the
single-variable Operator Cauchy sum. -/
theorem infOpA_mul_infOpAHat_eq_zero_of_notMem_box (a b : ℤ → K) (x y z w : K) {N M : ℕ}
    {μ ν lam : YoungDiagram} (hnot : lam ∉ boxDiagrams N M)
    (hL : (μ.colLen 0 < N ∧ y = dualSeq a N) ∨ (ν.colLen 0 < N ∧ w = dualSeq b N))
    (hR : (μ.rowLen 0 < M ∧ x = a M) ∨ (ν.rowLen 0 < M ∧ z = b M)) :
    infOpA a b x y 0 μ lam * infOpAHat a b z w 0 lam ν = 0 := by
  rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hnot
  rcases hnot with hcol | hrow
  · rcases hL with ⟨hμL, hy⟩ | ⟨hνL, hw⟩
    · rw [infOpA_eq_zero_of_gt_colLen a b x y hμL hcol hy, zero_mul]
    · rw [infOpAHat_eq_zero_of_gt_colLen a b z w hνL hcol hw, mul_zero]
  · rcases hR with ⟨hμR, hx⟩ | ⟨hνR, hz⟩
    · rw [infOpA_eq_zero_of_gt_rowLen a b x y hμR hrow hx, zero_mul]
    · rw [infOpAHat_eq_zero_of_gt_rowLen a b z w hνR hrow hz, mul_zero]

/-- **Asymmetric single-variable Operator Cauchy Identity** (`tsum` form). -/
theorem operator_cauchy_tsum_asym [TopologicalSpace K] (a b : ℤ → K) (x y z w : K) {N M : ℕ}
    {μ ν : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hμ : μ ∈ boxDiagrams N M) (hν : ν ∈ boxDiagrams N M)
    (hL : (μ.colLen 0 < N ∧ y = dualSeq a N) ∨ (ν.colLen 0 < N ∧ w = dualSeq b N))
    (hR : (μ.rowLen 0 < M ∧ x = a M) ∨ (ν.rowLen 0 < M ∧ z = b M))
    (hxz : 1 - x * z ≠ 0) (hyw : 1 - y * w ≠ 0)
    (hy : ∀ k ≤ N, 1 + b (-(k : ℤ)) * y ≠ 0) (hx : ∀ k ≤ M, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hw : ∀ k ≤ N, 1 + a (-(k : ℤ)) * w ≠ 0) (hz : ∀ k ≤ M, 1 - a ((k : ℤ) + 1) * z ≠ 0) :
    (∑' lam : YoungDiagram, infOpA a b x y 0 μ lam * infOpAHat a b z w 0 lam ν) =
      cauchyFactor x y z w *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          infOpAHat a b z w 0 μ ρ * infOpA a b x y 0 ρ ν := by
  rw [tsum_eq_sum (s := boxDiagrams N M) fun lam hnot ↦
    infOpA_mul_infOpAHat_eq_zero_of_notMem_box a b x y z w hnot hL hR]
  exact operator_cauchy_box_asym a b x y z w hN hM hμ hν hL hR hxz hyw hy hx hw hz

/-- **Theorem `thm:operatorcauchy`** (Section 4.1, unconditional `tsum` form). -/
theorem operator_cauchy_tsum [TopologicalSpace K] (a b : ℤ → K) (x y z w : K) {N M : ℕ}
    {μ ν : YoungDiagram} (hN : windowNegBound 0 μ ν ≤ N) (hM : windowPosBound 0 μ ν ≤ M)
    (hL : (y - dualSeq a N) * (w - dualSeq b N) = 0) (hR : (x - a M) * (z - b M) = 0)
    (hxz : 1 - x * z ≠ 0) (hyw : 1 - y * w ≠ 0)
    (hy : ∀ k ≤ N, 1 + b (-(k : ℤ)) * y ≠ 0) (hx : ∀ k ≤ M, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hw : ∀ k ≤ N, 1 + a (-(k : ℤ)) * w ≠ 0) (hz : ∀ k ≤ M, 1 - a ((k : ℤ) + 1) * z ≠ 0) :
    (∑' lam : YoungDiagram, infOpA a b x y 0 μ lam * infOpAHat a b z w 0 lam ν) =
      cauchyFactor x y z w *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          infOpAHat a b z w 0 μ ρ * infOpA a b x y 0 ρ ν := by
  have hb := windowBounds_ineq 0 μ ν
  have hL' : (μ.colLen 0 < N ∧ y = dualSeq a N) ∨ (ν.colLen 0 < N ∧ w = dualSeq b N) :=
    (mul_eq_zero.mp hL).imp (fun h ↦ ⟨by omega, sub_eq_zero.mp h⟩)
      (fun h ↦ ⟨by omega, sub_eq_zero.mp h⟩)
  have hR' : (μ.rowLen 0 < M ∧ x = a M) ∨ (ν.rowLen 0 < M ∧ z = b M) :=
    (mul_eq_zero.mp hR).imp (fun h ↦ ⟨by omega, sub_eq_zero.mp h⟩)
      (fun h ↦ ⟨by omega, sub_eq_zero.mp h⟩)
  rw [tsum_eq_sum (s := boxDiagrams N M) fun lam hnot ↦
    infOpA_mul_infOpAHat_eq_zero_of_notMem_box a b x y z w hnot hL' hR']
  exact operator_cauchy_box a b x y z w hN hM hL hR hxz hyw hy hx hw hz

end SingleOperatorCauchy

/-! ### Multi-variable iterated Operator Cauchy Identity (Section 4.1, lines 1417–1424) -/

section IteratedOperatorCauchy

variable {K : Type*} [Field K]

/-- Multi-step row-length vanishing for `ffSchur`: if `μ.rowLen 0 < M` and
`∀ i : Fin n, x i = a ((M + i : ℕ) : ℤ)`, then `ffSchur a b x y μ lam = 0` whenever
`M + n ≤ lam.rowLen 0`. -/
theorem ffSchur_eq_zero_of_ge_rowLen (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) {M : ℕ}
    {μ lam : YoungDiagram} (hμ : μ.rowLen 0 < M)
    (hx : ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ))
    (hlam : M + n ≤ lam.rowLen 0) : ffSchur a b x y μ lam = 0 := by
  induction n generalizing lam with
  | zero =>
    classical rw [ffSchur_zero]; exact ite_eq_right_iff.mpr fun h ↦ by subst h; omega
  | succ n ih =>
    rw [ffSchur_succ]; refine Finset.sum_eq_zero fun ν _ ↦ ?_
    by_cases hν : M + n ≤ ν.rowLen 0
    · rw [ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (fun i ↦ hx i.castSucc) hν, zero_mul]
    · rw [infOpA_eq_zero_of_gt_rowLen a b _ _ (M := M + n) (by omega) (by omega)
        (hx (Fin.last n)), mul_zero]

/-- Multi-step column-length vanishing for `ffSchur`. -/
theorem ffSchur_eq_zero_of_ge_colLen (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) {N : ℕ}
    {μ lam : YoungDiagram} (hμ : μ.colLen 0 < N)
    (hy : ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ))
    (hlam : N + n ≤ lam.colLen 0) : ffSchur a b x y μ lam = 0 := by
  induction n generalizing lam with
  | zero =>
    classical rw [ffSchur_zero]; exact ite_eq_right_iff.mpr fun h ↦ by subst h; omega
  | succ n ih =>
    rw [ffSchur_succ]; refine Finset.sum_eq_zero fun ν _ ↦ ?_
    by_cases hν : N + n ≤ ν.colLen 0
    · rw [ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (fun i ↦ hy i.castSucc) hν, zero_mul]
    · rw [infOpA_eq_zero_of_gt_colLen a b _ _ (N := N + n) (by omega) (by omega)
        (hy (Fin.last n)), mul_zero]

/-- Multi-step row-length vanishing for `dualFFSchur`. -/
theorem dualFFSchur_eq_zero_of_ge_rowLen (a b : ℤ → K) {m : ℕ} (z w : Fin m → K) {M : ℕ}
    {ν lam : YoungDiagram} (hν : ν.rowLen 0 < M)
    (hz : ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ))
    (hlam : M + m ≤ lam.rowLen 0) : dualFFSchur a b z w ν lam = 0 := by
  induction m generalizing lam with
  | zero =>
    classical rw [dualFFSchur_zero]; exact ite_eq_right_iff.mpr fun h ↦ by subst h; omega
  | succ m ih =>
    rw [dualFFSchur_succ]; refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : M + m ≤ τ.rowLen 0
    · rw [ih (z ∘ Fin.succ) (w ∘ Fin.succ) (fun j ↦ by
        have h := hz j.succ; dsimp only [Function.comp_apply]
        rw [h]; congr 2; simp only [Fin.val_succ]; have := j.isLt; omega) hτ, mul_zero]
    · rw [infOpAHat_eq_zero_of_gt_rowLen a b _ _ (M := M + m) (by omega) (by omega)
        (by simpa using hz 0), zero_mul]

/-- Multi-step column-length vanishing for `dualFFSchur`. -/
theorem dualFFSchur_eq_zero_of_ge_colLen (a b : ℤ → K) {m : ℕ} (z w : Fin m → K) {N : ℕ}
    {ν lam : YoungDiagram} (hν : ν.colLen 0 < N)
    (hw : ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ))
    (hlam : N + m ≤ lam.colLen 0) : dualFFSchur a b z w ν lam = 0 := by
  induction m generalizing lam with
  | zero =>
    classical rw [dualFFSchur_zero]; exact ite_eq_right_iff.mpr fun h ↦ by subst h; omega
  | succ m ih =>
    rw [dualFFSchur_succ]; refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : N + m ≤ τ.colLen 0
    · rw [ih (z ∘ Fin.succ) (w ∘ Fin.succ) (fun j ↦ by
        have h := hw j.succ; dsimp only [Function.comp_apply]
        rw [h]; congr 2; simp only [Fin.val_succ]; have := j.isLt; omega) hτ, mul_zero]
    · rw [infOpAHat_eq_zero_of_gt_colLen a b _ _ (N := N + m) (by omega) (by omega)
        (by simpa using hw 0), zero_mul]

/-- Commuting `ffSchur` (with `n` variables) past a single `infOpAHat(z, w)`. -/
theorem operator_cauchy_many_one_box (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (z w : K)
    {N M : ℕ} {μ ν : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (μ.colLen 0 < N ∧ ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.colLen 0 ≤ N ∧ ν.colLen 0 < N ∧ w = dualSeq b N))
    (hR : (μ.rowLen 0 < M ∧ ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.rowLen 0 ≤ M ∧ ν.rowLen 0 < M ∧ z = b M))
    (hxz : ∀ i : Fin n, 1 - x i * z ≠ 0) (hyw : ∀ i : Fin n, 1 - y i * w ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ k ≤ N + n, 1 + a (-(k : ℤ)) * w ≠ 0)
    (hz : ∀ k ≤ M + n, 1 - a ((k : ℤ) + 1) * z ≠ 0) :
    (∑ lam ∈ boxDiagrams (N + n) (M + n),
        ffSchur a b x y μ lam * infOpAHat a b z w 0 lam ν) =
      (∏ i : Fin n, cauchyFactor (x i) (y i) z w) *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          infOpAHat a b z w 0 μ ρ * ffSchur a b x y ρ ν := by
  classical
  induction n generalizing ν with
  | zero =>
    have hμ_box : μ ∈ boxDiagrams (N + 0) (M + 0) := mem_boxDiagrams_iff.mpr
      ⟨by rcases hL with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega,
       by rcases hR with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega⟩
    simp only [ffSchur_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.sum_ite_eq, hμ_box, ↓reduceIte,
      Finset.sum_ite_eq', YoungDiagram.mem_subdiagrams, le_inf_iff, le_rfl, and_true]
    split_ifs with hνμ
    · rfl
    · exact infOpAHat_eq_zero_of_not_le_or_twoByTwo a b z w 0 fun h ↦ hνμ h.1
  | succ n ih =>
    let x' := x ∘ Fin.castSucc; let y' := y ∘ Fin.castSucc
    let B := boxDiagrams (N + (n + 1)) (M + (n + 1))
    let N₁ := if μ.colLen 0 < N ∧ ∀ i : Fin (n + 1), y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)
      then N + n else N
    let M₁ := if μ.rowLen 0 < M ∧ ∀ i : Fin (n + 1), x i = a ((M + (i : ℕ) : ℕ) : ℤ)
      then M + n else M
    let B₁ := boxDiagrams N₁ M₁
    have hN₁_le : N₁ ≤ N + (n + 1) := by dsimp only [N₁]; split_ifs <;> omega
    have hM₁_le : M₁ ≤ M + (n + 1) := by dsimp only [M₁]; split_ifs <;> omega
    have hN₁_ge : 1 ≤ N₁ := by dsimp only [N₁]; split_ifs <;> omega
    have hM₁_ge : 1 ≤ M₁ := by dsimp only [M₁]; split_ifs <;> omega
    have hB₁_sub : B₁ ⊆ B := boxDiagrams_mono hN₁_le hM₁_le
    have hstep1 : (∑ lam ∈ B, ffSchur a b x y μ lam * infOpAHat a b z w 0 lam ν) =
        ∑ lam₁ ∈ B₁, ffSchur a b x' y' μ lam₁ *
          ∑ lam ∈ B, infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 lam₁ lam *
            infOpAHat a b z w 0 lam ν := by
      have h1 : ∀ lam ∈ B, ffSchur a b x y μ lam * infOpAHat a b z w 0 lam ν =
          ∑ lam₁ ∈ B₁, ffSchur a b x' y' μ lam₁ *
            (infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 lam₁ lam *
              infOpAHat a b z w 0 lam ν) := fun lam hlam ↦ by
        rw [ffSchur_succ, Finset.sum_mul]
        have hfill : (∑ lam₁ ∈ lam.subdiagrams, ffSchur a b x' y' μ lam₁ *
              infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 lam₁ lam *
              infOpAHat a b z w 0 lam ν) =
            ∑ lam₁ ∈ B, ffSchur a b x' y' μ lam₁ *
              infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 lam₁ lam *
              infOpAHat a b z w 0 lam ν :=
          Finset.sum_subset (subdiagrams_subset_boxDiagrams hlam) fun lam₁ _ hnot ↦ by
            rw [YoungDiagram.mem_subdiagrams] at hnot
            rw [infOpA_eq_zero_of_not_le_or_twoByTwo _ _ _ _ _ fun h ↦ hnot h.1, mul_zero,
              zero_mul]
        rw [hfill, ← Finset.sum_subset hB₁_sub fun lam₁ _ hnot ↦ ?_]
        · exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        · rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hnot
          rcases hnot with hcol | hrow
          · dsimp only [N₁] at hcol; split_ifs at hcol with hc
            · rw [ffSchur_eq_zero_of_ge_colLen a b x' y' hc.1 (fun i ↦ hc.2 i.castSucc) (by omega),
                zero_mul, zero_mul]
            · rcases hL with hc' | ⟨_, hνL, hwL⟩
              · exact absurd hc' hc
              · by_cases hle : lam₁ ≤ lam
                · have := colLen_le_of_le' hle 0
                  rw [infOpAHat_eq_zero_of_gt_colLen a b z w hνL (by omega) hwL, mul_zero]
                · rw [infOpA_eq_zero_of_not_le_or_twoByTwo _ _ _ _ _ fun h ↦ hle h.1,
                    mul_zero, zero_mul]
          · dsimp only [M₁] at hrow; split_ifs at hrow with hc
            · rw [ffSchur_eq_zero_of_ge_rowLen a b x' y' hc.1 (fun i ↦ hc.2 i.castSucc) (by omega),
                zero_mul, zero_mul]
            · rcases hR with hc' | ⟨_, hνR, hzR⟩
              · exact absurd hc' hc
              · by_cases hle : lam₁ ≤ lam
                · have := rowLen_le_of_le' hle 0
                  rw [infOpAHat_eq_zero_of_gt_rowLen a b z w hνR (by omega) hzR, mul_zero]
                · rw [infOpA_eq_zero_of_not_le_or_twoByTwo _ _ _ _ _ fun h ↦ hle h.1,
                    mul_zero, zero_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hstep1]
    have hstep2 : ∀ lam₁ ∈ B₁,
        ffSchur a b x' y' μ lam₁ *
          (∑ lam ∈ B, infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 lam₁ lam *
            infOpAHat a b z w 0 lam ν) =
        cauchyFactor (x (Fin.last n)) (y (Fin.last n)) z w *
          (ffSchur a b x' y' μ lam₁ *
            ∑ ρ ∈ (lam₁ ⊓ ν).subdiagrams,
              infOpAHat a b z w 0 lam₁ ρ *
                infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ ν) := by
      intro lam₁ hlam₁
      by_cases hff : ffSchur a b x' y' μ lam₁ = 0
      · simp [hff]
      · have hL' : (lam₁.colLen 0 < N₁ ∧ y (Fin.last n) = dualSeq a N₁) ∨
            (ν.colLen 0 < N₁ ∧ w = dualSeq b N₁) := by
          dsimp only [N₁]
          split_ifs with hc
          · refine Or.inl ⟨not_le.mp fun hge ↦
              hff (ffSchur_eq_zero_of_ge_colLen a b x' y' hc.1 (fun i ↦ hc.2 i.castSucc) hge),
              hc.2 (Fin.last n)⟩
          · rcases hL with hc' | ⟨_, hνL, hwL⟩
            · exact absurd hc' hc
            · exact Or.inr ⟨hνL, hwL⟩
        have hR' : (lam₁.rowLen 0 < M₁ ∧ x (Fin.last n) = a M₁) ∨
            (ν.rowLen 0 < M₁ ∧ z = b M₁) := by
          dsimp only [M₁]
          split_ifs with hc
          · refine Or.inl ⟨not_le.mp fun hge ↦
              hff (ffSchur_eq_zero_of_ge_rowLen a b x' y' hc.1 (fun i ↦ hc.2 i.castSucc) hge),
              hc.2 (Fin.last n)⟩
          · rcases hR with hc' | ⟨_, hνR, hzR⟩
            · exact absurd hc' hc
            · exact Or.inr ⟨hνR, hzR⟩
        by_cases hν_in : ν ∈ B₁
        · have hB_eq : (∑ lam ∈ B, infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 lam₁ lam *
              infOpAHat a b z w 0 lam ν) =
              ∑ lam ∈ B₁, infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 lam₁ lam *
                infOpAHat a b z w 0 lam ν :=
            (Finset.sum_subset hB₁_sub fun lam _ hnot ↦
              infOpA_mul_infOpAHat_eq_zero_of_notMem_box a b _ _ _ _ hnot hL' hR').symm
          rw [hB_eq, operator_cauchy_box_asym a b _ _ z w hN₁_ge hM₁_ge hlam₁ hν_in hL' hR'
            (hxz (Fin.last n)) (hyw (Fin.last n))
            (fun k hk ↦ hy (Fin.last n) k (by omega))
            (fun k hk ↦ hx (Fin.last n) k (by omega))
            (fun k hk ↦ hw k (by omega)) (fun k hk ↦ hz k (by omega))]
          ring
        · have hLHS0 : (∑ lam ∈ B, infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 lam₁ lam *
              infOpAHat a b z w 0 lam ν) = 0 :=
            Finset.sum_eq_zero fun lam _ ↦ by
              by_cases hlam : lam ∈ B₁
              · have hnotle : ¬ ν ≤ lam := fun hle ↦
                  hν_in (subdiagrams_subset_boxDiagrams hlam (YoungDiagram.mem_subdiagrams.mpr hle))
                rw [infOpAHat_eq_zero_of_not_le_or_twoByTwo _ _ _ _ _ fun h ↦ hnotle h.1, mul_zero]
              · exact infOpA_mul_infOpAHat_eq_zero_of_notMem_box a b _ _ _ _ hlam hL' hR'
          have hRHS0 : (∑ ρ ∈ (lam₁ ⊓ ν).subdiagrams,
              infOpAHat a b z w 0 lam₁ ρ *
                infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ ν) = 0 :=
            Finset.sum_eq_zero fun ρ hρ ↦ by
              have hρl : ρ ≤ lam₁ := (YoungDiagram.mem_subdiagrams.mp hρ).trans inf_le_left
              have hρ_col := colLen_le_of_le' hρl 0; have hρ_row := rowLen_le_of_le' hρl 0
              rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hν_in
              rcases hν_in with hcol | hrow
              · rcases hL' with ⟨hlam_c, hy_l⟩ | ⟨hν_c, _⟩
                · rw [infOpA_eq_zero_of_gt_colLen a b _ _ (by omega) hcol hy_l, mul_zero]
                · omega
              · rcases hR' with ⟨hlam_r, hx_l⟩ | ⟨hν_r, _⟩
                · rw [infOpA_eq_zero_of_gt_rowLen a b _ _ (by omega) hrow hx_l, mul_zero]
                · omega
          rw [hLHS0, hRHS0, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hstep2, ← Finset.mul_sum]
    have hB₁_sub_n : B₁ ⊆ boxDiagrams (N + n) (M + n) :=
      boxDiagrams_mono (by dsimp only [N₁]; split_ifs <;> omega)
        (by dsimp only [M₁]; split_ifs <;> omega)
    have hswap : (∑ lam₁ ∈ B₁, ffSchur a b x' y' μ lam₁ *
          ∑ ρ ∈ (lam₁ ⊓ ν).subdiagrams, infOpAHat a b z w 0 lam₁ ρ *
            infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ ν) =
        ∑ ρ ∈ ν.subdiagrams,
          (∑ lam₁ ∈ boxDiagrams (N + n) (M + n),
            ffSchur a b x' y' μ lam₁ * infOpAHat a b z w 0 lam₁ ρ) *
            infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ ν := by
      have h1 : ∀ lam₁ ∈ B₁, ffSchur a b x' y' μ lam₁ *
          (∑ ρ ∈ (lam₁ ⊓ ν).subdiagrams, infOpAHat a b z w 0 lam₁ ρ *
            infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ ν) =
          ∑ ρ ∈ ν.subdiagrams, ffSchur a b x' y' μ lam₁ * infOpAHat a b z w 0 lam₁ ρ *
            infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ ν := fun lam₁ _ ↦ by
        have hsub : (lam₁ ⊓ ν).subdiagrams ⊆ ν.subdiagrams := fun ρ hρ ↦
          YoungDiagram.mem_subdiagrams.mpr ((YoungDiagram.mem_subdiagrams.mp hρ).trans inf_le_right)
        rw [Finset.mul_sum, Finset.sum_subset hsub fun ρ hρ hnot ↦ by
          have hnotl : ¬ ρ ≤ lam₁ := fun hle ↦ hnot (YoungDiagram.mem_subdiagrams.mpr
            (le_inf hle (YoungDiagram.mem_subdiagrams.mp hρ)))
          rw [infOpAHat_eq_zero_of_not_le_or_twoByTwo _ _ _ _ _ fun h ↦ hnotl h.1, zero_mul,
            mul_zero]]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_subset hB₁_sub_n fun lam₁ _ hnot ↦ ?_
      rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hnot
      rcases hnot with hcol | hrow
      · dsimp only [N₁] at hcol; split_ifs at hcol with hc
        · rw [ffSchur_eq_zero_of_ge_colLen a b x' y' hc.1 (fun i ↦ hc.2 i.castSucc) (by omega),
            zero_mul, zero_mul]
        · rcases hL with hc' | ⟨_, hνL, hwL⟩
          · exact absurd hc' hc
          · have := colLen_le_of_le' (YoungDiagram.mem_subdiagrams.mp hρ) 0
            rw [infOpAHat_eq_zero_of_gt_colLen a b z w (by omega) hcol hwL, mul_zero, zero_mul]
      · dsimp only [M₁] at hrow; split_ifs at hrow with hc
        · rw [ffSchur_eq_zero_of_ge_rowLen a b x' y' hc.1 (fun i ↦ hc.2 i.castSucc) (by omega),
            zero_mul, zero_mul]
        · rcases hR with hc' | ⟨_, hνR, hzR⟩
          · exact absurd hc' hc
          · have := rowLen_le_of_le' (YoungDiagram.mem_subdiagrams.mp hρ) 0
            rw [infOpAHat_eq_zero_of_gt_rowLen a b z w (by omega) hrow hzR, mul_zero, zero_mul]
    rw [hswap]
    have hih_rw : ∀ ρ ∈ ν.subdiagrams,
        (∑ lam₁ ∈ boxDiagrams (N + n) (M + n),
          ffSchur a b x' y' μ lam₁ * infOpAHat a b z w 0 lam₁ ρ) *
          infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ ν =
        (∏ i : Fin n, cauchyFactor (x' i) (y' i) z w) *
          ∑ τ ∈ (μ ⊓ ν).subdiagrams,
            infOpAHat a b z w 0 μ τ *
              (ffSchur a b x' y' τ ρ * infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ρ ν) := by
      intro ρ hρ
      have hρν : ρ ≤ ν := YoungDiagram.mem_subdiagrams.mp hρ
      have hρc := colLen_le_of_le' hρν 0; have hρr := rowLen_le_of_le' hρν 0
      rw [ih x' y'
        (hL.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ h2 i.castSucc⟩)
          (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩))
        (hR.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ h2 i.castSucc⟩)
          (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩))
        (fun i ↦ hxz i.castSucc) (fun i ↦ hyw i.castSucc)
        (fun i k hk ↦ hy i.castSucc k (by omega)) (fun i k hk ↦ hx i.castSucc k (by omega))
        (fun k hk ↦ hw k (by omega)) (fun k hk ↦ hz k (by omega)), mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      have hsub : (μ ⊓ ρ).subdiagrams ⊆ (μ ⊓ ν).subdiagrams := fun τ hτ ↦ by
        rw [YoungDiagram.mem_subdiagrams, le_inf_iff] at hτ ⊢; exact ⟨hτ.1, hτ.2.trans hρν⟩
      rw [Finset.sum_subset hsub fun τ hτ hnot ↦ by
        rw [YoungDiagram.mem_subdiagrams, le_inf_iff] at hτ
        have hnotρ : ¬ τ ≤ ρ := fun hle ↦
          hnot (YoungDiagram.mem_subdiagrams.mpr (le_inf hτ.1 hle))
        rw [ffSchur_eq_zero_of_not_le a b x' y' hnotρ, mul_zero, zero_mul]]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [Finset.sum_congr rfl hih_rw, ← Finset.mul_sum, ← mul_assoc, Fin.prod_univ_castSucc,
      mul_comm (cauchyFactor (x (Fin.last n)) (y (Fin.last n)) z w), Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.mul_sum, ffSchur_succ]

/-- Vanishing of `ffSchur * dualFFSchur` outside `boxDiagrams (N + max n m) (M + max n m)`. -/
theorem ffSchur_mul_dualFFSchur_eq_zero_of_notMem_box (a b : ℤ → K) {n m : ℕ}
    (x y : Fin n → K) (z w : Fin m → K) {N M : ℕ} {μ ν lam : YoungDiagram}
    (hnot : lam ∉ boxDiagrams (N + max n m) (M + max n m))
    (hL : (μ.colLen 0 < N ∧ ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (ν.colLen 0 < N ∧ ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (μ.rowLen 0 < M ∧ ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (ν.rowLen 0 < M ∧ ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ))) :
    ffSchur a b x y μ lam * dualFFSchur a b z w ν lam = 0 := by
  rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hnot
  rcases hnot with hcol | hrow
  · rcases hL with ⟨hμL, hyL⟩ | ⟨hνL, hwL⟩
    · rw [ffSchur_eq_zero_of_ge_colLen a b x y hμL hyL (by omega), zero_mul]
    · rw [dualFFSchur_eq_zero_of_ge_colLen a b z w hνL hwL (by omega), mul_zero]
  · rcases hR with ⟨hμR, hxR⟩ | ⟨hνR, hzR⟩
    · rw [ffSchur_eq_zero_of_ge_rowLen a b x y hμR hxR (by omega), zero_mul]
    · rw [dualFFSchur_eq_zero_of_ge_rowLen a b z w hνR hzR (by omega), mul_zero]

/-- **Multi-variable iterated Operator Cauchy Identity** (Section 4.1, lines 1417–1424; finite-box
form): commutes `n` operators $\mathcal{A}(x_i, y_i)$ past `m` operators
$\widehat{\mathcal{A}}(z_j, w_j)$. -/
theorem operator_cauchy_iterated_box (a b : ℤ → K) {n m : ℕ} (x y : Fin n → K) (z w : Fin m → K)
    {N M : ℕ} {μ ν : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (μ.colLen 0 < N ∧ ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.colLen 0 ≤ N ∧ ν.colLen 0 < N ∧
        ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (μ.rowLen 0 < M ∧ ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.rowLen 0 ≤ M ∧ ν.rowLen 0 < M ∧
        ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hxz : ∀ i : Fin n, ∀ j : Fin m, 1 - x i * z j ≠ 0)
    (hyw : ∀ i : Fin n, ∀ j : Fin m, 1 - y i * w j ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + m, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + m, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + n + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + n + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    (∑ lam ∈ boxDiagrams (N + max n m) (M + max n m),
        ffSchur a b x y μ lam * dualFFSchur a b z w ν lam) =
      (∏ i : Fin n, ∏ j : Fin m, cauchyFactor (x i) (y i) (z j) (w j)) *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          dualFFSchur a b z w ρ μ * ffSchur a b x y ρ ν := by
  classical
  induction m generalizing μ with
  | zero =>
    simp only [dualFFSchur_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, one_mul,
      Finset.sum_ite_eq', YoungDiagram.mem_subdiagrams, le_inf_iff, le_rfl, true_and]
    by_cases hν_box : ν ∈ boxDiagrams (N + max n 0) (M + max n 0)
    · rw [Finset.sum_ite_eq _ _ _, ite_eq_left hν_box]
      split_ifs with hμν
      · rfl
      · exact ffSchur_eq_zero_of_not_le a b x y hμν
    · rw [Finset.sum_ite_eq _ _ _, ite_eq_right hν_box]
      split_ifs with hμν
      · rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hν_box
        symm
        rcases hν_box with hcol | hrow
        · rcases hL with ⟨hμL, hyL⟩ | ⟨_, hνL, _⟩
          · exact ffSchur_eq_zero_of_ge_colLen a b x y hμL hyL (by omega)
          · omega
        · rcases hR with ⟨hμR, hxR⟩ | ⟨_, hνR, _⟩
          · exact ffSchur_eq_zero_of_ge_rowLen a b x y hμR hxR (by omega)
          · omega
      · rfl
  | succ m ih =>
    let z' := z ∘ Fin.succ; let w' := w ∘ Fin.succ
    let B := boxDiagrams (N + max n (m + 1)) (M + max n (m + 1))
    let N₀ := if μ.colLen 0 < N ∧ ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)
      then N else N + m
    let M₀ := if μ.rowLen 0 < M ∧ ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)
      then M else M + m
    let B₂ := boxDiagrams (N + max n m) (M + max n m)
    let Bbig := boxDiagrams (N + n + m + 1) (M + n + m + 1)
    have hB₂_sub : B₂ ⊆ B := boxDiagrams_mono (by omega) (by omega)
    have hB_sub_big : B ⊆ Bbig := boxDiagrams_mono (by omega) (by omega)
    have hB0_sub_big : boxDiagrams (N₀ + n) (M₀ + n) ⊆ Bbig :=
      boxDiagrams_mono (by dsimp only [N₀]; split_ifs <;> omega)
        (by dsimp only [M₀]; split_ifs <;> omega)
    have hw_succ : ∀ h : ∀ j : Fin (m + 1), w j = dualSeq b ((N + (m + 1 - 1 - (j : ℕ)) : ℕ) : ℤ),
        ∀ j : Fin m, w' j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ) := fun h j ↦ by
      have hj := h j.succ; dsimp only [w', Function.comp_apply]
      rw [hj]; congr 2; simp only [Fin.val_succ]; have := j.isLt; omega
    have hz_succ : ∀ h : ∀ j : Fin (m + 1), z j = b ((M + (m + 1 - 1 - (j : ℕ)) : ℕ) : ℤ),
        ∀ j : Fin m, z' j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ) := fun h j ↦ by
      have hj := h j.succ; dsimp only [z', Function.comp_apply]
      rw [hj]; congr 2; simp only [Fin.val_succ]; have := j.isLt; omega
    have hstep1 : (∑ lam ∈ B, ffSchur a b x y μ lam * dualFFSchur a b z w ν lam) =
        ∑ lam₂ ∈ B₂,
          (∑ lam ∈ boxDiagrams (N₀ + n) (M₀ + n),
            ffSchur a b x y μ lam * infOpAHat a b (z 0) (w 0) 0 lam lam₂) *
            dualFFSchur a b z' w' ν lam₂ := by
      have h1 : ∀ lam ∈ B, ffSchur a b x y μ lam * dualFFSchur a b z w ν lam =
          ∑ lam₂ ∈ B₂, ffSchur a b x y μ lam * infOpAHat a b (z 0) (w 0) 0 lam lam₂ *
            dualFFSchur a b z' w' ν lam₂ := fun lam hlam ↦ by
        rw [dualFFSchur_succ, Finset.mul_sum]
        have hfill : (∑ lam₂ ∈ lam.subdiagrams, ffSchur a b x y μ lam *
              (infOpAHat a b (z 0) (w 0) 0 lam lam₂ * dualFFSchur a b z' w' ν lam₂)) =
            ∑ lam₂ ∈ B, ffSchur a b x y μ lam * infOpAHat a b (z 0) (w 0) 0 lam lam₂ *
              dualFFSchur a b z' w' ν lam₂ := by
          rw [Finset.sum_subset (subdiagrams_subset_boxDiagrams hlam) fun lam₂ _ hnot ↦ by
            rw [YoungDiagram.mem_subdiagrams] at hnot
            rw [infOpAHat_eq_zero_of_not_le_or_twoByTwo _ _ _ _ _ fun h ↦ hnot h.1,
              zero_mul, mul_zero]]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
        rw [hfill, ← Finset.sum_subset hB₂_sub fun lam₂ _ hnot ↦ ?_]
        rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hnot
        rcases hnot with hcol | hrow
        · rcases hL with ⟨hμL, hyL⟩ | ⟨_, hνL, hwL⟩
          · by_cases hle : lam₂ ≤ lam
            · have := colLen_le_of_le' hle 0
              rw [ffSchur_eq_zero_of_ge_colLen a b x y hμL hyL (by omega), zero_mul, zero_mul]
            · rw [infOpAHat_eq_zero_of_not_le_or_twoByTwo _ _ _ _ _ fun h ↦ hle h.1,
                mul_zero, zero_mul]
          · rw [dualFFSchur_eq_zero_of_ge_colLen a b z' w' hνL (hw_succ hwL) (by omega), mul_zero]
        · rcases hR with ⟨hμR, hxR⟩ | ⟨_, hνR, hzR⟩
          · by_cases hle : lam₂ ≤ lam
            · have := rowLen_le_of_le' hle 0
              rw [ffSchur_eq_zero_of_ge_rowLen a b x y hμR hxR (by omega), zero_mul, zero_mul]
            · rw [infOpAHat_eq_zero_of_not_le_or_twoByTwo _ _ _ _ _ fun h ↦ hle h.1,
                mul_zero, zero_mul]
          · rw [dualFFSchur_eq_zero_of_ge_rowLen a b z' w' hνR (hz_succ hzR) (by omega), mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
      rw [Finset.sum_mul]
      refine (Finset.sum_subset hB_sub_big fun lam _ hnot ↦ ?_).trans
        (Finset.sum_subset hB0_sub_big fun lam _ hnot ↦ ?_).symm
      · rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hnot
        rcases hnot with hcol | hrow
        · rcases hL with ⟨hμL, hyL⟩ | ⟨_, hνL, hwL⟩
          · rw [ffSchur_eq_zero_of_ge_colLen a b x y hμL hyL (by omega), zero_mul, zero_mul]
          · by_cases hlam₂ : N + m ≤ lam₂.colLen 0
            · rw [dualFFSchur_eq_zero_of_ge_colLen a b z' w' hνL (hw_succ hwL) hlam₂, mul_zero]
            · rw [infOpAHat_eq_zero_of_gt_colLen a b (z 0) (w 0) (N := N + m) (by omega)
                (by omega) (by simpa using hwL 0), mul_zero, zero_mul]
        · rcases hR with ⟨hμR, hxR⟩ | ⟨_, hνR, hzR⟩
          · rw [ffSchur_eq_zero_of_ge_rowLen a b x y hμR hxR (by omega), zero_mul, zero_mul]
          · by_cases hlam₂ : M + m ≤ lam₂.rowLen 0
            · rw [dualFFSchur_eq_zero_of_ge_rowLen a b z' w' hνR (hz_succ hzR) hlam₂, mul_zero]
            · rw [infOpAHat_eq_zero_of_gt_rowLen a b (z 0) (w 0) (M := M + m) (by omega)
                (by omega) (by simpa using hzR 0), mul_zero, zero_mul]
      · rw [mem_boxDiagrams_iff, not_and_or, not_le, not_le] at hnot
        rcases hnot with hcol | hrow
        · dsimp only [N₀] at hcol; split_ifs at hcol with hc
          · rw [ffSchur_eq_zero_of_ge_colLen a b x y hc.1 hc.2 (by omega), zero_mul, zero_mul]
          · rcases hL with hc' | ⟨hμL, hνL, hwL⟩
            · exact absurd hc' hc
            · by_cases hlam₂ : N + m ≤ lam₂.colLen 0
              · rw [dualFFSchur_eq_zero_of_ge_colLen a b z' w' hνL (hw_succ hwL) hlam₂, mul_zero]
              · rw [infOpAHat_eq_zero_of_gt_colLen a b (z 0) (w 0) (N := N + m) (by omega)
                  (by omega) (by simpa using hwL 0), mul_zero, zero_mul]
        · dsimp only [M₀] at hrow; split_ifs at hrow with hc
          · rw [ffSchur_eq_zero_of_ge_rowLen a b x y hc.1 hc.2 (by omega), zero_mul, zero_mul]
          · rcases hR with hc' | ⟨hμR, hνR, hzR⟩
            · exact absurd hc' hc
            · by_cases hlam₂ : M + m ≤ lam₂.rowLen 0
              · rw [dualFFSchur_eq_zero_of_ge_rowLen a b z' w' hνR (hz_succ hzR) hlam₂, mul_zero]
              · rw [infOpAHat_eq_zero_of_gt_rowLen a b (z 0) (w 0) (M := M + m) (by omega)
                  (by omega) (by simpa using hzR 0), mul_zero, zero_mul]
    rw [hstep1]
    have hstep2 : ∀ lam₂ ∈ B₂,
        (∑ lam ∈ boxDiagrams (N₀ + n) (M₀ + n),
          ffSchur a b x y μ lam * infOpAHat a b (z 0) (w 0) 0 lam lam₂) *
          dualFFSchur a b z' w' ν lam₂ =
        (∏ i : Fin n, cauchyFactor (x i) (y i) (z 0) (w 0)) *
          ∑ ρ ∈ μ.subdiagrams,
            infOpAHat a b (z 0) (w 0) 0 μ ρ *
              (ffSchur a b x y ρ lam₂ * dualFFSchur a b z' w' ν lam₂) := by
      intro lam₂ _
      by_cases hd : dualFFSchur a b z' w' ν lam₂ = 0
      · simp [hd]
      · have hL₀ : (μ.colLen 0 < N₀ ∧ ∀ i : Fin n, y i = dualSeq a ((N₀ + (i : ℕ) : ℕ) : ℤ)) ∨
            (μ.colLen 0 ≤ N₀ ∧ lam₂.colLen 0 < N₀ ∧ w 0 = dualSeq b N₀) := by
          dsimp only [N₀]; split_ifs with hc
          · exact Or.inl hc
          · rcases hL with hc' | ⟨hμL, hνL, hwL⟩
            · exact absurd hc' hc
            · refine Or.inr ⟨by omega, not_le.mp fun hge ↦
                hd (dualFFSchur_eq_zero_of_ge_colLen a b z' w' hνL (hw_succ hwL) hge),
                by simpa using hwL 0⟩
        have hR₀ : (μ.rowLen 0 < M₀ ∧ ∀ i : Fin n, x i = a ((M₀ + (i : ℕ) : ℕ) : ℤ)) ∨
            (μ.rowLen 0 ≤ M₀ ∧ lam₂.rowLen 0 < M₀ ∧ z 0 = b M₀) := by
          dsimp only [M₀]; split_ifs with hc
          · exact Or.inl hc
          · rcases hR with hc' | ⟨hμR, hνR, hzR⟩
            · exact absurd hc' hc
            · refine Or.inr ⟨by omega, not_le.mp fun hge ↦
                hd (dualFFSchur_eq_zero_of_ge_rowLen a b z' w' hνR (hz_succ hzR) hge),
                by simpa using hzR 0⟩
        rw [operator_cauchy_many_one_box a b x y (z 0) (w 0)
          (by dsimp only [N₀]; split_ifs <;> omega) (by dsimp only [M₀]; split_ifs <;> omega)
          hL₀ hR₀ (fun i ↦ hxz i 0) (fun i ↦ hyw i 0)
          (fun i k hk ↦ hy i k (by dsimp only [N₀] at hk; split_ifs at hk <;> omega))
          (fun i k hk ↦ hx i k (by dsimp only [M₀] at hk; split_ifs at hk <;> omega))
          (fun k hk ↦ hw 0 k (by dsimp only [N₀] at hk; split_ifs at hk <;> omega))
          (fun k hk ↦ hz 0 k (by dsimp only [M₀] at hk; split_ifs at hk <;> omega)), mul_assoc]
        congr 1
        have hsub : (μ ⊓ lam₂).subdiagrams ⊆ μ.subdiagrams := fun ρ hρ ↦
          YoungDiagram.mem_subdiagrams.mpr ((YoungDiagram.mem_subdiagrams.mp hρ).trans inf_le_left)
        rw [Finset.sum_mul, Finset.sum_subset hsub fun ρ hρ hnot ↦ by
          have hnotl : ¬ ρ ≤ lam₂ := fun hle ↦ hnot (YoungDiagram.mem_subdiagrams.mpr
            (le_inf (YoungDiagram.mem_subdiagrams.mp hρ) hle))
          rw [ffSchur_eq_zero_of_not_le a b x y hnotl, mul_zero, zero_mul]]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [Finset.sum_congr rfl hstep2, ← Finset.mul_sum, Finset.sum_comm]
    have hstep3 : ∀ ρ ∈ μ.subdiagrams,
        (∑ lam₂ ∈ B₂, infOpAHat a b (z 0) (w 0) 0 μ ρ *
          (ffSchur a b x y ρ lam₂ * dualFFSchur a b z' w' ν lam₂)) =
        (∏ i : Fin n, ∏ j : Fin m, cauchyFactor (x i) (y i) (z' j) (w' j)) *
          ∑ τ ∈ (μ ⊓ ν).subdiagrams,
            infOpAHat a b (z 0) (w 0) 0 μ ρ * dualFFSchur a b z' w' τ ρ *
              ffSchur a b x y τ ν := by
      intro ρ hρ
      have hρμ : ρ ≤ μ := YoungDiagram.mem_subdiagrams.mp hρ
      have hρc := colLen_le_of_le' hρμ 0; have hρr := rowLen_le_of_le' hρμ 0
      rw [← Finset.mul_sum, ih z' w'
        (hL.imp (fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩) (fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, h2, hw_succ h3⟩))
        (hR.imp (fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩) (fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, h2, hz_succ h3⟩))
        (fun i j ↦ hxz i j.succ) (fun i j ↦ hyw i j.succ)
        (fun i k hk ↦ hy i k (by omega)) (fun i k hk ↦ hx i k (by omega))
        (fun j k hk ↦ hw j.succ k (by omega)) (fun j k hk ↦ hz j.succ k (by omega))]
      rw [← mul_assoc, mul_comm (infOpAHat a b (z 0) (w 0) 0 μ ρ), mul_assoc, Finset.mul_sum]
      congr 1
      have hsub : (ρ ⊓ ν).subdiagrams ⊆ (μ ⊓ ν).subdiagrams := fun τ hτ ↦ by
        rw [YoungDiagram.mem_subdiagrams, le_inf_iff] at hτ ⊢; exact ⟨hτ.1.trans hρμ, hτ.2⟩
      rw [Finset.sum_subset hsub fun τ hτ hnot ↦ by
        rw [YoungDiagram.mem_subdiagrams, le_inf_iff] at hτ
        have hnotρ : ¬ τ ≤ ρ := fun hle ↦
          hnot (YoungDiagram.mem_subdiagrams.mpr (le_inf hle hτ.2))
        rw [dualFFSchur_eq_zero_of_not_le a b z' w' hnotρ, zero_mul, mul_zero]]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl hstep3, ← Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib,
      Finset.sum_comm]
    have hprod : (∏ i : Fin n, cauchyFactor (x i) (y i) (z 0) (w 0) *
          ∏ j : Fin m, cauchyFactor (x i) (y i) (z' j) (w' j)) =
        ∏ i : Fin n, ∏ j : Fin (m + 1), cauchyFactor (x i) (y i) (z j) (w j) :=
      Finset.prod_congr rfl fun i _ ↦
        (Fin.prod_univ_succ (fun j : Fin (m + 1) ↦ cauchyFactor (x i) (y i) (z j) (w j))).symm
    rw [hprod]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.sum_mul, dualFFSchur_succ]

/-- **Multi-variable iterated Operator Cauchy Identity** (Section 4.1, lines 1417–1424;
unconditional `tsum` form). -/
theorem operator_cauchy_iterated_tsum [TopologicalSpace K] (a b : ℤ → K) {n m : ℕ}
    (x y : Fin n → K) (z w : Fin m → K) {N M : ℕ} {μ ν : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (μ.colLen 0 < N ∧ ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.colLen 0 ≤ N ∧ ν.colLen 0 < N ∧
        ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (μ.rowLen 0 < M ∧ ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.rowLen 0 ≤ M ∧ ν.rowLen 0 < M ∧
        ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hxz : ∀ i : Fin n, ∀ j : Fin m, 1 - x i * z j ≠ 0)
    (hyw : ∀ i : Fin n, ∀ j : Fin m, 1 - y i * w j ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + m, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + m, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + n + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + n + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    (∑' lam : YoungDiagram, ffSchur a b x y μ lam * dualFFSchur a b z w ν lam) =
      (∏ i : Fin n, ∏ j : Fin m, cauchyFactor (x i) (y i) (z j) (w j)) *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          dualFFSchur a b z w ρ μ * ffSchur a b x y ρ ν := by
  rw [tsum_eq_sum (s := boxDiagrams (N + max n m) (M + max n m)) fun lam hnot ↦
    ffSchur_mul_dualFFSchur_eq_zero_of_notMem_box a b x y z w hnot
      (hL.imp id fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩) (hR.imp id fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩)]
  exact operator_cauchy_iterated_box a b x y z w hN hM hL hR hxz hyw hy hx hw hz

end IteratedOperatorCauchy

end Papers.arxiv_2301_12110
