module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07786.Defs
public import Papers.arxiv_2308_07786.MatrixMonotonicity
public import Papers.arxiv_2308_07786.MatrixPrimitivity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Giant Primitive Strongly Connected Component for Lower Vertical Scaling Matrices

This module proves an auxiliary strengthening for Jiang and Ruan (`arXiv:2308.07786v2`): when
$\rho_* > 1$ and each vertical scaling function $S_i$ has finitely many zeros on $I$ (without
assuming $\gamma_* \ge 1$), for all sufficiently large $k$, the lower vertical scaling matrix
$\underline{M}_k$ admits a giant communicating class $C \subseteq \mathrm{Fin}(N^k)$ whose
principal submatrix is primitive with Perron root equal to $\rho(\underline{M}_k)$, while the
complementary principal submatrix of $\overline{M}_k$ on $C^c$ has Perron root strictly less
than $1$.

## Main declarations

- `Papers.arxiv_2308_07786.GenAffineFIF.exists_giant_primitive_scc_lowerMat`: existence of the
  giant primitive communicating class $C$ of $\underline{M}_k$ with full Perron root and
  subcritical complementary $\overline{M}_k$-submatrix.
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators

namespace Papers.arxiv_2308_07786

/-! ### Graph Reachability, Cut Bounds, and Giant Communicating Class -/

section GiantSCCGraph

private noncomputable def reachSet {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ Relation.ReflTransGen (fun x y ↦ 0 < A x y) v u

private lemma mem_reachSet_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (v u : V) :
    u ∈ reachSet A v ↔ Relation.ReflTransGen (fun x y ↦ 0 < A x y) v u := by
  classical
  simp [reachSet]

private lemma reachSet_subset_of_adj {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {v u : V} (h : 0 < A v u) :
    reachSet A u ⊆ reachSet A v := by
  intro w hw
  rw [mem_reachSet_iff] at hw ⊢
  exact Relation.ReflTransGen.head h hw

private lemma reachSet_subset_of_reachable {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {u v : V} (h : Relation.ReflTransGen (fun x y ↦ 0 < A x y) u v) :
    reachSet A v ⊆ reachSet A u := by
  intro w hw
  rw [mem_reachSet_iff] at hw ⊢
  exact h.trans hw

private lemma matrix_pow_nonneg_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) : ∀ (m : ℕ) (i j : V), 0 ≤ (A ^ m) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (matrix_pow_nonneg_of_nonneg hA m i k) (hA k j)

private lemma reachable_of_hasAccess {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {u v : V} (h : Matrix.HasAccess A u v) :
    Relation.ReflTransGen (fun x y ↦ 0 < A x y) u v := by
  obtain ⟨m, -, hm⟩ := (Matrix.hasAccess_def A u v).mp h
  clear h
  induction m generalizing v with
  | zero =>
    rw [pow_zero] at hm
    by_cases huv : u = v
    · subst huv; exact Relation.ReflTransGen.refl
    · simp [huv] at hm
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply] at hm
    have hex : ∃ z : V, 0 < (A ^ m) u z * A z v := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_nonpos fun z (_ : z ∈ Finset.univ) ↦ hno z]
    obtain ⟨z, hz⟩ := hex
    have hnn1 : 0 ≤ (A ^ m) u z := matrix_pow_nonneg_of_nonneg hA m u z
    have hpos1 : 0 < (A ^ m) u z := lt_of_le_of_ne hnn1 fun h0 ↦ by simp [← h0] at hz
    have hpos2 : 0 < A z v := lt_of_le_of_ne (hA z v) fun h0 ↦ by simp [← h0] at hz
    exact Relation.ReflTransGen.tail (ih hpos1) hpos2

private lemma hasAccess_of_reachable_ne {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {u v : V}
    (h : Relation.ReflTransGen (fun x y ↦ 0 < A x y) u v) (hne : u ≠ v) :
    Matrix.HasAccess A u v := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c hab hbc ih =>
    by_cases hub : u = b
    · subst hub; exact Matrix.hasAccess_of_pos hbc
    · exact (ih hub).trans hA (Matrix.hasAccess_of_pos hbc)

private lemma reachable_transpose_iff {V : Type*} (A : Matrix V V ℝ) (u v : V) :
    Relation.ReflTransGen (fun x y ↦ 0 < Aᵀ x y) u v ↔
      Relation.ReflTransGen (fun x y ↦ 0 < A x y) v u := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact Relation.ReflTransGen.head hbc ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact Relation.ReflTransGen.head hbc ih

private lemma pow_eq_zero_of_no_outEdges {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {S : Finset V} (hno : ∀ x ∈ S, ∀ y ∉ S, A x y = 0) :
    ∀ (m : ℕ), ∀ x ∈ S, ∀ y ∉ S, (A ^ m) x y = 0
  | 0, x, hx, y, hy => by
    have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
    simp [hne]
  | m + 1, x, hx, y, hy => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ S
    · rw [hno z hz y hy, mul_zero]
    · rw [pow_eq_zero_of_no_outEdges hno m x hx z hz, zero_mul]

private lemma cut_dichotomy {N k m : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hbound : 8 * m * k + 4 ≤ N ^ k) {a : ℕ} (ha : a ≤ N ^ k)
    (hprod : a * (N ^ k - a) ≤ 2 * m * k * N ^ (k - 1)) :
    a ≤ 2 * m * k ∨ N ^ k - a ≤ 2 * m * k := by
  set M := 2 * m * k
  have h4M : 4 * M + 4 ≤ N ^ k := by
    have : 4 * M = 8 * m * k := by ring
    omega
  by_contra hnot
  push Not at hnot
  obtain ⟨ha1, ha2⟩ := hnot
  set b := M + 1
  have hba : b ≤ a := ha1
  have hbc : b ≤ N ^ k - a := ha2
  have hb_le : b * (N ^ k - b) ≤ a * (N ^ k - a) := by
    zify [ha, show b ≤ N ^ k by omega] at hba hbc ⊢
    nlinarith
  have hNk_eq : N * N ^ (k - 1) = N ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have h2Nk : 2 * N ^ (k - 1) ≤ N ^ k := by
    rw [← hNk_eq]
    exact Nat.mul_le_mul_right _ hN
  have hrem_gt : N ^ (k - 1) < N ^ k - b := by omega
  have hstrict : M * N ^ (k - 1) < b * (N ^ k - b) := by
    have h1 : M * N ^ (k - 1) ≤ M * (N ^ k - b) :=
      Nat.mul_le_mul_left _ hrem_gt.le
    have h2 : M * (N ^ k - b) < (M + 1) * (N ^ k - b) := by
      have hpos : 0 < N ^ k - b := by omega
      nlinarith
    exact lt_of_le_of_lt h1 h2
  omega

private lemma card_reachSet_compl_le_of_no_outEdges {N k m : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hbound : 8 * m * k + 4 ≤ N ^ k) {A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ}
    (hzeros : (Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦
      (A ^ k) p.1 p.2 = 0).card ≤ 2 * m * k * N ^ (k - 1))
    {S : Finset (Fin (N ^ k))} (hno : ∀ x ∈ S, ∀ y ∉ S, A x y = 0)
    (hgt : 2 * m * k < S.card) :
    N ^ k - S.card ≤ 2 * m * k := by
  have hsub : S ×ˢ Sᶜ ⊆
      Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦ (A ^ k) p.1 p.2 = 0 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_compl] at hp2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ p, pow_eq_zero_of_no_outEdges hno k p.1 hp1 p.2 hp2⟩
  have hprod : S.card * (N ^ k - S.card) ≤ 2 * m * k * N ^ (k - 1) := by
    have hcard_c : (Sᶜ).card = N ^ k - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [← hcard_c, ← Finset.card_product]
    exact (Finset.card_le_card hsub).trans hzeros
  have ha : S.card ≤ N ^ k := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  exact (cut_dichotomy hN hk hbound ha hprod).resolve_left (not_le.mpr hgt)

private lemma card_badOut_le {N k m : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hbound : 8 * m * k + 4 ≤ N ^ k) {A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hzeros : (Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦
      (A ^ k) p.1 p.2 = 0).card ≤ 2 * m * k * N ^ (k - 1)) :
    (Finset.univ.filter fun v : Fin (N ^ k) ↦ (reachSet A v).card ≤ 2 * m * k).card ≤
      2 * m * k := by
  classical
  set M := 2 * m * k
  have h4M : 4 * M + 4 ≤ N ^ k := by
    have : 4 * M = 8 * m * k := by ring
    omega
  set B := Finset.univ.filter fun v : Fin (N ^ k) ↦ (reachSet A v).card ≤ M
  have hno : ∀ x ∈ B, ∀ y ∉ B, A x y = 0 := by
    intro x hx y hy
    by_contra hne
    have hpos : 0 < A x y := lt_of_le_of_ne (hA x y) (Ne.symm hne)
    have hsub := reachSet_subset_of_adj hpos
    have hx' : (reachSet A x).card ≤ M := (Finset.mem_filter.mp hx).2
    have hy' : (reachSet A y).card ≤ M := (Finset.card_le_card hsub).trans hx'
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy'⟩)
  by_contra hgt
  have hgt' : M < B.card := lt_of_not_ge hgt
  have hcompl := card_reachSet_compl_le_of_no_outEdges hN hk hbound hzeros hno hgt'
  have hB_ge : N ^ k - M ≤ B.card := by omega
  set ZP := Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦
    p.1 ∈ B ∧ p.2 ∉ reachSet A p.1
  have hZP_sub : ZP ⊆
      Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦ (A ^ k) p.1 p.2 = 0 := by
    intro p hp
    obtain ⟨_, hp2⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
    by_contra hne
    have hpos : 0 < (A ^ k) p.1 p.2 :=
      lt_of_le_of_ne (matrix_pow_nonneg_of_nonneg hA k p.1 p.2) (Ne.symm hne)
    have hacc : Matrix.HasAccess A p.1 p.2 := ⟨k, hk, hpos⟩
    exact hp2 ((mem_reachSet_iff A p.1 p.2).mpr (reachable_of_hasAccess hA hacc))
  have hZP_card : (N ^ k - M) * (N ^ k - M) ≤ ZP.card := by
    have hsum_eq : ZP.card = ∑ v ∈ B, ((reachSet A v)ᶜ).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      have h1 : ∀ v : Fin (N ^ k),
          (∑ w : Fin (N ^ k), (if v ∈ B ∧ w ∉ reachSet A v then 1 else 0)) =
            if v ∈ B then ((reachSet A v)ᶜ).card else 0 := fun v ↦ by
        by_cases hv : v ∈ B
        · have hf : Finset.univ.filter (fun w : Fin (N ^ k) ↦ w ∉ reachSet A v) =
              (reachSet A v)ᶜ := by ext w; simp
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, ← hf, Finset.card_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [hv, true_and]
        · simp [hv]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_eq]
    have hle_sum : ∑ _v ∈ B, (N ^ k - M) ≤ ∑ v ∈ B, ((reachSet A v)ᶜ).card := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hv' : (reachSet A v).card ≤ M := (Finset.mem_filter.mp hv).2
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    calc (N ^ k - M) * (N ^ k - M)
        ≤ B.card * (N ^ k - M) := Nat.mul_le_mul_right _ hB_ge
      _ = ∑ _v ∈ B, (N ^ k - M) := by simp
      _ ≤ ∑ v ∈ B, ((reachSet A v)ᶜ).card := hle_sum
  have hNk_eq : N * N ^ (k - 1) = N ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have h2Nk : 2 * N ^ (k - 1) ≤ N ^ k := by
    rw [← hNk_eq]
    exact Nat.mul_le_mul_right _ hN
  have h1 : M < N ^ k - M := by omega
  have h2 : N ^ (k - 1) < N ^ k - M := by omega
  have hstrict : M * N ^ (k - 1) < (N ^ k - M) * (N ^ k - M) :=
    Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hle_zeros : ZP.card ≤ M * N ^ (k - 1) :=
    (Finset.card_le_card hZP_sub).trans hzeros
  omega

private lemma card_zero_entries_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (k : ℕ) :
    (Finset.univ.filter fun p : V × V ↦ (Aᵀ ^ k) p.1 p.2 = 0).card =
      (Finset.univ.filter fun p : V × V ↦ (A ^ k) p.1 p.2 = 0).card := by
  classical
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [← Matrix.transpose_pow, Matrix.transpose_apply] at hp
  · intro p₁ _ p₂ _ h
    ext
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rwa [← Matrix.transpose_pow, Matrix.transpose_apply]

private lemma giantSCC_properties {N k m : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hbound : 8 * m * k + 4 ≤ N ^ k) {A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hzeros : (Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦
      (A ^ k) p.1 p.2 = 0).card ≤ 2 * m * k * N ^ (k - 1)) :
    ∃ (C Bout Bin : Finset (Fin (N ^ k))),
      Cᶜ = Bout ∪ Bin ∧
      C.Nonempty ∧
      (Cᶜ : Finset (Fin (N ^ k))).card ≤ 4 * m * k ∧
      Matrix.IsCommunicatingClass A (C : Set (Fin (N ^ k))) ∧
      (∀ x ∈ Bout, ∀ y ∉ Bout, A x y = 0) ∧
      (∀ c ∈ C, ∀ j ∈ Bin, A c j = 0) := by
  classical
  set M := 2 * m * k
  have h4M : 4 * M + 4 ≤ N ^ k := by
    have : 4 * M = 8 * m * k := by ring
    omega
  set Bout := Finset.univ.filter fun v : Fin (N ^ k) ↦ (reachSet A v).card ≤ M
  set Bin := Finset.univ.filter fun v : Fin (N ^ k) ↦ (reachSet Aᵀ v).card ≤ M
  set C := Finset.univ \ (Bout ∪ Bin)
  have hAt : ∀ i j, 0 ≤ Aᵀ i j := fun i j ↦ hA j i
  have hzerosT : (Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦
      (Aᵀ ^ k) p.1 p.2 = 0).card ≤ M * N ^ (k - 1) := by
    rw [card_zero_entries_transpose A k]; exact hzeros
  have hBout : Bout.card ≤ M := card_badOut_le hN hk hbound hA hzeros
  have hBin : Bin.card ≤ M := card_badOut_le hN hk hbound hAt hzerosT
  have hC_compl : Cᶜ = Bout ∪ Bin := by
    ext x; simp only [C, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and,
      not_not, Finset.mem_union]
  have hCc_card_M : (Cᶜ : Finset (Fin (N ^ k))).card ≤ 2 * M := by
    rw [hC_compl]
    exact (Finset.card_union_le Bout Bin).trans (by omega)
  have hCc_card : (Cᶜ : Finset (Fin (N ^ k))).card ≤ 4 * m * k := by
    have : 2 * M = 4 * m * k := by ring
    omega
  have hC_card_ge : 2 ≤ C.card := by
    have hsum : C.card + (Cᶜ : Finset (Fin (N ^ k))).card = N ^ k := by
      have h := Finset.card_compl_add_card C
      rw [Fintype.card_fin] at h
      omega
    omega
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hmemC_out : ∀ u ∈ C, N ^ k - (reachSet A u).card ≤ M := by
    intro u hu
    have hu_out : M < (reachSet A u).card := by
      by_contra hle
      have : u ∈ Bout := Finset.mem_filter.mpr ⟨Finset.mem_univ u, not_lt.mp hle⟩
      simp [C, this] at hu
    have hno : ∀ x ∈ reachSet A u, ∀ y ∉ reachSet A u, A x y = 0 := by
      intro x hx y hy
      by_contra hne
      have hpos : 0 < A x y := lt_of_le_of_ne (hA x y) (Ne.symm hne)
      rw [mem_reachSet_iff] at hx hy
      exact hy (Relation.ReflTransGen.tail hx hpos)
    exact card_reachSet_compl_le_of_no_outEdges hN hk hbound hzeros hno hu_out
  have hmemC_in : ∀ v ∈ C, N ^ k - (reachSet Aᵀ v).card ≤ M := by
    intro v hv
    have hv_in : M < (reachSet Aᵀ v).card := by
      by_contra hle
      have : v ∈ Bin := Finset.mem_filter.mpr ⟨Finset.mem_univ v, not_lt.mp hle⟩
      simp [C, this] at hv
    have hno : ∀ x ∈ reachSet Aᵀ v, ∀ y ∉ reachSet Aᵀ v, Aᵀ x y = 0 := by
      intro x hx y hy
      by_contra hne
      have hpos : 0 < Aᵀ x y := lt_of_le_of_ne (hAt x y) (Ne.symm hne)
      rw [mem_reachSet_iff] at hx hy
      exact hy (Relation.ReflTransGen.tail hx hpos)
    exact card_reachSet_compl_le_of_no_outEdges hN hk hbound hzerosT hno hv_in
  have hreach_pair : ∀ u ∈ C, ∀ v ∈ C,
      Relation.ReflTransGen (fun x y ↦ 0 < A x y) u v := by
    intro u hu v hv
    have h1 := hmemC_out u hu
    have h2 := hmemC_in v hv
    have hsum_gt : N ^ k < (reachSet A u).card + (reachSet Aᵀ v).card := by
      have hu_le : (reachSet A u).card ≤ N ^ k := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (reachSet A u)
      have hv_le : (reachSet Aᵀ v).card ≤ N ^ k := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (reachSet Aᵀ v)
      omega
    have hunion_le : (reachSet A u ∪ reachSet Aᵀ v).card ≤ N ^ k := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_univ (reachSet A u ∪ reachSet Aᵀ v)
    have hinter_pos : 0 < (reachSet A u ∩ reachSet Aᵀ v).card := by
      have hinc := Finset.card_union_add_card_inter (reachSet A u) (reachSet Aᵀ v)
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
    rw [Finset.mem_inter, mem_reachSet_iff, mem_reachSet_iff, reachable_transpose_iff] at hw
    exact hw.1.trans hw.2
  have hcomm_pair : ∀ u ∈ C, ∀ v ∈ C, Matrix.Communicates A u v := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      obtain ⟨w, hw, hwne⟩ := Finset.exists_mem_ne hC_card_ge u
      have huw := hasAccess_of_reachable_ne hA (hreach_pair u hu w hw) hwne.symm
      have hwu := hasAccess_of_reachable_ne hA (hreach_pair w hw u hu) hwne
      have huu := huw.trans hA hwu
      exact ⟨huu, huu⟩
    · exact ⟨hasAccess_of_reachable_ne hA (hreach_pair u hu v hv) huv,
        hasAccess_of_reachable_ne hA (hreach_pair v hv u hu) (Ne.symm huv)⟩
  have hclosed : ∀ u ∈ C, ∀ w : Fin (N ^ k), w ∉ C → ¬ Matrix.Communicates A u w := by
    intro u hu w hw hcomm
    have huw := reachable_of_hasAccess hA hcomm.1
    have hwu := reachable_of_hasAccess hA hcomm.2
    have hsub_out : reachSet A u ⊆ reachSet A w := reachSet_subset_of_reachable hwu
    have hsub_in : reachSet Aᵀ u ⊆ reachSet Aᵀ w :=
      reachSet_subset_of_reachable ((reachable_transpose_iff A w u).mpr huw)
    have hu_out : M < (reachSet A u).card := by
      by_contra hle
      have : u ∈ Bout := Finset.mem_filter.mpr ⟨Finset.mem_univ u, not_lt.mp hle⟩
      simp [C, this] at hu
    have hu_in : M < (reachSet Aᵀ u).card := by
      by_contra hle
      have : u ∈ Bin := Finset.mem_filter.mpr ⟨Finset.mem_univ u, not_lt.mp hle⟩
      simp [C, this] at hu
    have hw_out : ¬ (reachSet A w).card ≤ M :=
      not_le.mpr (lt_of_lt_of_le hu_out (Finset.card_le_card hsub_out))
    have hw_in : ¬ (reachSet Aᵀ w).card ≤ M :=
      not_le.mpr (lt_of_lt_of_le hu_in (Finset.card_le_card hsub_in))
    apply hw
    simp [C, Bout, Bin, hw_out, hw_in]
  have hno_out : ∀ x ∈ Bout, ∀ y ∉ Bout, A x y = 0 := by
    intro x hx y hy
    by_contra hne
    have hpos : 0 < A x y := lt_of_le_of_ne (hA x y) (Ne.symm hne)
    have hsub := reachSet_subset_of_adj hpos
    have hx' : (reachSet A x).card ≤ M := (Finset.mem_filter.mp hx).2
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.card_le_card hsub).trans hx'⟩)
  have hno_C_in : ∀ c ∈ C, ∀ j ∈ Bin, A c j = 0 := by
    intro c hc j hj
    by_contra hne
    have hpos : 0 < A c j := lt_of_le_of_ne (hA c j) (Ne.symm hne)
    have hsub : reachSet Aᵀ c ⊆ reachSet Aᵀ j := reachSet_subset_of_adj (A := Aᵀ) hpos
    have hc_in : M < (reachSet Aᵀ c).card := by
      by_contra hle
      have : c ∈ Bin := Finset.mem_filter.mpr ⟨Finset.mem_univ c, not_lt.mp hle⟩
      simp [C, this] at hc
    have hj_in : (reachSet Aᵀ j).card ≤ M := (Finset.mem_filter.mp hj).2
    have hlt := lt_of_lt_of_le hc_in (Finset.card_le_card hsub)
    omega
  exact ⟨C, Bout, Bin, hC_compl, hC_ne, hCc_card, ⟨hC_ne, hcomm_pair, hclosed⟩, hno_out, hno_C_in⟩

end GiantSCCGraph

/-! ### Base-$N$ Word Encoding and Cyclic Walk Positivity -/

section CyclicWalks

private def encodeWords (N : ℕ) (hN : 0 < N) :
    ∀ k : ℕ, (Fin k → Fin N) → Fin (N ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, f =>
    ⟨(f 0).1 * N ^ k + (encodeWords N hN k (f ∘ Fin.succ)).1, by
      have h1 : (f 0).1 < N := (f 0).isLt
      have h2 : (encodeWords N hN k (f ∘ Fin.succ)).1 < N ^ k :=
        (encodeWords N hN k (f ∘ Fin.succ)).isLt
      calc (f 0).1 * N ^ k + (encodeWords N hN k (f ∘ Fin.succ)).1
          < (f 0).1 * N ^ k + N ^ k := Nat.add_lt_add_left h2 _
        _ = ((f 0).1 + 1) * N ^ k := by ring
        _ ≤ N * N ^ k := Nat.mul_le_mul_right _ h1
        _ = N ^ (k + 1) := by rw [pow_succ']⟩

private lemma encodeWords_injective (N : ℕ) (hN : 0 < N) :
    ∀ k : ℕ, Function.Injective (encodeWords N hN k)
  | 0, f, g, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, f, g, h => by
    have hv : (f 0).1 * N ^ k + (encodeWords N hN k (f ∘ Fin.succ)).1 =
        (g 0).1 * N ^ k + (encodeWords N hN k (g ∘ Fin.succ)).1 := congrArg Fin.val h
    have hNk : 0 < N ^ k := pow_pos hN k
    have hf_lt : (encodeWords N hN k (f ∘ Fin.succ)).1 < N ^ k := (encodeWords _ _ _ _).isLt
    have hg_lt : (encodeWords N hN k (g ∘ Fin.succ)).1 < N ^ k := (encodeWords _ _ _ _).isLt
    have hdiv : (f 0).1 = (g 0).1 := by
      have h1 : ((f 0).1 * N ^ k + (encodeWords N hN k (f ∘ Fin.succ)).1) / N ^ k =
          ((g 0).1 * N ^ k + (encodeWords N hN k (g ∘ Fin.succ)).1) / N ^ k :=
        congrArg (· / N ^ k) hv
      rw [mul_comm (f 0).1 (N ^ k), Nat.mul_add_div hNk, Nat.div_eq_of_lt hf_lt,
        mul_comm (g 0).1 (N ^ k), Nat.mul_add_div hNk, Nat.div_eq_of_lt hg_lt] at h1
      simpa only [Nat.add_zero] using h1
    have hmod : (encodeWords N hN k (f ∘ Fin.succ)).1 =
        (encodeWords N hN k (g ∘ Fin.succ)).1 := by
      have h1 := congrArg (· % N ^ k) hv
      rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hf_lt,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hg_lt] at h1
    have htail := encodeWords_injective N hN k (Fin.ext hmod)
    ext i
    refine Fin.cases (by exact congrArg Fin.val (Fin.ext hdiv)) (fun j ↦ ?_) i
    exact congrArg Fin.val (congrFun htail j)

private lemma encodeWords_succ_div_pow (N : ℕ) (hN : 0 < N) (k : ℕ) (f : Fin (k + 1) → Fin N) :
    (encodeWords N hN (k + 1) f).1 / N ^ k = (f 0).1 := by
  change ((f 0).1 * N ^ k + (encodeWords N hN k (f ∘ Fin.succ)).1) / N ^ k = (f 0).1
  have hlt : (encodeWords N hN k (f ∘ Fin.succ)).1 < N ^ k := (encodeWords _ _ _ _).isLt
  rw [mul_comm (f 0).1 (N ^ k), Nat.mul_add_div (pow_pos hN k),
    Nat.div_eq_of_lt hlt, Nat.add_zero]

private lemma encodeWords_succ_mod_pow (N : ℕ) (hN : 0 < N) (k : ℕ) (f : Fin (k + 1) → Fin N) :
    (encodeWords N hN (k + 1) f).1 % N ^ k = (encodeWords N hN k (f ∘ Fin.succ)).1 := by
  change ((f 0).1 * N ^ k + (encodeWords N hN k (f ∘ Fin.succ)).1) % N ^ k = _
  have hlt : (encodeWords N hN k (f ∘ Fin.succ)).1 < N ^ k := (encodeWords _ _ _ _).isLt
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma encodeWords_succ_eq_mul_add_last (N : ℕ) (hN : 0 < N) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin N),
      (encodeWords N hN (k + 1) f).1 =
        (encodeWords N hN k (f ∘ Fin.castSucc)).1 * N + (f (Fin.last k)).1
  | 0, f => by
    change (f 0).1 * N ^ 0 + 0 = 0 * N + (f (Fin.last 0)).1
    simp
  | k + 1, f => by
    change (f 0).1 * N ^ (k + 1) + (encodeWords N hN (k + 1) (f ∘ Fin.succ)).1 =
      ((f 0).1 * N ^ k + (encodeWords N hN k ((f ∘ Fin.castSucc) ∘ Fin.succ)).1) * N +
        (f (Fin.last (k + 1))).1
    rw [encodeWords_succ_eq_mul_add_last N hN k (f ∘ Fin.succ)]
    have hcomp : (f ∘ Fin.succ) ∘ Fin.castSucc = (f ∘ Fin.castSucc) ∘ Fin.succ := by
      ext i; rfl
    have hlast : (f ∘ Fin.succ) (Fin.last k) = f (Fin.last (k + 1)) := by rfl
    rw [hcomp, hlast, pow_succ]
    ring

private lemma encodeWords_succ_div_N (N : ℕ) (hN : 0 < N) (k : ℕ) (f : Fin (k + 1) → Fin N) :
    (encodeWords N hN (k + 1) f).1 / N = (encodeWords N hN k (f ∘ Fin.castSucc)).1 := by
  rw [encodeWords_succ_eq_mul_add_last N hN k f, mul_comm _ N,
    Nat.mul_add_div hN, Nat.div_eq_of_lt (f (Fin.last k)).isLt, Nat.add_zero]

private def sliceVertex (N : ℕ) (hN : 0 < N) (k L : ℕ) (hL : 0 < L)
    (w : Fin L → Fin N) (t : ℕ) : Fin (N ^ k) :=
  encodeWords N hN k fun i : Fin k ↦ w ⟨(t + i.1) % L, Nat.mod_lt _ hL⟩

private lemma sliceVertex_add_L (N : ℕ) (hN : 0 < N) (k L : ℕ) (hL : 0 < L)
    (w : Fin L → Fin N) :
    sliceVertex N hN k L hL w L = sliceVertex N hN k L hL w 0 := by
  dsimp only [sliceVertex]
  congr 1
  ext i
  simp

private lemma sliceVertex_edge (N : ℕ) (hN : 0 < N) (m L : ℕ) (hL : 0 < L)
    (w : Fin L → Fin N) (t : ℕ) :
    (sliceVertex N hN (m + 1) L hL w (t + 1)).1 / N =
      (sliceVertex N hN (m + 1) L hL w t).1 % N ^ m ∧
    (sliceVertex N hN (m + 1) L hL w t).1 / N ^ m =
      (w ⟨t % L, Nat.mod_lt _ hL⟩).1 := by
  dsimp only [sliceVertex]
  constructor
  · rw [encodeWords_succ_div_N, encodeWords_succ_mod_pow]
    congr 2
    ext i
    simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_succ]
    congr 2
    ring
  · rw [encodeWords_succ_div_pow]
    simp

private lemma prod_le_pow_diag {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (u : ℕ → V) :
    ∀ m : ℕ, ∏ t ∈ Finset.range m, A (u t) (u (t + 1)) ≤ (A ^ m) (u 0) (u m)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ, pow_succ, Matrix.mul_apply]
    have ih := prod_le_pow_diag hA u m
    have hprod_nn : 0 ≤ ∏ t ∈ Finset.range m, A (u t) (u (t + 1)) :=
      Finset.prod_nonneg fun t _ ↦ hA _ _
    have hmul : (∏ t ∈ Finset.range m, A (u t) (u (t + 1))) * A (u m) (u (m + 1)) ≤
        (A ^ m) (u 0) (u m) * A (u m) (u (m + 1)) :=
      mul_le_mul_of_nonneg_right ih (hA _ _)
    refine hmul.trans ?_
    exact Finset.single_le_sum
      (fun z _ ↦ mul_nonneg (matrix_pow_nonneg_of_nonneg hA m (u 0) z) (hA z (u (m + 1))))
      (Finset.mem_univ (u m))

private lemma card_zero_basic_sUnder_le' (G : GenAffineFIF)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) (k : ℕ) :
    (Finset.univ.filter fun p : Fin G.N × Fin (G.N ^ k) ↦ G.sUnder k p.1 p.2 = 0).card ≤
      2 * ∑ i : Fin G.N, (hfin i).toFinset.card := by
  classical
  have hpart :
      (Finset.univ.filter fun p : Fin G.N × Fin (G.N ^ k) ↦ G.sUnder k p.1 p.2 = 0).card =
      ∑ i : Fin G.N, (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ G.sUnder k i j = 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ G.sUnder k i j = 0) ⊆
      (hfin i).toFinset.biUnion fun x ↦
        Finset.univ.filter fun j : Fin (G.N ^ k) ↦ x ∈ subIcc G.N G.x₀ G.xN k j := by
    intro j hj
    obtain ⟨x, hxI, hxEq⟩ := G.exists_eq_sUnder k i j
    exact Finset.mem_biUnion.mpr ⟨x, (hfin i).mem_toFinset.mpr
      ⟨subIcc_subset_Icc G.N_pos G.hx.le k j hxI,
        abs_eq_zero.mp (hxEq.trans (Finset.mem_filter.mp hj).2)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxI⟩⟩
  have hle2 : ∀ x : ℝ,
      (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ x ∈ subIcc G.N G.x₀ G.xN k j).card ≤ 2 := by
    intro x
    set S := Finset.univ.filter fun j : Fin (G.N ^ k) ↦ x ∈ subIcc G.N G.x₀ G.xN k j
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    by_cases hne : (S.image Fin.val).Nonempty
    · obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
      have hj₀ : x ∈ subIcc G.N G.x₀ G.xN k j₀ := (Finset.mem_filter.mp hj₀S).2
      have hsubV : S.image Fin.val ⊆ {j₀.1, j₀.1 + 1} := fun b hb ↦ by
        have hge : j₀.1 ≤ b := hj₀_eq ▸ Finset.min'_le _ b hb
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hb
        have hj : x ∈ subIcc G.N G.x₀ G.xN k j := (Finset.mem_filter.mp hjS).2
        rw [subIcc_def] at hj₀ hj
        have h1 : (j.1 : ℝ) / (G.N : ℝ) ^ k ≤ ((j₀.1 : ℝ) + 1) / (G.N : ℝ) ^ k :=
          le_of_mul_le_mul_right (by linarith [hj.1, hj₀.2]) G.length_pos
        have hle : j.1 ≤ j₀.1 + 1 := by
          exact_mod_cast (div_le_div_iff_of_pos_right (pow_pos G.N_cast_pos k)).mp h1
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsubV).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  calc
    (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ G.sUnder k i j = 0).card
        ≤ ∑ x ∈ (hfin i).toFinset,
            (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ x ∈ subIcc G.N G.x₀ G.xN k j).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ (hfin i).toFinset, 2 := Finset.sum_le_sum fun x _ ↦ hle2 x
    _ = 2 * (hfin i).toFinset.card := by simp [mul_comm]

private lemma exists_good_cycle_pow_pos (G : GenAffineFIF)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite)
    {k L : ℕ} (hk : 1 ≤ k) (hkL : k ≤ L) (hLk1 : L ≤ k + 1)
    {C : Finset (Fin (G.N ^ k))}
    (hcnt : 2 * (∑ i : Fin G.N, (hfin i).toFinset.card) * L +
      (Cᶜ : Finset (Fin (G.N ^ k))).card * L * G.N ^ (L - k) < G.N ^ L) :
    ∃ u ∈ C, 0 < (G.lowerMat k hk ^ L) u u := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hL_pos : 0 < L := lt_of_lt_of_le (Nat.succ_pos m) hkL
  set ZB := Finset.univ.filter fun iv : Fin G.N × Fin (G.N ^ (m + 1)) ↦
    G.sUnder (m + 1) iv.1 iv.2 = 0
  let sv := sliceVertex G.N G.N_pos (m + 1) L hL_pos
  set badZero : Finset (Fin L → Fin G.N) :=
    ZB.biUnion fun iv ↦ Finset.univ.biUnion fun t : Fin L ↦
      Finset.univ.filter fun w : Fin L → Fin G.N ↦ w t = iv.1 ∧ sv w (t.1 + 1) = iv.2
  set badComp : Finset (Fin L → Fin G.N) :=
    (Cᶜ : Finset (Fin (G.N ^ (m + 1)))).biUnion fun v ↦ Finset.univ.biUnion fun t : Fin L ↦
      Finset.univ.filter fun w : Fin L → Fin G.N ↦ sv w t.1 = v
  have hbadZero_fiber : ∀ iv : Fin G.N × Fin (G.N ^ (m + 1)), ∀ t : Fin L,
      (Finset.univ.filter fun w : Fin L → Fin G.N ↦
        w t = iv.1 ∧ sv w (t.1 + 1) = iv.2).card ≤ 1 := by
    intro iv t
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    have hinj := encodeWords_injective G.N G.N_pos (m + 1) (hw₁.2.trans hw₂.2.symm)
    ext s
    set d := (s.1 + L - t.1) % L
    have hd_lt : d < L := Nat.mod_lt _ hL_pos
    have htd : (t.1 + d) % L = s.1 := by
      have ht_lt : t.1 < L := t.isLt
      have hs_lt : s.1 < L := s.isLt
      have h1 : t.1 + (s.1 + L - t.1) = L + s.1 := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_left, Nat.mod_eq_of_lt hs_lt]
    by_cases hd0 : d = 0
    · have hs_eq : s = t := Fin.ext (by rw [← htd, hd0, add_zero, Nat.mod_eq_of_lt t.isLt])
      rw [hs_eq, hw₁.1, hw₂.1]
    · have hd1 : d - 1 < m + 1 := by omega
      have hfun := congrFun hinj ⟨d - 1, hd1⟩
      have hidx : (⟨(t.1 + 1 + (d - 1)) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = s :=
        Fin.ext (by
          change (t.1 + 1 + (d - 1)) % L = s.1
          rw [show t.1 + 1 + (d - 1) = t.1 + d by omega, htd])
      simpa only [hidx] using congrArg Fin.val hfun
  have hbadZero_card : badZero.card ≤
      2 * (∑ i : Fin G.N, (hfin i).toFinset.card) * L := by
    calc badZero.card
        ≤ ∑ iv ∈ ZB, ∑ t : Fin L,
            (Finset.univ.filter fun w : Fin L → Fin G.N ↦
              w t = iv.1 ∧ sv w (t.1 + 1) = iv.2).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ _iv ∈ ZB, ∑ _t : Fin L, 1 :=
          Finset.sum_le_sum fun iv _ ↦ Finset.sum_le_sum fun t _ ↦ hbadZero_fiber iv t
      _ = ZB.card * L := by simp
      _ ≤ (2 * ∑ i : Fin G.N, (hfin i).toFinset.card) * L :=
          Nat.mul_le_mul_right L (card_zero_basic_sUnder_le' G hfin (m + 1))
  have hbadComp_fiber : ∀ v : Fin (G.N ^ (m + 1)), ∀ t : Fin L,
      (Finset.univ.filter fun w : Fin L → Fin G.N ↦ sv w t.1 = v).card ≤
        G.N ^ (L - (m + 1)) := by
    intro v t
    rcases eq_or_lt_of_le hkL with rfl | hlt
    · rw [show m.succ - (m + 1) = 0 by omega, pow_zero]
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have hinj := encodeWords_injective G.N G.N_pos (m + 1) (hw₁.trans hw₂.symm)
      ext s
      set d := (s.1 + m.succ - t.1) % m.succ
      have hd_lt : d < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
      have htd : (t.1 + d) % m.succ = s.1 := by
        have ht_lt : t.1 < m.succ := t.isLt
        have hs_lt : s.1 < m.succ := s.isLt
        have h1 : t.1 + (s.1 + m.succ - t.1) = m.succ + s.1 := by omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_left,
          Nat.mod_eq_of_lt hs_lt]
      have hfun := congrFun hinj ⟨d, hd_lt⟩
      have hidx : (⟨(t.1 + d) % m.succ, Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin m.succ) = s :=
        Fin.ext htd
      simpa only [hidx] using congrArg Fin.val hfun
    · rw [show L - (m + 1) = 1 by omega, pow_one]
      set S := Finset.univ.filter fun w : Fin L → Fin G.N ↦ sv w t.1 = v
      let lastPos : Fin L := ⟨(t.1 + (m + 1)) % L, Nat.mod_lt _ hL_pos⟩
      have hinj_on : Set.InjOn (fun w : Fin L → Fin G.N ↦ w lastPos) S := by
        intro w₁ hw₁ w₂ hw₂ hlast
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        have hinj := encodeWords_injective G.N G.N_pos (m + 1) (hw₁.trans hw₂.symm)
        ext s
        set d := (s.1 + L - t.1) % L
        have hd_lt : d < L := Nat.mod_lt _ hL_pos
        have htd : (t.1 + d) % L = s.1 := by
          have ht_lt : t.1 < L := t.isLt
          have hs_lt : s.1 < L := s.isLt
          have h1 : t.1 + (s.1 + L - t.1) = L + s.1 := by omega
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_left,
            Nat.mod_eq_of_lt hs_lt]
        rcases Nat.lt_or_eq_of_le (by omega : d ≤ m + 1) with hdk | hdk_eq
        · have hfun := congrFun hinj ⟨d, hdk⟩
          have hidx : (⟨(t.1 + d) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = s := Fin.ext htd
          simpa only [hidx] using congrArg Fin.val hfun
        · have hidx : lastPos = s :=
            Fin.ext (by change (t.1 + (m + 1)) % L = s.1; rw [← hdk_eq, htd])
          dsimp only at hlast
          rw [← hidx, hlast]
      calc S.card = (S.image fun w : Fin L → Fin G.N ↦ w lastPos).card :=
            (Finset.card_image_of_injOn hinj_on).symm
        _ ≤ Fintype.card (Fin G.N) := Finset.card_le_univ _
        _ = G.N := Fintype.card_fin G.N
  have hbadComp_card : badComp.card ≤
      (Cᶜ : Finset (Fin (G.N ^ (m + 1)))).card * L * G.N ^ (L - (m + 1)) := by
    calc badComp.card
        ≤ ∑ v ∈ (Cᶜ : Finset (Fin (G.N ^ (m + 1)))), ∑ t : Fin L,
            (Finset.univ.filter fun w : Fin L → Fin G.N ↦ sv w t.1 = v).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ _v ∈ (Cᶜ : Finset (Fin (G.N ^ (m + 1)))), ∑ _t : Fin L, G.N ^ (L - (m + 1)) :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun t _ ↦ hbadComp_fiber v t
      _ = (Cᶜ : Finset (Fin (G.N ^ (m + 1)))).card * L * G.N ^ (L - (m + 1)) := by
          simp [mul_assoc]
  have hlt_univ : (badZero ∪ badComp).card < (Finset.univ : Finset (Fin L → Fin G.N)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin L → Fin G.N)).card = G.N ^ L := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hcard_univ]
    change badComp.card ≤
        (Cᶜ : Finset (Fin (G.N ^ m.succ))).card * L * G.N ^ (L - m.succ) at hbadComp_card
    exact (Finset.card_union_le badZero badComp).trans_lt (by omega)
  obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  rw [Finset.mem_union, not_or] at hw_not
  obtain ⟨hw0, hwC⟩ := hw_not
  have huC : sv w 0 ∈ C := by
    by_contra hnot
    apply hwC
    exact Finset.mem_biUnion.mpr ⟨sv w 0, Finset.mem_compl.mpr hnot,
      Finset.mem_biUnion.mpr ⟨⟨0, hL_pos⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hedge_pos : ∀ t ∈ Finset.range L, 0 < G.lowerMat (m + 1) hk (sv w t) (sv w (t + 1)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    obtain ⟨hdiv, htop⟩ := sliceVertex_edge G.N G.N_pos m L hL_pos w t
    have hne0 : G.sUnder (m + 1) (w ⟨t, ht⟩) (sv w (t + 1)) ≠ 0 := by
      intro hz
      apply hw0
      refine Finset.mem_biUnion.mpr ⟨(w ⟨t, ht⟩, sv w (t + 1)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩,
        Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩⟩
    have hs_pos : 0 < G.sUnder (m + 1) (w ⟨t, ht⟩) (sv w (t + 1)) :=
      lt_of_le_of_ne (G.sUnder_nonneg (m + 1) _ _) (Ne.symm hne0)
    have hdiv' : (sv w (t + 1)).1 / G.N = (sv w t).1 % G.N ^ (m + 1 - 1) := hdiv
    rw [G.lowerMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd hdiv' h]
    have hidx : (⟨(sv w t).1 / G.N ^ (m + 1 - 1), by
        rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (m + 1 - 1))]
        have : G.N * G.N ^ (m + 1 - 1) = G.N ^ (m + 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ']
        omega⟩ : Fin G.N) = w ⟨t, ht⟩ := by
      ext
      change (sv w t).1 / G.N ^ m = (w ⟨t, ht⟩).1
      rw [htop]
      simp [Nat.mod_eq_of_lt ht]
    rwa [hidx]
  have hprod_pos : 0 < ∏ t ∈ Finset.range L, G.lowerMat (m + 1) hk (sv w t) (sv w (t + 1)) :=
    Finset.prod_pos hedge_pos
  have hle_pow := prod_le_pow_diag (G.lowerMat_nonneg (m + 1) hk) (sv w) L
  have hwrap : sv w L = sv w 0 := sliceVertex_add_L G.N G.N_pos (m + 1) L hL_pos w
  rw [hwrap] at hle_pow
  exact ⟨sv w 0, huC, lt_of_lt_of_le hprod_pos hle_pow⟩

end CyclicWalks

/-! ### Spectral Radius, Eigenvalue Restriction, and Primitivity Helpers -/

section Helpers

private lemma sum_coe_set_eq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x : (s : Set ι), f x.1) = ∑ x ∈ s, f x :=
  (Finset.sum_subtype s (fun _ ↦ Finset.mem_coe) f).symm

private lemma compl_perronRoot_lt_one (G : GenAffineFIF) {k m : ℕ} (hk : 1 ≤ k)
    (C : Finset (Fin (G.N ^ k)))
    (hCc_card : (Cᶜ : Finset (Fin (G.N ^ k))).card ≤ 4 * m * k)
    (hs_small : (4 * (m : ℝ) * (k : ℝ)) * G.maxAbsS ^ k < 1) :
    Matrix.perronRoot
      (Matrix.submatrixClass (G.upperMat k hk)
        ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k)))) < 1 := by
  set U := G.upperMat k hk
  set B := Matrix.submatrixClass U ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k)))
  have hU := G.upperMat_nonneg k hk
  rcases (Cᶜ : Finset (Fin (G.N ^ k))).eq_empty_or_nonempty with hE | hNE
  · have _ : IsEmpty ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))) := by
      rw [hE, Finset.coe_empty]; exact Set.isEmpty_coe_sort.mpr rfl
    classical
    let _ : NormedRing (Matrix ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k)))
      ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))) ℂ) := Matrix.linftyOpNormedRing
    rw [Matrix.perronRoot_eq_gelfandRadius, Subsingleton.elim (B.map Complex.ofReal) 0,
      gelfandRadius_zero]
    exact zero_lt_one
  · have _ : Nonempty ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))) :=
      ⟨⟨hNE.choose, hNE.choose_spec⟩⟩
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ hU i.1 j.1
    have hrow : ∀ i : ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))),
        ∑ j, (B ^ k) i j < 1 := fun i ↦ by
      have hle : ∑ j : ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))), (B ^ k) i j ≤
          (4 * (m : ℝ) * (k : ℝ)) * G.maxAbsS ^ k := by
        calc ∑ j, (B ^ k) i j
            ≤ ∑ _j : ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))), G.maxAbsS ^ k :=
              Finset.sum_le_sum fun j _ ↦
                (Matrix.pow_submatrixClass_le_of_nonneg hU _ k i j).trans
                  (G.upperMat_pow_entry_le k hk i.1 j.1)
          _ = ((Cᶜ : Finset (Fin (G.N ^ k))).card : ℝ) * G.maxAbsS ^ k := by simp
          _ ≤ (4 * (m : ℝ) * (k : ℝ)) * G.maxAbsS ^ k := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg G.maxAbsS_nonneg k)
              exact_mod_cast hCc_card
      exact hle.trans_lt hs_small
    have hpow_lt := Matrix.perronRoot_lt_of_pow_rowSum_lt hB_nn hk hrow
    by_contra hge
    have hge1 : 1 ≤ Matrix.perronRoot B := not_lt.mp hge
    have : 1 ≤ Matrix.perronRoot B ^ k := one_le_pow₀ hge1
    linarith

private lemma scc_perronRoot_eq (G : GenAffineFIF) {k : ℕ} (hk : 1 ≤ k)
    (C Bout Bin : Finset (Fin (G.N ^ k))) (hC_compl : Cᶜ = Bout ∪ Bin)
    (hμ_gt : 1 < Matrix.perronRoot (G.lowerMat k hk))
    (hCc_lt : Matrix.perronRoot
      (Matrix.submatrixClass (G.upperMat k hk)
        ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k)))) < 1)
    (hno_out : ∀ x ∈ Bout, ∀ y ∉ Bout, G.lowerMat k hk x y = 0)
    (hno_C_in : ∀ c ∈ C, ∀ j ∈ Bin, G.lowerMat k hk c j = 0) :
    Matrix.perronRoot (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))) =
      Matrix.perronRoot (G.lowerMat k hk) := by
  have hA := G.lowerMat_nonneg k hk
  have hU := G.upperMat_nonneg k hk
  apply le_antisymm
  · exact Matrix.perronRoot_submatrixClass_le hA (C : Set (Fin (G.N ^ k)))
  · set μ := Matrix.perronRoot (G.lowerMat k hk)
    set B := Matrix.submatrixClass (G.upperMat k hk)
      ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k)))
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ hU i.1 j.1
    have : Nonempty (Fin (G.N ^ k)) := ⟨⟨0, pow_pos G.N_pos k⟩⟩
    obtain ⟨v, hv_nn, hv_ne, hAv⟩ := perron_frobenius_nonneg hA
    have hv_Bout : ∀ j ∈ Bout, v j = 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀, hvj₀⟩ := hnot
      let w : ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))) → ℝ :=
        fun x ↦ if x.1 ∈ Bout then v x.1 else 0
      have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ by
        dsimp only [w]; split_ifs
        · exact hv_nn x.1
        · exact le_rfl
      have hj₀C : j₀ ∈ (Cᶜ : Finset (Fin (G.N ^ k))) := by
        rw [hC_compl]; exact Finset.mem_union_left Bin hj₀
      have hw_ne : w ≠ 0 := by
        intro hz
        have := congrFun hz ⟨j₀, hj₀C⟩
        simp only [w, Pi.zero_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h] at this
        exact hvj₀ this
      have hle : μ • w ≤ B *ᵥ w := fun x ↦ by
        rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        by_cases hxB : x.1 ∈ Bout
        · simp only [w, ite_eq_left_iff.mpr fun h ↦ absurd hxB h]
          have hAv_x : μ * v x.1 = ∑ u : Fin (G.N ^ k), G.lowerMat k hk x.1 u * v u := by
            have := congrFun hAv x.1
            simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this.symm
          rw [hAv_x]
          have hsub_sum : ∑ u : Fin (G.N ^ k), G.lowerMat k hk x.1 u * v u =
              ∑ u ∈ Bout, G.lowerMat k hk x.1 u * v u := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Bout) fun u _ hu ↦ ?_
            rw [hno_out x.1 hxB u hu, zero_mul]
          rw [hsub_sum]
          calc ∑ u ∈ Bout, G.lowerMat k hk x.1 u * v u
              ≤ ∑ u ∈ Bout, G.upperMat k hk x.1 u * v u :=
                Finset.sum_le_sum fun u _ ↦
                  mul_le_mul_of_nonneg_right (G.lowerMat_le_upperMat k hk x.1 u) (hv_nn u)
            _ = ∑ u ∈ (Cᶜ : Finset (Fin (G.N ^ k))),
                  G.upperMat k hk x.1 u * (if u ∈ Bout then v u else 0) := by
                have hsub : Bout ⊆ Cᶜ := by rw [hC_compl]; exact Finset.subset_union_left
                calc ∑ u ∈ Bout, G.upperMat k hk x.1 u * v u
                    = ∑ u ∈ Bout,
                        G.upperMat k hk x.1 u * (if u ∈ Bout then v u else 0) :=
                      Finset.sum_congr rfl fun u hu ↦ by
                        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
                  _ = ∑ u ∈ (Cᶜ : Finset (Fin (G.N ^ k))),
                        G.upperMat k hk x.1 u * (if u ∈ Bout then v u else 0) := by
                      refine Finset.sum_subset hsub fun u _ hu ↦ ?_
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, mul_zero]
            _ = ∑ y : ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))),
                  B x y * (if y.1 ∈ Bout then v y.1 else 0) := by
                exact (sum_coe_set_eq_sum (Cᶜ : Finset (Fin (G.N ^ k)))
                  (fun u ↦ G.upperMat k hk x.1 u * if u ∈ Bout then v u else 0)).symm
        · simp only [w, ite_eq_right_iff.mpr fun h ↦ absurd h hxB, mul_zero]
          exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hB_nn x y) (hw_nn y)
      have hμ_le := le_perronRoot_of_nonneg_smul_le_mulVec hB_nn hw_nn hw_ne hle
      linarith
    have hv_C_ne : (fun x : (C : Set (Fin (G.N ^ k))) ↦ v x.1) ≠ 0 := by
      intro hz
      have hv_C0 : ∀ c ∈ C, v c = 0 := fun c hc ↦ congrFun hz ⟨c, hc⟩
      let w : ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))) → ℝ := fun x ↦ v x.1
      have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ hv_nn x.1
      have hw_ne : w ≠ 0 := by
        intro hwz
        apply hv_ne
        ext j
        by_cases hj : j ∈ C
        · exact hv_C0 j hj
        · exact congrFun hwz ⟨j, Finset.mem_compl.mpr hj⟩
      have hle : μ • w ≤ B *ᵥ w := fun x ↦ by
        rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        dsimp only [w]
        have hAv_x : μ * v x.1 = ∑ j : Fin (G.N ^ k), G.lowerMat k hk x.1 j * v j := by
          have := congrFun hAv x.1
          simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this.symm
        rw [hAv_x]
        have hsub : ∑ j : Fin (G.N ^ k), G.lowerMat k hk x.1 j * v j =
            ∑ j ∈ (Cᶜ : Finset (Fin (G.N ^ k))), G.lowerMat k hk x.1 j * v j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          rw [Finset.mem_compl, not_not] at hj
          rw [hv_C0 j hj, mul_zero]
        calc ∑ j : Fin (G.N ^ k), G.lowerMat k hk x.1 j * v j
            = ∑ j ∈ (Cᶜ : Finset (Fin (G.N ^ k))), G.lowerMat k hk x.1 j * v j := hsub
          _ ≤ ∑ j ∈ (Cᶜ : Finset (Fin (G.N ^ k))), G.upperMat k hk x.1 j * v j :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (G.lowerMat_le_upperMat k hk x.1 j) (hv_nn j)
          _ = ∑ y : ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k))), B x y * v y.1 :=
              (sum_coe_set_eq_sum (Cᶜ : Finset (Fin (G.N ^ k)))
                (fun j ↦ G.upperMat k hk x.1 j * v j)).symm
      have hμ_le := le_perronRoot_of_nonneg_smul_le_mulVec hB_nn hw_nn hw_ne hle
      linarith
    have hAC_vec : Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k))) *ᵥ
        (fun x : (C : Set (Fin (G.N ^ k))) ↦ v x.1) =
        μ • (fun x : (C : Set (Fin (G.N ^ k))) ↦ v x.1) := by
      ext c
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hAv_c : μ * v c.1 = ∑ j : Fin (G.N ^ k), G.lowerMat k hk c.1 j * v j := by
        have := congrFun hAv c.1
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this.symm
      rw [hAv_c]
      calc ∑ y : (C : Set (Fin (G.N ^ k))),
            Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k))) c y * v y.1
          = ∑ j ∈ C, G.lowerMat k hk c.1 j * v j :=
            sum_coe_set_eq_sum C (fun j ↦ G.lowerMat k hk c.1 j * v j)
        _ = ∑ j : Fin (G.N ^ k), G.lowerMat k hk c.1 j * v j := by
            refine Finset.sum_subset (Finset.subset_univ C) fun j _ hj ↦ ?_
            have hjc : j ∈ Bout ∪ Bin := by
              rw [← hC_compl]; exact Finset.mem_compl.mpr hj
            rcases Finset.mem_union.mp hjc with hjB | hjI
            · rw [hv_Bout j hjB, mul_zero]
            · rw [hno_C_in c.1 c.2 j hjI, zero_mul]
    have hAC_nn : ∀ i j : (C : Set (Fin (G.N ^ k))),
        0 ≤ Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k))) i j :=
      fun i j ↦ hA i.1 j.1
    exact le_perronRoot_of_nonneg_mulVec_eq_smul hAC_nn (fun x ↦ hv_nn x.1) hv_C_ne hAC_vec

private lemma scc_isPrimitive (G : GenAffineFIF)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite)
    {k : ℕ} (hk : 1 ≤ k) (C : Finset (Fin (G.N ^ k)))
    (hC_comm : Matrix.IsCommunicatingClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k))))
    (hCc_card : (Cᶜ : Finset (Fin (G.N ^ k))).card ≤
      4 * (∑ i : Fin G.N, (hfin i).toFinset.card) * k)
    (hpoly : (12 * (∑ i : Fin G.N, (hfin i).toFinset.card) + 4) * k ^ 2 < G.N ^ k) :
    (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))).IsPrimitive := by
  classical
  set m := ∑ i : Fin G.N, (hfin i).toFinset.card
  have hA := G.lowerMat_nonneg k hk
  have hirr : (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))).IsIrreducible :=
    Matrix.isIrreducible_submatrixClass hA hC_comm
  refine isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one hirr ?_
  have hcnt_k : 2 * m * k + (Cᶜ : Finset (Fin (G.N ^ k))).card * k * G.N ^ (k - k) <
      G.N ^ k := by
    have hsub_le : 2 * m * k + (Cᶜ : Finset (Fin (G.N ^ k))).card * k * G.N ^ (k - k) ≤
        (12 * m + 4) * k ^ 2 := by
      rw [Nat.sub_self, pow_zero, mul_one]
      have h1 : (Cᶜ : Finset (Fin (G.N ^ k))).card * k ≤ 4 * m * k * k :=
        Nat.mul_le_mul_right k hCc_card
      nlinarith
    omega
  have hcnt_k1 : 2 * m * (k + 1) +
      (Cᶜ : Finset (Fin (G.N ^ k))).card * (k + 1) * G.N ^ (k + 1 - k) < G.N ^ (k + 1) := by
    have h1 : 2 * m * (k + 1) +
        (Cᶜ : Finset (Fin (G.N ^ k))).card * (k + 1) * G.N ^ (k + 1 - k) ≤
        (2 * m * (k + 1) + 4 * m * k * (k + 1)) * G.N := by
      rw [show k + 1 - k = 1 by omega, pow_one]
      have hle1 : 2 * m * (k + 1) ≤ 2 * m * (k + 1) * G.N :=
        Nat.le_mul_of_pos_right _ G.N_pos
      have hle2 : (Cᶜ : Finset (Fin (G.N ^ k))).card * (k + 1) ≤ 4 * m * k * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) hCc_card
      have hle3 : (Cᶜ : Finset (Fin (G.N ^ k))).card * (k + 1) * G.N ≤
          4 * m * k * (k + 1) * G.N := Nat.mul_le_mul_right G.N hle2
      linarith
    have h2 : 2 * m * (k + 1) + 4 * m * k * (k + 1) < G.N ^ k := by
      have hle : 2 * m * (k + 1) + 4 * m * k * (k + 1) ≤ (12 * m + 4) * k ^ 2 := by nlinarith
      omega
    rw [pow_succ]
    exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 G.N_pos)
  obtain ⟨u₁, hu₁, hu₁_pos⟩ := exists_good_cycle_pow_pos G hfin hk le_rfl (Nat.le_succ k) hcnt_k
  obtain ⟨u₂, hu₂, hu₂_pos⟩ :=
    exists_good_cycle_pow_pos G hfin hk (Nat.le_succ k) le_rfl hcnt_k1
  have hpow₁ : 0 < ((Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))) ^ k)
      ⟨u₁, hu₁⟩ ⟨u₁, hu₁⟩ := by
    rwa [Matrix.pow_submatrixClass_eq_of_isCommunicatingClass hA hC_comm k ⟨u₁, hu₁⟩ ⟨u₁, hu₁⟩]
  have hpow₂ : 0 < ((Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))) ^ (k + 1))
      ⟨u₂, hu₂⟩ ⟨u₂, hu₂⟩ := by
    rwa [Matrix.pow_submatrixClass_eq_of_isCommunicatingClass hA hC_comm (k + 1)
      ⟨u₂, hu₂⟩ ⟨u₂, hu₂⟩]
  have hdvd₁ : Matrix.matrixPeriod
      (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))) ∣ k := by
    rw [Matrix.matrixPeriod_eq_statePeriod hirr ⟨u₁, hu₁⟩]
    exact Matrix.statePeriod_dvd_of_pow_pos hk hpow₁
  have hdvd₂ : Matrix.matrixPeriod
      (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))) ∣ k + 1 := by
    rw [Matrix.matrixPeriod_eq_statePeriod hirr ⟨u₂, hu₂⟩]
    exact Matrix.statePeriod_dvd_of_pow_pos (Nat.succ_pos k) hpow₂
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hdvd₁).mp hdvd₂)

end Helpers

/-! ### Main Giant Primitive Communicating Class Theorem -/

namespace GenAffineFIF

variable (G : GenAffineFIF)

/-- For $\rho_* > 1$ and finitely many zeros of each vertical scaling function $S_i$ on $I$
(without requiring $\gamma_* \ge 1$), for all sufficiently large $k$, $\underline{M}_k$ has a
communicating class $C \subseteq \mathrm{Fin}(N^k)$ whose principal submatrix is primitive with
Perron root equal to $\rho(\underline{M}_k)$, while the complementary principal submatrix of
$\overline{M}_k$ on $C^c$ has Perron root strictly less than $1$. -/
theorem exists_giant_primitive_scc_lowerMat
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite)
    (hρ : 1 < G.rhoInf) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ < k → ∀ (hk : 1 ≤ k),
      ∃ C : Finset (Fin (G.N ^ k)),
        C.Nonempty ∧
        Matrix.IsCommunicatingClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k))) ∧
        (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))).IsPrimitive ∧
        Matrix.perronRoot (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))) =
          Matrix.perronRoot (G.lowerMat k hk) ∧
        Matrix.perronRoot
          (Matrix.submatrixClass (G.upperMat k hk)
            ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k)))) < 1 := by
  classical
  set m := ∑ i : Fin G.N, (hfin i).toFinset.card
  have h1 : ∀ᶠ k : ℕ in atTop,
      1 ≤ k ∧ ∀ (hk : 1 ≤ k), 1 < Matrix.perronRoot (G.lowerMat k hk) := by
    have hlt := G.tendsto_perronRoot_lowerMat.eventually (lt_mem_nhds hρ)
    rw [eventually_atTop] at hlt ⊢
    obtain ⟨k₁, hk₁⟩ := hlt
    refine ⟨k₁ + 1, fun k hk ↦ ⟨by omega, fun _ ↦ ?_⟩⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hk₁ n (by omega)
  have h2 : ∀ᶠ k : ℕ in atTop,
      (12 * (m : ℝ) + 4) * (k : ℝ) ^ 2 < (2 : ℝ) ^ k := by
    have hlim :=
      (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).const_mul
        (12 * (m : ℝ) + 4)
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with k hk
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hk' : ((12 * (m : ℝ) + 4) * (k : ℝ) ^ 2) / (2 : ℝ) ^ k < 1 := by
      simpa [mul_div_assoc'] using hk
    exact (div_lt_one hpow).mp hk'
  have h3 : ∀ᶠ k : ℕ in atTop, (4 * (m : ℝ) * (k : ℝ)) * G.maxAbsS ^ k < 1 := by
    rcases eq_or_lt_of_le G.maxAbsS_nonneg with hs0 | hs_pos
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [← hs0, zero_pow (by omega), mul_zero]
      exact zero_lt_one
    · have hθ : 1 < G.maxAbsS⁻¹ := (one_lt_inv₀ hs_pos).mpr G.maxAbsS_lt_one
      have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 hθ).const_mul (4 * (m : ℝ))
      rw [mul_zero] at hlim
      filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with k hk
      have heq : (4 * (m : ℝ)) * ((k : ℝ) ^ 1 / (G.maxAbsS⁻¹) ^ k) =
          (4 * (m : ℝ) * (k : ℝ)) * G.maxAbsS ^ k := by
        rw [pow_one, div_eq_mul_inv, inv_pow, inv_inv]
        ring
      rwa [heq] at hk
  have h4 : ∀ᶠ k : ℕ in atTop, 2 ≤ k := eventually_ge_atTop 2
  obtain ⟨k₀, hk₀⟩ := (h1.and (h2.and (h3.and h4))).exists_forall_of_atTop
  refine ⟨max 1 k₀, le_max_left 1 k₀, fun k hk_gt hk ↦ ?_⟩
  have hk_ge : k₀ ≤ k := (le_max_right 1 k₀).trans hk_gt.le
  obtain ⟨⟨_, hμ_fn⟩, hpoly, hs_small, hk2⟩ := hk₀ k hk_ge
  have hμ_gt : 1 < Matrix.perronRoot (G.lowerMat k hk) := hμ_fn hk
  have hpoly_nat : (12 * m + 4) * k ^ 2 < 2 ^ k := by exact_mod_cast hpoly
  have hpoly_N : (12 * m + 4) * k ^ 2 < G.N ^ k :=
    lt_of_lt_of_le hpoly_nat (Nat.pow_le_pow_left G.hN k)
  have hbound : 8 * m * k + 4 ≤ G.N ^ k := by
    have hk_sq : k ≤ k ^ 2 := by nlinarith
    have h4_le : 4 ≤ 4 * k ^ 2 := by nlinarith
    have hle : 8 * m * k + 4 ≤ (12 * m + 4) * k ^ 2 := by nlinarith
    omega
  obtain ⟨C, Bout, Bin, hC_compl, hC_ne, hCc_card, hC_comm, hno_out, hno_C_in⟩ :=
    giantSCC_properties G.hN hk hbound (G.lowerMat_nonneg k hk)
      (G.card_zero_entries_lowerMat_pow_le hfin k hk)
  have hCc_lt := compl_perronRoot_lt_one G hk C hCc_card hs_small
  have hperron_eq := scc_perronRoot_eq G hk C Bout Bin hC_compl hμ_gt hCc_lt hno_out hno_C_in
  have hprim := scc_isPrimitive G hfin hk C hC_comm hCc_card hpoly_N
  exact ⟨C, hC_ne, hC_comm, hprim, hperron_eq, hCc_lt⟩

end GenAffineFIF

end Papers.arxiv_2308_07786
