module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2307_03529.Defs

import CslibFrontier.Foundations.GroupTheory.Perm.ReverseCycle
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SkewDeterminant
import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Graph Matchings, Deterministic Unit Tutte Matrix, and Lovász Rank Bound (Section 4.2)

Defines canonical graph matchings (`IsGraphMatching`, `maxMatchingSize`), the deterministic unit
Tutte skew-symmetric matrix (`unitTutteMat`), Lovász's Tutte-rank bound
(`unitTutteMat_rank_le_two_mul_maxMatchingSize`) via `SkewDeterminant`, and turnstile graph edge
streams (`GraphEdgeUpdate`, `edgeUpdatesToMatUpdates`, `streamGraph`, `ValidGraphStream`,
`graphFromMatrix`) for Theorem 4.7 and Theorem 1.6 (`thm:apps-1`) of `arXiv:2307.03529`.
-/

open Equiv Equiv.Perm
open scoped BigOperators Matrix

namespace Papers.arxiv_2307_03529

public section

section TutteRankBound

/-- A finite set of edges `M ⊆ E(G)` is a matching of `G` when its edges are pairwise
vertex-disjoint (Definition 4.6, `main.tex:812-814`). -/
@[expose] def IsGraphMatching {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : Fin n, ¬ (v ∈ e₁ ∧ v ∈ e₂)

theorem isGraphMatching_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsGraphMatching G ∅ :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Maximum matching cardinality `ν(G)` of a finite simple graph `G` on `Fin n`. -/
noncomputable def maxMatchingSize {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  let _ := Classical.decPred (IsGraphMatching G)
  ((Finset.univ : Finset (Finset (Sym2 (Fin n)))).filter (IsGraphMatching G)).sup Finset.card

theorem card_le_maxMatchingSize {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM : IsGraphMatching G M) :
    M.card ≤ maxMatchingSize G := by
  classical
  unfold maxMatchingSize
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩)

theorem exists_maxMatching {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ M : Finset (Sym2 (Fin n)), IsGraphMatching G M ∧ M.card = maxMatchingSize G := by
  classical
  let s := (Finset.univ : Finset (Finset (Sym2 (Fin n)))).filter (IsGraphMatching G)
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isGraphMatching_empty G⟩⟩
  obtain ⟨M, hMs, hcard⟩ := Finset.exists_mem_eq_sup s hne Finset.card
  exact ⟨M, (Finset.mem_filter.mp hMs).2, hcard.symm⟩

/-- Deterministic unit Tutte skew-symmetric matrix `A'` of a simple graph `G` (`main.tex:822`):
`A'_{i,j} = 1` for `i < j` with `G.Adj i j`, `-1` for `j < i` with `G.Adj i j`, and `0`
otherwise. -/
noncomputable def unitTutteMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  let _ := Classical.decRel G.Adj
  Matrix.of fun i j ↦ if G.Adj i j then (if i < j then 1 else -1) else 0

theorem unitTutteMat_transpose {n : ℕ} (G : SimpleGraph (Fin n)) :
    (unitTutteMat G)ᵀ = -unitTutteMat G := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, unitTutteMat, Matrix.of_apply]
  by_cases hadj : G.Adj i j
  · have hadj' : G.Adj j i := (G.adj_comm i j).mp hadj
    have hne : i ≠ j := G.ne_of_adj hadj
    rw [ite_eq_left hadj', ite_eq_left hadj]
    by_cases hlt : i < j
    · have hnot : ¬ j < i := lt_asymm hlt
      rw [ite_eq_left hlt, ite_eq_right hnot]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      rw [ite_eq_right hlt, ite_eq_left hgt]; norm_num
  · have hadj' : ¬ G.Adj j i := fun h ↦ hadj ((G.adj_comm j i).mp h)
    rw [ite_eq_right hadj', ite_eq_right hadj, neg_zero]

theorem unitTutteMat_entryBound {n : ℕ} (G : SimpleGraph (Fin n)) :
    MatInEntryBound 1 (unitTutteMat G) := by
  classical
  intro i j
  simp only [unitTutteMat, Matrix.of_apply]
  split_ifs <;> norm_num

theorem unitTutteMat_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    G.Adj i j ↔ unitTutteMat G i j ≠ 0 := by
  classical
  simp only [unitTutteMat, Matrix.of_apply]
  by_cases h : G.Adj i j
  · rw [ite_eq_left h]; split_ifs <;> simp [h]
  · rw [ite_eq_right h]; simp [h]

/-- Every skew-symmetric real matrix `T` (`Tᵀ = -T`) possesses a nonsingular principal submatrix
of order `T.rank`. -/
private theorem skewSymmetric_exists_nonsingular_principal_submatrix {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = -T) :
    ∃ S : Finset (Fin n), S.card = T.rank ∧
      (T.submatrix (fun i : S ↦ i.val) (fun j : S ↦ j.val)).det ≠ 0 := by
  classical
  let col : Fin n → (Fin n → ℝ) := fun j ↦ T.mulVecLin (Pi.single j 1)
  have hcol_apply : ∀ j i : Fin n, col j i = T i j := fun j i ↦ by
    simp [col, Matrix.mulVec_single]
  have hspan_range : Submodule.span ℝ (Set.range col) = LinearMap.range T.mulVecLin := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact LinearMap.mem_range_self _ _
    · rintro _ ⟨x, rfl⟩
      have hdecomp : T.mulVecLin x = ∑ j : Fin n, x j • col j := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, hcol_apply, mul_comm]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range col)
  have ht_fin : t.Finite := (Set.finite_range col).subset ht_sub
  let : Fintype t := ht_fin.fintype
  let pickIdx : t → Fin n := fun w ↦ (ht_sub w.2).choose
  have hpick_spec : ∀ w : t, col (pickIdx w) = w.val := fun w ↦ (ht_sub w.2).choose_spec
  have hpick_inj : Function.Injective pickIdx := fun w₁ w₂ h ↦ by
    apply Subtype.ext
    rw [← hpick_spec w₁, ← hpick_spec w₂, h]
  let S : Finset (Fin n) := Finset.univ.image pickIdx
  have hS_card : S.card = Fintype.card t := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
  have hrank_eq : T.rank = Fintype.card t := by
    rw [Matrix.rank, ← hspan_range, ← ht_span]
    have h := finrank_span_eq_card ht_li
    rwa [Subtype.range_coe] at h
  have hS_range : Set.range (fun j : S ↦ col j.val) = t := by
    ext v
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨w, _, rfl⟩
      dsimp only
      rw [hpick_spec w]; exact w.2
    · intro hv
      have hmem : pickIdx ⟨v, hv⟩ ∈ S :=
        Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
      exact ⟨⟨pickIdx ⟨v, hv⟩, hmem⟩, hpick_spec ⟨v, hv⟩⟩
  have hS_span : Submodule.span ℝ (Set.range fun j : S ↦ col j.val) =
      LinearMap.range T.mulVecLin := by
    rw [hS_range, ht_span, hspan_range]
  have hS_li : LinearIndependent ℝ (fun j : S ↦ col j.val) := by
    let e : t ≃ S := Equiv.ofBijective
      (fun w ↦ ⟨pickIdx w, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun w₁ w₂ h ↦ hpick_inj (congrArg Subtype.val h), fun ⟨j, hj⟩ ↦ by
        rcases Finset.mem_image.mp hj with ⟨w, _, rfl⟩
        exact ⟨w, rfl⟩⟩
    have hcomp : (fun j : S ↦ col j.val) = ((↑) : t → Fin n → ℝ) ∘ e.symm := by
      funext j
      have h1 : pickIdx (e.symm j) = j.val := congrArg Subtype.val (e.apply_symm_apply j)
      rw [Function.comp_apply, ← hpick_spec (e.symm j), h1]
    rw [hcomp]
    exact ht_li.comp e.symm e.symm.injective
  refine ⟨S, hS_card.trans hrank_eq.symm, ?_⟩
  intro hdet0
  obtain ⟨x, hx_ne0, hTx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let y : Fin n → ℝ := fun j ↦ if hj : j ∈ S then x ⟨j, hj⟩ else 0
  have hTy_eq : ∀ i : Fin n, (T *ᵥ y) i = ∑ j : S, T i j.val * x j := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, y]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj])]
    rw [← Finset.sum_attach S fun j ↦ T i j * if hj : j ∈ S then x ⟨j, hj⟩ else 0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.2]
  have hTy_S : ∀ i : S, (T *ᵥ y) i.val = 0 := fun i ↦ by
    rw [hTy_eq i.val]
    exact congrFun hTx i
  have hT_skew : ∀ i j : Fin n, T i j = -T j i := fun i j ↦ by
    have h := congrFun (congrFun hT j) i
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hTy_all : T *ᵥ y = 0 := by
    funext i
    have hmem : col i ∈ Submodule.span ℝ (Set.range fun k : S ↦ col k.val) := by
      rw [hS_span]; exact LinearMap.mem_range_self _ _
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    rw [Finsupp.sum_fintype c (fun k a ↦ a • col k.val) (fun _ ↦ zero_smul ℝ _)] at hc
    have hrow : ∀ j : Fin n, T i j = ∑ k : S, c k * T k.val j := fun j ↦ by
      have hcj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol_apply] at hcj
      rw [hT_skew i j, ← hcj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hT_skew k.val j]; ring
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp_rw [hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    have hk0 : ∑ j : Fin n, T k.val j * y j = 0 := hTy_S k
    rw [hk0, mul_zero]
  have hlin0 : ∑ j : S, x j • col j.val = 0 := by
    funext i
    have hi := congrFun hTy_all i
    rw [hTy_eq i] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol_apply, Pi.zero_apply]
    simpa [mul_comm] using hi
  exact hx_ne0 (funext fun j ↦ (Fintype.linearIndependent_iff.mp hS_li x hlin0) j)

/-- Alternating even-cycle matching extraction: if `σ : Perm S` has only even cycle lengths and
every step `(x, σ x)` is an edge of `G`, then `G` has a matching of size `S.card / 2`. -/
private theorem exists_matching_of_evenCyclePerm {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (σ : Perm S)
    (heven : ∀ c ∈ σ.cycleType, Even c)
    (hadj : ∀ x : S, G.Adj x.val (σ x).val) :
    ∃ M : Finset (Sym2 (Fin n)), IsGraphMatching G M ∧ 2 * M.card = S.card := by
  classical
  have hmove : ∀ x : S, σ x ≠ x := fun x h ↦
    G.ne_of_adj (hadj x) (congrArg Subtype.val h).symm
  have hcyc_even : ∀ x : S, Even (σ.cycleOf x).support.card :=
    Equiv.Perm.forall_even_cycleType_iff.mp heven
  have hcyc_ne : ∀ x : S, (σ.cycleOf x).support.Nonempty := fun x ↦
    ⟨x, (Equiv.Perm.mem_support_cycleOf_iff' (hmove x)).mpr (Equiv.Perm.SameCycle.refl _ _)⟩
  let rep : S → S := fun x ↦ (σ.cycleOf x).support.min' (hcyc_ne x)
  have hrep_same : ∀ x : S, σ.SameCycle (rep x) x := fun x ↦ by
    have hmem : rep x ∈ (σ.cycleOf x).support := Finset.min'_mem _ _
    exact ((Equiv.Perm.mem_support_cycleOf_iff' (hmove x)).mp hmem).symm
  have hrep_eq : ∀ {x y : S}, σ.SameCycle x y → rep x = rep y := by
    intro x y hxy
    have hcyc : σ.cycleOf x = σ.cycleOf y := hxy.cycleOf_eq
    dsimp only [rep]
    congr 1; rw [hcyc]
  have hzpow_mod2 : ∀ {x : S} {k₁ k₂ : ℤ},
      (σ ^ k₁) (rep x) = (σ ^ k₂) (rep x) → (k₁ : ZMod 2) = (k₂ : ZMod 2) := by
    intro x k₁ k₂ heq
    have hmod := (Equiv.Perm.zpow_eq_zpow_on_iff σ (hmove (rep x))).mp heq
    obtain ⟨m, hm⟩ := hcyc_even (rep x)
    have h2dvd : (2 : ℤ) ∣ ((σ.cycleOf (rep x)).support.card : ℤ) := by
      refine ⟨m, ?_⟩; omega
    have hsub : ((σ.cycleOf (rep x)).support.card : ℤ) ∣ k₁ - k₂ := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    have h2sub : (2 : ℤ) ∣ k₁ - k₂ := dvd_trans h2dvd hsub
    have h0 : ((k₁ - k₂ : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2sub
    rw [Int.cast_sub, sub_eq_zero] at h0
    exact h0
  let parity : S → ZMod 2 := fun x ↦ ((hrep_same x).choose : ZMod 2)
  have hparity_step : ∀ x : S, parity (σ x) = parity x + 1 := fun x ↦ by
    have hsame : σ.SameCycle x (σ x) := ⟨1, by simp⟩
    have hr : rep (σ x) = rep x := (hrep_eq hsame).symm
    have h1 : (σ ^ (hrep_same (σ x)).choose) (rep x) = σ x := by
      rw [← hr]; exact (hrep_same (σ x)).choose_spec
    have h2 : (σ ^ ((hrep_same x).choose + 1)) (rep x) = σ x := by
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, (hrep_same x).choose_spec]
    have hmod := hzpow_mod2 (h1.trans h2.symm)
    simpa [parity] using hmod
  have hσ_inv : ∀ z : S, σ (σ⁻¹ z) = z := fun z ↦ by
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hinv_σ : ∀ z : S, σ⁻¹ (σ z) = z := fun z ↦ by
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hparity_inv : ∀ x : S, parity (σ⁻¹ x) = parity x + 1 := fun x ↦ by
    have h1 := hparity_step (σ⁻¹ x)
    rw [hσ_inv] at h1
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    calc parity (σ⁻¹ x) = parity (σ⁻¹ x) + (1 + 1) := by rw [h2, add_zero]
      _ = (parity (σ⁻¹ x) + 1) + 1 := by ring
      _ = parity x + 1 := by rw [← h1]
  let τ : S → S := fun x ↦ if parity x = 0 then σ x else σ⁻¹ x
  have hτ_inv : ∀ x : S, τ (τ x) = x := fun x ↦ by
    dsimp only [τ]
    by_cases hp : parity x = 0
    · rw [ite_eq_left hp]
      have hp1 : parity (σ x) ≠ 0 := by rw [hparity_step, hp, zero_add]; decide
      rw [ite_eq_right hp1, hinv_σ]
    · rw [ite_eq_right hp]
      have hpx : parity x = 1 := by
        revert hp; generalize parity x = z; fin_cases z
        · intro h; exact absurd rfl h
        · intro _; rfl
      have hp0 : parity (σ⁻¹ x) = 0 := by rw [hparity_inv, hpx]; decide
      rw [ite_eq_left hp0, hσ_inv]
  have hτ_ne : ∀ x : S, τ x ≠ x := fun x ↦ by
    dsimp only [τ]
    split_ifs
    · exact hmove x
    · intro h; exact hmove x (by simpa [hσ_inv] using (congrArg σ h).symm)
  have hτ_adj : ∀ x : S, G.Adj x.val (τ x).val := fun x ↦ by
    dsimp only [τ]
    split_ifs
    · exact hadj x
    · have h := hadj (σ⁻¹ x)
      rw [hσ_inv] at h
      exact (G.adj_comm _ _).mp h
  let f : S → Sym2 (Fin n) := fun x ↦ s(x.val, (τ x).val)
  let M : Finset (Sym2 (Fin n)) := Finset.univ.image f
  have hM_match : IsGraphMatching G M := by
    constructor
    · intro e he
      rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
      exact hτ_adj x
    · intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
      rcases Finset.mem_image.mp he₁ with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨y, _, rfl⟩
      have hx : v = x.val ∨ v = (τ x).val := by simpa [f, Sym2.mem_iff] using hv₁
      have hy : v = y.val ∨ v = (τ y).val := by simpa [f, Sym2.mem_iff] using hv₂
      apply hne
      have hsym : ∀ z : S, f (τ z) = f z := fun z ↦ by
        dsimp only [f]; rw [hτ_inv z, Sym2.eq_swap]
      rcases hx with rfl | rfl <;> rcases hy with heq | heq
      · exact congrArg f (Subtype.ext heq)
      · have : y = τ x := by
          have := congrArg τ (Subtype.ext heq)
          rw [hτ_inv] at this
          exact this.symm
        rw [this, hsym]
      · have : x = τ y := by
          have := congrArg τ (Subtype.ext heq)
          rwa [hτ_inv] at this
        rw [this, hsym]
      · have : x = y := by
          have := congrArg τ (Subtype.ext heq)
          rwa [hτ_inv, hτ_inv] at this
        rw [this]
  have hcard : 2 * M.card = S.card := by
    have hfib : ∀ e ∈ M, (Finset.univ.filter fun x : S ↦ f x = e).card = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
      have hset : (Finset.univ.filter fun y : S ↦ f y = f x) = ({x, τ x} : Finset S) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          have hmem : y.val ∈ f x := by
            rw [← h]; simp [f]
          rcases (Sym2.mem_iff.mp hmem) with h1 | h1
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h1)
        · rintro (rfl | rfl)
          · rfl
          · dsimp only [f]; rw [hτ_inv x, Sym2.eq_swap]
      rw [hset, Finset.card_pair (hτ_ne x).symm]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset S)) (t := M)
      (fun x _ ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    rw [Finset.card_univ, Fintype.card_coe] at hsum
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨M, hM_match, hcard⟩

/-- **Lovász Tutte-rank bound for the deterministic unit Tutte matrix (`main.tex:821-822`)**:
for every simple graph `G` on `Fin n`, `matRank (unitTutteMat G) ≤ 2 * maxMatchingSize G`. -/
theorem unitTutteMat_rank_le_two_mul_maxMatchingSize {n : ℕ} (G : SimpleGraph (Fin n)) :
    matRank (unitTutteMat G) ≤ 2 * maxMatchingSize G := by
  let T : Matrix (Fin n) (Fin n) ℝ := (unitTutteMat G).map (Int.cast : ℤ → ℝ)
  have hT_skew : Tᵀ = -T := by
    ext i j
    have h := congrFun (congrFun (unitTutteMat_transpose G) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [T, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply]
    exact_mod_cast h
  obtain ⟨S, hScard, hSdet⟩ := skewSymmetric_exists_nonsingular_principal_submatrix hT_skew
  let TS : Matrix S S ℝ := T.submatrix (fun i : S ↦ i.val) (fun j : S ↦ j.val)
  have hTS_skew : TSᵀ = -TS := by
    ext i j
    have h := congrFun (congrFun hT_skew i.val) j.val
    simpa [TS, Matrix.transpose_apply, Matrix.neg_apply] using h
  rw [Matrix.det_eq_sum_even_cycleType_of_transpose_eq_neg hTS_skew] at hSdet
  obtain ⟨σ, hσ_mem, hσ_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSdet
  have heven : ∀ c ∈ σ.cycleType, Even c := (Finset.mem_filter.mp hσ_mem).2
  have hprod_ne0 : ∏ i : S, TS (σ i) i ≠ 0 := fun h0 ↦ by
    rw [h0, smul_zero] at hσ_ne0; exact hσ_ne0 rfl
  have hadj : ∀ x : S, G.Adj x.val (σ x).val := fun x ↦ by
    have hne : TS (σ x) x ≠ 0 := fun h0 ↦
      hprod_ne0 (Finset.prod_eq_zero (Finset.mem_univ x) h0)
    have hne_int : unitTutteMat G (σ x).val x.val ≠ 0 := fun h0 ↦
      hne (by simp [TS, T, h0])
    exact (G.adj_comm _ _).mp ((unitTutteMat_adj_iff G _ _).mpr hne_int)
  obtain ⟨M, hM, h2M⟩ := exists_matching_of_evenCyclePerm σ heven hadj
  have hle : M.card ≤ maxMatchingSize G := card_le_maxMatchingSize hM
  change T.rank ≤ 2 * maxMatchingSize G
  omega

end TutteRankBound

section GraphEdgeStreams


/-- A single undirected edge insertion/deletion update `(u, v, delta)` in a graph stream
(Definition 4.6, `main.tex:812-814`). -/
@[ext]
structure GraphEdgeUpdate (n : ℕ) where
  /-- First endpoint of the updated edge. -/
  u : Fin n
  /-- Second endpoint of the updated edge. -/
  v : Fin n
  /-- `+1` for insertion, `-1` for deletion (in `[-1, 1]`). -/
  delta : ℤ
  deriving DecidableEq

/-- Encoding of a graph edge update as `((u.val, v.val), delta)`. -/
@[expose] def encodeGraphEdgeUpdate {n : ℕ} (e : GraphEdgeUpdate n) : (ℕ × ℕ) × ℤ :=
  ((e.u.val, e.v.val), e.delta)

theorem encodeGraphEdgeUpdate_apply {n : ℕ} (e : GraphEdgeUpdate n) :
    encodeGraphEdgeUpdate e = ((e.u.val, e.v.val), e.delta) := rfl

/-- Deterministic length-2 translation of an undirected edge update into skew-symmetric matrix
turnstile updates maintaining `unitTutteMat G` (`main.tex:822`). -/
@[expose] def edgeUpdateToMatUpdates {n : ℕ} (e : GraphEdgeUpdate n) :
    List (TurnstileUpdate (n * n)) :=
  if e.u < e.v then
    [⟨finProdFinEquiv (e.u, e.v), e.delta⟩, ⟨finProdFinEquiv (e.v, e.u), -e.delta⟩]
  else if e.v < e.u then
    [⟨finProdFinEquiv (e.v, e.u), e.delta⟩, ⟨finProdFinEquiv (e.u, e.v), -e.delta⟩]
  else
    [⟨finProdFinEquiv (e.u, e.u), 0⟩, ⟨finProdFinEquiv (e.u, e.u), 0⟩]

theorem edgeUpdateToMatUpdates_of_lt {n : ℕ} {e : GraphEdgeUpdate n} (h : e.u < e.v) :
    edgeUpdateToMatUpdates e =
      [⟨finProdFinEquiv (e.u, e.v), e.delta⟩, ⟨finProdFinEquiv (e.v, e.u), -e.delta⟩] := by
  simp [edgeUpdateToMatUpdates, h]

theorem edgeUpdateToMatUpdates_of_gt {n : ℕ} {e : GraphEdgeUpdate n} (h : e.v < e.u) :
    edgeUpdateToMatUpdates e =
      [⟨finProdFinEquiv (e.v, e.u), e.delta⟩, ⟨finProdFinEquiv (e.u, e.v), -e.delta⟩] := by
  simp [edgeUpdateToMatUpdates, lt_asymm h, h]

theorem edgeUpdateToMatUpdates_of_eq {n : ℕ} {e : GraphEdgeUpdate n}
    (h1 : ¬ e.u < e.v) (h2 : ¬ e.v < e.u) :
    edgeUpdateToMatUpdates e =
      [⟨finProdFinEquiv (e.u, e.u), 0⟩, ⟨finProdFinEquiv (e.u, e.u), 0⟩] := by
  simp [edgeUpdateToMatUpdates, h1, h2]

/-- Stream-level translation of graph edge updates into matrix turnstile updates. -/
@[expose] def edgeUpdatesToMatUpdates {n : ℕ} (s : List (GraphEdgeUpdate n)) :
    List (TurnstileUpdate (n * n)) :=
  s.flatMap edgeUpdateToMatUpdates

theorem edgeUpdatesToMatUpdates_cons {n : ℕ} (e : GraphEdgeUpdate n)
    (s : List (GraphEdgeUpdate n)) :
    edgeUpdatesToMatUpdates (e :: s) =
      edgeUpdateToMatUpdates e ++ edgeUpdatesToMatUpdates s := rfl

theorem edgeUpdatesToMatUpdates_append {n : ℕ} (s t : List (GraphEdgeUpdate n)) :
    edgeUpdatesToMatUpdates (s ++ t) =
      edgeUpdatesToMatUpdates s ++ edgeUpdatesToMatUpdates t :=
  List.flatMap_append

theorem edgeUpdateToMatUpdates_length {n : ℕ} (e : GraphEdgeUpdate n) :
    (edgeUpdateToMatUpdates e).length = 2 := by
  dsimp only [edgeUpdateToMatUpdates]
  split_ifs <;> rfl

theorem edgeUpdatesToMatUpdates_length {n : ℕ} (s : List (GraphEdgeUpdate n)) :
    (edgeUpdatesToMatUpdates s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons e es ih =>
    simp only [edgeUpdatesToMatUpdates, List.flatMap_cons, List.length_append,
      edgeUpdateToMatUpdates_length, List.length_cons] at ih ⊢
    omega

theorem edgeUpdatesToMatUpdates_take {n : ℕ} (s : List (GraphEdgeUpdate n)) (t : ℕ) :
    (edgeUpdatesToMatUpdates s).take (2 * t) = edgeUpdatesToMatUpdates (s.take t) := by
  induction s generalizing t with
  | nil => simp [edgeUpdatesToMatUpdates]
  | cons e es ih =>
    cases t with
    | zero => simp [edgeUpdatesToMatUpdates]
    | succ t =>
      simp only [edgeUpdatesToMatUpdates, List.flatMap_cons, List.take_succ_cons]
      have hlen : (edgeUpdateToMatUpdates e).length = 2 := edgeUpdateToMatUpdates_length e
      rw [Nat.mul_succ, add_comm (2 * t) 2, List.take_append, hlen,
        List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      exact congrArg (edgeUpdateToMatUpdates e ++ ·) (ih t)

theorem edgeUpdatesToMatUpdates_skew {n : ℕ} (s : List (GraphEdgeUpdate n)) :
    (vecToMat (streamVec (edgeUpdatesToMatUpdates s)))ᵀ =
      -vecToMat (streamVec (edgeUpdatesToMatUpdates s)) ∧
    ∀ i : Fin n, vecToMat (streamVec (edgeUpdatesToMatUpdates s)) i i = 0 := by
  induction s using List.reverseRecOn with
  | nil =>
    constructor
    · ext i j; simp [edgeUpdatesToMatUpdates, streamVec_nil, vecToMat_apply]
    · intro i; simp [edgeUpdatesToMatUpdates, streamVec_nil, vecToMat_apply]
  | append_singleton s e ih =>
    have hflat : edgeUpdatesToMatUpdates (s ++ [e]) =
        edgeUpdatesToMatUpdates s ++ edgeUpdateToMatUpdates e := by
      simp [edgeUpdatesToMatUpdates]
    have hstep : ∀ i j : Fin n,
        vecToMat (streamVec (edgeUpdatesToMatUpdates (s ++ [e]))) i j =
          vecToMat (streamVec (edgeUpdatesToMatUpdates s)) i j +
            vecToMat (streamVec (edgeUpdateToMatUpdates e)) i j := fun i j ↦ by
      rw [hflat]; exact streamVec_append _ _ _
    have hpair : ∀ (a b : Fin n) (hab : a ≠ b) (d : ℤ),
        (vecToMat (streamVec [⟨finProdFinEquiv (a, b), d⟩, ⟨finProdFinEquiv (b, a), -d⟩]))ᵀ =
          -vecToMat (streamVec [⟨finProdFinEquiv (a, b), d⟩, ⟨finProdFinEquiv (b, a), -d⟩]) ∧
        ∀ i : Fin n,
          vecToMat (streamVec [⟨finProdFinEquiv (a, b), d⟩,
            ⟨finProdFinEquiv (b, a), -d⟩]) i i = 0 := by
      intro a b hab d
      have heval : ∀ i j : Fin n,
          vecToMat (streamVec [⟨finProdFinEquiv (a, b), d⟩, ⟨finProdFinEquiv (b, a), -d⟩]) i j =
            (if (i, j) = (a, b) then d else 0) + (if (i, j) = (b, a) then -d else 0) := fun i j ↦ by
        have hlist : ([⟨finProdFinEquiv (a, b), d⟩, ⟨finProdFinEquiv (b, a), -d⟩] :
            List (TurnstileUpdate (n * n))) =
            ([] ++ [⟨finProdFinEquiv (a, b), d⟩]) ++ [⟨finProdFinEquiv (b, a), -d⟩] := rfl
        rw [vecToMat_apply, hlist, streamVec_concat_apply, streamVec_concat_apply, streamVec_nil,
          Pi.zero_apply, zero_add]
        simp [finProdFinEquiv.injective.eq_iff]
      constructor
      · ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, heval]
        by_cases h1 : (j, i) = (a, b) <;> by_cases h2 : (j, i) = (b, a)
        · have : a = b := congrArg Prod.fst (h1.symm.trans h2); exact absurd this hab
        · have h1' : (i, j) = (b, a) := by
            rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
          have h2' : (i, j) ≠ (a, b) := fun h ↦ h2 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h2', ite_eq_left h1']; ring
        · have h2' : (i, j) = (a, b) := by
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
          have h1' : (i, j) ≠ (b, a) := fun h ↦ h1 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2', ite_eq_right h1']; ring
        · have h1' : (i, j) ≠ (b, a) := fun h ↦ h1 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          have h2' : (i, j) ≠ (a, b) := fun h ↦ h2 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2', ite_eq_right h1']; ring
      · intro i
        rw [heval]
        have h1 : (i, i) ≠ (a, b) := fun h ↦ hab (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        have h2 : (i, i) ≠ (b, a) := fun h ↦ hab (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        simp [h1, h2]
    have he_skew : (vecToMat (streamVec (edgeUpdateToMatUpdates e)))ᵀ =
        -vecToMat (streamVec (edgeUpdateToMatUpdates e)) ∧
        ∀ i : Fin n, vecToMat (streamVec (edgeUpdateToMatUpdates e)) i i = 0 := by
      dsimp only [edgeUpdateToMatUpdates]
      split_ifs with h1 h2
      · exact hpair e.u e.v (ne_of_lt h1) e.delta
      · exact hpair e.v e.u (ne_of_lt h2) e.delta
      · have h0 : ∀ i j : Fin n,
            vecToMat (streamVec [⟨finProdFinEquiv (e.u, e.u), 0⟩,
              ⟨finProdFinEquiv (e.u, e.u), 0⟩]) i j = 0 := fun i j ↦ by
          have hlist : ([⟨finProdFinEquiv (e.u, e.u), 0⟩, ⟨finProdFinEquiv (e.u, e.u), 0⟩] :
              List (TurnstileUpdate (n * n))) =
              ([] ++ [⟨finProdFinEquiv (e.u, e.u), 0⟩]) ++ [⟨finProdFinEquiv (e.u, e.u), 0⟩] := rfl
          rw [vecToMat_apply, hlist, streamVec_concat_apply, streamVec_concat_apply, streamVec_nil]
          simp
        exact ⟨by ext i j; simp [Matrix.transpose_apply, Matrix.neg_apply, h0], fun i ↦ h0 i i⟩
    constructor
    · ext i j
      have h1 := congrFun (congrFun ih.1 i) j
      have h2 := congrFun (congrFun he_skew.1 i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1 h2 ⊢
      rw [hstep j i, hstep i j, h1, h2]; ring
    · intro i
      rw [hstep i i, ih.2 i, he_skew.2 i, add_zero]

/-- Underlying undirected simple graph determined by a turnstile graph edge stream `s`. -/
@[expose] def streamGraph {n : ℕ} (s : List (GraphEdgeUpdate n)) : SimpleGraph (Fin n) where
  Adj i j := vecToMat (streamVec (edgeUpdatesToMatUpdates s)) i j ≠ 0
  symm := ⟨fun i j h ↦ by
    have hsk := congrFun (congrFun (edgeUpdatesToMatUpdates_skew s).1 j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
    rw [hsk] at h
    exact fun h0 ↦ h (by rw [h0, neg_zero])⟩
  loopless := ⟨fun i h ↦ h ((edgeUpdatesToMatUpdates_skew s).2 i)⟩

/-- Promise that `s` is a valid simple-graph turnstile stream: at every prefix `s.take t`, every
undirected pair `i < j` has net edge multiplicity `0` or `1`. -/
@[expose] def ValidGraphStream {n : ℕ} (s : List (GraphEdgeUpdate n)) : Prop :=
  ∀ t, t ≤ s.length → ∀ i j : Fin n, i < j →
    vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j = 0 ∨
      vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j = 1

theorem validGraphStream_mat_eq_unitTutteMat {n : ℕ} {s : List (GraphEdgeUpdate n)}
    (hs : ValidGraphStream s) (t : ℕ) (ht : t ≤ s.length) :
    vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) =
      unitTutteMat (streamGraph (s.take t)) := by
  classical
  ext i j
  simp only [unitTutteMat, Matrix.of_apply]
  have hsk := edgeUpdatesToMatUpdates_skew (s.take t)
  by_cases hlt : i < j
  · rcases hs t ht i j hlt with h0 | h1
    · have hna : ¬ (streamGraph (s.take t)).Adj i j := by
        change ¬ vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j ≠ 0; simp [h0]
      rw [ite_eq_right hna, h0]
    · have ha : (streamGraph (s.take t)).Adj i j := by
        change vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j ≠ 0; simp [h1]
      rw [ite_eq_left ha, ite_eq_left hlt, h1]
  · by_cases hgt : j < i
    · have htr := congrFun (congrFun hsk.1 j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at htr
      rcases hs t ht j i hgt with h0 | h1
      · have hv0 : vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j = 0 := by
          rw [htr, h0, neg_zero]
        have hna : ¬ (streamGraph (s.take t)).Adj i j := by
          change ¬ vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j ≠ 0; simp [hv0]
        rw [ite_eq_right hna, hv0]
      · have hv1 : vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j = -1 := by
          rw [htr, h1]
        have ha : (streamGraph (s.take t)).Adj i j := by
          change vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j ≠ 0; simp [hv1]
        rw [ite_eq_left ha, ite_eq_right hlt, hv1]
    · have heq : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      have hna : ¬ (streamGraph (s.take t)).Adj i i := (streamGraph (s.take t)).loopless.irrefl i
      rw [ite_eq_right hna, hsk.2 i]

theorem validGraphStream_streamInEntryBound {n : ℕ} {s : List (GraphEdgeUpdate n)}
    (hs : ValidGraphStream s) :
    StreamInEntryBound 1 (edgeUpdatesToMatUpdates s) := by
  intro m hm
  rw [← matToVec_vecToMat (streamVec _), ← matInEntryBound_iff_matToVec]
  have hm_len : m ≤ 2 * s.length := by rwa [edgeUpdatesToMatUpdates_length] at hm
  by_cases heven : m % 2 = 0
  · have hm_eq : m = 2 * (m / 2) := by omega
    rw [hm_eq, edgeUpdatesToMatUpdates_take,
      validGraphStream_mat_eq_unitTutteMat hs (m / 2) (by omega)]
    exact unitTutteMat_entryBound _
  · let t := m / 2
    have ht_lt : t < s.length := by omega
    have hm_eq : m = 2 * t + 1 := by omega
    have htake_s : s.take (t + 1) = s.take t ++ [s[t]'ht_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt]; simp
    have htake1 : (edgeUpdatesToMatUpdates s).take (2 * t + 1) =
        edgeUpdatesToMatUpdates (s.take t) ++ [(edgeUpdateToMatUpdates (s[t]'ht_lt))[0]'(by
          rw [edgeUpdateToMatUpdates_length]; omega)] := by
      have htake2 : (edgeUpdatesToMatUpdates s).take (2 * (t + 1)) =
          edgeUpdatesToMatUpdates (s.take t) ++ edgeUpdateToMatUpdates (s[t]'ht_lt) := by
        rw [edgeUpdatesToMatUpdates_take, htake_s]
        simp only [edgeUpdatesToMatUpdates, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
      have hsub : (edgeUpdatesToMatUpdates s).take (2 * t + 1) =
          ((edgeUpdatesToMatUpdates s).take (2 * (t + 1))).take (2 * t + 1) := by
        rw [List.take_take, min_eq_left (by omega)]
      have hlen_t : (edgeUpdatesToMatUpdates (s.take t)).length = 2 * t := by
        rw [edgeUpdatesToMatUpdates_length, List.length_take_of_le (by omega)]
      rw [hsub, htake2, List.take_append, hlen_t, List.take_of_length_le (by omega)]
      have hdiff : 2 * t + 1 - 2 * t = 1 := by omega
      rw [hdiff]
      congr 1
      have hlen2 : (edgeUpdateToMatUpdates (s[t]'ht_lt)).length = 2 :=
        edgeUpdateToMatUpdates_length _
      apply List.ext_getElem
      · simp [hlen2]
      · intro k hk _
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp
    have hprev := validGraphStream_mat_eq_unitTutteMat hs t (by omega)
    have hnext := validGraphStream_mat_eq_unitTutteMat hs (t + 1) (by omega)
    have hnext_eq : edgeUpdatesToMatUpdates (s.take (t + 1)) =
        edgeUpdatesToMatUpdates (s.take t) ++ edgeUpdateToMatUpdates (s[t]'ht_lt) := by
      rw [htake_s]
      simp only [edgeUpdatesToMatUpdates, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [hm_eq, htake1]
    intro i j
    let e := s[t]'ht_lt
    by_cases h1 : e.u < e.v
    · have he_eq : edgeUpdateToMatUpdates e =
          [⟨finProdFinEquiv (e.u, e.v), e.delta⟩, ⟨finProdFinEquiv (e.v, e.u), -e.delta⟩] := by
        simp [edgeUpdateToMatUpdates, h1]
      have he0 : (edgeUpdateToMatUpdates e)[0]'(by rw [edgeUpdateToMatUpdates_length]; omega) =
          ⟨finProdFinEquiv (e.u, e.v), e.delta⟩ := by
        simp [he_eq]
      rw [he_eq] at hnext_eq
      rw [he0]
      by_cases hij : (i, j) = (e.u, e.v)
      · have hval : vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t) ++
            [⟨finProdFinEquiv (e.u, e.v), e.delta⟩])) i j =
            vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take (t + 1)))) i j := by
          rw [hnext_eq, vecToMat_apply, vecToMat_apply]
          have hpair : ([⟨finProdFinEquiv (e.u, e.v), e.delta⟩,
              ⟨finProdFinEquiv (e.v, e.u), -e.delta⟩] : List (TurnstileUpdate (n * n))) =
              [⟨finProdFinEquiv (e.u, e.v), e.delta⟩] ++ [⟨finProdFinEquiv (e.v, e.u), -e.delta⟩] :=
            rfl
          rw [hpair, ← List.append_assoc]
          conv_rhs => rw [streamVec_concat_apply]
          have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (e.v, e.u) := fun heq ↦ by
            have := finProdFinEquiv.injective heq
            rw [hij] at this
            have : e.u = e.v := congrArg Prod.fst this
            exact ne_of_lt h1 this
          simp [hne]
        rw [hval, hnext]; exact unitTutteMat_entryBound _ i j
      · have hval : vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t) ++
            [⟨finProdFinEquiv (e.u, e.v), e.delta⟩])) i j =
            vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j := by
          rw [vecToMat_apply, streamVec_concat_apply, vecToMat_apply]
          have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (e.u, e.v) := fun heq ↦
            hij (finProdFinEquiv.injective heq)
          simp [hne]
        rw [hval, hprev]; exact unitTutteMat_entryBound _ i j
    · by_cases h2 : e.v < e.u
      · have he_eq : edgeUpdateToMatUpdates e =
            [⟨finProdFinEquiv (e.v, e.u), e.delta⟩, ⟨finProdFinEquiv (e.u, e.v), -e.delta⟩] := by
          simp [edgeUpdateToMatUpdates, h1, h2]
        have he0 : (edgeUpdateToMatUpdates e)[0]'(by rw [edgeUpdateToMatUpdates_length]; omega) =
            ⟨finProdFinEquiv (e.v, e.u), e.delta⟩ := by
          simp [he_eq]
        rw [he_eq] at hnext_eq
        rw [he0]
        by_cases hij : (i, j) = (e.v, e.u)
        · have hval : vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t) ++
              [⟨finProdFinEquiv (e.v, e.u), e.delta⟩])) i j =
              vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take (t + 1)))) i j := by
            rw [hnext_eq, vecToMat_apply, vecToMat_apply]
            have hpair : ([⟨finProdFinEquiv (e.v, e.u), e.delta⟩,
                ⟨finProdFinEquiv (e.u, e.v), -e.delta⟩] : List (TurnstileUpdate (n * n))) =
                [⟨finProdFinEquiv (e.v, e.u), e.delta⟩] ++
                  [⟨finProdFinEquiv (e.u, e.v), -e.delta⟩] :=
              rfl
            rw [hpair, ← List.append_assoc]
            conv_rhs => rw [streamVec_concat_apply]
            have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (e.u, e.v) := fun heq ↦ by
              have := finProdFinEquiv.injective heq
              rw [hij] at this
              have : e.v = e.u := congrArg Prod.fst this
              exact ne_of_lt h2 this
            simp [hne]
          rw [hval, hnext]; exact unitTutteMat_entryBound _ i j
        · have hval : vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t) ++
              [⟨finProdFinEquiv (e.v, e.u), e.delta⟩])) i j =
              vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j := by
            rw [vecToMat_apply, streamVec_concat_apply, vecToMat_apply]
            have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (e.v, e.u) := fun heq ↦
              hij (finProdFinEquiv.injective heq)
            simp [hne]
          rw [hval, hprev]; exact unitTutteMat_entryBound _ i j
      · have he_eq : edgeUpdateToMatUpdates e =
            [⟨finProdFinEquiv (e.u, e.u), 0⟩, ⟨finProdFinEquiv (e.u, e.u), 0⟩] := by
          simp [edgeUpdateToMatUpdates, h1, h2]
        have he0 : (edgeUpdateToMatUpdates e)[0]'(by rw [edgeUpdateToMatUpdates_length]; omega) =
            ⟨finProdFinEquiv (e.u, e.u), 0⟩ := by
          simp [he_eq]
        rw [he0]
        have hval : vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t) ++
            [⟨finProdFinEquiv (e.u, e.u), 0⟩])) i j =
            vecToMat (streamVec (edgeUpdatesToMatUpdates (s.take t))) i j := by
          rw [vecToMat_apply, streamVec_concat_apply, vecToMat_apply]; simp
        rw [hval, hprev]; exact unitTutteMat_entryBound _ i j

/-- Reconstruct a simple graph from a recovered skew-symmetric matrix `A'` by taking all
off-diagonal nonzero entries as edges (`main.tex:822`). -/
@[expose] def graphFromMatrix {n : ℕ} (A' : Matrix (Fin n) (Fin n) ℤ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (A' i j ≠ 0 ∨ A' j i ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem graphFromMatrix_unitTutteMat {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphFromMatrix (unitTutteMat G) = G := by
  ext i j
  simp only [graphFromMatrix, ← unitTutteMat_adj_iff G]
  exact ⟨fun h ↦ h.2.elim id (fun hji ↦ (G.adj_comm j i).mp hji), fun h ↦ ⟨G.ne_of_adj h, Or.inl h⟩⟩

end GraphEdgeStreams

end

end Papers.arxiv_2307_03529
