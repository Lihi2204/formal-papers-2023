module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v4,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03762.DegreeProductTheorem
public import Papers.arxiv_2303_03762.DegreeSumCase2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Degree-Sum Main Theorems and HIST Specializations (Theorems 1 and 2)

Assembly of the common Section 3 degree-sum argument into the main existence and characterization
theorems for `[2, k]`-spanning trees (`[2, k]`-STs) and their `k = 2` homeomorphically irreducible
spanning tree (HIST) specializations:

1. **Unified degree-sum theorem (`exists_isSpanningStemFreeTree_of_degSumCase`)**: combines
   Theorem C (`δ(G) ≥ c_k √n`), singleton-domination Claim 3.3, optimal dominating sets
   `(S1)`–`(S3)`, Case 1 (`|S_tilde| = 1`), and Case 2 (`|S_tilde| ∈ {2, 3}`, split at
   `|S| ≥ (k - 1)|S_tilde| + 2`) to deduce a `[2, k]`-ST under either `(G1)` or `(G2)`.
2. **Theorem 1 (`exists_isSpanningStemFreeTree_iff_not_exists_iso_exceptionalFamily`,
   `exists_isSpanningStemFreeTree_iff_not_isExceptionalGraph`)**: for `k ≥ 2`, `n ≥ n₀(k)`,
   `G` connected, and `σ₂(G) ≥ n - 2`, `G` admits a `[2, k]`-ST if and only if `G` is not
   isomorphic to any graph in `𝒢_{k,n}` (equivalently `¬ IsExceptionalGraph k G`), together with
   the `k = 2` (`n₀(2) = 295`) HIST equivalence and the `n ≥ 295` specialization of Ito–Tsuchiya's
   `σ₂(G) ≥ n - 1` criterion (Theorem A, `exists_isHIST_of_sigmaTwo_sub_one_of_large`).
3. **Theorem 2 (`exists_isSpanningStemFreeTree_iff_not_exists_isBlockingSet`)**: for `k ≥ 2`,
   `n ≥ n₁(k)`, `G` connected, and `σ₂(G) ≥ (n + 2k - 2) / 2`, `G` admits a `[2, k]`-ST if and
   only if `G` has no `k`-blocking set, together with the `k = 2` (`n₁(2) = 1091`) HIST corollary.
4. **Non-vacuity and sharpness witnesses**: concrete non-complete finite graphs (`Fin 295`,
   `Fin 1091`, `Fin 100`) and minimal complete/exceptional witnesses (`Fin 4`,
   `canonicalExceptionalGraph 2 295`, `sharpnessGraph 2 1091`) verifying joint satisfiability of
   all hypotheses in Theorems 1, 2, and 3.

## Main declarations

- `Papers.arxiv_2303_03762.exists_isSpanningStemFreeTree_of_degSumCase`
- `Papers.arxiv_2303_03762.exists_isSpanningStemFreeTree_iff_not_isExceptionalGraph`,
  `Papers.arxiv_2303_03762.exists_isSpanningStemFreeTree_iff_not_exists_iso_exceptionalFamily`,
  `Papers.arxiv_2303_03762.exists_isHIST_iff_not_isExceptionalGraph`,
  `Papers.arxiv_2303_03762.exists_isHIST_iff_not_exists_iso_exceptionalFamily`,
  `Papers.arxiv_2303_03762.exists_isHIST_of_sigmaTwo_sub_one_of_large`
- `Papers.arxiv_2303_03762.exists_isSpanningStemFreeTree_iff_not_exists_isBlockingSet`,
  `Papers.arxiv_2303_03762.exists_isHIST_iff_not_exists_isBlockingSet`
- `Papers.arxiv_2303_03762.witness_thm2_pos_noncomplete`,
  `Papers.arxiv_2303_03762.witness_thm2_exceptional`,
  `Papers.arxiv_2303_03762.witness_thm3_pos_noncomplete`,
  `Papers.arxiv_2303_03762.witness_thm4_min_order`,
  `Papers.arxiv_2303_03762.witness_thm4_noncomplete`

## Source correspondence

Corresponds to `arXiv:2303.03762v4` (`Part2_202505.tex`):
- Theorem 1 (`\label{thm2+}`, lines 220–231):
  `exists_isSpanningStemFreeTree_iff_not_isExceptionalGraph`,
  `exists_isSpanningStemFreeTree_iff_not_exists_iso_exceptionalFamily`,
  `exists_isHIST_iff_not_isExceptionalGraph`,
  `exists_isHIST_iff_not_exists_iso_exceptionalFamily`,
  `exists_isHIST_of_sigmaTwo_sub_one_of_large`.
- Theorem 2 (`\label{thm3}`, lines 246–252):
  `exists_isSpanningStemFreeTree_iff_not_exists_isBlockingSet`,
  `exists_isHIST_iff_not_exists_isBlockingSet`.
- Section 3 (`\label{sec-pf-thm3}`, lines 567–1048): unified `(G1)`/`(G2)` assembly
  `exists_isSpanningStemFreeTree_of_degSumCase`.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Unified `(G1)` / `(G2)` Degree-Sum Theorem -/

section DegreeSumAssembly

/-- **Unified Section 3 Reduction**: for `2 ≤ k`, any finite connected simple graph `G` satisfying
either `(G1)` (`DegSumCase1 k G`) or `(G2)` (`DegSumCase2 k G`) admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_degSumCase {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcase : DegSumCase1 k G ∨ DegSumCase2 k G) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  by_cases hδ : stemFreeConst k * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)
  · exact exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree hk G hconn hδ
  push Not at hδ
  let S := smallDegSet G (degSumThreshold k G)
  let H := G.induce Sᶜ
  obtain ⟨u₀, hu₀S, _⟩ := smallDegSet_nonempty hcase hδ
  have hS_ne : S.Nonempty := ⟨u₀, hu₀S⟩
  have hne_comp : Nonempty H.ConnectedComponent := compl_smallDegSet_nonempty hk hcase hδ
  by_cases hsing : ∃ u ∈ S, DominatesComps G S {u} ∧ k + 1 ≤ (G.neighborSet u).ncard
  · obtain ⟨u, huS, hdom, hdeg⟩ := hsing
    exact exists_isSpanningStemFreeTree_of_singleton_dominates hk hcase hδ huS hdom hdeg
  have hsmall : ∀ u ∈ S, DominatesComps G S {u} → (G.neighborSet u).ncard ≤ k := by
    intro u huS hdom
    by_contra! hgt
    exact hsing ⟨u, huS, hdom, hgt⟩
  obtain ⟨S_tilde, htil⟩ := exists_isOptimalDomSet hconn hS_ne
  have h1_le : 1 ≤ S_tilde.ncard := htil.isMinDomSet.one_le_ncard hne_comp
  have hle_comp : S_tilde.ncard ≤ Nat.card H.ConnectedComponent :=
    htil.isMinDomSet.ncard_le_card_component
  rcases hcase with h1 | h2
  · have hq1 : Nat.card H.ConnectedComponent = 1 := card_component_eq_one_of_case1 h1 hδ
    have hs1 : S_tilde.ncard = 1 := by omega
    exact exists_isSpanningStemFreeTree_of_optimal_ncard_eq_one hk hconn (Or.inl h1) hδ htil hs1
      hsmall
  · have hq3 : Nat.card H.ConnectedComponent ≤ 3 := card_component_le_three_of_case2 hk h2 hδ
    by_cases hs1 : S_tilde.ncard = 1
    · exact exists_isSpanningStemFreeTree_of_optimal_ncard_eq_one hk hconn (Or.inr h2) hδ htil hs1
        hsmall
    · have hs23 : S_tilde.ncard = 2 ∨ S_tilde.ncard = 3 := by omega
      by_cases hS_large : (k - 1) * S_tilde.ncard + 2 ≤ S.ncard
      · exact exists_isSpanningStemFreeTree_of_case2_large_smallDegSet hk h2 hδ htil hs23
          hS_large
      · exact exists_isSpanningStemFreeTree_of_case2_small_smallDegSet hk hconn h2 hδ htil hs23
          (by dsimp only [S] at hS_large; omega) hsmall

end DegreeSumAssembly

/-! ### 2. Main Degree-Sum Characterization Theorems (`Theorem 1` and `Theorem 2`) -/

section MainTheorems

/-- **Theorem 1 (structural form)**: for `2 ≤ k`, let `G` be a finite connected graph of order
`n ≥ n₀(k)` with `σ₂(G) ≥ n - 2`. Then `G` admits a `[2, k]`-spanning tree if and only if `G` is
not `k`-exceptional. -/
theorem exists_isSpanningStemFreeTree_iff_not_isExceptionalGraph
    {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold0 k ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hsig : (((Fintype.card V : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo) :
    (∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T) ↔ ¬ IsExceptionalGraph k G := by
  refine ⟨fun ⟨_, hT⟩ hEx ↦ not_exists_isSpanningStemFreeTree_of_isExceptionalGraph hEx ⟨_, hT⟩,
    fun hnot ↦ ?_⟩
  exact exists_isSpanningStemFreeTree_of_degSumCase hk hconn
    (Or.inl (degSumCase1_iff.mpr ⟨hn, hsig, hnot⟩))

/-- **Theorem 1**: for `2 ≤ k`, let `G` be a finite connected graph of order
`n ≥ n₀(k)` with `σ₂(G) ≥ n - 2`. Then `G` admits a `[2, k]`-spanning tree if and only if `G` is
not isomorphic to any graph in `exceptionalFamily k n` (`𝒢_{k,n}`). -/
theorem exists_isSpanningStemFreeTree_iff_not_exists_iso_exceptionalFamily
    {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold0 k ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hsig : (((Fintype.card V : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo) :
    (∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T) ↔
      ¬ ∃ H ∈ exceptionalFamily k (Fintype.card V), Nonempty (G ≃g H) := by
  rw [exists_isSpanningStemFreeTree_iff_not_isExceptionalGraph hk hn G hconn hsig,
    ← isExceptionalGraph_iff_exists_iso_exceptionalFamily]

/-- Specialization of Theorem 1 to `k = 2` (`n₀(2) = 295`, structural form): a connected graph of
order `n ≥ 295` with `σ₂(G) ≥ n - 2` admits a HIST if and only if `¬ IsExceptionalGraph 2 G`. -/
theorem exists_isHIST_iff_not_isExceptionalGraph
    {V : Type*} [Fintype V] (hn : 295 ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hsig : (((Fintype.card V : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo) :
    (∃ T : SimpleGraph V, G.IsHIST T) ↔ ¬ IsExceptionalGraph 2 G := by
  simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
  exact exists_isSpanningStemFreeTree_iff_not_isExceptionalGraph (by decide)
    (degSumOrderThreshold0_two.symm ▸ hn) G hconn hsig

/-- Specialization of Theorem 1 to `k = 2` (`n₀(2) = 295`): a connected graph of order `n ≥ 295`
with `σ₂(G) ≥ n - 2` admits a HIST if and only if `G` is not isomorphic to any graph in
`exceptionalFamily 2 n`. -/
theorem exists_isHIST_iff_not_exists_iso_exceptionalFamily
    {V : Type*} [Fintype V] (hn : 295 ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hsig : (((Fintype.card V : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo) :
    (∃ T : SimpleGraph V, G.IsHIST T) ↔
      ¬ ∃ H ∈ exceptionalFamily 2 (Fintype.card V), Nonempty (G ≃g H) := by
  simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
  exact exists_isSpanningStemFreeTree_iff_not_exists_iso_exceptionalFamily (by decide)
    (degSumOrderThreshold0_two.symm ▸ hn) G hconn hsig

/-- Direct corollary of Theorem 1 for `n ≥ 295` recovering the Ito–Tsuchiya degree-sum criterion
(Theorem A): every connected graph of order `n ≥ 295` satisfying `σ₂(G) ≥ n - 1` admits a HIST. -/
theorem exists_isHIST_of_sigmaTwo_sub_one_of_large
    {V : Type*} [Fintype V] (hn : 295 ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hsig : (((Fintype.card V : ℝ) - 1 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo) :
    ∃ T : SimpleGraph V, G.IsHIST T := by
  have hsig2 : (((Fintype.card V : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo :=
    le_trans (WithTop.coe_le_coe.mpr (by linarith)) hsig
  refine (exists_isHIST_iff_not_isExceptionalGraph hn G hconn hsig2).mpr fun hEx ↦ ?_
  have hEq := sigmaTwo_eq_of_isExceptionalGraph (by decide) (by omega) hEx
  rw [hEq, WithTop.coe_le_coe] at hsig
  linarith

/-- **Theorem 2**: for `2 ≤ k`, let `G` be a finite connected graph of order
`n ≥ n₁(k)` with `σ₂(G) ≥ (n + 2k - 2) / 2`. Then `G` admits a `[2, k]`-spanning tree if and only
if `G` has no `k`-blocking set. -/
theorem exists_isSpanningStemFreeTree_iff_not_exists_isBlockingSet
    {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold1 k ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hsig : ((((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo) :
    (∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T) ↔ ¬ ∃ U, IsBlockingSet k G U := by
  refine ⟨fun ⟨_, hT⟩ ↦ not_exists_isBlockingSet_of_isSpanningStemFreeTree hT, fun hnoblock ↦ ?_⟩
  by_cases hG1 : DegSumCase1 k G
  · exact exists_isSpanningStemFreeTree_of_degSumCase hk hconn (Or.inl hG1)
  · exact exists_isSpanningStemFreeTree_of_degSumCase hk hconn
      (Or.inr (degSumCase2_iff.mpr ⟨hG1, hn, hsig, hnoblock⟩))

/-- Specialization of Theorem 2 to `k = 2` (`n₁(2) = 1091`): a connected graph of order
`n ≥ 1091` with `σ₂(G) ≥ (n + 2) / 2` admits a HIST if and only if `G` has no `2`-blocking set.
-/
theorem exists_isHIST_iff_not_exists_isBlockingSet
    {V : Type*} [Fintype V] (hn : 1091 ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hsig : ((((Fintype.card V : ℝ) + 2) / 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo) :
    (∃ T : SimpleGraph V, G.IsHIST T) ↔ ¬ ∃ U, IsBlockingSet 2 G U := by
  simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
  have hsig' : ((((Fintype.card V : ℝ) + 2 * ((2 : ℕ) : ℝ) - 2) / 2 : ℝ) : WithTop ℝ) ≤
      G.sigmaTwo := by
    convert hsig using 2
    norm_num
    ring
  exact exists_isSpanningStemFreeTree_iff_not_exists_isBlockingSet (by decide)
    (degSumOrderThreshold1_two.symm ▸ hn) G hconn hsig'

end MainTheorems

/-! ### 3. Non-Vacuity and Sharpness Witnesses for Theorems 1, 2, and 3 -/

section Witnesses

private def deleteZeroOneAdj (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h01 ↦
    h.2 (h01.elim (fun a ↦ Or.inr a.symm) (fun a ↦ Or.inl a.symm))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma deleteZeroOneAdj_connected {n : ℕ} (hn : 4 ≤ n) :
    (deleteZeroOneAdj n).Connected := by
  let c : Fin n := ⟨2, by omega⟩
  have : Nonempty (Fin n) := ⟨c⟩
  have hreach : ∀ x : Fin n, (deleteZeroOneAdj n).Reachable x c := fun x ↦ by
    by_cases hxc : x = c
    · subst hxc; exact Reachable.rfl
    · refine Adj.reachable ⟨hxc, fun h ↦ ?_⟩
      rcases h with ⟨_, hc1⟩ | ⟨_, hc0⟩
      · exact absurd hc1 (by dsimp only [c] at hc1; omega)
      · exact absurd hc0 (by dsimp only [c] at hc0; omega)
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

private lemma deleteZeroOneAdj_ncard_neighborSet_ge {n : ℕ} (hn : 4 ≤ n) (x : Fin n) :
    n - 2 ≤ ((deleteZeroOneAdj n).neighborSet x).ncard := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  have hu01 : u₀ ≠ u₁ := Fin.ne_of_val_ne (by dsimp only [u₀, u₁]; omega)
  by_cases hx01 : x = u₀ ∨ x = u₁
  · have hsub : ({u₀, u₁}ᶜ : Set (Fin n)) ⊆ (deleteZeroOneAdj n).neighborSet x := fun y hy ↦ by
      rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
      have hxy : x ≠ y := fun h ↦ hx01.elim (fun hx0 ↦ hy.1 (h.symm.trans hx0))
        (fun hx1 ↦ hy.2 (h.symm.trans hx1))
      refine ⟨hxy, fun hbad ↦ ?_⟩
      rcases hbad with ⟨_, hy1⟩ | ⟨_, hy0⟩
      · exact hy.2 (Fin.ext hy1)
      · exact hy.1 (Fin.ext hy0)
    have hcard : ({u₀, u₁}ᶜ : Set (Fin n)).ncard = n - 2 := by
      rw [Set.ncard_compl, Nat.card_fin, Set.ncard_pair hu01]
    exact hcard ▸ Set.ncard_le_ncard hsub
  · push Not at hx01
    have hx0 : x.val ≠ 0 := fun h ↦ hx01.1 (Fin.ext h)
    have hx1 : x.val ≠ 1 := fun h ↦ hx01.2 (Fin.ext h)
    have hsub : ({x}ᶜ : Set (Fin n)) ⊆ (deleteZeroOneAdj n).neighborSet x := fun y hy ↦ by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
      refine ⟨Ne.symm hy, fun hbad ↦ ?_⟩
      rcases hbad with ⟨h0, _⟩ | ⟨h1, _⟩ <;> [exact hx0 h0; exact hx1 h1]
    have hcard : ({x}ᶜ : Set (Fin n)).ncard = n - 1 := by
      rw [Set.ncard_compl, Nat.card_fin, Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub
    rw [hcard] at hle
    omega

private lemma deleteZeroOneAdj_sigmaTwo_ge {n : ℕ} (hn : 4 ≤ n) :
    (((2 * (n : ℝ) - 4 : ℝ) : WithTop ℝ)) ≤ (deleteZeroOneAdj n).sigmaTwo := by
  rw [le_sigmaTwo_iff_ncard]
  intro u v _ _
  have hu := deleteZeroOneAdj_ncard_neighborSet_ge hn u
  have hv := deleteZeroOneAdj_ncard_neighborSet_ge hn v
  have hcast : (2 * (n : ℝ) - 4) ≤
      (((deleteZeroOneAdj n).neighborSet u).ncard +
        ((deleteZeroOneAdj n).neighborSet v).ncard : ℝ) := by
    have h1 : ((n - 2 : ℕ) : ℝ) ≤ ((deleteZeroOneAdj n).neighborSet u).ncard :=
      Nat.cast_le.mpr hu
    have h2 : ((n - 2 : ℕ) : ℝ) ≤ ((deleteZeroOneAdj n).neighborSet v).ncard :=
      Nat.cast_le.mpr hv
    rw [Nat.cast_sub (by omega)] at h1 h2
    push_cast at h1 h2
    linarith
  exact hcast

private lemma deleteZeroOneAdj_piTwo_ge {n : ℕ} (hn : 4 ≤ n) :
    ((((((n : ℝ) - 2) * ((n : ℝ) - 2) : ℝ) : WithTop ℝ))) ≤ (deleteZeroOneAdj n).piTwo := by
  rw [le_piTwo_iff_ncard]
  intro u v _ _
  have hu := deleteZeroOneAdj_ncard_neighborSet_ge hn u
  have hv := deleteZeroOneAdj_ncard_neighborSet_ge hn v
  have h1 : (n : ℝ) - 2 ≤ ((deleteZeroOneAdj n).neighborSet u).ncard := by
    have hc : ((n - 2 : ℕ) : ℝ) ≤ ((deleteZeroOneAdj n).neighborSet u).ncard :=
      Nat.cast_le.mpr hu
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at hc
  have h2 : (n : ℝ) - 2 ≤ ((deleteZeroOneAdj n).neighborSet v).ncard := by
    have hc : ((n - 2 : ℕ) : ℝ) ≤ ((deleteZeroOneAdj n).neighborSet v).ncard :=
      Nat.cast_le.mpr hv
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at hc
  have hnn : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  nlinarith

private lemma deleteZeroOneAdj_sigmaTwo_ne_top {n : ℕ} (hn : 4 ≤ n) :
    (deleteZeroOneAdj n).sigmaTwo ≠ ⊤ := by
  intro htop
  have hG_top : deleteZeroOneAdj n = ⊤ := sigmaTwo_eq_top_iff.mp htop
  have hadj : (deleteZeroOneAdj n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [hG_top, top_adj]
    exact Fin.ne_of_val_ne Nat.zero_ne_one
  exact hadj.2 (Or.inl ⟨rfl, rfl⟩)

private lemma deleteZeroOneAdj_exists_isHIST {n : ℕ} (hn : 4 ≤ n) :
    ∃ T : SimpleGraph (Fin n), (deleteZeroOneAdj n).IsHIST T := by
  let c : Fin n := ⟨2, by omega⟩
  refine ⟨starGraph c, ?_⟩
  rw [← isSpanningStemFreeTree_two_iff_isHIST, isSpanningStemFreeTree_iff]
  refine ⟨starGraph_le_iff.mpr fun v hvc ↦ ⟨hvc, fun hbad ↦ ?_⟩,
    isStemFreeTree_starGraph c (Or.inr (by simpa [Fintype.card_fin] using hn))⟩
  rcases hbad with ⟨hc0, _⟩ | ⟨hc1, _⟩
  · exact absurd hc0 (by dsimp only [c] at hc0; omega)
  · exact absurd hc1 (by dsimp only [c] at hc1; omega)

/-- Non-complete positive witness for Theorem 1 at `k = 2, n = 295 = n₀(2)`:
`deleteZeroOneAdj 295` is connected of order `295`, satisfies `σ₂(G) ≥ 295 - 2` with `σ₂(G) ≠ ⊤`,
is not in `exceptionalFamily 2 295`, and admits a HIST. -/
theorem witness_thm2_pos_noncomplete :
    ∃ G : SimpleGraph (Fin 295),
      degSumOrderThreshold0 2 ≤ Fintype.card (Fin 295) ∧
      G.Connected ∧
      (((Fintype.card (Fin 295) : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo ∧
      G.sigmaTwo ≠ ⊤ ∧
      (¬ ∃ H ∈ exceptionalFamily 2 (Fintype.card (Fin 295)), Nonempty (G ≃g H)) ∧
      (∃ T : SimpleGraph (Fin 295), G.IsHIST T) := by
  let G := deleteZeroOneAdj 295
  have hconn := deleteZeroOneAdj_connected (n := 295) (by omega)
  have hsig_hi := deleteZeroOneAdj_sigmaTwo_ge (n := 295) (by omega)
  have hsig : (((Fintype.card (Fin 295) : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo := by
    refine le_trans (WithTop.coe_le_coe.mpr ?_) hsig_hi
    rw [Fintype.card_fin]
    norm_num
  have hne_top : G.sigmaTwo ≠ ⊤ := deleteZeroOneAdj_sigmaTwo_ne_top (n := 295) (by omega)
  have hnotEx : ¬ ∃ H ∈ exceptionalFamily 2 (Fintype.card (Fin 295)), Nonempty (G ≃g H) := by
    intro hmem
    have hEx : IsExceptionalGraph 2 G :=
      isExceptionalGraph_iff_exists_iso_exceptionalFamily.mpr hmem
    have hEq := sigmaTwo_eq_of_isExceptionalGraph (by omega) (by rw [Fintype.card_fin]; omega) hEx
    rw [hEq, Fintype.card_fin, WithTop.coe_le_coe] at hsig_hi
    norm_num at hsig_hi
  exact ⟨G, by rw [Fintype.card_fin]; exact degSumOrderThreshold0_two.le, hconn, hsig, hne_top,
    hnotEx, deleteZeroOneAdj_exists_isHIST (n := 295) (by omega)⟩

/-- Exceptional sharpness witness for Theorem 1 at `k = 2, n = 295 = n₀(2)`:
`canonicalExceptionalGraph 2 295` is connected, satisfies `σ₂(G) = 293 = 295 - 2`, belongs to
`exceptionalFamily 2 295`, and admits no HIST. -/
theorem witness_thm2_exceptional :
    (canonicalExceptionalGraph 2 295).Connected ∧
      (canonicalExceptionalGraph 2 295).sigmaTwo = (293 : WithTop ℝ) ∧
      canonicalExceptionalGraph 2 295 ∈ exceptionalFamily 2 295 ∧
      (¬ ∃ T : SimpleGraph (Fin 295), (canonicalExceptionalGraph 2 295).IsHIST T) := by
  have hmem : canonicalExceptionalGraph 2 295 ∈ exceptionalFamily 2 295 :=
    canonicalExceptionalGraph_mem_exceptionalFamily (by omega) (by omega)
  have hcs := connected_and_sigmaTwo_eq_of_mem_exceptionalFamily (by omega) (by omega) hmem
  refine ⟨hcs.1, ?_, hmem, ?_⟩
  · rw [hcs.2]; norm_num
  · simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
    exact not_exists_isSpanningStemFreeTree_of_isExceptionalGraph
      ((mem_exceptionalFamily_iff).mp hmem)

/-- Non-complete positive witness for Theorem 2 at `k = 2, n = 1091 = n₁(2)`:
`deleteZeroOneAdj 1091` is connected of order `1091`, satisfies `σ₂(G) ≥ (1091 + 2) / 2` with
`σ₂(G) ≠ ⊤`, possesses no `2`-blocking set, and admits a HIST. -/
theorem witness_thm3_pos_noncomplete :
    ∃ G : SimpleGraph (Fin 1091),
      degSumOrderThreshold1 2 ≤ Fintype.card (Fin 1091) ∧
      G.Connected ∧
      ((((Fintype.card (Fin 1091) : ℝ) + 2) / 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo ∧
      G.sigmaTwo ≠ ⊤ ∧
      (¬ ∃ U, IsBlockingSet 2 G U) ∧
      (∃ T : SimpleGraph (Fin 1091), G.IsHIST T) := by
  let G := deleteZeroOneAdj 1091
  have hconn := deleteZeroOneAdj_connected (n := 1091) (by omega)
  have hsig_hi := deleteZeroOneAdj_sigmaTwo_ge (n := 1091) (by omega)
  have hsig : ((((Fintype.card (Fin 1091) : ℝ) + 2) / 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo := by
    refine le_trans (WithTop.coe_le_coe.mpr ?_) hsig_hi
    rw [Fintype.card_fin]
    norm_num
  have hne_top : G.sigmaTwo ≠ ⊤ := deleteZeroOneAdj_sigmaTwo_ne_top (n := 1091) (by omega)
  have hex : ∃ T : SimpleGraph (Fin 1091), G.IsHIST T :=
    deleteZeroOneAdj_exists_isHIST (n := 1091) (by omega)
  have hnoblock : ¬ ∃ U, IsBlockingSet 2 G U := by
    obtain ⟨T, hT⟩ := hex
    exact not_exists_isBlockingSet_of_isSpanningStemFreeTree
      (isSpanningStemFreeTree_two_iff_isHIST.mpr hT)
  exact ⟨G, by rw [Fintype.card_fin]; exact degSumOrderThreshold1_two.le,
    hconn, hsig, hne_top, hnoblock, hex⟩

/-- Minimal-order complete witness for Theorem 3 at `k = 2, n = 4`:
`⊤ : SimpleGraph (Fin 4)` satisfies all hypotheses of
`exists_isHIST_of_degProdConst_two_mul_le_piTwo` and admits a HIST. -/
theorem witness_thm4_min_order :
    4 ≤ Fintype.card (Fin 4) ∧
      (⊤ : SimpleGraph (Fin 4)).Connected ∧
      ((degProdConst 2 * (Fintype.card (Fin 4) : ℝ) : ℝ) : WithTop ℝ) ≤
        (⊤ : SimpleGraph (Fin 4)).piTwo ∧
      (∃ T : SimpleGraph (Fin 4), (⊤ : SimpleGraph (Fin 4)).IsHIST T) := by
  refine ⟨by rw [Fintype.card_fin], SimpleGraph.connected_top, ?_, exists_isHIST_top_four⟩
  rw [piTwo_top]
  exact le_top

/-- Non-complete witness for Theorem 3 at `k = 2, n = 100`:
`deleteZeroOneAdj 100` is connected of order `100`, satisfies `p_2 · 100 ≤ π₂(G)` with
`π₂(G) ≤ 9604 < ⊤`, and admits a HIST. -/
theorem witness_thm4_noncomplete :
    ∃ G : SimpleGraph (Fin 100),
      4 ≤ Fintype.card (Fin 100) ∧
      G.Connected ∧
      ((degProdConst 2 * (Fintype.card (Fin 100) : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo ∧
      G.piTwo ≠ ⊤ ∧
      (∃ T : SimpleGraph (Fin 100), G.IsHIST T) := by
  let G := deleteZeroOneAdj 100
  have hp2 : degProdConst 2 < 93 := by
    rw [degProdConst_def, stemFreeConst_two]
    have hsqrt : Real.sqrt (4 ^ 2 + 4 * ((2 : ℕ) : ℝ) ^ 2 + 8 * ((2 : ℕ) : ℝ) + 4) < 44 / 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hpi : ((degProdConst 2 * (Fintype.card (Fin 100) : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo := by
    refine le_trans (WithTop.coe_le_coe.mpr ?_) (deleteZeroOneAdj_piTwo_ge (n := 100) (by omega))
    rw [Fintype.card_fin]
    norm_num
    linarith
  have hne_top : G.piTwo ≠ ⊤ := by
    intro htop
    have hG_top : G = ⊤ := piTwo_eq_top_iff.mp htop
    have hadj : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [hG_top, top_adj]
      exact Fin.ne_of_val_ne Nat.zero_ne_one
    exact hadj.2 (Or.inl ⟨rfl, rfl⟩)
  exact ⟨G, by rw [Fintype.card_fin]; omega, deleteZeroOneAdj_connected (n := 100) (by omega),
    hpi, hne_top, deleteZeroOneAdj_exists_isHIST (n := 100) (by omega)⟩

end Witnesses

end Papers.arxiv_2303_03762
