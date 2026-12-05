module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2308_11572.DiameterTwo
public import Papers.arxiv_2308_11572.SchurRing
public import Papers.arxiv_2308_11572.SmallValencyEliminations

/-!
# Neumaier Cayley Graphs of Valency 9 (`arXiv:2308.11572v1`)

Classification of feasible parameter tuples and explicit Cayley-graph realizations and separations
for Neumaier graphs of valency `9`, formalizing the `k = 9` analysis in Section 4.3 (line 347) of
Mojtaba Jazaeri, "Neumaier Cayley graphs" (`arXiv:2308.11572v1`), proved under standard Lean axioms.

## Main declarations

- **Feasible parameter classification (`k = 9`)**:
  `Papers.«arxiv-2308.11572».valency_nine_feasible`,
  `Papers.«arxiv-2308.11572».valency_nine_cayley_feasible`.
- **Complete equipartite cases (`K_{9, 9}` and `K_{3, 3, 3, 3}`)**:
  `Papers.«arxiv-2308.11572».iso_completeEquipartite_of_eighteen_nine_zero`,
  `Papers.«arxiv-2308.11572».witness_eighteen_nine_zero_cayley`,
  `Papers.«arxiv-2308.11572».iso_completeEquipartite_of_twelve_nine_six`,
  `Papers.«arxiv-2308.11572».witness_twelve_nine_six_cayley`.
- **Two non-isomorphic strictly Neumaier Cayley graphs with parameters `(28, 9, 2; 1, 4)`**:
  `Papers.«arxiv-2308.11572».zmod28CayleySet`,
  `Papers.«arxiv-2308.11572».zmod2x14CayleySet`,
  `Papers.«arxiv-2308.11572».witness_zmod28_strict_neumaier`,
  `Papers.«arxiv-2308.11572».witness_zmod2x14_strict_neumaier`,
  `Papers.«arxiv-2308.11572».not_iso_twentyEight_cayley`.
- **Strictly Neumaier (`D_{16} ≃g Z_8 × Z_2`) and strongly regular (`(H(2, 4))ᶜ`) Cayley graphs
  with parameters `(16, 9, 4; 2, 4)`**:
  `Papers.«arxiv-2308.11572».dihedral8CayleySet`,
  `Papers.«arxiv-2308.11572».witness_dihedral8_strict_neumaier`,
  `Papers.«arxiv-2308.11572».zmod8x2CayleySet`,
  `Papers.«arxiv-2308.11572».zmod8x2IsoDihedral8`,
  `Papers.«arxiv-2308.11572».witness_zmod8x2_strict_neumaier`,
  `Papers.«arxiv-2308.11572».zmod4SqComplCayleySet`,
  `Papers.«arxiv-2308.11572».hamming24ComplIsoZMod4SqCayley`,
  `Papers.«arxiv-2308.11572».hamming24DiagClique`,
  `Papers.«arxiv-2308.11572».witness_hamming24_compl_srg_neumaier`.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (`arXiv:2308.11572v1`,
Section 4.3, line 347):
- Diameter-`2` vertex bound `n ≤ 73` and elimination of all valency-`9` parameter tuples outside
  `{(18, 0, 1, 2), (28, 2, 1, 4), (16, 4, 2, 4), (12, 6, 3, 4)}`:
  `valency_nine_feasible`, `valency_nine_cayley_feasible`.
- Identification and Cayley realizations of `(18, 9, 0; 1, 2)` as `K_{9, 9}` and `(12, 9, 6; 3, 4)`
  as `K_{3, 3, 3, 3}`: `iso_completeEquipartite_of_eighteen_nine_zero`,
  `witness_eighteen_nine_zero_cayley`, `iso_completeEquipartite_of_twelve_nine_six`,
  `witness_twelve_nine_six_cayley`.
- The two non-isomorphic `(28, 9, 2; 1, 4)` strictly Neumaier Cayley graphs over `Z_{28}` and
  `Z_2 × Z_{14}`: `zmod28CayleySet`, `zmod2x14CayleySet`, `witness_zmod28_strict_neumaier`,
  `witness_zmod2x14_strict_neumaier`, `not_iso_twentyEight_cayley`.
- Strictly Neumaier `(16, 9, 4; 2, 4)` Cayley realizations over `D_{16}` (`DihedralGroup 8`) and
  `Z_8 × Z_2`, together with the strongly regular Neumaier Cayley realization `(H(2, 4))ᶜ`:
  `dihedral8CayleySet`, `witness_dihedral8_strict_neumaier`, `zmod8x2CayleySet`,
  `zmod8x2IsoDihedral8`, `witness_zmod8x2_strict_neumaier`, `witness_hamming24_compl_srg_neumaier`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. Feasible Parameter Classification for Valency 9 -/

section FeasibleParameters

/-- Every Neumaier graph of valency `9` (including any diameter-`2` `(n, 9, l; a, c)`-Neumaier
graph, which satisfies `n ≤ 73` by `card_le_of_ediam_le_two`) has `n ≤ 73` and parameter tuple
`(n, l, a, c) ∈ {(18, 0, 1, 2), (28, 2, 1, 4), (16, 4, 2, 4), (12, 6, 3, 4)}`. -/
theorem valency_nine_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 9 l a c) :
    n ≤ 73 ∧ (n, l, a, c) ∈
      ({(18, 0, 1, 2), (28, 2, 1, 4), (16, 4, 2, 4), (12, 6, 3, 4)} :
        Set (ℕ × ℕ × ℕ × ℕ)) := by
  have hc_lo := hN.two_le_c; have hc_hi := hN.c_le_k
  have ha_lo := hN.a_pos; have ha_hi := hN.a_lt_c
  have hl_lo := hN.sub_two_le_l; have hl_hi := hN.l_add_one_lt_k
  have hn_lo := hN.k_add_one_lt_n; have hcnt := hN.counting; have heq1 := eq_3_1 hN
  suffices hmem : (n, l, a, c) ∈
      ({(18, 0, 1, 2), (28, 2, 1, 4), (16, 4, 2, 4), (12, 6, 3, 4)} :
        Set (ℕ × ℕ × ℕ × ℕ)) by
    refine ⟨?_, hmem⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  interval_cases c
  · interval_cases a; left; omega
  · interval_cases a
    · exact ((Nat.not_even_iff_odd.mpr ⟨4, rfl⟩) (remark_3_2 hN).2).elim
    · omega
  · interval_cases a
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega
  · interval_cases a
    · have hn30 : n = 30 := by omega
      have hl3 : l = 3 := by omega
      subst hn30 hl3; exact (not_isNeumaierWith_thirty_nine_three hN).elim
    all_goals omega
  · interval_cases a
    · have := (remark_3_1 hN).2.2; omega
    all_goals omega
  · interval_cases a
    · have := (remark_3_1 hN).2.2; omega
    · omega
    · have hn14 : n = 14 := by omega
      have hl6 : l = 6 := by omega
      subst hn14 hl6
      have hcc := l_eq_of_compl_clique_of_isNeumaierWith hN (by decide); omega
    all_goals omega
  · interval_cases a
    · have := (remark_3_1 hN).2.2; omega
    all_goals omega
  · obtain ⟨_, hk, _⟩ := hN.of_k_le_c (le_refl 9); omega

/-- Cayley specialization of `valency_nine_feasible`: any Neumaier Cayley graph of valency `9` has
diameter `2`, at most `73` vertices, and parameter tuple
`(n, l, a, c) ∈ {(18, 0, 1, 2), (28, 2, 1, 4), (16, 4, 2, 4), (12, 6, 3, 4)}`. -/
theorem valency_nine_cayley_feasible {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (rightCayley S).Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith (rightCayley S) n 9 l a c) :
    (rightCayley S).diam = 2 ∧ n ≤ 73 ∧ (n, l, a, c) ∈
      ({(18, 0, 1, 2), (28, 2, 1, 4), (16, 4, 2, 4), (12, 6, 3, 4)} :
        Set (ℕ × ℕ × ℕ × ℕ)) := by
  have hed : (rightCayley S).ediam ≤ 2 := hN.rightCayley_ediam_eq_two.le
  have hbound := hN.card_le_of_ediam_le_two hed
  exact ⟨hN.rightCayley_diam_eq_two, by simpa using hbound, (valency_nine_feasible hN).2⟩

end FeasibleParameters

/-! ### 2. Complete Equipartite Cases: `(18, 9, 0; 1, 2)` and `(12, 9, 6; 3, 4)` -/

section EquipartiteCases

/-- Every `(18, 9, 0; 1, 2)`-Neumaier graph is complete multipartite, strongly regular with
parameters `(18, 9, 0, 9)`, and isomorphic to both `completeEquipartiteGraph 2 9` and
`completeBipartiteGraph (Fin 9) (Fin 9)` (`K_{9, 9}`). -/
theorem iso_completeEquipartite_of_eighteen_nine_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 18 9 0 1 2) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith 18 9 0 9 ∧
      Nonempty (G ≃g completeEquipartiteGraph 2 9) ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin 9) (Fin 9)) := by
  obtain ⟨hcm, hSRG, hisoEq⟩ :=
    iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 2) (t := 9) hN.isEdgeRegularWith
      (by decide) (by decide)
  obtain ⟨_, _, _, hisoBip⟩ := hN.of_c_eq_two
  exact ⟨hcm, hSRG, hisoEq, hisoBip⟩

/-- Strongly regular Neumaier Cayley realization of `completeEquipartiteGraph 2 9` (`K_{9, 9}`)
with parameters `(18, 9, 0, 9; 1, 2)` over `Multiplicative (ZMod 2 × ZMod 9)`. -/
theorem witness_eighteen_nine_zero_cayley :
    (completeEquipartiteGraph 2 9).IsSRGWith 18 9 0 9 ∧
      IsNeumaierWith (completeEquipartiteGraph 2 9) 18 9 0 1 2 ∧
      Nonempty (completeEquipartiteGraph 2 9 ≃g
        rightCayley
          (Set.univ \ Set.range (fun y : ZMod 9 ↦ Multiplicative.ofAdd ((0 : ZMod 2), y)))) := by
  simpa using example_4_6_completeEquipartite (n := 2) (m := 9) (by decide) (by decide)

/-- Every `(12, 9, 6; 3, 4)`-Neumaier graph is complete multipartite, strongly regular with
parameters `(12, 9, 6, 9)`, and isomorphic to `completeEquipartiteGraph 4 3` (`K_{3, 3, 3, 3}`). -/
theorem iso_completeEquipartite_of_twelve_nine_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 12 9 6 3 4) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith 12 9 6 9 ∧
      Nonempty (G ≃g completeEquipartiteGraph 4 3) :=
  iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 4) (t := 3) hN.isEdgeRegularWith
    (by decide) (by decide)

/-- Strongly regular Neumaier Cayley realization of `completeEquipartiteGraph 4 3`
(`K_{3, 3, 3, 3}`) with parameters `(12, 9, 6, 9; 3, 4)` over
`Multiplicative (ZMod 4 × ZMod 3)`. -/
theorem witness_twelve_nine_six_cayley :
    (completeEquipartiteGraph 4 3).IsSRGWith 12 9 6 9 ∧
      IsNeumaierWith (completeEquipartiteGraph 4 3) 12 9 6 3 4 ∧
      Nonempty (completeEquipartiteGraph 4 3 ≃g
        rightCayley
          (Set.univ \ Set.range (fun y : ZMod 3 ↦ Multiplicative.ofAdd ((0 : ZMod 4), y)))) := by
  simpa using example_4_6_completeEquipartite (n := 4) (m := 3) (by decide) (by decide)

end EquipartiteCases

/-! ### 3. Reusable Cayley Verification Helpers -/

section CayleyHelpers

private lemma isEdgeRegularWith_rightCayley_of_mem {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {S : Finset G} [DecidableRel (rightCayley (S : Set G)).Adj]
    {n k l : ℕ} (hcard : Fintype.card G = n) (hn : 0 < n) (hk : S.card = k)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hl : ∀ s ∈ S, ((rightCayley (S : Set G)).neighborFinset 1 ∩
      (rightCayley (S : Set G)).neighborFinset s).card = l) :
    (rightCayley (S : Set G)).IsEdgeRegularWith n k l := by
  let Gc := rightCayley (S : Set G)
  have h1S : (1 : G) ∉ (S : Set G) := h1
  have hSS : ∀ x ∈ (S : Set G), x⁻¹ ∈ (S : Set G) := hS
  refine ⟨hcard, hn, hk ▸ isRegularOfDegree_rightCayley_finset S h1S hSS, fun x y hxy ↦ ?_⟩
  let φ := rightCayleyMulRightIso (S : Set G) x⁻¹
  have hs_adj : Gc.Adj 1 (y * x⁻¹) := by
    have hφ := φ.map_adj_iff.mpr hxy
    simp only [φ, rightCayleyMulRightIso_apply, mul_inv_cancel] at hφ
    exact hφ
  have hs_mem : y * x⁻¹ ∈ S := by
    have hm := (mem_neighborFinset Gc 1 (y * x⁻¹)).mpr hs_adj
    rwa [rightCayley_neighborFinset_one h1 hS] at hm
  rw [← φ.card_commonNeighbors_eq x y]
  simp only [φ, rightCayleyMulRightIso_apply, mul_inv_cancel]
  rw [← Gc.card_neighborFinset_inter_eq_card_commonNeighbors]
  exact hl (y * x⁻¹) hs_mem

private def cayleyNeumaierCheck {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S C : Finset G) [DecidableRel (rightCayley (S : Set G)).Adj]
    (n k l a c : ℕ) : Bool :=
  decide (Fintype.card G = n ∧ 0 < n ∧ S.card = k ∧ k + 1 < n ∧ (1 : G) ∉ S ∧
      0 < c ∧ 0 < a ∧ C.card = c) &&
    decide (∀ x ∈ S, x⁻¹ ∈ S) &&
    decide (∀ s ∈ S, ((rightCayley (S : Set G)).neighborFinset 1 ∩
      (rightCayley (S : Set G)).neighborFinset s).card = l) &&
    decide (∀ x ∈ C, ∀ y ∈ C, x ≠ y → (rightCayley (S : Set G)).Adj x y) &&
    decide (∀ x : G, x ∉ C →
      ((rightCayley (S : Set G)).neighborFinset x ∩ C).card = a)

private lemma isNeumaierWith_rightCayley_of_check {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {S C : Finset G} [DecidableRel (rightCayley (S : Set G)).Adj]
    {n k l a c : ℕ} (h : cayleyNeumaierCheck S C n k l a c = true) :
    IsNeumaierWith (rightCayley (S : Set G)) n k l a c := by
  simp only [cayleyNeumaierCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hcard, hn, hk, hkn, h1, hc_pos, ha_pos, hC_card⟩, hS⟩, hl⟩, hcl⟩, hC_nex⟩ := h
  have hER := isEdgeRegularWith_rightCayley_of_mem hcard hn hk h1 hS hl
  have htop : rightCayley (S : Set G) ≠ ⊤ := fun ht ↦ by
    have hsub : (rightCayley (S : Set G)).neighborFinset 1 = Finset.univ.erase 1 := by
      ext g; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨Adj.ne', fun hne ↦ by rw [ht]; exact (top_adj 1 g).mpr hne.symm⟩
    have hd := hER.card_neighborFinset_eq 1
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hcard] at hd
    omega
  have hclique : (rightCayley (S : Set G)).IsClique (C : Set G) :=
    fun x hx y hy hne ↦ hcl x hx y hy hne
  exact ⟨htop, hER, ⟨C, ⟨hclique, Finset.card_pos.mp (hC_card ▸ hc_pos), ha_pos, hC_nex⟩, hC_card⟩⟩

end CayleyHelpers

/-! ### 4. Two Non-Isomorphic Strictly Neumaier Cayley Graphs on 28 Vertices -/

section TwentyEightVertices

/-- Connection set `{1, -1, 4, -4, 5, -5, 7, -7, 14}` in `Multiplicative (ZMod 28)` realizing the
cyclic `(28, 9, 2; 1, 4)` strictly Neumaier Cayley graph. -/
def zmod28CayleySet : Finset (Multiplicative (ZMod 28)) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1),
    Multiplicative.ofAdd 4, Multiplicative.ofAdd (-4),
    Multiplicative.ofAdd 5, Multiplicative.ofAdd (-5),
    Multiplicative.ofAdd 7, Multiplicative.ofAdd (-7),
    Multiplicative.ofAdd 14}

private def zmod28Clique : Finset (Multiplicative (ZMod 28)) :=
  {1, Multiplicative.ofAdd 7, Multiplicative.ofAdd 14, Multiplicative.ofAdd 21}

/-- Connection set `{(1, 0), (0, 1), (0, -1), (0, 7), (1, 2), (1, -2), (1, 3), (1, -3), (1, 7)}`
in `Multiplicative (ZMod 2 × ZMod 14)` realizing the non-cyclic abelian `(28, 9, 2; 1, 4)`
strictly Neumaier Cayley graph. -/
def zmod2x14CayleySet : Finset (Multiplicative (ZMod 2 × ZMod 14)) :=
  {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, -1),
    Multiplicative.ofAdd (0, 7), Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (1, -2),
    Multiplicative.ofAdd (1, 3), Multiplicative.ofAdd (1, -3), Multiplicative.ofAdd (1, 7)}

private def zmod2x14Clique : Finset (Multiplicative (ZMod 2 × ZMod 14)) :=
  {1, Multiplicative.ofAdd (0, 7), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 7)}

/-- The Cayley graph of `Multiplicative (ZMod 28)` with connection set `zmod28CayleySet` is a
strictly Neumaier graph with parameters `(28, 9, 2; 1, 4)`. -/
theorem witness_zmod28_strict_neumaier :
    let G₁ := rightCayley
      (zmod28CayleySet : Set (Multiplicative (ZMod 28)))
    IsNeumaierWith G₁ 28 9 2 1 4 ∧ ¬ G₁.IsStronglyRegular := by
  let G₁ := rightCayley
    (zmod28CayleySet : Set (Multiplicative (ZMod 28)))
  have hN : IsNeumaierWith G₁ 28 9 2 1 4 :=
    isNeumaierWith_rightCayley_of_check (C := zmod28Clique) (by decide)
  refine ⟨hN, fun hSR ↦ ?_⟩
  obtain ⟨μ, hSRG⟩ := hN.isStronglyRegular_iff_exists_isSRGWith.mp hSR
  exact not_isSRGWith_twentyeight_nine_two hSRG

/-- The Cayley graph of `Multiplicative (ZMod 2 × ZMod 14)` with connection set `zmod2x14CayleySet`
is a strictly Neumaier graph with parameters `(28, 9, 2; 1, 4)`. -/
theorem witness_zmod2x14_strict_neumaier :
    let G₂ := rightCayley
      (zmod2x14CayleySet : Set (Multiplicative (ZMod 2 × ZMod 14)))
    IsNeumaierWith G₂ 28 9 2 1 4 ∧ ¬ G₂.IsStronglyRegular := by
  let G₂ := rightCayley
    (zmod2x14CayleySet : Set (Multiplicative (ZMod 2 × ZMod 14)))
  have hN : IsNeumaierWith G₂ 28 9 2 1 4 :=
    isNeumaierWith_rightCayley_of_check (C := zmod2x14Clique) (by decide)
  refine ⟨hN, fun hSR ↦ ?_⟩
  obtain ⟨μ, hSRG⟩ := hN.isStronglyRegular_iff_exists_isSRGWith.mp hSR
  exact not_isSRGWith_twentyeight_nine_two hSRG

private def muTwoOrderedAdjCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  let M : Finset V := Finset.univ.filter fun w ↦
    ¬ G.Adj x w ∧ (G.neighborFinset x ∩ G.neighborFinset w).card = 2
  ((M ×ˢ M).filter fun p ↦ G.Adj p.1 p.2).card

private lemma iso_muTwoOrderedAdjCount_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (x : V) :
    muTwoOrderedAdjCount H (φ x) = muTwoOrderedAdjCount G x := by
  have hmem : ∀ w : V,
      (¬ H.Adj (φ x) (φ w) ∧ (H.neighborFinset (φ x) ∩ H.neighborFinset (φ w)).card = 2) ↔
      (¬ G.Adj x w ∧ (G.neighborFinset x ∩ G.neighborFinset w).card = 2) := fun w ↦ by
    rw [φ.map_adj_iff, H.card_neighborFinset_inter_eq_card_commonNeighbors,
      G.card_neighborFinset_inter_eq_card_commonNeighbors, φ.card_commonNeighbors_eq]
  dsimp only [muTwoOrderedAdjCount]
  refine (Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ heq ↦ Prod.ext (φ.injective (congrArg Prod.fst heq))
      (φ.injective (congrArg Prod.snd heq))) (fun q hq ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨⟨(hmem p.1).mpr hp.1.1, (hmem p.2).mpr hp.1.2⟩, φ.map_adj_iff.mpr hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    refine ⟨(φ.symm q.1, φ.symm q.2), ?_,
      Prod.ext (φ.apply_symm_apply q.1) (φ.apply_symm_apply q.2)⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    have hq1 : ¬ H.Adj (φ x) (φ (φ.symm q.1)) ∧
        (H.neighborFinset (φ x) ∩ H.neighborFinset (φ (φ.symm q.1))).card = 2 := by
      rw [φ.apply_symm_apply]; exact hq.1.1
    have hq2 : ¬ H.Adj (φ x) (φ (φ.symm q.2)) ∧
        (H.neighborFinset (φ x) ∩ H.neighborFinset (φ (φ.symm q.2))).card = 2 := by
      rw [φ.apply_symm_apply]; exact hq.1.2
    exact ⟨⟨(hmem _).mp hq1, (hmem _).mp hq2⟩,
      φ.map_adj_iff.mp (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hq.2)⟩

/-- The two `(28, 9, 2; 1, 4)` strictly Neumaier Cayley graphs over `ZMod 28` and
`ZMod 2 × ZMod 14` are not isomorphic: the set of non-neighbors at common-neighbor count `2`
around any vertex induces `9` edges (`18` ordered adjacent pairs) in the `ZMod 28` graph, versus
`6` edges (`12` ordered adjacent pairs) in the `ZMod 2 × ZMod 14` graph. -/
theorem not_iso_twentyEight_cayley :
    ¬ Nonempty
      (rightCayley
          (zmod28CayleySet : Set (Multiplicative (ZMod 28))) ≃g
        rightCayley
          (zmod2x14CayleySet : Set (Multiplicative (ZMod 2 × ZMod 14)))) := by
  rintro ⟨φ⟩
  let G₁ := rightCayley
    (zmod28CayleySet : Set (Multiplicative (ZMod 28)))
  let G₂ := rightCayley
    (zmod2x14CayleySet : Set (Multiplicative (ZMod 2 × ZMod 14)))
  have h1 : muTwoOrderedAdjCount G₁ 1 = 18 := by decide
  have h2_one : muTwoOrderedAdjCount G₂ 1 = 12 := by decide
  let τ := rightCayleyMulRightIso
    (zmod2x14CayleySet : Set (Multiplicative (ZMod 2 × ZMod 14))) (φ 1)
  have h2_phi : muTwoOrderedAdjCount G₂ (φ 1) = 12 := by
    have htr := iso_muTwoOrderedAdjCount_eq τ 1
    simp only [τ, rightCayleyMulRightIso_apply, one_mul] at htr
    exact htr.trans h2_one
  have heq := iso_muTwoOrderedAdjCount_eq φ 1
  dsimp only [G₁, G₂] at h1 h2_phi
  omega

end TwentyEightVertices

/-! ### 5. Strictly Neumaier and Strongly Regular Cayley Graphs on 16 Vertices -/

section SixteenVertices

/-- Connection set `{r 1, r 7, r 2, r 6, sr 0, sr 1, sr 3, sr 4, sr 6}` in `DihedralGroup 8`
realizing the smallest strictly Neumaier graph `(16, 9, 4; 2, 4)` as a Cayley graph over `D_{16}`.
-/
def dihedral8CayleySet : Finset (DihedralGroup 8) :=
  {.r 1, .r 7, .r 2, .r 6, .sr 0, .sr 1, .sr 3, .sr 4, .sr 6}

private def dihedral8Clique : Finset (DihedralGroup 8) :=
  {.r 0, .r 2, .sr 0, .sr 6}

/-- The Cayley graph of `DihedralGroup 8` (`D_{16}`) with connection set `dihedral8CayleySet` is a
strictly Neumaier graph with parameters `(16, 9, 4; 2, 4)` (non-neighbors `.r 4` and `.r 3` of `1`
have `4` and `6` common neighbors with `1`, respectively). -/
theorem witness_dihedral8_strict_neumaier :
    let G := rightCayley (dihedral8CayleySet : Set (DihedralGroup 8))
    IsNeumaierWith G 16 9 4 2 4 ∧ ¬ G.IsStronglyRegular := by
  let G := rightCayley (dihedral8CayleySet : Set (DihedralGroup 8))
  have hN : IsNeumaierWith G 16 9 4 2 4 :=
    isNeumaierWith_rightCayley_of_check (C := dihedral8Clique) (by decide)
  refine ⟨hN, fun hSR ↦ ?_⟩
  obtain ⟨μ, hSRG⟩ := hN.isStronglyRegular_iff_exists_isSRGWith.mp hSR
  have hne4 : (1 : DihedralGroup 8) ≠ .r 4 := by decide
  have hna4 : ¬ G.Adj 1 (.r 4) := by decide
  have hne3 : (1 : DihedralGroup 8) ≠ .r 3 := by decide
  have hna3 : ¬ G.Adj 1 (.r 3) := by decide
  have hμ4 := hSRG.of_not_adj hne4 hna4
  have hμ3 := hSRG.of_not_adj hne3 hna3
  rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors] at hμ4 hμ3
  have hc4 : (G.neighborFinset 1 ∩ G.neighborFinset (.r 4)).card = 4 := by decide
  have hc3 : (G.neighborFinset 1 ∩ G.neighborFinset (.r 3)).card = 6 := by decide
  omega

/-- Connection set `{(0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (5, 1), (6, 0), (6, 1), (7, 0)}` in
`Multiplicative (ZMod 8 × ZMod 2)` realizing the `(16, 9, 4; 2, 4)` strictly Neumaier graph as an
abelian Cayley graph over `Z_8 × Z_2`. -/
def zmod8x2CayleySet : Finset (Multiplicative (ZMod 8 × ZMod 2)) :=
  {Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0),
    Multiplicative.ofAdd (2, 1), Multiplicative.ofAdd (3, 1), Multiplicative.ofAdd (5, 1),
    Multiplicative.ofAdd (6, 0), Multiplicative.ofAdd (6, 1), Multiplicative.ofAdd (7, 0)}

/-- Explicit graph isomorphism between the `ZMod 8 × ZMod 2` and `DihedralGroup 8` right-Cayley
graphs on `16` vertices, mapping `(a, 0) ↦ r a` and `(a, 1) ↦ sr (6 + a)` (equivalently
`(a, 0) ↦ r (-a)` and `(a, 1) ↦ sr (6 - a)` via group inversion). -/
def zmod8x2IsoDihedral8 :
    rightCayley
        (zmod8x2CayleySet : Set (Multiplicative (ZMod 8 × ZMod 2))) ≃g
      rightCayley (dihedral8CayleySet : Set (DihedralGroup 8)) where
  toEquiv :=
    { toFun := fun g ↦
        if (Multiplicative.toAdd g).2 = 0 then .r (Multiplicative.toAdd g).1
        else .sr (6 + (Multiplicative.toAdd g).1)
      invFun := fun d ↦ match d with
        | .r i => Multiplicative.ofAdd (i, 0)
        | .sr i => Multiplicative.ofAdd (i - 6, 1)
      left_inv := fun g ↦ by revert g; decide
      right_inv := fun d ↦ by revert d; decide }
  map_rel_iff' {x y} := by revert x y; decide

/-- The Cayley graph of `Multiplicative (ZMod 8 × ZMod 2)` with connection set `zmod8x2CayleySet`
is isomorphic to the `DihedralGroup 8` Cayley graph and is therefore a strictly Neumaier graph with
parameters `(16, 9, 4; 2, 4)`. -/
theorem witness_zmod8x2_strict_neumaier :
    let G := rightCayley
      (zmod8x2CayleySet : Set (Multiplicative (ZMod 8 × ZMod 2)))
    IsNeumaierWith G 16 9 4 2 4 ∧ ¬ G.IsStronglyRegular := by
  obtain ⟨hN, hns⟩ := witness_dihedral8_strict_neumaier
  exact ⟨(iso_isNeumaierWith_iff zmod8x2IsoDihedral8).mpr hN,
    mt zmod8x2IsoDihedral8.isStronglyRegular_iff.mp hns⟩

/-- Connection set `{(a, b) | a ≠ 0 ∧ b ≠ 0}` in `Multiplicative (ZMod 4 × ZMod 4)` realizing the
complement `(H(2, 4))ᶜ` of the Hamming graph `uniformHammingGraph 2 4` as an abelian Cayley graph.
-/
def zmod4SqComplCayleySet : Finset (Multiplicative (ZMod 4 × ZMod 4)) :=
  Finset.univ.filter fun g ↦
    (Multiplicative.toAdd g).1 ≠ 0 ∧ (Multiplicative.toAdd g).2 ≠ 0

/-- Explicit graph isomorphism `(uniformHammingGraph 2 4)ᶜ ≃g Cay((ZMod 4)², {(a, b) | a, b ≠ 0})`
identifying a word `x : Fin 2 → Fin 4` with `((x 0 : ZMod 4), (x 1 : ZMod 4))`. -/
def hamming24ComplIsoZMod4SqCayley :
    (uniformHammingGraph 2 4)ᶜ ≃g
      rightCayley
        (zmod4SqComplCayleySet : Set (Multiplicative (ZMod 4 × ZMod 4))) where
  toEquiv :=
    { toFun := fun x ↦ Multiplicative.ofAdd (((x 0).val : ZMod 4), ((x 1).val : ZMod 4))
      invFun := fun g i ↦ match i with
        | 0 => ⟨(Multiplicative.toAdd g).1.val, ZMod.val_lt _⟩
        | 1 => ⟨(Multiplicative.toAdd g).2.val, ZMod.val_lt _⟩
      left_inv := fun x ↦ by revert x; decide
      right_inv := fun g ↦ by revert g; decide }
  map_rel_iff' {x y} := by revert x y; decide

/-- Diagonal clique `{fun _ ↦ a | a : Fin 4}` of size `4` in `(uniformHammingGraph 2 4)ᶜ`. -/
def hamming24DiagClique : Finset (Fin 2 → Fin 4) :=
  Finset.univ.image fun a : Fin 4 ↦ fun _ : Fin 2 ↦ a

/-- The complement `(uniformHammingGraph 2 4)ᶜ` of the Hamming graph `H(2, 4)` is a strongly
regular Neumaier graph with parameters `(16, 9, 4, 6; 2, 4)` (witnessed by the diagonal regular
`4`-clique `hamming24DiagClique`) and is isomorphic to the Cayley graph on
`Multiplicative (ZMod 4 × ZMod 4)` with connection set `zmod4SqComplCayleySet`. -/
theorem witness_hamming24_compl_srg_neumaier :
    let Hc := (uniformHammingGraph 2 4)ᶜ
    IsNeumaierWith Hc 16 9 4 2 4 ∧ Hc.IsSRGWith 16 9 4 6 ∧
      Hc.IsRegularCliqueWith hamming24DiagClique 4 2 ∧
      Nonempty (Hc ≃g rightCayley
        (zmod4SqComplCayleySet : Set (Multiplicative (ZMod 4 × ZMod 4)))) := by
  let Hc := (uniformHammingGraph 2 4)ᶜ
  let φ := hamming24ComplIsoZMod4SqCayley
  have h1 : (1 : Multiplicative (ZMod 4 × ZMod 4)) ∉ zmod4SqComplCayleySet := by decide
  have hS : ∀ x ∈ zmod4SqComplCayleySet, x⁻¹ ∈ zmod4SqComplCayleySet := by decide
  have hER : Hc.IsEdgeRegularWith 16 9 4 :=
    φ.isEdgeRegularWith_iff.mpr
      (isEdgeRegularWith_rightCayley_of_mem (by decide) (by decide) (by decide) h1 hS
        (by decide))
  have hSRG : Hc.IsSRGWith 16 9 4 6 :=
    hER.isSRGWith_iff.mpr fun x y hxy hna ↦ by
      rw [← Hc.card_neighborFinset_inter_eq_card_commonNeighbors]
      revert x y hxy hna; decide
  have hC : Hc.IsRegularCliqueWith hamming24DiagClique 4 2 :=
    ⟨⟨fun x hx y hy hne ↦ by revert x hx y hy hne; decide, by decide, by decide,
      fun x hx ↦ by revert x hx; decide⟩, by decide⟩
  exact ⟨⟨hSRG.ne_top (by decide), hER, ⟨hamming24DiagClique, hC⟩⟩, hSRG, hC, ⟨φ⟩⟩

end SixteenVertices

end Papers.arxiv_2308_11572
