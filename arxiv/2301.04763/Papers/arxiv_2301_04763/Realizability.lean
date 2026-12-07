module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Akane Kanno, Ryota
   Ueji, "Behaviors of pairs of dimensions and depths of edge ideals", arXiv:2301.04763,
   https://arxiv.org/abs/2301.04763, DOI: https://doi.org/10.1080/00927872.2023.2186698.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.Bouquet
public import Papers.arxiv_2301_04763.Defs

import Papers.arxiv_2301_04763.LargeIndep

/-!
# Realizability of $C^*(n)$ by Connected Chordal Graphs (`arXiv:2301.04763v2`, Section 4.1)

This module formalizes Section 4.1 of Akihiro Higashitani, Akane Kanno, and Ryota Ueji,
*Behaviors of pairs of dimensions and depths of edge ideals* (`arXiv:2301.04763v2`), proving the
inclusion $C^*(n) \subseteq \mathrm{Graph}_{\mathrm{depth},\dim}^{\mathrm{chordal}}(n)$ for all
$n$ by decomposing $(a, b) \in C^*(n)$ into two regimes:

1. **Low-sum regime $a + b \le n$ (`lowSumChordalGraph`, Proposition 4.1)**:
   For integers $1 \le a \le b \le n - 1$ with $a + b \le n$, the split graph on
   $U \sqcup W$ ($|U| = n - b$, $|W| = b$) with clique $U$, matching edges $\{u_i, w_i\}$ for
   $0 \le i < a - 1$, and complete bipartite join $\{u_j, w_k\}$ for $a - 1 \le j < n - b$,
   $a - 1 \le k < b$ is connected and chordal with $\dim = b$, $\mathrm{pdim} = n - a$, and
   $\mathrm{depth} = a$.
2. **High-sum regime $a + b > n$ (`hkkmvGraph`, after Hibi–Kanno–Kimura–Matsuda–Van Tuyl)**:
   For $m = n - b \ge 1$, $q = b - a + 1 \ge 2$, and positive leaf counts $s_0, \dots, s_{m-1}$
   summing to $b$ with maximum $q$, attaching $s_i$ pendant leaves to the $i$-th vertex of an
   $m$-clique yields a connected chordal split graph on $n$ vertices with $\dim = b$,
   $\mathrm{pdim} = m - 1 + q = n - a$, and $\mathrm{depth} = a$.

## Main declarations

- `lowSumChordalGraph`, `lowSumChordalGraph_adj_inl_inl`, `lowSumChordalGraph_adj_inl_inr`,
  `lowSumChordalGraph_adj_inr_inl`, `lowSumChordalGraph_adj_inr_inr`,
  `connected_lowSumChordalGraph`, `isChordal_lowSumChordalGraph`, `indepNum_lowSumChordalGraph`,
  `edgeRingProjDim_lowSumChordalGraph`, `edgeRingDepth_lowSumChordalGraph`,
  `mem_chordalGraphDepthDim_of_add_le`
- `hkkmvGraph`, `hkkmvGraph_adj_inl_inl`, `hkkmvGraph_adj_inl_inr`, `hkkmvGraph_adj_inr_inl`,
  `hkkmvGraph_adj_inr_inr`, `connected_hkkmvGraph`, `isChordal_hkkmvGraph`, `indepNum_hkkmvGraph`,
  `edgeRingProjDim_hkkmvGraph`, `edgeRingDepth_hkkmvGraph`,
  `mem_chordalGraphDepthDim_of_mem_cStar_of_lt_add`
- `cStar_subset_chordalGraphDepthDim`

## Source correspondence

- Source document: `main.tex` (`arXiv:2301.04763v2`).
- Section 4.1 (`The inclusion C^*(n) \subset \gddcc(n)`, lines 690–740):
  - Case (i) $a + b > n$ (lines 700, 704–706, citing `\cite[Construction 2.5, Theorem 2.8]{HKKMV}`):
    `hkkmvGraph`, `connected_hkkmvGraph`, `isChordal_hkkmvGraph`, `indepNum_hkkmvGraph`,
    `edgeRingProjDim_hkkmvGraph`, `edgeRingDepth_hkkmvGraph`,
    `mem_chordalGraphDepthDim_of_mem_cStar_of_lt_add`.
  - Case (ii) $a + b \le n$ (Proposition 4.1, lines 701, 708–740):
    `lowSumChordalGraph`, `connected_lowSumChordalGraph`, `isChordal_lowSumChordalGraph`,
    `indepNum_lowSumChordalGraph`, `edgeRingProjDim_lowSumChordalGraph`,
    `edgeRingDepth_lowSumChordalGraph`, `mem_chordalGraphDepthDim_of_add_le`.
  - Combined inclusion: `cStar_subset_chordalGraphDepthDim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04763

open SimpleGraph

/-! ### 1. Transport Helper to `SimpleGraph (Fin n)` -/

section EquivalenceTransport

private lemma mem_chordalGraphDepthDim_of_equiv {k : Type*} [Field k] {n : ℕ}
    {V : Type*} (e : V ≃ Fin n) (G : SimpleGraph V)
    (hconn : G.Connected) (hch : G.IsChordal) :
    ((G.edgeRingDepth k : ℤ), (G.edgeRingDim k : ℤ)) ∈ chordalGraphDepthDim k n := by
  have : Finite V := Finite.of_equiv (Fin n) e.symm
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [G'] }
  rw [mem_chordalGraphDepthDim_iff_edgeRing]
  refine ⟨G', iso.connected_iff.mp hconn, iso.isChordal_iff.mp hch, ?_⟩
  rw [iso.edgeRingDepth_eq k, iso.edgeRingDim_eq k]

end EquivalenceTransport

/-! ### 2. Low-Sum Construction for `a + b ≤ n` (Proposition 4.1) -/

section LowSumConstruction

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    Fintype.card {x : α // x ≠ x₀} = Fintype.card α - 1 := by
  have h := Fintype.card_subtype_compl (fun x : α ↦ x = x₀)
  simp only [Fintype.card_unique] at h
  exact h

/-- Explicit chordal split graph on `Fin (n - b) ⊕ Fin b` realizing `(a, b)` when
`1 ≤ a ≤ b ≤ n - 1` and `a + b ≤ n`: `Fin (n - b)` forms a clique `U`, `Fin b` forms an
independent set `W`, `{u_i, w_i}` is an edge for `i < a - 1`, and `{u_j, w_k}` is an edge for
`a - 1 ≤ j` and `a - 1 ≤ k`. -/
def lowSumChordalGraph (n a b : ℕ) : SimpleGraph (Fin (n - b) ⊕ Fin b) where
  Adj
    | .inl j₁, .inl j₂ => j₁ ≠ j₂
    | .inl j, .inr k => (j.val = k.val ∧ j.val < a - 1) ∨ (a - 1 ≤ j.val ∧ a - 1 ≤ k.val)
    | .inr k, .inl j => (j.val = k.val ∧ j.val < a - 1) ∨ (a - 1 ≤ j.val ∧ a - 1 ≤ k.val)
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ match x, y, h with
    | .inl _, .inl _, h => h.symm
    | .inl _, .inr _, h => h
    | .inr _, .inl _, h => h
    | .inr _, .inr _, h => h.elim⟩
  loopless := ⟨fun x h ↦ match x, h with
    | .inl _, h => h rfl
    | .inr _, h => h⟩

/-- Adjacency between clique vertices of `lowSumChordalGraph`. -/
@[simp]
lemma lowSumChordalGraph_adj_inl_inl (n a b : ℕ) (j₁ j₂ : Fin (n - b)) :
    (lowSumChordalGraph n a b).Adj (.inl j₁) (.inl j₂) ↔ j₁ ≠ j₂ :=
  Iff.rfl

/-- Adjacency from a clique vertex to an independent-set vertex of `lowSumChordalGraph`. -/
@[simp]
lemma lowSumChordalGraph_adj_inl_inr (n a b : ℕ) (j : Fin (n - b)) (k : Fin b) :
    (lowSumChordalGraph n a b).Adj (.inl j) (.inr k) ↔
      (j.val = k.val ∧ j.val < a - 1) ∨ (a - 1 ≤ j.val ∧ a - 1 ≤ k.val) :=
  Iff.rfl

/-- Adjacency from an independent-set vertex to a clique vertex of `lowSumChordalGraph`. -/
@[simp]
lemma lowSumChordalGraph_adj_inr_inl (n a b : ℕ) (k : Fin b) (j : Fin (n - b)) :
    (lowSumChordalGraph n a b).Adj (.inr k) (.inl j) ↔
      (j.val = k.val ∧ j.val < a - 1) ∨ (a - 1 ≤ j.val ∧ a - 1 ≤ k.val) :=
  Iff.rfl

/-- Non-adjacency between independent-set vertices of `lowSumChordalGraph`. -/
@[simp]
lemma lowSumChordalGraph_adj_inr_inr (n a b : ℕ) (k₁ k₂ : Fin b) :
    ¬ (lowSumChordalGraph n a b).Adj (.inr k₁) (.inr k₂) :=
  id

/-- `lowSumChordalGraph n a b` is connected whenever `1 ≤ a` and `a + b ≤ n`. -/
theorem connected_lowSumChordalGraph {n a b : ℕ} (ha : 1 ≤ a) (hsum : a + b ≤ n) :
    (lowSumChordalGraph n a b).Connected := by
  let G := lowSumChordalGraph n a b
  let u₀ : Fin (n - b) := ⟨0, by omega⟩
  have hreach_inl : ∀ j : Fin (n - b), G.Reachable (.inl u₀) (.inl j) := fun j ↦ by
    by_cases hju : u₀ = j
    · subst hju; exact Reachable.refl _
    · exact Adj.reachable hju
  refine connected_iff _ |>.mpr ⟨fun x y ↦ ?_, ⟨.inl u₀⟩⟩
  have hfrom : ∀ z : Fin (n - b) ⊕ Fin b, G.Reachable (.inl u₀) z := by
    rintro (j | k)
    · exact hreach_inl j
    · by_cases hk : k.val < a - 1
      · let j : Fin (n - b) := ⟨k.val, by omega⟩
        have hadj : G.Adj (.inl j) (.inr k) := Or.inl ⟨rfl, hk⟩
        exact (hreach_inl j).trans hadj.reachable
      · let j : Fin (n - b) := ⟨a - 1, by omega⟩
        have hadj : G.Adj (.inl j) (.inr k) := Or.inr ⟨le_rfl, by omega⟩
        exact (hreach_inl j).trans hadj.reachable
  exact (hfrom x).symm.trans (hfrom y)

private def lowSumPeo (n b : ℕ) :
    Fin (Fintype.card (Fin (n - b) ⊕ Fin b)) ≃ Fin (n - b) ⊕ Fin b :=
  (finCongr (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm])).trans
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin b) (Fin (n - b))))

private lemma lowSumPeo_is_inl_of_lt {n b : ℕ}
    {i j : Fin (Fintype.card (Fin (n - b) ⊕ Fin b))} (hij : i < j) {u : Fin (n - b)}
    (hi : lowSumPeo n b i = .inl u) :
    ∃ v : Fin (n - b), lowSumPeo n b j = .inl v := by
  let hcard : Fintype.card (Fin (n - b) ⊕ Fin b) = b + (n - b) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm]
  let c := finCongr hcard
  cases hj : lowSumPeo n b j with
  | inl v => exact ⟨v, rfl⟩
  | inr w =>
    exfalso
    have h1 : finSumFinEquiv.symm (c i) = .inr u := by
      have hi' : Equiv.sumComm (Fin b) (Fin (n - b)) (finSumFinEquiv.symm (c i)) = .inl u := hi
      cases hs1 : finSumFinEquiv.symm (c i) with
      | inl x => simp [hs1] at hi'
      | inr y =>
        simp only [hs1] at hi'
        cases hi'
        rfl
    have h2 : finSumFinEquiv.symm (c j) = .inl w := by
      have hj' : Equiv.sumComm (Fin b) (Fin (n - b)) (finSumFinEquiv.symm (c j)) = .inr w := hj
      cases hs2 : finSumFinEquiv.symm (c j) with
      | inl x =>
        simp only [hs2] at hj'
        cases hj'
        rfl
      | inr y => simp [hs2] at hj'
    have hci : c i = Fin.natAdd b u := by
      have := congrArg finSumFinEquiv h1
      simpa using this
    have hcj : c j = Fin.castAdd (n - b) w := by
      have := congrArg finSumFinEquiv h2
      simpa using this
    have hval_i : i.val = b + u.val := by simpa [c] using congrArg Fin.val hci
    have hval_j : j.val = w.val := by simpa [c] using congrArg Fin.val hcj
    have hlt : j.val < b := hval_j ▸ w.isLt
    have hlt_ij : i.val < j.val := hij
    omega

/-- `lowSumChordalGraph n a b` is chordal (ordered by `W` followed by the clique `U`). -/
theorem isChordal_lowSumChordalGraph (n a b : ℕ) :
    (lowSumChordalGraph n a b).IsChordal := by
  refine isChordal_iff_exists_isPerfectElimination.mpr ⟨lowSumPeo n b, ?_⟩
  rw [isPerfectElimination_iff]
  intro i j k hij hik hjk hadj_j hadj_k
  have hne : lowSumPeo n b j ≠ lowSumPeo n b k := (lowSumPeo n b).injective.ne hjk
  cases hi : lowSumPeo n b i with
  | inl u =>
    obtain ⟨v, hj⟩ := lowSumPeo_is_inl_of_lt hij hi
    obtain ⟨w, hk⟩ := lowSumPeo_is_inl_of_lt hik hi
    rw [hj, hk] at hne ⊢
    exact fun hvw ↦ hne (congrArg Sum.inl hvw)
  | inr w =>
    rw [hi] at hadj_j hadj_k
    cases hj : lowSumPeo n b j <;> rw [hj] at hadj_j
    · cases hk : lowSumPeo n b k <;> rw [hk] at hadj_k
      · rw [hj, hk] at hne
        exact fun hvw ↦ hne (congrArg Sum.inl hvw)
      · exact hadj_k.elim
    · exact hadj_j.elim

/-- `lowSumChordalGraph n a b` has independence number `b` whenever `1 ≤ a ≤ b` and `a + b ≤ n`. -/
theorem indepNum_lowSumChordalGraph {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ n) :
    (lowSumChordalGraph n a b).indepNum = b := by
  let G := lowSumChordalGraph n a b
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_cases hex : ∃ j : Fin (n - b), Sum.inl j ∈ s
    · obtain ⟨j₀, hj₀⟩ := hex
      let k₀ : Fin b := if h : j₀.val < a - 1 then ⟨j₀.val, by omega⟩ else ⟨a - 1, by omega⟩
      have hadj₀ : G.Adj (.inl j₀) (.inr k₀) := by
        dsimp only [G, lowSumChordalGraph, k₀]
        split_ifs with hlt
        · exact Or.inl ⟨rfl, hlt⟩
        · exact Or.inr ⟨by omega, le_rfl⟩
      let f : ↥(s.erase (.inl j₀)) → {k : Fin b // k ≠ k₀} := fun x ↦
        match hx : x.1 with
        | .inl j =>
          False.elim <| by
            have hxs : Sum.inl j ∈ s := (Finset.mem_erase.mp (hx ▸ x.2)).2
            have hne : j ≠ j₀ := fun h ↦ (Finset.mem_erase.mp (hx ▸ x.2)).1 (congrArg Sum.inl h)
            exact hs.isIndepSet hxs hj₀ (fun h ↦ hne (Sum.inl_injective h)) hne
        | .inr k =>
          ⟨k, fun hk_eq ↦ by
            have hxs : Sum.inr k ∈ s := (Finset.mem_erase.mp (hx ▸ x.2)).2
            exact hs.isIndepSet hj₀ hxs (by simp) (hk_eq ▸ hadj₀)⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
        cases x₁ with
        | inl j =>
          exfalso
          have hxs : Sum.inl j ∈ s := (Finset.mem_erase.mp hx₁).2
          have hne : j ≠ j₀ := fun h ↦ (Finset.mem_erase.mp hx₁).1 (congrArg Sum.inl h)
          exact hs.isIndepSet hxs hj₀ (fun h ↦ hne (Sum.inl_injective h)) hne
        | inr k₁ =>
          cases x₂ with
          | inl j =>
            exfalso
            have hxs : Sum.inl j ∈ s := (Finset.mem_erase.mp hx₂).2
            have hne : j ≠ j₀ := fun h ↦ (Finset.mem_erase.mp hx₂).1 (congrArg Sum.inl h)
            exact hs.isIndepSet hxs hj₀ (fun h ↦ hne (Sum.inl_injective h)) hne
          | inr k₂ =>
            have hk12 : k₁ = k₂ := congrArg Subtype.val hfeq
            exact Subtype.ext (congrArg Sum.inr hk12)
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, Finset.card_erase_of_mem hj₀, card_subtype_ne k₀,
        Fintype.card_fin] at hcard_le
      omega
    · push Not at hex
      let f : ↥s → Fin b := fun x ↦
        match hx : x.1 with
        | .inl j => False.elim (hex j (hx ▸ x.2))
        | .inr k => k
      have hf_inj : Function.Injective f := by
        rintro ⟨j | k₁, hx₁⟩ ⟨j' | k₂, hx₂⟩ hfeq
        · exact (hex j hx₁).elim
        · exact (hex j hx₁).elim
        · exact (hex j' hx₂).elim
        · exact Subtype.ext (congrArg Sum.inr hfeq)
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      simpa using hcard_le
  · let W : Finset (Fin (n - b) ⊕ Fin b) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hW_ind : G.IsIndepSet (W : Set (Fin (n - b) ⊕ Fin b)) := by
      rintro _ h1 _ h2 _ hadj
      obtain ⟨k₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h1)
      obtain ⟨k₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h2)
      exact hadj
    have hW_card : W.card = b := by simp [W]
    calc b = W.card := hW_card.symm
      _ ≤ G.indepNum := hW_ind.card_le_indepNum

/-- Over any field `k`, `lowSumChordalGraph n a b` has projective dimension `n - a` whenever
`1 ≤ a ≤ b` and `a + b ≤ n`. -/
theorem edgeRingProjDim_lowSumChordalGraph (k : Type*) [Field k] {n a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hsum : a + b ≤ n) :
    (lowSumChordalGraph n a b).edgeRingProjDim k = n - a := by
  let G := lowSumChordalGraph n a b
  let U : Set (Fin (n - b) ⊕ Fin b) := Set.range Sum.inl
  refine le_antisymm ?_ ?_
  · rw [(isChordal_lowSumChordalGraph n a b).edgeRingProjDim_eq_sSup_ncard_isMinimalVertexCover k]
    refine csSup_le ⟨U.ncard, ⟨U, ?_, rfl⟩⟩ ?_
    · refine isMinimalVertexCover_iff.mpr ⟨?_, ?_⟩
      · rintro (j₁ | k₁) (j₂ | k₂) hadj
        · exact Or.inl ⟨j₁, rfl⟩
        · exact Or.inl ⟨j₁, rfl⟩
        · exact Or.inr ⟨j₂, rfl⟩
        · exact hadj.elim
      · rintro D hD hDU _ ⟨j, rfl⟩
        let k₀ : Fin b := if h : j.val < a - 1 then ⟨j.val, by omega⟩ else ⟨a - 1, by omega⟩
        have hadj₀ : G.Adj (.inl j) (.inr k₀) := by
          dsimp only [G, lowSumChordalGraph, k₀]
          split_ifs with hlt
          · exact Or.inl ⟨rfl, hlt⟩
          · exact Or.inr ⟨by omega, le_rfl⟩
        rcases hD hadj₀ with hjD | hkD
        · exact hjD
        · rcases hDU hkD with ⟨j', hj'⟩
          exact absurd hj' (by simp)
    · rintro _ ⟨C, hC, rfl⟩
      by_cases hUC : U ⊆ C
      · have hCU : C ⊆ U := (isMinimalVertexCover_iff.mp hC).2
          (by rintro (j₁ | k₁) (j₂ | k₂) hadj
              · exact Or.inl ⟨j₁, rfl⟩
              · exact Or.inl ⟨j₁, rfl⟩
              · exact Or.inr ⟨j₂, rfl⟩
              · exact hadj.elim) hUC
        have hEq : C = U := Set.Subset.antisymm hCU hUC
        rw [hEq, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
        omega
      · obtain ⟨_, ⟨j₀, rfl⟩, hj₀C⟩ := Set.not_subset.mp hUC
        have hU_other : ∀ j : Fin (n - b), j ≠ j₀ → Sum.inl j ∈ C := fun j hne ↦
          (hC.isVertexCover (by exact hne : G.Adj (.inl j) (.inl j₀))).resolve_right hj₀C
        have hne_card : {j : Fin (n - b) | j ≠ j₀}.ncard = n - b - 1 := by
          have hcompl : {j : Fin (n - b) | j ≠ j₀}ᶜ = {j₀} := by ext j; simp
          have hsum_c := Set.ncard_add_ncard_compl {j : Fin (n - b) | j ≠ j₀}
          rw [hcompl, Set.ncard_singleton, Nat.card_fin] at hsum_c
          omega
        by_cases hj₀_lt : j₀.val < a - 1
        · let k₀ : Fin b := ⟨j₀.val, by omega⟩
          have hadj₀ : G.Adj (.inl j₀) (.inr k₀) := Or.inl ⟨rfl, hj₀_lt⟩
          have hk₀C : Sum.inr k₀ ∈ C := (hC.isVertexCover hadj₀).resolve_left hj₀C
          let C₁ : Set (Fin (n - b) ⊕ Fin b) := insert (.inr k₀) (Sum.inl '' {j | j ≠ j₀})
          have hC₁_cov : G.IsVertexCover C₁ := by
            rintro (j₁ | k₁) (j₂ | k₂) hadj
            · by_cases hj₁ : j₁ = j₀
              · rw [hj₁] at hadj; exact Or.inr (Or.inr ⟨j₂, hadj.symm, rfl⟩)
              · exact Or.inl (Or.inr ⟨j₁, hj₁, rfl⟩)
            · by_cases hj₁ : j₁ = j₀
              · rw [hj₁] at hadj
                rcases hadj with ⟨hjk, _⟩ | ⟨hge, _⟩
                · have hk_eq : k₂ = k₀ := Fin.ext hjk.symm
                  exact Or.inr (hk_eq ▸ Set.mem_insert _ _)
                · omega
              · exact Or.inl (Or.inr ⟨j₁, hj₁, rfl⟩)
            · by_cases hj₂ : j₂ = j₀
              · rw [hj₂] at hadj
                rcases hadj with ⟨hjk, _⟩ | ⟨hge, _⟩
                · have hk_eq : k₁ = k₀ := Fin.ext hjk.symm
                  exact Or.inl (hk_eq ▸ Set.mem_insert _ _)
                · omega
              · exact Or.inr (Or.inr ⟨j₂, hj₂, rfl⟩)
            · exact hadj.elim
          have hC₁_sub : C₁ ⊆ C := by
            rintro x (rfl | ⟨j, hjne, rfl⟩)
            · exact hk₀C
            · exact hU_other j hjne
          have hC_sub : C ⊆ C₁ := (isMinimalVertexCover_iff.mp hC).2 hC₁_cov hC₁_sub
          have hnot : (Sum.inr k₀ : Fin (n - b) ⊕ Fin b) ∉ Sum.inl '' {j | j ≠ j₀} := by
            rintro ⟨j, -, hj⟩; exact absurd hj (by simp)
          have hcard₁ : C₁.ncard = n - b := by
            rw [Set.ncard_insert_of_notMem hnot,
              Set.ncard_image_of_injective _ Sum.inl_injective, hne_card]
            omega
          exact (Set.ncard_le_ncard hC_sub).trans (by omega)
        · have hk_all : ∀ k : Fin b, a - 1 ≤ k.val → Sum.inr k ∈ C := fun k hk ↦ by
            have hadj : G.Adj (.inl j₀) (.inr k) := Or.inr ⟨by omega, hk⟩
            exact (hC.isVertexCover hadj).resolve_left hj₀C
          let C₂ : Set (Fin (n - b) ⊕ Fin b) :=
            (Sum.inl '' {j : Fin (n - b) | j ≠ j₀}) ∪ (Sum.inr '' {k : Fin b | a - 1 ≤ k.val})
          have hC₂_cov : G.IsVertexCover C₂ := by
            rintro (j₁ | k₁) (j₂ | k₂) hadj
            · by_cases hj₁ : j₁ = j₀
              · rw [hj₁] at hadj; exact Or.inr (Or.inl ⟨j₂, hadj.symm, rfl⟩)
              · exact Or.inl (Or.inl ⟨j₁, hj₁, rfl⟩)
            · by_cases hj₁ : j₁ = j₀
              · rw [hj₁] at hadj
                rcases hadj with ⟨_, hlt⟩ | ⟨_, hk⟩
                · omega
                · exact Or.inr (Or.inr ⟨k₂, hk, rfl⟩)
              · exact Or.inl (Or.inl ⟨j₁, hj₁, rfl⟩)
            · by_cases hj₂ : j₂ = j₀
              · rw [hj₂] at hadj
                rcases hadj with ⟨_, hlt⟩ | ⟨_, hk⟩
                · omega
                · exact Or.inl (Or.inr ⟨k₁, hk, rfl⟩)
              · exact Or.inr (Or.inl ⟨j₂, hj₂, rfl⟩)
            · exact hadj.elim
          have hC₂_sub : C₂ ⊆ C := by
            rintro x (⟨j, hjne, rfl⟩ | ⟨k, hk, rfl⟩)
            · exact hU_other j hjne
            · exact hk_all k hk
          have hC_sub : C ⊆ C₂ := (isMinimalVertexCover_iff.mp hC).2 hC₂_cov hC₂_sub
          have hdisj : Disjoint (Sum.inl '' {j : Fin (n - b) | j ≠ j₀})
              (Sum.inr '' {k : Fin b | a - 1 ≤ k.val}) :=
            Set.disjoint_left.mpr fun _ ⟨_, _, hx1⟩ ⟨_, _, hx2⟩ ↦ by cases hx1.trans hx2.symm
          have hW_tail : {k : Fin b | a - 1 ≤ k.val}.ncard = b - (a - 1) := by
            have hcompl : {k : Fin b | a - 1 ≤ k.val}ᶜ = {k : Fin b | k.val < a - 1} := by
              ext k; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
            have hsum_c := Set.ncard_add_ncard_compl {k : Fin b | a - 1 ≤ k.val}
            rw [hcompl, Nat.card_fin] at hsum_c
            have hlt_card : {k : Fin b | k.val < a - 1}.ncard = a - 1 := by
              let f : Fin (a - 1) → ↥{k : Fin b | k.val < a - 1} :=
                fun r ↦ ⟨⟨r.val, by omega⟩, r.isLt⟩
              have hbij : Function.Bijective f :=
                ⟨fun _ _ h ↦ Fin.ext (congrArg (fun x ↦ x.1.val) h),
                 fun ⟨k, hk⟩ ↦ ⟨⟨k.val, hk⟩, Subtype.ext (Fin.ext rfl)⟩⟩
              rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hbij).symm,
                Nat.card_fin]
            omega
          have hcard₂ : C₂.ncard = n - a := by
            rw [Set.ncard_union_eq hdisj,
              Set.ncard_image_of_injective _ Sum.inl_injective,
              Set.ncard_image_of_injective _ Sum.inr_injective,
              hne_card, hW_tail]
            omega
          exact (Set.ncard_le_ncard hC_sub).trans hcard₂.le
  · let j₀ : Fin (n - b) := ⟨a - 1, by omega⟩
    have hj₀_val : j₀.val = a - 1 := rfl
    let C₀ : Set (Fin (n - b) ⊕ Fin b) :=
      (Sum.inl '' {j : Fin (n - b) | j ≠ j₀}) ∪ (Sum.inr '' {k : Fin b | a - 1 ≤ k.val})
    have hC₀_cov : G.IsVertexCover C₀ := by
      rintro (j₁ | k₁) (j₂ | k₂) hadj
      · by_cases hj₁ : j₁ = j₀
        · rw [hj₁] at hadj; exact Or.inr (Or.inl ⟨j₂, hadj.symm, rfl⟩)
        · exact Or.inl (Or.inl ⟨j₁, hj₁, rfl⟩)
      · by_cases hj₁ : j₁ = j₀
        · rw [hj₁] at hadj
          rcases hadj with ⟨_, hlt⟩ | ⟨_, hk⟩
          · omega
          · exact Or.inr (Or.inr ⟨k₂, hk, rfl⟩)
        · exact Or.inl (Or.inl ⟨j₁, hj₁, rfl⟩)
      · by_cases hj₂ : j₂ = j₀
        · rw [hj₂] at hadj
          rcases hadj with ⟨_, hlt⟩ | ⟨_, hk⟩
          · omega
          · exact Or.inl (Or.inr ⟨k₁, hk, rfl⟩)
        · exact Or.inr (Or.inl ⟨j₂, hj₂, rfl⟩)
      · exact hadj.elim
    have hC₀_min : G.IsMinimalVertexCover C₀ := isMinimalVertexCover_iff.mpr
      ⟨hC₀_cov, fun D hD hDC x hx ↦ by
        rcases hx with ⟨j, hjne, rfl⟩ | ⟨k, hk, rfl⟩
        · exact (hD (by exact hjne : G.Adj (.inl j) (.inl j₀))).resolve_right fun hj₀D ↦
            (hDC hj₀D).elim (fun ⟨_, hne, heq⟩ ↦ hne (Sum.inl_injective heq))
              (fun ⟨_, _, heq⟩ ↦ by cases heq)
        · have hadj : G.Adj (.inl j₀) (.inr k) := Or.inr ⟨le_rfl, hk⟩
          exact (hD hadj).resolve_left fun hj₀D ↦
            (hDC hj₀D).elim (fun ⟨_, hne, heq⟩ ↦ hne (Sum.inl_injective heq))
              (fun ⟨_, _, heq⟩ ↦ by cases heq)⟩
    have hdisj : Disjoint (Sum.inl '' {j : Fin (n - b) | j ≠ j₀})
        (Sum.inr '' {k : Fin b | a - 1 ≤ k.val}) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, hx1⟩ ⟨_, _, hx2⟩ ↦ by cases hx1.trans hx2.symm
    have hne_card : {j : Fin (n - b) | j ≠ j₀}.ncard = n - b - 1 := by
      have hcompl : {j : Fin (n - b) | j ≠ j₀}ᶜ = {j₀} := by ext j; simp
      have hsum_c := Set.ncard_add_ncard_compl {j : Fin (n - b) | j ≠ j₀}
      rw [hcompl, Set.ncard_singleton, Nat.card_fin] at hsum_c
      omega
    have hW_tail : {k : Fin b | a - 1 ≤ k.val}.ncard = b - (a - 1) := by
      have hcompl : {k : Fin b | a - 1 ≤ k.val}ᶜ = {k : Fin b | k.val < a - 1} := by
        ext k; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      have hsum_c := Set.ncard_add_ncard_compl {k : Fin b | a - 1 ≤ k.val}
      rw [hcompl, Nat.card_fin] at hsum_c
      have hlt_card : {k : Fin b | k.val < a - 1}.ncard = a - 1 := by
        let f : Fin (a - 1) → ↥{k : Fin b | k.val < a - 1} :=
          fun r ↦ ⟨⟨r.val, by omega⟩, r.isLt⟩
        have hbij : Function.Bijective f :=
          ⟨fun _ _ h ↦ Fin.ext (congrArg (fun x ↦ x.1.val) h),
           fun ⟨k, hk⟩ ↦ ⟨⟨k.val, hk⟩, Subtype.ext (Fin.ext rfl)⟩⟩
        rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_fin]
      omega
    have hcard₀ : C₀.ncard = n - a := by
      rw [Set.ncard_union_eq hdisj,
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective,
        hne_card, hW_tail]
      omega
    exact hcard₀ ▸ ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hC₀_min

/-- Over any field `k`, `lowSumChordalGraph n a b` has edge-ring depth `a` whenever `1 ≤ a ≤ b`
and `a + b ≤ n`. -/
theorem edgeRingDepth_lowSumChordalGraph (k : Type*) [Field k] {n a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hsum : a + b ≤ n) :
    (lowSumChordalGraph n a b).edgeRingDepth k = a := by
  have hab_eq := (lowSumChordalGraph n a b).edgeRingProjDim_add_edgeRingDepth_eq_card k
  rw [edgeRingProjDim_lowSumChordalGraph k ha hab hsum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at hab_eq
  omega

/-- **Proposition 4.1 (`arXiv:2301.04763v2`, Section 4.1)**: for integers `1 ≤ a ≤ b ≤ n - 1`
satisfying `a + b ≤ n`, `(a, b) ∈ chordalGraphDepthDim k n`. -/
theorem mem_chordalGraphDepthDim_of_add_le (k : Type*) [Field k] {n : ℕ} {a b : ℤ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ (n : ℤ) - 1) (hsum : a + b ≤ (n : ℤ)) :
    (a, b) ∈ chordalGraphDepthDim k n := by
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  have ha' : 1 ≤ a := by omega
  have hab' : a ≤ b := by omega
  have hb' : b ≤ n - 1 := by omega
  have hsum' : a + b ≤ n := by omega
  let e : (Fin (n - b) ⊕ Fin b) ≃ Fin n :=
    (Fintype.equivFin (Fin (n - b) ⊕ Fin b)).trans
      (finCongr (by simp [Fintype.card_sum]; omega))
  have hmem := mem_chordalGraphDepthDim_of_equiv (k := k) e (lowSumChordalGraph n a b)
    (connected_lowSumChordalGraph ha' hsum') (isChordal_lowSumChordalGraph n a b)
  rw [edgeRingDepth_lowSumChordalGraph k ha' hab' hsum',
    edgeRingDim_eq_indepNum, indepNum_lowSumChordalGraph ha' hab' hsum'] at hmem
  exact hmem

end LowSumConstruction

/-! ### 3. High-Sum Construction for `a + b > n` (`hkkmvGraph`, Section 4.1(i)) -/

section HighSumConstruction

/-- The Hibi–Kanno–Kimura–Matsuda–Van Tuyl graph `G(m; s_0, ..., s_{m-1})` on
`Fin m ⊕ Σ i : Fin m, Fin (s i)`, consisting of a central `m`-clique `Fin m` with `s i` pendant
leaves attached to the `i`-th clique vertex. -/
def hkkmvGraph {m : ℕ} (s : Fin m → ℕ) : SimpleGraph (Fin m ⊕ Σ i : Fin m, Fin (s i)) where
  Adj
    | .inl i₁, .inl i₂ => i₁ ≠ i₂
    | .inl i, .inr ⟨j, _⟩ => i = j
    | .inr ⟨j, _⟩, .inl i => i = j
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ match x, y, h with
    | .inl _, .inl _, h => h.symm
    | .inl _, .inr ⟨_, _⟩, h => h
    | .inr ⟨_, _⟩, .inl _, h => h
    | .inr _, .inr _, h => h.elim⟩
  loopless := ⟨fun x h ↦ match x, h with
    | .inl _, h => h rfl
    | .inr _, h => h⟩

/-- Adjacency between clique vertices of `hkkmvGraph`. -/
@[simp]
lemma hkkmvGraph_adj_inl_inl {m : ℕ} (s : Fin m → ℕ) (i₁ i₂ : Fin m) :
    (hkkmvGraph s).Adj (.inl i₁) (.inl i₂) ↔ i₁ ≠ i₂ :=
  Iff.rfl

/-- Adjacency from a clique vertex to a pendant leaf of `hkkmvGraph`. -/
@[simp]
lemma hkkmvGraph_adj_inl_inr {m : ℕ} (s : Fin m → ℕ) (i : Fin m) (w : Σ j : Fin m, Fin (s j)) :
    (hkkmvGraph s).Adj (.inl i) (.inr w) ↔ i = w.1 :=
  Iff.rfl

/-- Adjacency from a pendant leaf to a clique vertex of `hkkmvGraph`. -/
@[simp]
lemma hkkmvGraph_adj_inr_inl {m : ℕ} (s : Fin m → ℕ) (w : Σ j : Fin m, Fin (s j)) (i : Fin m) :
    (hkkmvGraph s).Adj (.inr w) (.inl i) ↔ i = w.1 :=
  Iff.rfl

/-- Non-adjacency between pendant leaves of `hkkmvGraph`. -/
@[simp]
lemma hkkmvGraph_adj_inr_inr {m : ℕ} (s : Fin m → ℕ) (w₁ w₂ : Σ j : Fin m, Fin (s j)) :
    ¬ (hkkmvGraph s).Adj (.inr w₁) (.inr w₂) :=
  id

/-- `hkkmvGraph s` is connected whenever `1 ≤ m`. -/
theorem connected_hkkmvGraph {m : ℕ} (hm : 1 ≤ m) (s : Fin m → ℕ) :
    (hkkmvGraph s).Connected := by
  let G := hkkmvGraph s
  let u₀ : Fin m := ⟨0, by omega⟩
  have hreach_inl : ∀ i : Fin m, G.Reachable (.inl u₀) (.inl i) := fun i ↦ by
    by_cases hiu : u₀ = i
    · subst hiu; exact Reachable.refl _
    · exact Adj.reachable hiu
  refine connected_iff _ |>.mpr ⟨fun x y ↦ ?_, ⟨.inl u₀⟩⟩
  have hfrom : ∀ z : Fin m ⊕ Σ i : Fin m, Fin (s i), G.Reachable (.inl u₀) z := by
    rintro (i | ⟨j, r⟩)
    · exact hreach_inl i
    · exact (hreach_inl j).trans (Adj.reachable (rfl : G.Adj (.inl j) (.inr ⟨j, r⟩)))
  exact (hfrom x).symm.trans (hfrom y)

private noncomputable def hkkmvPeo {m : ℕ} (s : Fin m → ℕ) :
    Fin (Fintype.card (Fin m ⊕ Σ i : Fin m, Fin (s i))) ≃ Fin m ⊕ Σ i : Fin m, Fin (s i) :=
  (finCongr (by rw [Fintype.card_sum, Nat.add_comm])).trans
    (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm
        (Fintype.equivFin (Fin m)).symm).trans
        (Equiv.sumComm (Σ i : Fin m, Fin (s i)) (Fin m))))

private lemma hkkmvPeo_is_inl_of_lt {m : ℕ} (s : Fin m → ℕ)
    {i j : Fin (Fintype.card (Fin m ⊕ Σ i : Fin m, Fin (s i)))} (hij : i < j) {u : Fin m}
    (hi : hkkmvPeo s i = .inl u) :
    ∃ v : Fin m, hkkmvPeo s j = .inl v := by
  let hcard : Fintype.card (Fin m ⊕ Σ i : Fin m, Fin (s i)) =
      Fintype.card (Σ i : Fin m, Fin (s i)) + Fintype.card (Fin m) := by
    rw [Fintype.card_sum, Nat.add_comm]
  let c := finCongr hcard
  let eSigma := Fintype.equivFin (Σ i : Fin m, Fin (s i))
  let eFin := Fintype.equivFin (Fin m)
  cases hj : hkkmvPeo s j with
  | inl v => exact ⟨v, rfl⟩
  | inr w =>
    exfalso
    have h1 : finSumFinEquiv.symm (c i) = .inr (eFin u) := by
      have hi' : Equiv.sumComm _ _
          (Equiv.sumCongr eSigma.symm eFin.symm (finSumFinEquiv.symm (c i))) = .inl u := hi
      cases hs1 : finSumFinEquiv.symm (c i) with
      | inl a => simp [hs1] at hi'
      | inr b =>
        simp only [hs1, Equiv.sumCongr_apply, Sum.map_inr] at hi'
        cases hi'
        simp
    have h2 : finSumFinEquiv.symm (c j) = .inl (eSigma w) := by
      have hj' : Equiv.sumComm _ _
          (Equiv.sumCongr eSigma.symm eFin.symm (finSumFinEquiv.symm (c j))) = .inr w := hj
      cases hs2 : finSumFinEquiv.symm (c j) with
      | inl a =>
        simp only [hs2, Equiv.sumCongr_apply, Sum.map_inl] at hj'
        cases hj'
        simp
      | inr b => simp [hs2] at hj'
    have hci : c i = Fin.natAdd (Fintype.card (Σ i : Fin m, Fin (s i))) (eFin u) := by
      have := congrArg finSumFinEquiv h1
      simpa using this
    have hcj : c j = Fin.castAdd (Fintype.card (Fin m)) (eSigma w) := by
      have := congrArg finSumFinEquiv h2
      simpa using this
    have hval_i : i.val = Fintype.card (Σ i : Fin m, Fin (s i)) + (eFin u).val := by
      simpa [c] using congrArg Fin.val hci
    have hval_j : j.val = (eSigma w).val := by
      simpa [c] using congrArg Fin.val hcj
    have hlt : j.val < Fintype.card (Σ i : Fin m, Fin (s i)) := hval_j ▸ (eSigma w).isLt
    have hlt_ij : i.val < j.val := hij
    omega

/-- `hkkmvGraph s` is chordal (putting all pendant leaves before the central clique). -/
theorem isChordal_hkkmvGraph {m : ℕ} (s : Fin m → ℕ) :
    (hkkmvGraph s).IsChordal := by
  refine isChordal_iff_exists_isPerfectElimination.mpr ⟨hkkmvPeo s, ?_⟩
  rw [isPerfectElimination_iff]
  intro i j k hij hik hjk hadj_j hadj_k
  have hne : hkkmvPeo s j ≠ hkkmvPeo s k := (hkkmvPeo s).injective.ne hjk
  cases hi : hkkmvPeo s i with
  | inl u =>
    obtain ⟨v, hj⟩ := hkkmvPeo_is_inl_of_lt s hij hi
    obtain ⟨w, hk⟩ := hkkmvPeo_is_inl_of_lt s hik hi
    rw [hj, hk] at hne ⊢
    exact fun hvw ↦ hne (congrArg Sum.inl hvw)
  | inr w =>
    rw [hi] at hadj_j hadj_k
    cases hj : hkkmvPeo s j <;> rw [hj] at hadj_j
    · cases hk : hkkmvPeo s k <;> rw [hk] at hadj_k
      · rw [hj, hk] at hne
        exact fun hvw ↦ hne (congrArg Sum.inl hvw)
      · exact hadj_k.elim
    · exact hadj_j.elim

/-- `hkkmvGraph s` has independence number `∑ i : Fin m, s i` whenever `1 ≤ s i` for all `i`. -/
theorem indepNum_hkkmvGraph {m : ℕ} {s : Fin m → ℕ} (hs : ∀ i : Fin m, 1 ≤ s i) :
    (hkkmvGraph s).indepNum = ∑ i : Fin m, s i := by
  let G := hkkmvGraph s
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_cases hex : ∃ i : Fin m, Sum.inl i ∈ I
    · obtain ⟨i₀, hi₀⟩ := hex
      let r₀ : Fin (s i₀) := ⟨0, hs i₀⟩
      let f : ↥(I.erase (.inl i₀)) → {w : Σ i : Fin m, Fin (s i) // w ≠ ⟨i₀, r₀⟩} := fun x ↦
        match hx : x.1 with
        | .inl i =>
          False.elim <| by
            have hxs : Sum.inl i ∈ I := (Finset.mem_erase.mp (hx ▸ x.2)).2
            have hne : i ≠ i₀ := fun h ↦ (Finset.mem_erase.mp (hx ▸ x.2)).1 (congrArg Sum.inl h)
            exact hI.isIndepSet hxs hi₀ (fun h ↦ hne (Sum.inl_injective h)) hne
        | .inr w =>
          ⟨w, fun hw_eq ↦ by
            have hxs : Sum.inr w ∈ I := (Finset.mem_erase.mp (hx ▸ x.2)).2
            have hadj : G.Adj (.inl i₀) (.inr ⟨i₀, r₀⟩) := rfl
            exact hI.isIndepSet hi₀ hxs (by simp) (hw_eq ▸ hadj)⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨i | w₁, hx₁⟩ ⟨i' | w₂, hx₂⟩ hfeq
        · exfalso
          have hxs : Sum.inl i ∈ I := (Finset.mem_erase.mp hx₁).2
          have hne : i ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hx₁).1 (congrArg Sum.inl h)
          exact hI.isIndepSet hxs hi₀ (fun h ↦ hne (Sum.inl_injective h)) hne
        · exfalso
          have hxs : Sum.inl i ∈ I := (Finset.mem_erase.mp hx₁).2
          have hne : i ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hx₁).1 (congrArg Sum.inl h)
          exact hI.isIndepSet hxs hi₀ (fun h ↦ hne (Sum.inl_injective h)) hne
        · exfalso
          have hxs : Sum.inl i' ∈ I := (Finset.mem_erase.mp hx₂).2
          have hne : i' ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hx₂).1 (congrArg Sum.inl h)
          exact hI.isIndepSet hxs hi₀ (fun h ↦ hne (Sum.inl_injective h)) hne
        · exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val hfeq))
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, Finset.card_erase_of_mem hi₀,
        card_subtype_ne (⟨i₀, r₀⟩ : Σ i : Fin m, Fin (s i)),
        Fintype.card_sigma] at hcard_le
      simp only [Fintype.card_fin] at hcard_le
      have hsum_pos : 1 ≤ ∑ i : Fin m, s i :=
        (hs i₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
      omega
    · push Not at hex
      let f : ↥I → Σ i : Fin m, Fin (s i) := fun x ↦
        match hx : x.1 with
        | .inl i => False.elim (hex i (hx ▸ x.2))
        | .inr w => w
      have hf_inj : Function.Injective f := by
        rintro ⟨i | w₁, hx₁⟩ ⟨i' | w₂, hx₂⟩ hfeq
        · exact (hex i hx₁).elim
        · exact (hex i hx₁).elim
        · exact (hex i' hx₂).elim
        · exact Subtype.ext (congrArg Sum.inr hfeq)
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      simpa using hcard_le
  · let W : Finset (Fin m ⊕ Σ i : Fin m, Fin (s i)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hW_ind : G.IsIndepSet (W : Set (Fin m ⊕ Σ i : Fin m, Fin (s i))) := by
      rintro _ h1 _ h2 _ hadj
      obtain ⟨w₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h1)
      obtain ⟨w₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h2)
      exact hadj
    have hW_card : W.card = ∑ i : Fin m, s i := by simp [W]
    exact hW_card ▸ hW_ind.card_le_indepNum

/-- Over any field `k`, `hkkmvGraph s` has projective dimension `m - 1 + Finset.univ.sup s`
whenever `1 ≤ m` and `1 ≤ s i` for all `i`. -/
theorem edgeRingProjDim_hkkmvGraph (k : Type*) [Field k] {m : ℕ} (hm : 1 ≤ m) {s : Fin m → ℕ}
    (hs : ∀ i : Fin m, 1 ≤ s i) :
    (hkkmvGraph s).edgeRingProjDim k = m - 1 + Finset.univ.sup s := by
  let G := hkkmvGraph s
  let U : Set (Fin m ⊕ Σ i : Fin m, Fin (s i)) := Set.range Sum.inl
  refine le_antisymm ?_ ?_
  · rw [(isChordal_hkkmvGraph s).edgeRingProjDim_eq_sSup_ncard_isMinimalVertexCover k]
    refine csSup_le ⟨U.ncard, ⟨U, ?_, rfl⟩⟩ ?_
    · refine isMinimalVertexCover_iff.mpr ⟨?_, ?_⟩
      · rintro (i₁ | ⟨j₁, r₁⟩) (i₂ | ⟨j₂, r₂⟩) hadj
        · exact Or.inl ⟨i₁, rfl⟩
        · exact Or.inl ⟨i₁, rfl⟩
        · exact Or.inr ⟨i₂, rfl⟩
        · exact hadj.elim
      · rintro D hD hDU _ ⟨i, rfl⟩
        let r₀ : Fin (s i) := ⟨0, hs i⟩
        have hadj : G.Adj (.inl i) (.inr ⟨i, r₀⟩) := rfl
        rcases hD hadj with hiD | hrD
        · exact hiD
        · rcases hDU hrD with ⟨i', hi'⟩
          exact absurd hi' (by simp)
    · rintro _ ⟨C, hC, rfl⟩
      by_cases hUC : U ⊆ C
      · have hCU : C ⊆ U := (isMinimalVertexCover_iff.mp hC).2
          (by rintro (i₁ | ⟨j₁, r₁⟩) (i₂ | ⟨j₂, r₂⟩) hadj
              · exact Or.inl ⟨i₁, rfl⟩
              · exact Or.inl ⟨i₁, rfl⟩
              · exact Or.inr ⟨i₂, rfl⟩
              · exact hadj.elim) hUC
        have hEq : C = U := Set.Subset.antisymm hCU hUC
        rw [hEq, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
        let i₀ : Fin m := ⟨0, by omega⟩
        have hle_sup : 1 ≤ Finset.univ.sup s :=
          (hs i₀).trans (Finset.le_sup (Finset.mem_univ i₀))
        omega
      · obtain ⟨_, ⟨i₀, rfl⟩, hi₀C⟩ := Set.not_subset.mp hUC
        have hU_other : ∀ i : Fin m, i ≠ i₀ → Sum.inl i ∈ C := fun i hne ↦
          (hC.isVertexCover (by exact hne : G.Adj (.inl i) (.inl i₀))).resolve_right hi₀C
        have hW_i₀ : ∀ r : Fin (s i₀), Sum.inr ⟨i₀, r⟩ ∈ C := fun r ↦ by
          have hadj : G.Adj (.inl i₀) (.inr ⟨i₀, r⟩) := rfl
          exact (hC.isVertexCover hadj).resolve_left hi₀C
        let C_i₀ : Set (Fin m ⊕ Σ i : Fin m, Fin (s i)) :=
          (Sum.inl '' {i : Fin m | i ≠ i₀}) ∪
            (Sum.inr '' {w : Σ i : Fin m, Fin (s i) | w.1 = i₀})
        have hC_i₀_cov : G.IsVertexCover C_i₀ := by
          rintro (i₁ | ⟨j₁, r₁⟩) (i₂ | ⟨j₂, r₂⟩) hadj
          · by_cases hi₁ : i₁ = i₀
            · rw [hi₁] at hadj; exact Or.inr (Or.inl ⟨i₂, hadj.symm, rfl⟩)
            · exact Or.inl (Or.inl ⟨i₁, hi₁, rfl⟩)
          · by_cases hi₁ : i₁ = i₀
            · rw [hi₁] at hadj
              exact Or.inr (Or.inr ⟨⟨j₂, r₂⟩, (by exact Eq.symm hadj), rfl⟩)
            · exact Or.inl (Or.inl ⟨i₁, hi₁, rfl⟩)
          · by_cases hi₂ : i₂ = i₀
            · rw [hi₂] at hadj
              exact Or.inl (Or.inr ⟨⟨j₁, r₁⟩, (by exact Eq.symm hadj), rfl⟩)
            · exact Or.inr (Or.inl ⟨i₂, hi₂, rfl⟩)
          · exact hadj.elim
        have hC_i₀_sub : C_i₀ ⊆ C := by
          rintro x (⟨i, hne, rfl⟩ | ⟨⟨j, r⟩, hj, rfl⟩)
          · exact hU_other i hne
          · have hj' : j = i₀ := hj
            subst hj'
            exact hW_i₀ r
        have hC_sub : C ⊆ C_i₀ := (isMinimalVertexCover_iff.mp hC).2 hC_i₀_cov hC_i₀_sub
        have hdisj : Disjoint (Sum.inl '' {i : Fin m | i ≠ i₀})
            (Sum.inr '' {w : Σ i : Fin m, Fin (s i) | w.1 = i₀}) :=
          Set.disjoint_left.mpr fun _ ⟨_, _, hx1⟩ ⟨_, _, hx2⟩ ↦ by cases hx1.trans hx2.symm
        have hne_card : {i : Fin m | i ≠ i₀}.ncard = m - 1 := by
          have hcompl : {i : Fin m | i ≠ i₀}ᶜ = {i₀} := by ext i; simp
          have hsum_c := Set.ncard_add_ncard_compl {i : Fin m | i ≠ i₀}
          rw [hcompl, Set.ncard_singleton, Nat.card_fin] at hsum_c
          omega
        have hleaf_card : {w : Σ i : Fin m, Fin (s i) | w.1 = i₀}.ncard = s i₀ := by
          let f : Fin (s i₀) → ↥{w : Σ i : Fin m, Fin (s i) | w.1 = i₀} :=
            fun r ↦ ⟨⟨i₀, r⟩, rfl⟩
          have hbij : Function.Bijective f :=
            ⟨fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2,
             fun ⟨⟨j, r⟩, hj⟩ ↦ by
               have hj' : j = i₀ := hj
               subst hj'
               exact ⟨r, rfl⟩⟩
          rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_fin]
        have hcard_i₀ : C_i₀.ncard = m - 1 + s i₀ := by
          rw [Set.ncard_union_eq hdisj,
            Set.ncard_image_of_injective _ Sum.inl_injective,
            Set.ncard_image_of_injective _ Sum.inr_injective,
            hne_card, hleaf_card]
        have hle_sup : s i₀ ≤ Finset.univ.sup s := Finset.le_sup (Finset.mem_univ i₀)
        exact (Set.ncard_le_ncard hC_sub).trans (by omega)
  · have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne s
    let C₀ : Set (Fin m ⊕ Σ i : Fin m, Fin (s i)) :=
      (Sum.inl '' {i : Fin m | i ≠ i₀}) ∪
        (Sum.inr '' {w : Σ i : Fin m, Fin (s i) | w.1 = i₀})
    have hC₀_cov : G.IsVertexCover C₀ := by
      rintro (i₁ | ⟨j₁, r₁⟩) (i₂ | ⟨j₂, r₂⟩) hadj
      · by_cases hi₁ : i₁ = i₀
        · rw [hi₁] at hadj; exact Or.inr (Or.inl ⟨i₂, hadj.symm, rfl⟩)
        · exact Or.inl (Or.inl ⟨i₁, hi₁, rfl⟩)
      · by_cases hi₁ : i₁ = i₀
        · rw [hi₁] at hadj
          exact Or.inr (Or.inr ⟨⟨j₂, r₂⟩, (by exact Eq.symm hadj), rfl⟩)
        · exact Or.inl (Or.inl ⟨i₁, hi₁, rfl⟩)
      · by_cases hi₂ : i₂ = i₀
        · rw [hi₂] at hadj
          exact Or.inl (Or.inr ⟨⟨j₁, r₁⟩, (by exact Eq.symm hadj), rfl⟩)
        · exact Or.inr (Or.inl ⟨i₂, hi₂, rfl⟩)
      · exact hadj.elim
    have hC₀_min : G.IsMinimalVertexCover C₀ := isMinimalVertexCover_iff.mpr
      ⟨hC₀_cov, fun D hD hDC x hx ↦ by
        rcases hx with ⟨i, hne, rfl⟩ | ⟨⟨j, r⟩, hj, rfl⟩
        · exact (hD (by exact hne : G.Adj (.inl i) (.inl i₀))).resolve_right fun hi₀D ↦
            (hDC hi₀D).elim (fun ⟨_, hne', heq⟩ ↦ hne' (Sum.inl_injective heq))
              (fun ⟨_, _, heq⟩ ↦ by cases heq)
        · have hj' : j = i₀ := hj
          subst hj'
          have hadj : G.Adj (.inl j) (.inr ⟨j, r⟩) := rfl
          exact (hD hadj).resolve_left fun hjD ↦
            (hDC hjD).elim (fun ⟨_, hne', heq⟩ ↦ hne' (Sum.inl_injective heq))
              (fun ⟨_, _, heq⟩ ↦ by cases heq)⟩
    have hdisj : Disjoint (Sum.inl '' {i : Fin m | i ≠ i₀})
        (Sum.inr '' {w : Σ i : Fin m, Fin (s i) | w.1 = i₀}) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, hx1⟩ ⟨_, _, hx2⟩ ↦ by cases hx1.trans hx2.symm
    have hne_card : {i : Fin m | i ≠ i₀}.ncard = m - 1 := by
      have hcompl : {i : Fin m | i ≠ i₀}ᶜ = {i₀} := by ext i; simp
      have hsum_c := Set.ncard_add_ncard_compl {i : Fin m | i ≠ i₀}
      rw [hcompl, Set.ncard_singleton, Nat.card_fin] at hsum_c
      omega
    have hleaf_card : {w : Σ i : Fin m, Fin (s i) | w.1 = i₀}.ncard = s i₀ := by
      let f : Fin (s i₀) → ↥{w : Σ i : Fin m, Fin (s i) | w.1 = i₀} :=
        fun r ↦ ⟨⟨i₀, r⟩, rfl⟩
      have hbij : Function.Bijective f :=
        ⟨fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2,
         fun ⟨⟨j, r⟩, hj⟩ ↦ by
           have hj' : j = i₀ := hj
           subst hj'
           exact ⟨r, rfl⟩⟩
      rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_fin]
    have hcard₀ : C₀.ncard = m - 1 + Finset.univ.sup s := by
      rw [Set.ncard_union_eq hdisj,
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective,
        hne_card, hleaf_card, hi₀_sup]
    exact hcard₀ ▸ ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hC₀_min

/-- Over any field `k`, `hkkmvGraph s` has edge-ring depth `(∑ i, s i) + 1 - Finset.univ.sup s`
whenever `1 ≤ m` and `1 ≤ s i` for all `i`. -/
theorem edgeRingDepth_hkkmvGraph (k : Type*) [Field k] {m : ℕ} (hm : 1 ≤ m) {s : Fin m → ℕ}
    (hs : ∀ i : Fin m, 1 ≤ s i) :
    (hkkmvGraph s).edgeRingDepth k = (∑ i : Fin m, s i) + 1 - Finset.univ.sup s := by
  have hab := (hkkmvGraph s).edgeRingProjDim_add_edgeRingDepth_eq_card k
  rw [edgeRingProjDim_hkkmvGraph k hm hs, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma] at hab
  simp only [Fintype.card_fin] at hab
  omega

private def hkkmvWeights (m q R : ℕ) (i : Fin m) : ℕ :=
  1 + min (q - 1) (R - min R (i.val * (q - 1)))

private lemma sum_hkkmvWeights {m q R : ℕ} (hR : R ≤ m * (q - 1)) :
    ∑ i : Fin m, hkkmvWeights m q R i = m + R := by
  have hteles : ∀ k : ℕ, k ≤ m →
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k),
        min (q - 1) (R - min R (i.val * (q - 1)))) = min R (k * (q - 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hsplit : Finset.univ.filter (fun i : Fin m ↦ i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : (⟨k, hk⟩ : Fin m) ∉
          Finset.univ.filter (fun i : Fin m ↦ i.val < k) := by
        simp
      rw [hsplit, Finset.sum_insert hnotMem, ih (by omega)]
      have hmul_step : (k + 1) * (q - 1) = k * (q - 1) + (q - 1) := Nat.succ_mul k (q - 1)
      by_cases h1 : R ≤ k * (q - 1)
      · have h2 : R ≤ (k + 1) * (q - 1) := by omega
        simp [Nat.min_eq_left h1, Nat.min_eq_left h2]
      · have h1' : k * (q - 1) ≤ R := by omega
        by_cases h2 : R ≤ (k + 1) * (q - 1)
        · simp [Nat.min_eq_right h1', Nat.min_eq_left h2]
          omega
        · have h2' : (k + 1) * (q - 1) ≤ R := by omega
          simp [Nat.min_eq_right h1', Nat.min_eq_right h2']
          omega
  have hall : Finset.univ.filter (fun i : Fin m ↦ i.val < m) = Finset.univ := by
    ext i; simp
  have hsum_d : (∑ i : Fin m, min (q - 1) (R - min R (i.val * (q - 1)))) = R := by
    have h := hteles m le_rfl
    rw [hall, Nat.min_eq_left hR] at h
    exact h
  simp only [hkkmvWeights, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, hsum_d]

private lemma sup_hkkmvWeights {m q R : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (hR : q - 1 ≤ R) :
    Finset.univ.sup (hkkmvWeights m q R) = q := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ ↦ ?_
    dsimp only [hkkmvWeights]
    omega
  · let i₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
    have h0 : hkkmvWeights m q R i₀ = q := by
      dsimp only [hkkmvWeights, i₀]
      simp only [zero_mul, Nat.zero_le, inf_of_le_right, tsub_zero]
      omega
    have hle := Finset.le_sup (f := hkkmvWeights m q R) (Finset.mem_univ i₀)
    omega

/-- **Section 4.1(i) (`arXiv:2301.04763v2`)**: every pair `(a, b) ∈ cStar n` with `n < a + b`
belongs to `chordalGraphDepthDim k n`. -/
theorem mem_chordalGraphDepthDim_of_mem_cStar_of_lt_add (k : Type*) [Field k] {n : ℕ} {a b : ℤ}
    (hmem : (a, b) ∈ cStar n) (hsum : (n : ℤ) < a + b) :
    (a, b) ∈ chordalGraphDepthDim k n := by
  rw [mem_cStar_iff_mul] at hmem
  rcases hmem with ⟨ha1, hab, hbn1, hmul⟩
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  have hm : 1 ≤ n - b := by omega
  have hq : 2 ≤ b - a + 1 := by
    by_contra hq1
    have hab_eq : a = b := by omega
    subst hab_eq
    have hmul' : (a : ℤ) ≤ ((n : ℤ) - (a : ℤ)) * 1 := by simpa using hmul
    omega
  have hb_le_n : b ≤ n := by omega
  have ha_le_b : a ≤ b := by omega
  have hR_low : b - a + 1 - 1 ≤ b - (n - b) := by omega
  have hR_high : b - (n - b) ≤ (n - b) * (b - a + 1 - 1) := by
    have hmul_nat : b ≤ (n - b) * (b - a + 1) := by
      zify [hb_le_n, ha_le_b]
      exact hmul
    rw [Nat.add_sub_cancel]
    have hdist : (n - b) * (b - a + 1) = (n - b) * (b - a) + (n - b) := by ring
    omega
  let m := n - b
  let q := b - a + 1
  let R := b - m
  let s : Fin m → ℕ := hkkmvWeights m q R
  have hs_pos : ∀ i : Fin m, 1 ≤ s i := fun i ↦ by dsimp only [s, hkkmvWeights]; omega
  have hs_sum : ∑ i : Fin m, s i = b := by
    rw [sum_hkkmvWeights hR_high]
    omega
  have hs_sup : Finset.univ.sup s = q := sup_hkkmvWeights hm hq hR_low
  let e : (Fin m ⊕ Σ i : Fin m, Fin (s i)) ≃ Fin n :=
    (Fintype.equivFin (Fin m ⊕ Σ i : Fin m, Fin (s i))).trans
      (finCongr (by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [hs_sum]
        omega))
  have hmem' := mem_chordalGraphDepthDim_of_equiv (k := k) e (hkkmvGraph s)
    (connected_hkkmvGraph hm s) (isChordal_hkkmvGraph s)
  rw [edgeRingDepth_hkkmvGraph k hm hs_pos, edgeRingDim_eq_indepNum,
    indepNum_hkkmvGraph hs_pos, hs_sum, hs_sup] at hmem'
  have hdep_eq : ((b + 1 - q : ℕ) : ℤ) = (a : ℤ) := by omega
  rw [hdep_eq] at hmem'
  exact hmem'

/-- **Main chordal lower-bound inclusion (`arXiv:2301.04763v2`, Section 4.1)**: for every field `k`
and vertex count `n`, `cStar n ⊆ chordalGraphDepthDim k n`. -/
theorem cStar_subset_chordalGraphDepthDim (k : Type*) [Field k] (n : ℕ) :
    cStar n ⊆ chordalGraphDepthDim k n := by
  rintro ⟨a, b⟩ hmem
  by_cases hsum : a + b ≤ (n : ℤ)
  · have ⟨ha1, hab, hbn1, _⟩ := mem_cStar_iff_mul.mp hmem
    exact mem_chordalGraphDepthDim_of_add_le k ha1 hab hbn1 hsum
  · exact mem_chordalGraphDepthDim_of_mem_cStar_of_lt_add k hmem (by omega)

end HighSumConstruction

end Papers.arxiv_2301_04763

end
