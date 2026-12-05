module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea I. Luppi, Eckehard Olbrich, Conor
   Finn, Laura E. Suárez, Fernando E. Rosas, Pedro A. M. Mediano, Jürgen Jost, "Quantifying
   synergy and redundancy in multiplex networks", arXiv:2306.01645 (v1),
   https://arxiv.org/abs/2306.01645. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Papers.arxiv_2306_01645.RedundancyLattice
public import Papers.arxiv_2306_01645.TwoLayer

/-!
# General Partial Network Decomposition, Möbius Atoms, and Non-Negativity

This module formalizes the general Partial Network Decomposition (PND) of Luppi et al.,
*Quantifying synergy and redundancy in multiplex networks* (`arXiv:2306.01645v1`):

- **Unrestricted source collections and axioms**: pairwise and global efficiency redundancy on
  nonempty collections of nonempty layer subsets (`collectionPairRedundancy`,
  `collectionGlobalRedundancy`), satisfying symmetry, self-intersection, deterministic equality
  (and reduction to minimal antichains `RedundancyLattice.ofFinset`), and monotonicity.
- **Lattice-indexed redundancy $f_\cap^\alpha$ and $F_\cap^\alpha$**: pairwise and expected
  redundancy (`pairRedundancy`, `networkRedundancy`, `globalNetworkRedundancy`), monotonicity on
  `RedundancyLattice ι` (`pairRedundancy_mono`, `globalNetworkRedundancy_mono`), and evaluation on
  finite meets (`pairRedundancy_finsetInf`).
- **Möbius inversion atoms $f_\partial^\alpha$ and $F_\partial^\alpha$**: incidence-algebra Möbius
  inversion (`pairAtom`, `networkAtom`, `globalNetworkAtom`), zeta-sum recovery, recursive Möbius
  identities, full efficiency decomposition (`sum_univ_pairAtom`, `sum_univ_globalNetworkAtom`),
  inclusion-exclusion over lower covers (`pairAtom_eq_sub_sum_lowerCovers_powerset`,
  `pairAtom_eq_sub_sum_card_lowerCovers`), maximum-minimums closed forms (`pairAtom_eq_sub_sup'`,
  `pairAtom_eq_sub_sup'_inf'`), and non-negativity (`pairAtom_nonneg`,
  `globalNetworkAtom_nonneg`).
- **Two-layer specialization and dominant character**: enumeration of `RedundancyLattice (Fin 2)`
  (`univ_redundancyLattice_fin2`), agreement of `Fin 2` atoms with two-layer PND, existence of
  `IsDominantCharacter`, and two-layer uniqueness (`existsUnique_isDominantCharacter_fin2`).

## Main declarations

- `Papers.arxiv_2306_01645.collectionPairRedundancy`,
  `Papers.arxiv_2306_01645.collectionGlobalRedundancy`: collection redundancy and PND axioms.
- `Papers.arxiv_2306_01645.pairRedundancy`, `Papers.arxiv_2306_01645.globalNetworkRedundancy`,
  `Papers.arxiv_2306_01645.pairRedundancy_mono`: lattice redundancy and monotonicity.
- `Papers.arxiv_2306_01645.pairAtom`, `Papers.arxiv_2306_01645.globalNetworkAtom`,
  `Papers.arxiv_2306_01645.pairAtom_eq_sub_sum_lowerCovers_powerset`,
  `Papers.arxiv_2306_01645.pairAtom_eq_sub_sup'_inf'`,
  `Papers.arxiv_2306_01645.pairAtom_nonneg`,
  `Papers.arxiv_2306_01645.globalNetworkAtom_nonneg`: Möbius atoms, closed forms, and
  non-negativity.
- `Papers.arxiv_2306_01645.IsDominantCharacter`,
  `Papers.arxiv_2306_01645.existsUnique_isDominantCharacter_fin2`: dominant character and
  uniqueness on two-layer multiplex networks.

## Source correspondence

- `arXiv_version_UPDATED.tex` (`arXiv:2306.01645v1`):
  - Materials and Methods, General framework of Partial Network Decomposition (lines 385–452),
    Eq. (7), Eqs. (8)–(9), Eq. (10):
    `collectionPairRedundancy`, `collectionGlobalRedundancy`, `pairRedundancy`,
    `globalNetworkRedundancy`, `pairAtom`, `globalNetworkAtom`, `pairAtom_eq_sub_sum_Iio`,
    `sum_Iic_globalNetworkAtom`, `sum_univ_globalNetworkAtom`, `IsDominantCharacter`,
    `existsUnique_isDominantCharacter_fin2`.
  - Appendix Section 1, Eq. (15), Theorem 2,
    Theorem 3, Theorem 4, Theorem 5, and Theorem 6: `pairRedundancy_mono`,
    `pairAtom_eq_sub_sum_lowerCovers_powerset`, `pairAtom_eq_sub_sum_card_lowerCovers`,
    `pairAtom_eq_sub_sup'_inf'`, `pairAtom_eq_sub_sup'`, `pairAtom_nonneg`,
    `globalNetworkAtom_nonneg`.
-/

@[expose] public section

namespace Papers.arxiv_2306_01645

open SimpleGraph Finset

section SourceCollectionAxioms

variable {ι V : Type*}

/-- Pairwise redundancy $\min_{a \in S} f((u, v); \mathcal{E}^a)$ over a nonempty collection `S`
of nonempty layer subsets. -/
noncomputable def collectionPairRedundancy (G : ι → SimpleGraph V)
    (S : Finset {a : Finset ι // a.Nonempty}) (hS : S.Nonempty) (u v : V) : ℝ :=
  S.inf' hS fun a ↦ pairEfficiency (layerUnion G a.1) u v

/-- Definitional unfolding of `collectionPairRedundancy`. -/
lemma collectionPairRedundancy_def (G : ι → SimpleGraph V)
    (S : Finset {a : Finset ι // a.Nonempty}) (hS : S.Nonempty) (u v : V) :
    collectionPairRedundancy G S hS u v =
      S.inf' hS fun a ↦ pairEfficiency (layerUnion G a.1) u v := rfl

/-- Global network redundancy $F_\cap(S)$ under the uniform distinct-pair distribution. -/
noncomputable def collectionGlobalRedundancy [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (S : Finset {a : Finset ι // a.Nonempty}) (hS : S.Nonempty) : ℝ :=
  expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ collectionPairRedundancy G S hS ω.1 ω.2)

/-- Definitional unfolding of `collectionGlobalRedundancy`. -/
lemma collectionGlobalRedundancy_def [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (S : Finset {a : Finset ι // a.Nonempty}) (hS : S.Nonempty) :
    collectionGlobalRedundancy G S hS = expectedUtility (uniformDistinctPairWeight V)
      (fun ω ↦ collectionPairRedundancy G S hS ω.1 ω.2) := rfl

private lemma list_toFinset_eq_of_perm {α : Type*} [DecidableEq α] {L₁ L₂ : List α}
    (h : L₁.Perm L₂) : L₁.toFinset = L₂.toFinset := by ext x; simp [h.mem_iff]

/-- **Symmetry axiom (pointwise)**: re-ordering a nonempty list of source subsets preserves
`collectionPairRedundancy`. -/
theorem collectionPairRedundancy_perm [DecidableEq ι] (G : ι → SimpleGraph V)
    {L₁ L₂ : List {a : Finset ι // a.Nonempty}} (hperm : L₁.Perm L₂)
    (h₁ : L₁.toFinset.Nonempty) (h₂ : L₂.toFinset.Nonempty) (u v : V) :
    collectionPairRedundancy G L₁.toFinset h₁ u v =
      collectionPairRedundancy G L₂.toFinset h₂ u v := by
  simp only [collectionPairRedundancy_def, list_toFinset_eq_of_perm hperm]

/-- **Symmetry axiom (global)**: re-ordering a nonempty list of source subsets preserves
`collectionGlobalRedundancy`. -/
theorem collectionGlobalRedundancy_perm [DecidableEq ι] [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) {L₁ L₂ : List {a : Finset ι // a.Nonempty}} (hperm : L₁.Perm L₂)
    (h₁ : L₁.toFinset.Nonempty) (h₂ : L₂.toFinset.Nonempty) :
    collectionGlobalRedundancy G L₁.toFinset h₁ =
      collectionGlobalRedundancy G L₂.toFinset h₂ := by
  simp only [collectionGlobalRedundancy_def, collectionPairRedundancy_perm G hperm h₁ h₂]

/-- **Self-intersection axiom (pointwise)**: on `{a}`, pairwise redundancy equals
`pairEfficiency (layerUnion G a.1)`. -/
@[simp] theorem collectionPairRedundancy_singleton (G : ι → SimpleGraph V)
    (a : {a : Finset ι // a.Nonempty}) (u v : V) :
    collectionPairRedundancy G {a} (Finset.singleton_nonempty a) u v =
      pairEfficiency (layerUnion G a.1) u v := by simp [collectionPairRedundancy_def]

/-- **Self-intersection axiom (global)**: on `{a}`, global redundancy equals
`globalEfficiency (layerUnion G a.1)`. -/
@[simp] theorem collectionGlobalRedundancy_singleton [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) (a : {a : Finset ι // a.Nonempty}) :
    collectionGlobalRedundancy G {a} (Finset.singleton_nonempty a) =
      globalEfficiency (layerUnion G a.1) := by
  simp [collectionGlobalRedundancy_def, globalEfficiency_def]

/-- **Deterministic equality axiom (pointwise)**: if $a, b \in S$ are distinct and
$\mathcal{E}^a \le \mathcal{E}^b$, removing $b$ from `S` preserves `collectionPairRedundancy`. -/
theorem collectionPairRedundancy_erase_of_layerUnion_le [DecidableEq ι] (G : ι → SimpleGraph V)
    {S : Finset {a : Finset ι // a.Nonempty}} (hS : S.Nonempty)
    {a b : {a : Finset ι // a.Nonempty}} (ha : a ∈ S) (hab : a ≠ b)
    (hle : layerUnion G a.1 ≤ layerUnion G b.1)
    (hSe : (S.erase b).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩⟩) (u v : V) :
    collectionPairRedundancy G S hS u v = collectionPairRedundancy G (S.erase b) hSe u v := by
  rw [collectionPairRedundancy_def, collectionPairRedundancy_def]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    exact fun c hc ↦ Finset.inf'_le _ (Finset.erase_subset b S hc)
  · rw [Finset.le_inf'_iff]
    intro c hc
    by_cases hcb : c = b
    · subst hcb
      have ha_er : a ∈ S.erase c := Finset.mem_erase.mpr ⟨hab, ha⟩
      exact (Finset.inf'_le _ ha_er).trans (pairEfficiency_mono hle u v)
    · exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hcb, hc⟩)

/-- **Deterministic equality axiom (global)**: if $a, b \in S$ are distinct and
$\mathcal{E}^a \le \mathcal{E}^b$, removing $b$ from `S` preserves
`collectionGlobalRedundancy`. -/
theorem collectionGlobalRedundancy_erase_of_layerUnion_le [DecidableEq ι]
    [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    {S : Finset {a : Finset ι // a.Nonempty}} (hS : S.Nonempty)
    {a b : {a : Finset ι // a.Nonempty}} (ha : a ∈ S) (hab : a ≠ b)
    (hle : layerUnion G a.1 ≤ layerUnion G b.1)
    (hSe : (S.erase b).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩⟩) :
    collectionGlobalRedundancy G S hS = collectionGlobalRedundancy G (S.erase b) hSe := by
  simp only [collectionGlobalRedundancy_def,
    collectionPairRedundancy_erase_of_layerUnion_le G hS ha hab hle hSe]

/-- Deterministic equality specialized to subset inclusion $a \subseteq b$ of layer index sets. -/
theorem collectionPairRedundancy_erase_of_subset [DecidableEq ι] (G : ι → SimpleGraph V)
    {S : Finset {a : Finset ι // a.Nonempty}} (hS : S.Nonempty)
    {a b : {a : Finset ι // a.Nonempty}} (ha : a ∈ S) (hab : a ≠ b) (hsub : a.1 ⊆ b.1)
    (hSe : (S.erase b).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩⟩) (u v : V) :
    collectionPairRedundancy G S hS u v = collectionPairRedundancy G (S.erase b) hSe u v :=
  collectionPairRedundancy_erase_of_layerUnion_le G hS ha hab (layerUnion_mono G hsub) hSe u v

/-- **Monotonicity under collection inclusion (pointwise)**: `S ⊆ T` implies
`collectionPairRedundancy G T ≤ collectionPairRedundancy G S`. -/
theorem collectionPairRedundancy_anti (G : ι → SimpleGraph V)
    {S T : Finset {a : Finset ι // a.Nonempty}} (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : S ⊆ T) (u v : V) :
    collectionPairRedundancy G T hT u v ≤ collectionPairRedundancy G S hS u v := by
  rw [collectionPairRedundancy_def, collectionPairRedundancy_def, Finset.le_inf'_iff]
  exact fun a ha ↦ Finset.inf'_le _ (hST ha)

/-- **Monotonicity axiom (pointwise)**: inserting an additional source subset `b` into `S`
satisfies $f_\cap(S \cup \{b\}) \le f_\cap(S)$. -/
theorem collectionPairRedundancy_insert_le [DecidableEq ι] (G : ι → SimpleGraph V)
    (b : {a : Finset ι // a.Nonempty}) {S : Finset {a : Finset ι // a.Nonempty}}
    (hS : S.Nonempty) (u v : V) :
    collectionPairRedundancy G (insert b S) (Finset.insert_nonempty b S) u v ≤
      collectionPairRedundancy G S hS u v :=
  collectionPairRedundancy_anti G hS (Finset.insert_nonempty b S) (Finset.subset_insert b S) u v

/-- **Monotonicity axiom (global)**: inserting an additional source subset `b` into `S` satisfies
$F_\cap(S \cup \{b\}) \le F_\cap(S)$. -/
theorem collectionGlobalRedundancy_insert_le [DecidableEq ι] [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) (b : {a : Finset ι // a.Nonempty})
    {S : Finset {a : Finset ι // a.Nonempty}} (hS : S.Nonempty) :
    collectionGlobalRedundancy G (insert b S) (Finset.insert_nonempty b S) ≤
      collectionGlobalRedundancy G S hS :=
  expectedUtility_mono (uniformDistinctPairWeight_nonneg V)
    (fun ω ↦ collectionPairRedundancy_insert_le G b hS ω.1 ω.2)

/-- Canonical projection of any nonempty source collection `S` onto its minimal antichain
$\underline{S}$ in `RedundancyLattice ι`. -/
noncomputable def RedundancyLattice.ofFinset [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (S : Finset {a : Finset ι // a.Nonempty}) (hS : S.Nonempty) : RedundancyLattice ι := by
  classical
  exact ⟨minimalsFinset S, minimalsFinset_nonempty_iff.mpr hS, minimalsFinset_isAntichain S⟩

/-- Carrier of `RedundancyLattice.ofFinset S hS` is `minimalsFinset S`. -/
theorem RedundancyLattice.carrier_ofFinset [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (S : Finset {a : Finset ι // a.Nonempty}) (hS : S.Nonempty)
    [DecidableLE {a : Finset ι // a.Nonempty}] :
    (RedundancyLattice.ofFinset S hS).carrier = minimalsFinset S := by
  ext x; simp [RedundancyLattice.ofFinset, minimalsFinset_def]

end SourceCollectionAxioms

section LatticeRedundancy

variable {ι V : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Pairwise redundancy $f_\cap^\alpha(u, v) = \min_{a \in \alpha} f((u, v); \mathcal{E}^a)$
indexed by $\alpha \in \mathcal{A}$. -/
noncomputable def pairRedundancy (G : ι → SimpleGraph V) (α : RedundancyLattice ι)
    (u v : V) : ℝ :=
  α.carrier.inf' α.nonempty fun a ↦ pairEfficiency (layerUnion G a.1) u v

/-- Definitional unfolding of `pairRedundancy`. -/
lemma pairRedundancy_def (G : ι → SimpleGraph V) (α : RedundancyLattice ι) (u v : V) :
    pairRedundancy G α u v =
      α.carrier.inf' α.nonempty fun a ↦ pairEfficiency (layerUnion G a.1) u v := rfl

/-- Weighted network redundancy $F_{\cap, p}^\alpha = \mathbb{E}_p[f_\cap^\alpha(\Omega)]$. -/
noncomputable def networkRedundancy [Fintype V] (p : V × V → ℝ) (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) : ℝ :=
  expectedUtility p (fun ω ↦ pairRedundancy G α ω.1 ω.2)

/-- Definitional unfolding of `networkRedundancy`. -/
lemma networkRedundancy_def [Fintype V] (p : V × V → ℝ) (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    networkRedundancy p G α = expectedUtility p (fun ω ↦ pairRedundancy G α ω.1 ω.2) := rfl

/-- Global network redundancy $F_\cap^\alpha = \mathbb{E}[f_\cap^\alpha(\Omega)]$ under the
uniform distinct-pair distribution. -/
noncomputable def globalNetworkRedundancy [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) : ℝ :=
  networkRedundancy (uniformDistinctPairWeight V) G α

/-- Definitional unfolding of `globalNetworkRedundancy`. -/
lemma globalNetworkRedundancy_def [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    globalNetworkRedundancy G α =
      expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ pairRedundancy G α ω.1 ω.2) := rfl

/-- `pairRedundancy` agrees with `collectionPairRedundancy` on `α.carrier`. -/
theorem pairRedundancy_eq_collectionPairRedundancy (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) (u v : V) :
    pairRedundancy G α u v = collectionPairRedundancy G α.carrier α.nonempty u v := rfl

/-- `globalNetworkRedundancy` agrees with `collectionGlobalRedundancy` on `α.carrier`. -/
theorem globalNetworkRedundancy_eq_collectionGlobalRedundancy [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) (α : RedundancyLattice ι) :
    globalNetworkRedundancy G α = collectionGlobalRedundancy G α.carrier α.nonempty := rfl

/-- Reducing any nonempty collection `S` to `RedundancyLattice.ofFinset S hS` preserves pairwise
redundancy. -/
theorem collectionPairRedundancy_eq_pairRedundancy_ofFinset (G : ι → SimpleGraph V)
    (S : Finset {a : Finset ι // a.Nonempty}) (hS : S.Nonempty) (u v : V) :
    collectionPairRedundancy G S hS u v =
      pairRedundancy G (RedundancyLattice.ofFinset S hS) u v := by
  classical
  rw [collectionPairRedundancy_def, pairRedundancy_def]
  have hcar := RedundancyLattice.carrier_ofFinset S hS
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    exact fun a ha ↦ Finset.inf'_le _ (minimalsFinset_subset S (hcar ▸ ha))
  · rw [Finset.le_inf'_iff]
    intro x hx
    obtain ⟨m, hm, hmx⟩ := exists_mem_minimalsFinset_le hx
    exact (Finset.inf'_le _ (hcar.symm ▸ hm)).trans (pairEfficiency_layerUnion_mono G hmx u v)

/-- Reducing any nonempty collection `S` to `RedundancyLattice.ofFinset S hS` preserves global
network redundancy. -/
theorem collectionGlobalRedundancy_eq_globalNetworkRedundancy_ofFinset [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) (S : Finset {a : Finset ι // a.Nonempty}) (hS : S.Nonempty) :
    collectionGlobalRedundancy G S hS =
      globalNetworkRedundancy G (RedundancyLattice.ofFinset S hS) := by
  simp only [collectionGlobalRedundancy_def, globalNetworkRedundancy_def,
    collectionPairRedundancy_eq_pairRedundancy_ofFinset]

/-- Pairwise redundancy $f_\cap^\alpha(u, v)$ is everywhere non-negative. -/
theorem pairRedundancy_nonneg (G : ι → SimpleGraph V) (α : RedundancyLattice ι) (u v : V) :
    0 ≤ pairRedundancy G α u v := by
  rw [pairRedundancy_def, Finset.le_inf'_iff]
  exact fun a _ ↦ pairEfficiency_nonneg (layerUnion G a.1) u v

/-- Pairwise redundancy on `{a}` recovers `pairEfficiency (layerUnion G a.1)`. -/
@[simp] theorem pairRedundancy_singleton (G : ι → SimpleGraph V)
    (a : {a : Finset ι // a.Nonempty}) (u v : V) :
    pairRedundancy G (RedundancyLattice.singleton a) u v =
      pairEfficiency (layerUnion G a.1) u v := by simp [pairRedundancy_def]

/-- Global network redundancy on `{a}` recovers `globalEfficiency (layerUnion G a.1)`. -/
@[simp] theorem globalNetworkRedundancy_singleton [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) (a : {a : Finset ι // a.Nonempty}) :
    globalNetworkRedundancy G (RedundancyLattice.singleton a) =
      globalEfficiency (layerUnion G a.1) := by
  simp [globalNetworkRedundancy_def, globalEfficiency_def]

/-- Pairwise redundancy at `⊤` equals pairwise efficiency of the full joint network. -/
@[simp] theorem pairRedundancy_top (G : ι → SimpleGraph V) (u v : V) :
    pairRedundancy G ⊤ u v = pairEfficiency (layerUnion G Finset.univ) u v :=
  pairRedundancy_singleton G ⟨Finset.univ, Finset.univ_nonempty⟩ u v

/-- Global network redundancy at `⊤` equals global efficiency of the full joint network. -/
@[simp] theorem globalNetworkRedundancy_top [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V) :
    globalNetworkRedundancy G ⊤ = globalEfficiency (layerUnion G Finset.univ) :=
  globalNetworkRedundancy_singleton G ⟨Finset.univ, Finset.univ_nonempty⟩

/-- Pairwise redundancy at `⊥` equals the minimum pairwise efficiency across all layers `G i`. -/
theorem pairRedundancy_bot (G : ι → SimpleGraph V) (u v : V) :
    pairRedundancy G ⊥ u v =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ pairEfficiency (G i) u v := by
  rw [pairRedundancy_def]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    have hi : (⟨{i}, Finset.singleton_nonempty i⟩ : {a : Finset ι // a.Nonempty}) ∈
        (⊥ : RedundancyLattice ι).carrier := by
      rw [RedundancyLattice.carrier_bot]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hle := Finset.inf'_le (fun a : {a : Finset ι // a.Nonempty} ↦
      pairEfficiency (layerUnion G a.1) u v) hi
    rwa [layerUnion_singleton] at hle
  · rw [Finset.le_inf'_iff]
    intro a ha
    rw [RedundancyLattice.carrier_bot] at ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    change _ ≤ pairEfficiency (layerUnion G {i}) u v
    rw [layerUnion_singleton]
    exact Finset.inf'_le (fun j ↦ pairEfficiency (G j) u v) hi

/-- **Lattice monotonicity of pairwise redundancy**: $\alpha \preceq \beta$ implies
$f_\cap^\alpha(u, v) \le f_\cap^\beta(u, v)$. -/
theorem pairRedundancy_mono (G : ι → SimpleGraph V) {α β : RedundancyLattice ι} (hαβ : α ≤ β)
    (u v : V) : pairRedundancy G α u v ≤ pairRedundancy G β u v := by
  rw [pairRedundancy_def, pairRedundancy_def, Finset.le_inf'_iff]
  intro b hb
  obtain ⟨a, ha, hab⟩ := RedundancyLattice.le_iff.mp hαβ b hb
  exact (Finset.inf'_le _ ha).trans (pairEfficiency_layerUnion_mono G hab u v)

/-- Weighted network redundancy is monotone on `RedundancyLattice ι` for non-negative weights. -/
theorem networkRedundancy_mono [Fintype V] {p : V × V → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (G : ι → SimpleGraph V) {α β : RedundancyLattice ι} (hαβ : α ≤ β) :
    networkRedundancy p G α ≤ networkRedundancy p G β :=
  expectedUtility_mono hp (fun ω ↦ pairRedundancy_mono G hαβ ω.1 ω.2)

/-- **Lattice monotonicity of global network redundancy**: $\alpha \preceq \beta$ implies
$F_\cap^\alpha \le F_\cap^\beta$. -/
theorem globalNetworkRedundancy_mono [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    {α β : RedundancyLattice ι} (hαβ : α ≤ β) :
    globalNetworkRedundancy G α ≤ globalNetworkRedundancy G β :=
  networkRedundancy_mono (uniformDistinctPairWeight_nonneg V) G hαβ

/-- Pairwise redundancy commutes with nonempty finite meets on `RedundancyLattice ι`:
$f_\cap^{\bigwedge \mathcal{B}}(u, v) = \min_{\beta \in \mathcal{B}} f_\cap^\beta(u, v)$. -/
theorem pairRedundancy_finsetInf (G : ι → SimpleGraph V) (B : Finset (RedundancyLattice ι))
    (hB : B.Nonempty) (u v : V) :
    pairRedundancy G (RedundancyLattice.finsetInf B hB) u v =
      B.inf' hB fun β ↦ pairRedundancy G β u v := by
  classical
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    exact fun β hβ ↦ pairRedundancy_mono G (RedundancyLattice.finsetInf_le hB hβ) u v
  · rw [pairRedundancy_def, Finset.le_inf'_iff]
    intro m hm
    rw [RedundancyLattice.carrier_finsetInf B hB] at hm
    rcases Finset.mem_biUnion.mp (minimalsFinset_subset _ hm) with ⟨β, hβ, hmβ⟩
    exact (Finset.inf'_le (fun γ ↦ pairRedundancy G γ u v) hβ).trans
      (Finset.inf'_le (fun a : {a : Finset ι // a.Nonempty} ↦
        pairEfficiency (layerUnion G a.1) u v) hmβ)

end LatticeRedundancy

section MoebiusAtoms

variable {ι V : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Pointwise PND atom $f_\partial^\alpha(u, v)$, defined as the incidence-algebra Möbius
inversion of `pairRedundancy` on `RedundancyLattice ι`. -/
noncomputable def pairAtom (G : ι → SimpleGraph V) (α : RedundancyLattice ι) (u v : V) : ℝ :=
  ∑ β ∈ Finset.Iic α, IncidenceAlgebra.mu ℝ β α * pairRedundancy G β u v

/-- Definitional unfolding of `pairAtom`. -/
lemma pairAtom_def (G : ι → SimpleGraph V) (α : RedundancyLattice ι) (u v : V) :
    pairAtom G α u v =
      ∑ β ∈ Finset.Iic α, IncidenceAlgebra.mu ℝ β α * pairRedundancy G β u v := rfl

/-- Weighted network atom $F_{\partial, p}^\alpha$, defined as the Möbius inversion of
`networkRedundancy p G` on `RedundancyLattice ι`. -/
noncomputable def networkAtom [Fintype V] (p : V × V → ℝ) (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) : ℝ :=
  ∑ β ∈ Finset.Iic α, IncidenceAlgebra.mu ℝ β α * networkRedundancy p G β

/-- Definitional unfolding of `networkAtom`. -/
lemma networkAtom_def [Fintype V] (p : V × V → ℝ) (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    networkAtom p G α =
      ∑ β ∈ Finset.Iic α, IncidenceAlgebra.mu ℝ β α * networkRedundancy p G β := rfl

/-- Global network atom $F_\partial^\alpha$ under the uniform distinct-pair distribution. -/
noncomputable def globalNetworkAtom [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) : ℝ :=
  networkAtom (uniformDistinctPairWeight V) G α

/-- Definitional unfolding of `globalNetworkAtom`. -/
lemma globalNetworkAtom_def [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    globalNetworkAtom G α =
      ∑ β ∈ Finset.Iic α, IncidenceAlgebra.mu ℝ β α * globalNetworkRedundancy G β := rfl

/-- Expectation commutes with Möbius inversion: $F_{\partial, p}^\alpha =
\mathbb{E}_p[f_\partial^\alpha(\Omega)]$. -/
theorem networkAtom_eq_expectedUtility [Fintype V] (p : V × V → ℝ) (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    networkAtom p G α = expectedUtility p (fun ω ↦ pairAtom G α ω.1 ω.2) := by
  rw [networkAtom_def, expectedUtility_def]
  simp only [networkRedundancy_def, expectedUtility_def, pairAtom_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- Global network atom equals the uniform distinct-pair expectation of `pairAtom`. -/
theorem globalNetworkAtom_eq_expectedUtility [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    globalNetworkAtom G α =
      expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ pairAtom G α ω.1 ω.2) :=
  networkAtom_eq_expectedUtility (uniformDistinctPairWeight V) G α

private lemma sum_Iic_moebius_inv (g : RedundancyLattice ι → ℝ) (α : RedundancyLattice ι) :
    ∑ β ∈ Finset.Iic α, (∑ γ ∈ Finset.Iic β, IncidenceAlgebra.mu ℝ γ β * g γ) = g α := by
  have h_ext : ∀ β ∈ Finset.Iic α,
      ∑ γ ∈ Finset.Iic β, IncidenceAlgebra.mu ℝ γ β * g γ =
        ∑ γ ∈ Finset.Iic α, IncidenceAlgebra.mu ℝ γ β * g γ := fun β hβ ↦
    Finset.sum_subset (Finset.Iic_subset_Iic.mpr (Finset.mem_Iic.mp hβ)) fun γ _ hnot ↦ by
      rw [IncidenceAlgebra.apply_eq_zero_of_not_le (Finset.mem_Iic.not.mp hnot), zero_mul]
  rw [Finset.sum_congr rfl h_ext, Finset.sum_comm]
  have h_inner : ∀ γ ∈ Finset.Iic α,
      ∑ β ∈ Finset.Iic α, IncidenceAlgebra.mu ℝ γ β * g γ =
        (if γ = α then (1 : ℝ) else 0) * g γ := fun γ _ ↦ by
    rw [← Finset.sum_mul, ← IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℝ) γ α]
    refine congrArg (· * g γ) (Eq.symm (Finset.sum_subset
      (fun β hβ ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hβ).2) fun β hβα hnot ↦ ?_))
    exact IncidenceAlgebra.apply_eq_zero_of_not_le
      (fun hγβ ↦ hnot (Finset.mem_Icc.mpr ⟨hγβ, Finset.mem_Iic.mp hβα⟩)) _
  rw [Finset.sum_congr rfl h_inner]; simp

/-- **Zeta-sum recovery (pointwise)**: $\sum_{\beta \preceq \alpha} f_\partial^\beta(u, v) =
f_\cap^\alpha(u, v)$. -/
theorem sum_Iic_pairAtom (G : ι → SimpleGraph V) (α : RedundancyLattice ι) (u v : V) :
    ∑ β ∈ Finset.Iic α, pairAtom G β u v = pairRedundancy G α u v :=
  sum_Iic_moebius_inv (fun β ↦ pairRedundancy G β u v) α

/-- **Zeta-sum recovery (weighted)**: $\sum_{\beta \preceq \alpha} F_{\partial, p}^\beta =
F_{\cap, p}^\alpha$. -/
theorem sum_Iic_networkAtom [Fintype V] (p : V × V → ℝ) (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    ∑ β ∈ Finset.Iic α, networkAtom p G β = networkRedundancy p G α :=
  sum_Iic_moebius_inv (fun β ↦ networkRedundancy p G β) α

/-- **Zeta-sum recovery (global)**: $\sum_{\beta \preceq \alpha} F_\partial^\beta =
F_\cap^\alpha$. -/
theorem sum_Iic_globalNetworkAtom [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    ∑ β ∈ Finset.Iic α, globalNetworkAtom G β = globalNetworkRedundancy G α :=
  sum_Iic_networkAtom (uniformDistinctPairWeight V) G α

private lemma Iic_eq_insert_Iio (α : RedundancyLattice ι) :
    Finset.Iic α = insert α (Finset.Iio α) := by ext β; simp [le_iff_eq_or_lt]

/-- **Recursive Möbius identity (pointwise)**:
$f_\partial^\alpha(u, v) = f_\cap^\alpha(u, v) -
\sum_{\beta \prec \alpha} f_\partial^\beta(u, v)$. -/
theorem pairAtom_eq_sub_sum_Iio (G : ι → SimpleGraph V) (α : RedundancyLattice ι) (u v : V) :
    pairAtom G α u v = pairRedundancy G α u v - ∑ β ∈ Finset.Iio α, pairAtom G β u v := by
  have h := sum_Iic_pairAtom G α u v
  rw [Iic_eq_insert_Iio, Finset.sum_insert Finset.notMem_Iio_self] at h; linarith

/-- **Recursive Möbius identity (global)**:
$F_\partial^\alpha = F_\cap^\alpha - \sum_{\beta \prec \alpha} F_\partial^\beta$. -/
theorem globalNetworkAtom_eq_sub_sum_Iio [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) :
    globalNetworkAtom G α =
      globalNetworkRedundancy G α - ∑ β ∈ Finset.Iio α, globalNetworkAtom G β := by
  have h := sum_Iic_globalNetworkAtom G α
  rw [Iic_eq_insert_Iio, Finset.sum_insert Finset.notMem_Iio_self] at h; linarith

/-- Uniqueness of the recursive Möbius decomposition: any function satisfying
$d(\alpha) = f_\cap^\alpha(u, v) - \sum_{\beta \prec \alpha} d(\beta)$ equals
`pairAtom G · u v`. -/
theorem eq_pairAtom_of_eq_sub_sum_Iio (G : ι → SimpleGraph V) (u v : V)
    (d : RedundancyLattice ι → ℝ)
    (hd : ∀ α, d α = pairRedundancy G α u v - ∑ β ∈ Finset.Iio α, d β)
    (α : RedundancyLattice ι) : d α = pairAtom G α u v := by
  refine IncidenceAlgebra.moebius_inversion_bot d (fun β ↦ pairRedundancy G β u v) (fun x ↦ ?_) α
  rw [Iic_eq_insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, hd x]; ring

/-- At `⊥`, `pairAtom` equals `pairRedundancy`. -/
@[simp] theorem pairAtom_bot (G : ι → SimpleGraph V) (u v : V) :
    pairAtom G ⊥ u v = pairRedundancy G ⊥ u v := by rw [pairAtom_eq_sub_sum_Iio]; simp

/-- At `⊥`, `globalNetworkAtom` equals `globalNetworkRedundancy`. -/
@[simp] theorem globalNetworkAtom_bot [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V) :
    globalNetworkAtom G ⊥ = globalNetworkRedundancy G ⊥ := by
  rw [globalNetworkAtom_eq_sub_sum_Iio]; simp

/-- **Full pointwise decomposition**: summing `pairAtom` over `RedundancyLattice ι` recovers
`pairEfficiency (layerUnion G Finset.univ)`. -/
theorem sum_univ_pairAtom (G : ι → SimpleGraph V) (u v : V) :
    ∑ α : RedundancyLattice ι, pairAtom G α u v =
      pairEfficiency (layerUnion G Finset.univ) u v := by
  have huniv : (Finset.Iic (⊤ : RedundancyLattice ι)) = Finset.univ := by ext α; simp
  rw [← huniv, sum_Iic_pairAtom, pairRedundancy_top]

/-- **Full global decomposition**: summing `globalNetworkAtom` over `RedundancyLattice ι`
decomposes the global efficiency of the joint network. -/
theorem sum_univ_globalNetworkAtom [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V) :
    ∑ α : RedundancyLattice ι, globalNetworkAtom G α =
      globalEfficiency (layerUnion G Finset.univ) := by
  have huniv : (Finset.Iic (⊤ : RedundancyLattice ι)) = Finset.univ := by ext α; simp
  rw [← huniv, sum_Iic_globalNetworkAtom, globalNetworkRedundancy_top]

/-- **Inclusion-exclusion meet representation of `pairAtom`** over nonempty subsets of lower
covers $\alpha^-$:
$f_\partial^\alpha(u, v) = f_\cap^\alpha(u, v) -
\sum_{\varnothing \neq \mathcal{B} \subseteq \alpha^-} (-1)^{|\mathcal{B}| - 1}
f_\cap^{\bigwedge \mathcal{B}}(u, v)$. -/
theorem pairAtom_eq_sub_sum_lowerCovers_powerset (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) (u v : V) :
    pairAtom G α u v = pairRedundancy G α u v -
      ∑ B ∈ (RedundancyLattice.lowerCovers α).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (B.card - 1) *
          (if hB : B.Nonempty then
            pairRedundancy G (RedundancyLattice.finsetInf B hB) u v
          else 0) := by
  rw [pairAtom_eq_sub_sum_Iio]
  refine congrArg (pairRedundancy G α u v - ·) (Eq.symm ?_)
  let S := RedundancyLattice.lowerCovers α
  let P := S.powerset.filter Finset.Nonempty
  have h_term : ∀ B ∈ P,
      (-1 : ℝ) ^ (B.card - 1) *
        (if hB : B.Nonempty then
          pairRedundancy G (RedundancyLattice.finsetInf B hB) u v
        else 0) =
      ∑ γ ∈ Finset.Iio α,
        (if ∀ β ∈ B, γ ≤ β then (-1 : ℝ) ^ (B.card - 1) * pairAtom G γ u v else 0) := by
    intro B hBP
    obtain ⟨hBS, hB⟩ := Finset.mem_filter.mp hBP
    have hB_sub : B ⊆ S := Finset.mem_powerset.mp hBS
    simp only [hB, ↓reduceDIte, ← sum_Iic_pairAtom, Finset.mul_sum]
    have ⟨β₀, hβ₀⟩ := hB
    have hinf_lt : RedundancyLattice.finsetInf B hB < α :=
      (RedundancyLattice.finsetInf_le hB hβ₀).trans_lt
        (RedundancyLattice.mem_lowerCovers_iff.mp (hB_sub hβ₀)).lt
    have h_iic : Finset.Iic (RedundancyLattice.finsetInf B hB) =
        (Finset.Iio α).filter (fun γ ↦ ∀ β ∈ B, γ ≤ β) := by
      ext γ
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_Iio,
        RedundancyLattice.le_finsetInf_iff hB]
      exact ⟨fun h ↦ ⟨((RedundancyLattice.le_finsetInf_iff hB).mpr h).trans_lt hinf_lt, h⟩,
        fun h ↦ h.2⟩
    rw [h_iic, Finset.sum_filter]
  rw [Finset.sum_congr rfl h_term, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  let Sγ := S.filter fun β ↦ γ ≤ β
  have hSγ_ne : Sγ.Nonempty :=
    let ⟨β, hβ, hγβ⟩ := RedundancyLattice.exists_mem_lowerCovers_ge (Finset.mem_Iio.mp hγ)
    ⟨β, Finset.mem_filter.mpr ⟨hβ, hγβ⟩⟩
  have h_filt : P.filter (fun B ↦ ∀ β ∈ B, γ ≤ β) = Sγ.powerset.filter Finset.Nonempty := by
    ext B; simp only [P, Sγ, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨⟨hBS, hne⟩, hall⟩ ↦ ⟨fun β hβ ↦ Finset.mem_filter.mpr ⟨hBS hβ, hall β hβ⟩, hne⟩,
      fun ⟨hBSγ, hne⟩ ↦ ⟨⟨fun β hβ ↦ (Finset.mem_filter.mp (hBSγ hβ)).1, hne⟩,
        fun β hβ ↦ (Finset.mem_filter.mp (hBSγ hβ)).2⟩⟩
  rw [← Finset.sum_filter, h_filt, ← Finset.sum_mul, sum_powerset_nonempty_neg_one_pow hSγ_ne,
    one_mul]

/-- Cardinality-grouped inclusion-exclusion meet formula for `pairAtom`:
$f_\partial^\alpha(u, v) = f_\cap^\alpha(u, v) - \sum_{k = 1}^{|\alpha^-|} (-1)^{k - 1}
  \sum_{\mathcal{B} \subseteq \alpha^-,\, |\mathcal{B}| = k}
  f_\cap^{\bigwedge \mathcal{B}}(u, v)$. -/
theorem pairAtom_eq_sub_sum_card_lowerCovers (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) (u v : V) :
    pairAtom G α u v = pairRedundancy G α u v -
      ∑ k ∈ Finset.Icc 1 (RedundancyLattice.lowerCovers α).card, (-1 : ℝ) ^ (k - 1) *
        ∑ B ∈ (RedundancyLattice.lowerCovers α).powersetCard k,
          (if hB : B.Nonempty then
            pairRedundancy G (RedundancyLattice.finsetInf B hB) u v
          else 0) := by
  rw [pairAtom_eq_sub_sum_lowerCovers_powerset]
  refine congrArg (pairRedundancy G α u v - ·) ?_
  let S := RedundancyLattice.lowerCovers α
  have h_bi : S.powerset.filter Finset.Nonempty =
      (Finset.Icc 1 S.card).biUnion (fun k ↦ S.powersetCard k) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hsub, hne⟩ ↦
        ⟨B.card, ⟨Finset.one_le_card.mpr hne, Finset.card_le_card hsub⟩, hsub, rfl⟩,
      fun ⟨_, ⟨hk1, _⟩, hsub, hcard⟩ ↦ ⟨hsub, Finset.one_le_card.mp (hcard ▸ hk1)⟩⟩
  have h_disj : ((Finset.Icc 1 S.card : Set ℕ)).PairwiseDisjoint (fun k ↦ S.powersetCard k) := by
    intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    exact fun B h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [h_bi, Finset.sum_biUnion h_disj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2]

/-- **Maximum-minimums closed form for `pairAtom` (redundancy form)**: for any element $\alpha$
with nonempty lower-cover set $\alpha^-$,
$f_\partial^\alpha(u, v) = f_\cap^\alpha(u, v) - \max_{\beta \in \alpha^-} f_\cap^\beta(u, v)$. -/
theorem pairAtom_eq_sub_sup' (G : ι → SimpleGraph V) {α : RedundancyLattice ι}
    (hα : (RedundancyLattice.lowerCovers α).Nonempty) (u v : V) :
    pairAtom G α u v = pairRedundancy G α u v -
      (RedundancyLattice.lowerCovers α).sup' hα (fun β ↦ pairRedundancy G β u v) := by
  rw [pairAtom_eq_sub_sum_lowerCovers_powerset,
    ← sum_powerset_nonempty_neg_one_pow_mul_inf' hα (fun β ↦ pairRedundancy G β u v)]
  refine congrArg (pairRedundancy G α u v - ·) (Finset.sum_congr rfl fun B hB ↦ ?_)
  obtain ⟨_, hne⟩ := Finset.mem_filter.mp hB
  simp [hne, pairRedundancy_finsetInf]

/-- **Maximum-minimums closed form for `pairAtom` (layer-union form)**: for any element $\alpha$
with nonempty lower-cover set $\alpha^-$,
$f_\partial^\alpha(u, v) = f_\cap^\alpha(u, v) -
\max_{\beta \in \alpha^-} \min_{b \in \beta} f((u, v); \mathcal{E}^b)$. -/
theorem pairAtom_eq_sub_sup'_inf' (G : ι → SimpleGraph V) {α : RedundancyLattice ι}
    (hα : (RedundancyLattice.lowerCovers α).Nonempty) (u v : V) :
    pairAtom G α u v = pairRedundancy G α u v -
      (RedundancyLattice.lowerCovers α).sup' hα
        (fun β ↦ β.carrier.inf' β.nonempty fun b ↦ pairEfficiency (layerUnion G b.1) u v) :=
  pairAtom_eq_sub_sup' G hα u v

/-- **Non-negativity of pointwise PND atoms**: $0 \le f_\partial^\alpha(u, v)$ for every multiplex
network `G`, lattice element `α`, and vertex pair `(u, v)`. -/
theorem pairAtom_nonneg (G : ι → SimpleGraph V) (α : RedundancyLattice ι) (u v : V) :
    0 ≤ pairAtom G α u v := by
  by_cases hbot : α = ⊥
  · subst hbot; rw [pairAtom_bot]; exact pairRedundancy_nonneg G ⊥ u v
  · have hcov := RedundancyLattice.lowerCovers_nonempty_iff.mpr hbot
    rw [pairAtom_eq_sub_sup' G hcov u v, sub_nonneg, Finset.sup'_le_iff hcov]
    exact fun β hβ ↦ pairRedundancy_mono G (RedundancyLattice.mem_lowerCovers_iff.mp hβ).le u v

/-- Weighted network atoms are non-negative under non-negative pair weights. -/
theorem networkAtom_nonneg [Fintype V] {p : V × V → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (G : ι → SimpleGraph V) (α : RedundancyLattice ι) : 0 ≤ networkAtom p G α := by
  rw [networkAtom_eq_expectedUtility]
  exact expectedUtility_nonneg hp (fun ω ↦ pairAtom_nonneg G α ω.1 ω.2)

/-- **Non-negativity of global PND atoms**: $0 \le F_\partial^\alpha$ for every finite multiplex
network `G` and lattice element `α`. -/
theorem globalNetworkAtom_nonneg [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V)
    (α : RedundancyLattice ι) : 0 ≤ globalNetworkAtom G α :=
  networkAtom_nonneg (uniformDistinctPairWeight_nonneg V) G α

end MoebiusAtoms

section TwoLayerAndDominantCharacter

/-- First unique-layer antichain `{{0}}` in `RedundancyLattice (Fin 2)`. -/
def fin2FirstAtom : RedundancyLattice (Fin 2) :=
  RedundancyLattice.singleton ⟨{0}, Finset.singleton_nonempty 0⟩

/-- Second unique-layer antichain `{{1}}` in `RedundancyLattice (Fin 2)`. -/
def fin2SecondAtom : RedundancyLattice (Fin 2) :=
  RedundancyLattice.singleton ⟨{1}, Finset.singleton_nonempty 1⟩

private def fin2Source₀ : {a : Finset (Fin 2) // a.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
private def fin2Source₁ : {a : Finset (Fin 2) // a.Nonempty} := ⟨{1}, Finset.singleton_nonempty 1⟩
private def fin2Source₀₁ : {a : Finset (Fin 2) // a.Nonempty} :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

private lemma fin2Source_cases (a : {a : Finset (Fin 2) // a.Nonempty}) :
    a = fin2Source₀ ∨ a = fin2Source₁ ∨ a = fin2Source₀₁ := by
  by_cases h0 : (0 : Fin 2) ∈ a.1 <;> by_cases h1 : (1 : Fin 2) ∈ a.1
  · right; right; apply Subtype.ext; ext i; fin_cases i <;> simp [fin2Source₀₁, h0, h1]
  · left; apply Subtype.ext; ext i; fin_cases i <;> simp [fin2Source₀, h0, h1]
  · right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [fin2Source₁, h0, h1]
  · obtain ⟨i, hi⟩ := a.2; fin_cases i <;> contradiction

private lemma carrier_bot_fin2 :
    (⊥ : RedundancyLattice (Fin 2)).carrier = {fin2Source₀, fin2Source₁} := by
  ext x; rw [RedundancyLattice.carrier_bot]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, fin2Source₀, fin2Source₁],
    fun h ↦ h.elim (fun hx ↦ ⟨0, hx.symm⟩) (fun hx ↦ ⟨1, hx.symm⟩)⟩

private lemma ext_carrier {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α β : RedundancyLattice ι} (h : α.carrier = β.carrier) : α = β := by
  cases α; cases β; cases h; rfl

/-- Complete enumeration of the four elements of `RedundancyLattice (Fin 2)`:
`⊥ = {{0}, {1}}`, `fin2FirstAtom = {{0}}`, `fin2SecondAtom = {{1}}`, and `⊤ = {{0, 1}}`. -/
theorem univ_redundancyLattice_fin2 :
    (Finset.univ : Finset (RedundancyLattice (Fin 2))) =
      {⊥, fin2FirstAtom, fin2SecondAtom, ⊤} := by
  ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h01 : fin2Source₀₁ ∈ α.carrier
  · right; right; right; apply ext_carrier; ext x
    rw [RedundancyLattice.carrier_top, Finset.mem_singleton]
    exact ⟨fun hx ↦ by_contra fun hne ↦ α.isAntichain hx h01 hne (Finset.subset_univ x.1),
      fun hx ↦ hx ▸ h01⟩
  · by_cases h0 : fin2Source₀ ∈ α.carrier
    · by_cases h1 : fin2Source₁ ∈ α.carrier
      · left; apply ext_carrier; ext x
        rw [carrier_bot_fin2, Finset.mem_insert, Finset.mem_singleton]
        rcases fin2Source_cases x with rfl | rfl | rfl
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h0⟩
        · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h1⟩
        · exact ⟨fun h ↦ absurd h h01,
            fun h ↦ h.elim (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))⟩
      · right; left; apply ext_carrier; ext x
        change x ∈ α.carrier ↔ x ∈ ({fin2Source₀} : Finset _)
        rw [Finset.mem_singleton]
        rcases fin2Source_cases x with rfl | rfl | rfl
        · exact ⟨fun _ ↦ rfl, fun _ ↦ h0⟩
        · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
    · obtain ⟨x, hx⟩ := α.nonempty
      rcases fin2Source_cases x with rfl | rfl | rfl
      · exact absurd hx h0
      · right; right; left; apply ext_carrier; ext y
        change y ∈ α.carrier ↔ y ∈ ({fin2Source₁} : Finset _)
        rw [Finset.mem_singleton]
        rcases fin2Source_cases y with rfl | rfl | rfl
        · exact ⟨fun h ↦ absurd h h0, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ hx⟩
        · exact ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
      · exact absurd hx h01

private lemma not_singleton_le_of_mem {a b : {s : Finset (Fin 2) // s.Nonempty}}
    {α : RedundancyLattice (Fin 2)} (hb : b ∈ α.carrier) (hnot : ¬(a.1 ⊆ b.1)) :
    ¬(RedundancyLattice.singleton a ≤ α) := fun h ↦ by
  obtain ⟨c, hc, hcb⟩ := RedundancyLattice.le_iff.mp h b hb
  exact hnot ((Finset.mem_singleton.mp hc) ▸ hcb)

/-- Order relations on `RedundancyLattice (Fin 2)`: strict chain inequalities
`⊥ < fin2FirstAtom < ⊤` and `⊥ < fin2SecondAtom < ⊤`, with `fin2FirstAtom` and `fin2SecondAtom`
incomparable. -/
theorem fin2_redundancyLattice_order :
    (⊥ : RedundancyLattice (Fin 2)) < fin2FirstAtom ∧
      fin2FirstAtom < ⊤ ∧
      (⊥ : RedundancyLattice (Fin 2)) < fin2SecondAtom ∧
      fin2SecondAtom < ⊤ ∧
      ¬(fin2FirstAtom ≤ fin2SecondAtom) ∧
      ¬(fin2SecondAtom ≤ fin2FirstAtom) := by
  have hb1 : fin2Source₁ ∈ (⊥ : RedundancyLattice (Fin 2)).carrier := by
    rw [carrier_bot_fin2]; simp
  have hb0 : fin2Source₀ ∈ (⊥ : RedundancyLattice (Fin 2)).carrier := by
    rw [carrier_bot_fin2]; simp
  exact ⟨lt_of_le_not_ge bot_le (not_singleton_le_of_mem hb1 (by decide)),
    lt_of_le_not_ge le_top (not_singleton_le_of_mem (Finset.mem_singleton_self _) (by decide)),
    lt_of_le_not_ge bot_le (not_singleton_le_of_mem hb0 (by decide)),
    lt_of_le_not_ge le_top (not_singleton_le_of_mem (Finset.mem_singleton_self _) (by decide)),
    not_singleton_le_of_mem (Finset.mem_singleton_self _) (by decide),
    not_singleton_le_of_mem (Finset.mem_singleton_self _) (by decide)⟩

private lemma fin2_cases (α : RedundancyLattice (Fin 2)) :
    α = ⊥ ∨ α = fin2FirstAtom ∨ α = fin2SecondAtom ∨ α = ⊤ := by
  have h := Finset.mem_univ α; rw [univ_redundancyLattice_fin2] at h; simpa using h

/-- On `Fin 2`, `pairAtom` at `⊥` coincides with `twoLayerRedundancy (G 0) (G 1)`. -/
theorem pairAtom_fin2_bot {V : Type*} (G : Fin 2 → SimpleGraph V) (u v : V) :
    pairAtom G ⊥ u v = twoLayerRedundancy (G 0) (G 1) u v := by
  rw [pairAtom_bot, pairRedundancy_bot, twoLayerRedundancy_def]
  refine le_antisymm
    (le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))) ?_
  rw [Finset.le_inf'_iff]; intro i _; fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- On `Fin 2`, `pairAtom` at `fin2FirstAtom` coincides with `twoLayerUnique₁ (G 0) (G 1)`. -/
theorem pairAtom_fin2_first {V : Type*} (G : Fin 2 → SimpleGraph V) (u v : V) :
    pairAtom G fin2FirstAtom u v = twoLayerUnique₁ (G 0) (G 1) u v := by
  obtain ⟨hbot1, h1top, hbot2, _, _, hn21⟩ := fin2_redundancyLattice_order
  have hiio : Finset.Iio fin2FirstAtom = {⊥} := by
    ext β; rcases fin2_cases β with rfl | rfl | rfl | rfl
    · simp [hbot1]
    · simp [ne_of_gt hbot1]
    · simp [show ¬(fin2SecondAtom < fin2FirstAtom) from fun h ↦ hn21 h.le, ne_of_gt hbot2]
    · simp [not_lt_of_gt h1top, ne_of_gt (hbot1.trans h1top)]
  rw [pairAtom_eq_sub_sum_Iio, hiio, Finset.sum_singleton, pairAtom_fin2_bot, fin2FirstAtom,
    pairRedundancy_singleton, layerUnion_singleton, twoLayerUnique₁_def]

/-- On `Fin 2`, `pairAtom` at `fin2SecondAtom` coincides with `twoLayerUnique₂ (G 0) (G 1)`. -/
theorem pairAtom_fin2_second {V : Type*} (G : Fin 2 → SimpleGraph V) (u v : V) :
    pairAtom G fin2SecondAtom u v = twoLayerUnique₂ (G 0) (G 1) u v := by
  obtain ⟨hbot1, _, hbot2, h2top, hn12, _⟩ := fin2_redundancyLattice_order
  have hiio : Finset.Iio fin2SecondAtom = {⊥} := by
    ext β; rcases fin2_cases β with rfl | rfl | rfl | rfl
    · simp [hbot2]
    · simp [show ¬(fin2FirstAtom < fin2SecondAtom) from fun h ↦ hn12 h.le, ne_of_gt hbot1]
    · simp [ne_of_gt hbot2]
    · simp [not_lt_of_gt h2top, ne_of_gt (hbot2.trans h2top)]
  rw [pairAtom_eq_sub_sum_Iio, hiio, Finset.sum_singleton, pairAtom_fin2_bot, fin2SecondAtom,
    pairRedundancy_singleton, layerUnion_singleton, twoLayerUnique₂_def]

/-- On `Fin 2`, `pairAtom` at `⊤` coincides with `twoLayerSynergy (G 0) (G 1)`. -/
theorem pairAtom_fin2_top {V : Type*} (G : Fin 2 → SimpleGraph V) (u v : V) :
    pairAtom G ⊤ u v = twoLayerSynergy (G 0) (G 1) u v := by
  obtain ⟨hbot1, h1top, hbot2, h2top, hn12, _⟩ := fin2_redundancyLattice_order
  have hiio : Finset.Iio (⊤ : RedundancyLattice (Fin 2)) =
      {⊥, fin2FirstAtom, fin2SecondAtom} := by
    ext β; rcases fin2_cases β with rfl | rfl | rfl | rfl
    · simp [hbot1.trans h1top]
    · simp [h1top]
    · simp [h2top]
    · simp [ne_of_gt (hbot1.trans h1top), ne_of_gt h1top, ne_of_gt h2top]
  have hbot_not : (⊥ : RedundancyLattice (Fin 2)) ∉
      ({fin2FirstAtom, fin2SecondAtom} : Finset (RedundancyLattice (Fin 2))) := by
    simp [ne_of_lt hbot1, ne_of_lt hbot2]
  have h1_not : fin2FirstAtom ∉ ({fin2SecondAtom} : Finset (RedundancyLattice (Fin 2))) := by
    simp [show fin2FirstAtom ≠ fin2SecondAtom from fun h ↦ hn12 h.le]
  have huniv : layerUnion G (Finset.univ : Finset (Fin 2)) = G 0 ⊔ G 1 := by
    have hu : (Finset.univ : Finset (Fin 2)) = {0} ∪ {1} := by ext i; fin_cases i <;> simp
    rw [hu, layerUnion_union, layerUnion_singleton, layerUnion_singleton]
  rw [pairAtom_eq_sub_sum_Iio, hiio, Finset.sum_insert hbot_not, Finset.sum_insert h1_not,
    Finset.sum_singleton, pairAtom_fin2_bot, pairAtom_fin2_first, pairAtom_fin2_second,
    pairRedundancy_top, huniv, twoLayerSynergy_def]
  ring

/-- Global two-layer correspondence: `globalNetworkAtom` on `Fin 2` recovers `globalRedundancy`,
`globalUnique₁`, `globalUnique₂`, and `globalSynergy`. -/
theorem globalNetworkAtom_fin2_correspondence {V : Type*} [Fintype V] [DecidableEq V]
    (G : Fin 2 → SimpleGraph V) :
    globalNetworkAtom G ⊥ = globalRedundancy (G 0) (G 1) ∧
      globalNetworkAtom G fin2FirstAtom = globalUnique₁ (G 0) (G 1) ∧
      globalNetworkAtom G fin2SecondAtom = globalUnique₂ (G 0) (G 1) ∧
      globalNetworkAtom G ⊤ = globalSynergy (G 0) (G 1) :=
  ⟨by simp only [globalNetworkAtom_eq_expectedUtility, pairAtom_fin2_bot, globalRedundancy_def],
   by simp only [globalNetworkAtom_eq_expectedUtility, pairAtom_fin2_first, globalUnique₁_def],
   by simp only [globalNetworkAtom_eq_expectedUtility, pairAtom_fin2_second, globalUnique₂_def],
   by simp only [globalNetworkAtom_eq_expectedUtility, pairAtom_fin2_top, globalSynergy_def]⟩

/-- **Dominant character** of a vertex pair `(u, v)` in a multiplex network `G`: an element
$\alpha \in \mathcal{A}$ such that $f_\partial^\alpha(u, v) > 0$ and
$f_\partial^\beta(u, v) = 0$ for every $\beta \succ \alpha$. -/
def IsDominantCharacter {ι V : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : ι → SimpleGraph V) (u v : V) (α : RedundancyLattice ι) : Prop :=
  0 < pairAtom G α u v ∧ ∀ β, α < β → pairAtom G β u v = 0

/-- Characterization of `IsDominantCharacter`. -/
@[simp] theorem isDominantCharacter_iff {ι V : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {G : ι → SimpleGraph V} {u v : V} {α : RedundancyLattice ι} :
    IsDominantCharacter G u v α ↔ 0 < pairAtom G α u v ∧ ∀ β, α < β → pairAtom G β u v = 0 :=
  Iff.rfl

private lemma exists_maximal_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P : Finset (RedundancyLattice ι)} (hP : P.Nonempty) :
    ∃ α ∈ P, ∀ β ∈ P, ¬(α < β) := by
  suffices ∀ n : ℕ, ∀ α : RedundancyLattice ι, α ∈ P → (Finset.Ici α).card = n →
      ∃ m ∈ P, ∀ β ∈ P, ¬(m < β) from let ⟨α, hα⟩ := hP; this _ α hα rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hα hn
    by_cases hmax : ∀ β ∈ P, ¬(α < β)
    · exact ⟨α, hα, hmax⟩
    · push Not at hmax
      obtain ⟨β, hβ, hαβ⟩ := hmax
      have hss : Finset.Ici β ⊂ Finset.Ici α := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.Ici_subset_Ici.mpr hαβ.le, fun heq ↦
          not_le_of_gt hαβ (Finset.mem_Ici.mp (heq ▸ Finset.mem_Ici.mpr le_rfl))⟩
      exact ih _ (hn ▸ Finset.card_lt_card hss) β hβ rfl

/-- For any finite nonempty layer set `ι`, a vertex pair `(u, v)` admits a dominant character if
and only if `u ≠ v` and `(u, v)` is reachable in `layerUnion G Finset.univ`. -/
theorem exists_isDominantCharacter_iff {ι V : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : ι → SimpleGraph V) (u v : V) :
    (∃ α : RedundancyLattice ι, IsDominantCharacter G u v α) ↔
      u ≠ v ∧ (layerUnion G Finset.univ).Reachable u v := by
  classical
  rw [← pairEfficiency_pos_iff, ← sum_univ_pairAtom]
  refine ⟨fun ⟨α, hpos, _⟩ ↦ hpos.trans_le (Finset.single_le_sum
    (fun β _ ↦ pairAtom_nonneg G β u v) (Finset.mem_univ α)), fun hsum_pos ↦ ?_⟩
  let P := Finset.univ.filter (fun β : RedundancyLattice ι ↦ 0 < pairAtom G β u v)
  have hP : P.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ β : RedundancyLattice ι, pairAtom G β u v = 0 := by
      refine Finset.sum_eq_zero fun β _ ↦ le_antisymm ?_ (pairAtom_nonneg G β u v)
      have hnot : β ∉ P := by simp [hemp]
      simpa [P] using hnot
    linarith
  obtain ⟨α, hαP, hmax⟩ := exists_maximal_of_nonempty hP
  refine ⟨α, (Finset.mem_filter.mp hαP).2, fun β hαβ ↦ ?_⟩
  have hβ_not : β ∉ P := fun hβP ↦ hmax β hβP hαβ
  exact le_antisymm (by simpa [P] using hβ_not) (pairAtom_nonneg G β u v)

/-- On `Fin 2`, `IsDominantCharacter G u v α` on distinct vertices `u ≠ v` matches the four
connected modes of `classifyTwoLayerPair (G 0) (G 1) u v`. -/
theorem isDominantCharacter_fin2_iff_classify {V : Type*} {G : Fin 2 → SimpleGraph V} {u v : V}
    (hne : u ≠ v) :
    (IsDominantCharacter G u v ⊤ ↔ classifyTwoLayerPair (G 0) (G 1) u v = .synergistic) ∧
      (IsDominantCharacter G u v fin2FirstAtom ↔
        classifyTwoLayerPair (G 0) (G 1) u v = .uniqueFirst) ∧
      (IsDominantCharacter G u v fin2SecondAtom ↔
        classifyTwoLayerPair (G 0) (G 1) u v = .uniqueSecond) ∧
      (IsDominantCharacter G u v ⊥ ↔ classifyTwoLayerPair (G 0) (G 1) u v = .redundant) := by
  obtain ⟨hbot1, h1top, hbot2, h2top, hn12, hn21⟩ := fin2_redundancyLattice_order
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isDominantCharacter_iff, pairAtom_fin2_top,
      classifyTwoLayerPair_eq_synergistic_iff_pos hne]; simp
  · rw [isDominantCharacter_iff, pairAtom_fin2_first,
      classifyTwoLayerPair_eq_uniqueFirst_iff_atoms hne]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ pairAtom_fin2_top G u v ▸ h ⊤ h1top, fun h β hlt ↦ ?_⟩
    rcases fin2_cases β with rfl | rfl | rfl | rfl
    · exact absurd hlt (not_lt_of_gt hbot1)
    · exact absurd hlt (lt_irrefl _)
    · exact absurd hlt.le hn12
    · rwa [pairAtom_fin2_top]
  · rw [isDominantCharacter_iff, pairAtom_fin2_second,
      classifyTwoLayerPair_eq_uniqueSecond_iff_atoms hne]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ pairAtom_fin2_top G u v ▸ h ⊤ h2top, fun h β hlt ↦ ?_⟩
    rcases fin2_cases β with rfl | rfl | rfl | rfl
    · exact absurd hlt (not_lt_of_gt hbot2)
    · exact absurd hlt.le hn21
    · exact absurd hlt (lt_irrefl _)
    · rwa [pairAtom_fin2_top]
  · rw [isDominantCharacter_iff, pairAtom_fin2_bot,
      classifyTwoLayerPair_eq_redundant_iff_atoms hne]
    refine and_congr_right fun _ ↦ ⟨fun h ↦
      ⟨pairAtom_fin2_top G u v ▸ h ⊤ (hbot1.trans h1top),
       pairAtom_fin2_first G u v ▸ h fin2FirstAtom hbot1,
       pairAtom_fin2_second G u v ▸ h fin2SecondAtom hbot2⟩, fun ⟨hs, hu1, hu2⟩ β hlt ↦ ?_⟩
    rcases fin2_cases β with rfl | rfl | rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · rwa [pairAtom_fin2_first]
    · rwa [pairAtom_fin2_second]
    · rwa [pairAtom_fin2_top]

/-- **Uniqueness of the dominant character for two-layer multiplex networks**: for any two-layer
network `G : Fin 2 → SimpleGraph V` and distinct vertices `u ≠ v` reachable in `G 0 ⊔ G 1`, there
exists a unique element $\alpha \in \mathcal{A}$ satisfying `IsDominantCharacter G u v α`. -/
theorem existsUnique_isDominantCharacter_fin2 {V : Type*} (G : Fin 2 → SimpleGraph V)
    {u v : V} (hne : u ≠ v) (hr : (G 0 ⊔ G 1).Reachable u v) :
    ∃! α : RedundancyLattice (Fin 2), IsDominantCharacter G u v α := by
  obtain ⟨htop_iff, h1_iff, h2_iff, hbot_iff⟩ :=
    isDominantCharacter_fin2_iff_classify (G := G) hne
  have hndisc : classifyTwoLayerPair (G 0) (G 1) u v ≠ .disconnected := by
    rw [ne_eq, classifyTwoLayerPair_eq_disconnected_iff]; push Not; exact ⟨hne, hr⟩
  have huniq : ∀ α β : RedundancyLattice (Fin 2),
      IsDominantCharacter G u v α → IsDominantCharacter G u v β → α = β := by
    intro α β hα hβ
    rcases fin2_cases α with rfl | rfl | rfl | rfl <;>
      rcases fin2_cases β with rfl | rfl | rfl | rfl <;> simp_all
  cases hc : classifyTwoLayerPair (G 0) (G 1) u v with
  | synergistic => exact ⟨⊤, htop_iff.mpr hc, fun β hβ ↦ huniq β ⊤ hβ (htop_iff.mpr hc)⟩
  | uniqueFirst => exact ⟨fin2FirstAtom, h1_iff.mpr hc,
      fun β hβ ↦ huniq β fin2FirstAtom hβ (h1_iff.mpr hc)⟩
  | uniqueSecond => exact ⟨fin2SecondAtom, h2_iff.mpr hc,
      fun β hβ ↦ huniq β fin2SecondAtom hβ (h2_iff.mpr hc)⟩
  | redundant => exact ⟨⊥, hbot_iff.mpr hc, fun β hβ ↦ huniq β ⊥ hβ (hbot_iff.mpr hc)⟩
  | disconnected => exact absurd hc hndisc

end TwoLayerAndDominantCharacter

end Papers.arxiv_2306_01645
