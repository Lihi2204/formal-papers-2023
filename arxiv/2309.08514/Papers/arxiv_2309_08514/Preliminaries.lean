module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Anil Kumar, and Sweta Ahlawat,
"On the rna number of powers of cycles", arXiv:2309.08514 (v1), https://arxiv.org/abs/2309.08514
(Indian J. Discret. Math. Vol. 10, No. 2, (2024) pp. 93-103). Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ParitySigned

/-!
# Preliminaries on Parity Signed Graphs, Equicuts, and Spanning Subgraphs

This module formalizes Section 2 (`Preliminaries`) and Lemma 1 of Section 3 (`Our results`) of
Deepak Sehrawat, Anil Kumar, and Sweta Ahlawat, *"On the rna number of powers of cycles"*
(`arXiv:2309.08514v1`).

In the paper, parity labelings are bijections $f : V(G) \to \{1, \dots, n\}$ on a finite simple
graph $G$ of order $n = |V(G)|$. We construct the canonical shift equivalence
`SimpleGraph.finEquivIccOne` between `Fin n` and `Finset.Icc 1 n`, define the 1-based parity
signature `SimpleGraph.iccParitySignature` and its odd/even parity sets
`SimpleGraph.iccOddParitySet` ($V_1$) and `SimpleGraph.iccEvenParitySet` ($V_2$), bridge them to
`SimpleGraph.paritySignature` and `SimpleGraph.IsParitySignature`, formalize the negative-edge
parity criterion for cycle balance and balancedness of parity signed graphs, characterize parity
signed graphs via switching `(G, +)` at sets of size $\lfloor n / 2 \rfloor$ and via sequences of
two-vertex parity switchings, record the edge-connectivity lower bound on $\sigma^-(G)$, and prove
monotonicity of the *rna* number across spanning subgraphs.

## Main declarations

* **1-based index shift and parity signatures**:
  `SimpleGraph.finEquivIccOne`, `SimpleGraph.iccParitySignature`,
  `SimpleGraph.iccParitySignature_get_even_iff`,
  `SimpleGraph.iccParitySignature_eq_paritySignature`,
  `SimpleGraph.isParitySignature_iff_exists_iccParitySignature`.
* **1-based parity sets $V_1, V_2$ and Harary equicuts**:
  `SimpleGraph.iccOddParitySet`, `SimpleGraph.iccEvenParitySet`,
  `SimpleGraph.iccOddParitySet_eq_oddParitySet`, `SimpleGraph.iccEvenParitySet_eq_evenParitySet`,
  `SimpleGraph.compl_iccEvenParitySet`, `SimpleGraph.card_iccEvenParitySet`,
  `SimpleGraph.card_iccOddParitySet`, `SimpleGraph.isHararySet_iccOddParitySet`,
  `SimpleGraph.isHararySet_iccEvenParitySet`,
  `SimpleGraph.iccParitySignature_eq_switchSet_iccEvenParitySet`.
* **Cycle balance, *rna* number, and switching characterizations**:
  `SimpleGraph.isBalanced_iff_forall_isCycle_even_countP_neg`,
  `SimpleGraph.iccParitySignature_isBalanced`,
  `SimpleGraph.rnaNumber_eq_sInf_iccParitySignature`,
  `SimpleGraph.negEdgeCount_iccParitySignature_eq_card_edgeBoundaryFinset`,
  `SimpleGraph.exists_iccParitySignature_iff_exists_switchSet`,
  `SimpleGraph.IsIccParitySwitchStep`,
  `SimpleGraph.isIccParitySwitchStep_iff_isParitySwitchStep`,
  `SimpleGraph.exists_iccParitySignature_iff_reflTransGen_isIccParitySwitchStep`,
  `SimpleGraph.isParitySignature_iff_reflTransGen_isIccParitySwitchStep`.
* **Spanning-subgraph lower bound**:
  `SimpleGraph.rnaNumber_ge_of_spanning_subgraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.08514v1`), Section 2
(`\label{prelim}`) and Section 3 (`\label{Sec: main results}`, Lemma 1):

* **Section 2, Definition 1** (`\label{def of parity labeling and parity signed graph}`):
  `SimpleGraph.finEquivIccOne`, `SimpleGraph.finEquivIccOne_apply`,
  `SimpleGraph.finEquivIccOne_symm_apply`, `SimpleGraph.iccParitySignature`,
  `SimpleGraph.iccParitySignature_def`, `SimpleGraph.iccParitySignature_get`,
  `SimpleGraph.iccParitySignature_get_even_iff`,
  `SimpleGraph.iccParitySignature_eq_paritySignature`,
  `SimpleGraph.isParitySignature_iff_exists_iccParitySignature`.
* **Section 2, cycle balance and balancedness of parity signed graphs** (following Definition 1,
  citing Acharya–Kureethara–Zaslavsky):
  `SimpleGraph.isBalanced_iff_forall_isCycle_even_countP_neg`,
  `SimpleGraph.iccParitySignature_isBalanced`, `SimpleGraph.IsParitySignature.isBalanced`.
* **Section 2, Definition 2 and parity sets / equicuts** ($V_1, V_2$ and equicut minimum of
  $\sigma^-(G)$):
  `SimpleGraph.rnaNumber`, `SimpleGraph.rnaNumber_eq_sInf_iccParitySignature`,
  `SimpleGraph.iccOddParitySet`, `SimpleGraph.iccOddParitySet_def`,
  `SimpleGraph.mem_iccOddParitySet_iff`, `SimpleGraph.iccEvenParitySet`,
  `SimpleGraph.iccEvenParitySet_def`, `SimpleGraph.mem_iccEvenParitySet_iff`,
  `SimpleGraph.iccOddParitySet_eq_oddParitySet`, `SimpleGraph.iccEvenParitySet_eq_evenParitySet`,
  `SimpleGraph.compl_iccEvenParitySet`, `SimpleGraph.card_iccEvenParitySet`,
  `SimpleGraph.card_iccOddParitySet`, `SimpleGraph.isHararySet_iccOddParitySet`,
  `SimpleGraph.isHararySet_iccEvenParitySet`,
  `SimpleGraph.iccParitySignature_eq_switchSet_iccEvenParitySet`,
  `SimpleGraph.negEdgeCount_iccParitySignature_eq_card_edgeBoundaryFinset`,
  `SimpleGraph.rnaNumber_eq_sInf_edgeBoundaryFinset`, `SimpleGraph.rnaNumber_eq_sInf_harary`.
* **Section 2, Proposition 1** (switching characterization from $(G, +)$, Kang–Chen–Jin):
  `SimpleGraph.exists_iccParitySignature_iff_exists_switchSet`,
  `SimpleGraph.isParitySignature_iff_exists_switchSet`.
* **Section 2, Proposition 2** (generation by two-vertex parity switchings, Kang–Chen–Jin):
  `SimpleGraph.IsIccParitySwitchStep`, `SimpleGraph.isIccParitySwitchStep_def`,
  `SimpleGraph.isIccParitySwitchStep_iff_isParitySwitchStep`,
  `SimpleGraph.exists_iccParitySignature_iff_reflTransGen_isIccParitySwitchStep`,
  `SimpleGraph.isParitySignature_iff_reflTransGen_isIccParitySwitchStep`.
* **Section 2, Proposition 3** (`\label{Prop-rna no and edge-connect}`, Sehrawat–Bhattacharjya):
  `SimpleGraph.le_rnaNumber_of_edgeConnectivity_eq_nat`,
  `SimpleGraph.edgeConnectivity_le_rnaNumber`,
  `SimpleGraph.le_rnaNumber_of_isEdgeConnected`.
* **Section 3, Lemma 1** (spanning-subgraph lower bound on $\sigma^-(G)$):
  `Papers.arxiv_2309_08514.rnaNumber_ge_of_spanning_subgraph`.
-/

@[expose] public section

namespace Papers.arxiv_2309_08514

open SimpleGraph

/-! ### 1. 1-Based Parity Labelings and Parity Signatures -/

section IccParitySignature

variable {V : Type*}

/-- Canonical order-preserving bijection `i ↦ i + 1` from `Fin n` onto the 1-based integer
interval `Finset.Icc 1 n = {1, ..., n}`. -/
def finEquivIccOne (n : ℕ) : Fin n ≃ Finset.Icc 1 n where
  toFun i := ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨k.1 - 1, by have hk := Finset.mem_Icc.mp k.2; omega⟩
  left_inv i := by ext; dsimp only; omega
  right_inv k := by
    ext
    have hk := Finset.mem_Icc.mp k.2
    dsimp only
    omega

/-- Forward evaluation of `SimpleGraph.finEquivIccOne` at `i : Fin n`. -/
@[simp, grind =]
theorem finEquivIccOne_apply (n : ℕ) (i : Fin n) :
    finEquivIccOne n i = ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := rfl

/-- Inverse evaluation of `SimpleGraph.finEquivIccOne` at `k : Finset.Icc 1 n`. -/
@[simp, grind =]
theorem finEquivIccOne_symm_apply (n : ℕ) (k : Finset.Icc 1 n) :
    (finEquivIccOne n).symm k =
      ⟨k.1 - 1, by have hk := Finset.mem_Icc.mp k.2; omega⟩ := rfl

private lemma trans_finEquivIccOne_symm [Fintype V] (g : V ≃ Fin (Fintype.card V)) :
    (g.trans (finEquivIccOne (Fintype.card V))).trans
      (finEquivIccOne (Fintype.card V)).symm = g := by
  ext v
  simp

/-- The parity signature $\sigma_f$ on `G` induced by a 1-based bijection
`f : V ≃ Finset.Icc 1 |V|`: assigns `+1` to an edge `u ~ v` when `f u` and `f v` have the same
parity and `-1` when they have opposite parity. -/
def iccParitySignature [Fintype V] {G : SimpleGraph V}
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) : G.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun u v _ ↦ if (f u).1 % 2 = (f v).1 % 2 then 1 else -1)
    (fun u v _ ↦ by by_cases h : (f u).1 % 2 = (f v).1 % 2 <;> simp [h, eq_comm])

/-- Definitional expansion of `SimpleGraph.iccParitySignature`. -/
theorem iccParitySignature_def [Fintype V] {G : SimpleGraph V}
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    iccParitySignature (G := G) f =
      EdgeLabeling.mk (fun u v _ ↦ if (f u).1 % 2 = (f v).1 % 2 then 1 else -1)
        (fun u v _ ↦ by by_cases h : (f u).1 % 2 = (f v).1 % 2 <;> simp [h, eq_comm]) := rfl

/-- Evaluation of `SimpleGraph.iccParitySignature` on an adjacent pair `u ~ v`. -/
@[simp, grind =]
theorem iccParitySignature_get [Fintype V] {G : SimpleGraph V}
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) {u v : V} (h : G.Adj u v) :
    (iccParitySignature (G := G) f).get u v h =
      if (f u).1 % 2 = (f v).1 % 2 then 1 else -1 := rfl

/-- Parity-equivalence formulation of `SimpleGraph.iccParitySignature` on an edge `u ~ v` in terms
of `Even (f u).1 ↔ Even (f v).1`. -/
theorem iccParitySignature_get_even_iff [Fintype V] {G : SimpleGraph V}
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) {u v : V} (h : G.Adj u v) :
    (iccParitySignature (G := G) f).get u v h =
      if (Even (f u).1 ↔ Even (f v).1) then 1 else -1 := by
  rw [iccParitySignature_get]
  have heq : ((f u).1 % 2 = (f v).1 % 2) ↔ (Even (f u).1 ↔ Even (f v).1) := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  by_cases hmod : (f u).1 % 2 = (f v).1 % 2
  · simp [hmod, heq.mp hmod]
  · simp [hmod, mt heq.mpr hmod]

/-- Bridge from the 1-based parity signature `iccParitySignature f` to the 0-based
`paritySignature` along `finEquivIccOne`. -/
theorem iccParitySignature_eq_paritySignature [Fintype V] {G : SimpleGraph V}
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    iccParitySignature (G := G) f =
      paritySignature (f.trans (finEquivIccOne (Fintype.card V)).symm) := by
  refine EdgeLabeling.ext_get fun u v h ↦ ?_
  rw [iccParitySignature_get, paritySignature_get]
  simp only [Equiv.trans_apply, finEquivIccOne_symm_apply]
  have hu : 1 ≤ (f u).1 := (Finset.mem_Icc.mp (f u).2).1
  have hv : 1 ≤ (f v).1 := (Finset.mem_Icc.mp (f v).2).1
  have hmod : ((f u).1 % 2 = (f v).1 % 2) ↔ (((f u).1 - 1) % 2 = ((f v).1 - 1) % 2) := by omega
  by_cases hm : (f u).1 % 2 = (f v).1 % 2
  · simp [hm, hmod.mp hm]
  · simp [hm, mt hmod.mpr hm]

/-- The odd parity set $V_1 = \{v \in V \mid f(v) \text{ is odd}\}$ of a 1-based parity labeling
`f : V ≃ Finset.Icc 1 |V|`. -/
def iccOddParitySet [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) : Finset V :=
  Finset.univ.filter fun v ↦ Odd (f v).1

/-- Definitional expansion of `SimpleGraph.iccOddParitySet`. -/
theorem iccOddParitySet_def [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    iccOddParitySet f = Finset.univ.filter fun v ↦ Odd (f v).1 := rfl

/-- Membership characterization for `SimpleGraph.iccOddParitySet`. -/
@[simp, grind =]
theorem mem_iccOddParitySet_iff [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) (v : V) :
    v ∈ iccOddParitySet f ↔ Odd (f v).1 := by
  simp [iccOddParitySet_def]

/-- The even parity set $V_2 = \{v \in V \mid f(v) \text{ is even}\}$ of a 1-based parity labeling
`f : V ≃ Finset.Icc 1 |V|`. -/
def iccEvenParitySet [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) : Finset V :=
  Finset.univ.filter fun v ↦ Even (f v).1

/-- Definitional expansion of `SimpleGraph.iccEvenParitySet`. -/
theorem iccEvenParitySet_def [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    iccEvenParitySet f = Finset.univ.filter fun v ↦ Even (f v).1 := rfl

/-- Membership characterization for `SimpleGraph.iccEvenParitySet`. -/
@[simp, grind =]
theorem mem_iccEvenParitySet_iff [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) (v : V) :
    v ∈ iccEvenParitySet f ↔ Even (f v).1 := by
  simp [iccEvenParitySet_def]

/-- Bridge identifying `iccOddParitySet f` with `oddParitySet` of the shifted `Fin`-labeling. -/
theorem iccOddParitySet_eq_oddParitySet [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    iccOddParitySet f = oddParitySet (f.trans (finEquivIccOne (Fintype.card V)).symm) := by
  ext v
  rw [mem_iccOddParitySet_iff, mem_oddParitySet_iff, Nat.odd_iff]
  simp only [Equiv.trans_apply, finEquivIccOne_symm_apply]
  have hv : 1 ≤ (f v).1 := (Finset.mem_Icc.mp (f v).2).1
  omega

/-- Bridge identifying `iccEvenParitySet f` with `evenParitySet` of the shifted `Fin`-labeling. -/
theorem iccEvenParitySet_eq_evenParitySet [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    iccEvenParitySet f = evenParitySet (f.trans (finEquivIccOne (Fintype.card V)).symm) := by
  ext v
  rw [mem_iccEvenParitySet_iff, mem_evenParitySet_iff, Nat.even_iff]
  simp only [Equiv.trans_apply, finEquivIccOne_symm_apply]
  have hv : 1 ≤ (f v).1 := (Finset.mem_Icc.mp (f v).2).1
  omega

/-- The complement of the even parity set $V_2$ is the odd parity set $V_1$. -/
@[simp, grind =]
theorem compl_iccEvenParitySet [Fintype V] [DecidableEq V]
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    (iccEvenParitySet f)ᶜ = iccOddParitySet f := by
  rw [iccEvenParitySet_eq_evenParitySet, iccOddParitySet_eq_oddParitySet, compl_evenParitySet]

/-- The even parity set $V_2$ has cardinality $\lfloor |V| / 2 \rfloor$. -/
theorem card_iccEvenParitySet [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    (iccEvenParitySet f).card = Fintype.card V / 2 := by
  rw [iccEvenParitySet_eq_evenParitySet, card_evenParitySet]

/-- The odd parity set $V_1$ has cardinality $\lceil |V| / 2 \rceil = (|V| + 1) / 2$. -/
theorem card_iccOddParitySet [Fintype V] (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    (iccOddParitySet f).card = (Fintype.card V + 1) / 2 := by
  rw [iccOddParitySet_eq_oddParitySet, card_oddParitySet]

/-- Every even parity set $V_2$ is a Harary set (`||V_2| - |V_2ᶜ|| ≤ 1`). -/
theorem isHararySet_iccEvenParitySet [Fintype V] [DecidableEq V]
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    IsHararySet (iccEvenParitySet f) :=
  (isHararySet_iff_card_eq_half_or_compl _).mpr (Or.inl (card_iccEvenParitySet f))

/-- Every odd parity set $V_1$ is a Harary set (`||V_1| - |V_1ᶜ|| ≤ 1`). -/
theorem isHararySet_iccOddParitySet [Fintype V] [DecidableEq V]
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    IsHararySet (iccOddParitySet f) := by
  refine (isHararySet_iff_card_eq_half_or_compl _).mpr (Or.inr ?_)
  rw [← compl_iccEvenParitySet, compl_compl, card_iccEvenParitySet]

/-- The 1-based parity signature `iccParitySignature f` equals the switching of `(G, +)` at its
even parity set `iccEvenParitySet f`. -/
theorem iccParitySignature_eq_switchSet_iccEvenParitySet [Fintype V] {G : SimpleGraph V}
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    iccParitySignature (G := G) f = switchSet (allPositiveSignature G) (iccEvenParitySet f) := by
  rw [iccParitySignature_eq_paritySignature, iccEvenParitySet_eq_evenParitySet,
    paritySignature_eq_switchSet_evenParitySet]

/-- Characterization of `SimpleGraph.IsParitySignature` via 1-based bijections
`f : V ≃ Finset.Icc 1 |V|`. -/
theorem isParitySignature_iff_exists_iccParitySignature [Fintype V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} :
    IsParitySignature σ ↔
      ∃ f : V ≃ Finset.Icc 1 (Fintype.card V), iccParitySignature (G := G) f = σ := by
  rw [isParitySignature_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.trans (finEquivIccOne (Fintype.card V)), ?_⟩
    rw [iccParitySignature_eq_paritySignature, trans_finEquivIccOne_symm]
  · rintro ⟨f, rfl⟩
    exact ⟨f.trans (finEquivIccOne (Fintype.card V)).symm,
      (iccParitySignature_eq_paritySignature f).symm⟩

/-! ### 2. Cycle Balance, *rna* Number, and Parity-Switching Characterizations -/

/-- A signed graph `(G, σ)` is balanced if and only if every cycle of `G` contains an even number
of negative edges (oriented darts with sign `-1`). -/
theorem isBalanced_iff_forall_isCycle_even_countP_neg {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) :
    IsBalanced σ ↔ ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle →
      Even (c.darts.countP fun d ↦ decide (σ.get d.fst d.snd d.adj = -1)) := by
  simp only [isBalanced_def, Walk.sign_eq_one_iff_even_countP_neg]

/-- Every parity signed graph `(G, iccParitySignature f)` induced by a 1-based parity labeling is
balanced (Acharya–Kureethara–Zaslavsky). -/
theorem iccParitySignature_isBalanced [Fintype V] {G : SimpleGraph V}
    (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    IsBalanced (iccParitySignature (G := G) f) :=
  (isParitySignature_iff_exists_iccParitySignature.mpr ⟨f, rfl⟩).isBalanced

/-- Characterization of the *rna* number $\sigma^-(G)$ directly as the minimum number of negative
edges over all 1-based parity labelings `f : V ≃ Finset.Icc 1 |V|`. -/
theorem rnaNumber_eq_sInf_iccParitySignature [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.rnaNumber = sInf {k : ℕ | ∃ f : V ≃ Finset.Icc 1 (Fintype.card V),
      negEdgeCount (iccParitySignature (G := G) f) = k} := by
  rw [rnaNumber_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, isParitySignature_iff_exists_iccParitySignature]
  exact ⟨fun ⟨_, ⟨f, rfl⟩, hk⟩ ↦ ⟨f, hk⟩, fun ⟨f, hk⟩ ↦ ⟨_, ⟨f, rfl⟩, hk⟩⟩

/-- For any 1-based parity labeling `f`, the number of negative edges in
`(G, iccParitySignature f)` equals the size of the equicut separating $V_2$ and $V_1$. -/
theorem negEdgeCount_iccParitySignature_eq_card_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V ≃ Finset.Icc 1 (Fintype.card V)) :
    negEdgeCount (iccParitySignature (G := G) f) =
      (G.edgeBoundaryFinset (iccEvenParitySet f)).card := by
  rw [iccParitySignature_eq_switchSet_iccEvenParitySet, negEdgeCount_switchSet_allPositive]

/-- **Equicut switching characterization of 1-based parity signed graphs** (Kang–Chen–Jin): a
signed graph `(G, σ)` on `|V|` vertices is induced by a 1-based parity labeling if and only if it
is obtained from `(G, +)` by switching a vertex subset of cardinality `⌊|V| / 2⌋`. -/
theorem exists_iccParitySignature_iff_exists_switchSet [Fintype V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} :
    (∃ f : V ≃ Finset.Icc 1 (Fintype.card V), iccParitySignature (G := G) f = σ) ↔
      ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
        switchSet (allPositiveSignature G) S = σ := by
  rw [← isParitySignature_iff_exists_iccParitySignature, isParitySignature_iff_exists_switchSet]

/-- A single 1-based *parity-switching* step in `(G, σ)`, switching one vertex `u` in the odd
parity set $V_1$ and one vertex `v` in the even parity set $V_2$ of a 1-based parity labeling `f`
representing `σ`. -/
def IsIccParitySwitchStep [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (σ σ' : G.EdgeLabeling ℤˣ) : Prop :=
  ∃ (f : V ≃ Finset.Icc 1 (Fintype.card V)) (u v : V),
    iccParitySignature (G := G) f = σ ∧
    u ∈ iccOddParitySet f ∧ v ∈ iccEvenParitySet f ∧
    switchVertex (switchVertex σ u) v = σ'

/-- Definitional expansion of `SimpleGraph.IsIccParitySwitchStep`. -/
theorem isIccParitySwitchStep_def [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (σ σ' : G.EdgeLabeling ℤˣ) :
    IsIccParitySwitchStep σ σ' ↔
      ∃ (f : V ≃ Finset.Icc 1 (Fintype.card V)) (u v : V),
        iccParitySignature (G := G) f = σ ∧
        u ∈ iccOddParitySet f ∧ v ∈ iccEvenParitySet f ∧
        switchVertex (switchVertex σ u) v = σ' := Iff.rfl

/-- Equivalence between 1-based `IsIccParitySwitchStep` and 0-based `IsParitySwitchStep`. -/
@[simp, grind =]
theorem isIccParitySwitchStep_iff_isParitySwitchStep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ σ' : G.EdgeLabeling ℤˣ} :
    IsIccParitySwitchStep σ σ' ↔ IsParitySwitchStep σ σ' := by
  rw [isIccParitySwitchStep_def, isParitySwitchStep_def]
  constructor
  · rintro ⟨f, u, v, hσ, hu, hv, hsw⟩
    refine ⟨f.trans (finEquivIccOne (Fintype.card V)).symm, u, v, ?_, ?_, ?_, hsw⟩
    · rwa [← iccParitySignature_eq_paritySignature]
    · rwa [← iccOddParitySet_eq_oddParitySet]
    · rwa [← iccEvenParitySet_eq_evenParitySet]
  · rintro ⟨g, u, v, hσ, hu, hv, hsw⟩
    refine ⟨g.trans (finEquivIccOne (Fintype.card V)), u, v, ?_, ?_, ?_, hsw⟩
    · rwa [iccParitySignature_eq_paritySignature, trans_finEquivIccOne_symm]
    · rwa [iccOddParitySet_eq_oddParitySet, trans_finEquivIccOne_symm]
    · rwa [iccEvenParitySet_eq_evenParitySet, trans_finEquivIccOne_symm]

/-- **Generation of parity signed graphs by 1-based parity switchings** (Kang–Chen–Jin): given a
parity signed graph `(G, σ)`, another signed graph `(G, σ')` is a parity signed graph if and only
if `σ'` is obtained from `σ` by a finite sequence of 1-based parity-switching steps. -/
theorem isParitySignature_iff_reflTransGen_isIccParitySwitchStep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ σ' : G.EdgeLabeling ℤˣ} (hσ : IsParitySignature σ) :
    IsParitySignature σ' ↔ Relation.ReflTransGen IsIccParitySwitchStep σ σ' := by
  have hrel : (IsIccParitySwitchStep (G := G)) = IsParitySwitchStep := by
    ext τ₁ τ₂
    exact isIccParitySwitchStep_iff_isParitySwitchStep
  rw [hrel, isParitySignature_iff_reflTransGen_isParitySwitchStep hσ]

/-- **Generation of 1-based parity signed graphs by parity switchings** (Kang–Chen–Jin): if `σ` is
induced by a 1-based parity labeling on `G`, then `σ'` is induced by a 1-based parity labeling on
`G` if and only if `σ'` is reachable from `σ` by a finite sequence of 1-based parity-switching
steps. -/
theorem exists_iccParitySignature_iff_reflTransGen_isIccParitySwitchStep
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {σ σ' : G.EdgeLabeling ℤˣ}
    (hσ : ∃ f : V ≃ Finset.Icc 1 (Fintype.card V), iccParitySignature (G := G) f = σ) :
    (∃ f' : V ≃ Finset.Icc 1 (Fintype.card V), iccParitySignature (G := G) f' = σ') ↔
      Relation.ReflTransGen IsIccParitySwitchStep σ σ' := by
  rw [← isParitySignature_iff_exists_iccParitySignature]
  exact isParitySignature_iff_reflTransGen_isIccParitySwitchStep
    (isParitySignature_iff_exists_iccParitySignature.mpr hσ)

end IccParitySignature

/-! ### 3. Spanning-Subgraph Lower Bound for the *rna* Number -/

section SpanningSubgraph

variable {V : Type*}

/-- If `H` is a spanning subgraph of a finite graph `G` (`H ≤ G`) with `H.rnaNumber = r`, then
`r ≤ G.rnaNumber`. -/
theorem rnaNumber_ge_of_spanning_subgraph [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hsub : H ≤ G) {r : ℕ}
    (hr : H.rnaNumber = r) :
    r ≤ G.rnaNumber :=
  hr ▸ rnaNumber_mono hsub

end SpanningSubgraph

end Papers.arxiv_2309_08514
