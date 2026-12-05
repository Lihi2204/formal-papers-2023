module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanath Kumar Vengaldas, Adarsh Reddy
   Muthyala, Bharath Chaitanya Konkati, P. Venkata Subba Reddy, "Integer Linear Programming
   Formulations for Triple and Quadruple Roman Domination Problems", arXiv:2305.00730 (v1),
   https://arxiv.org/abs/2305.00730v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic

/-!
# Neighborhood Counts and Foundational Roman Domination Variants

Formalization of the foundational neighborhood-count primitives and Section 1
definitions of dominating functions ($\gamma(G)$), Roman dominating functions ($\gamma_R(G)$),
double Roman dominating functions ($\gamma_{dR}(G)$), and general $[k]$-Roman dominating functions
($\gamma_{[kR]}(G)$) from Vengaldas, Muthyala, Konkati, and Reddy, *Integer Linear Programming
Formulations for Triple and Quadruple Roman Domination Problems* (`arXiv:2305.00730v1`), on
canonical `SimpleGraph V` carriers.

## Main declarations

- **Weights and neighborhood label counts**:
  `Papers.arxiv_2305_00730.labelingWeight`, `Papers.arxiv_2305_00730.neighborCountEq`,
  `Papers.arxiv_2305_00730.neighborCountGe`, `Papers.arxiv_2305_00730.oneCount`.
- **Dominating functions and domination number $\gamma(G)$**:
  `Papers.arxiv_2305_00730.IsDominatingFunction`,
  `Papers.arxiv_2305_00730.isDominatingFunction_iff_isDominatingSet`,
  `Papers.arxiv_2305_00730.sInf_labelingWeight_isDominatingFunction_eq_dominationNumber`.
- **Roman and double Roman domination ($\gamma_R(G)$ and $\gamma_{dR}(G)$)**:
  `Papers.arxiv_2305_00730.IsRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.romanDominationNumber`,
  `Papers.arxiv_2305_00730.dominationNumber_le_romanDominationNumber`,
  `Papers.arxiv_2305_00730.romanDominationNumber_le_two_mul_dominationNumber`,
  `Papers.arxiv_2305_00730.IsDoubleRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.doubleRomanDominationNumber`.
- **General $[k]$-Roman domination ($k$RDF and $\gamma_{[kR]}(G)$)**:
  `Papers.arxiv_2305_00730.activeNeighborFinset`,
  `Papers.arxiv_2305_00730.activeClosedNeighborFinset`,
  `Papers.arxiv_2305_00730.literalActiveIntersectionFinset`,
  `Papers.arxiv_2305_00730.literalActiveIntersectionFinset_eq_empty`,
  `Papers.arxiv_2305_00730.IsLiteralKRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.eq_succ_of_isLiteralKRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.IsKRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.isKRomanDominatingFunction_iff_sum_sub_one`,
  `Papers.arxiv_2305_00730.kRomanDominationNumber`,
  `Papers.arxiv_2305_00730.exists_isKRomanDominatingFunction_eq_kRomanDominationNumber`,
  `Papers.arxiv_2305_00730.isKRomanDominatingFunction_one_iff`,
  `Papers.arxiv_2305_00730.kRomanDominationNumber_one`,
  `Papers.arxiv_2305_00730.isKRomanDominatingFunction_two_iff`,
  `Papers.arxiv_2305_00730.kRomanDominationNumber_two`.

## Source correspondence

-  (`ws-dmaa.tex:66–99`): open and closed neighborhoods (`SimpleGraph.neighborSet`,
  `SimpleGraph.closedNeighborSet`), dominating functions and $\gamma(G)$ (`ws-dmaa.tex:73`),
  Roman dominating functions and $\gamma_R(G)$ (`ws-dmaa.tex:75`), double Roman dominating
  functions and $\gamma_{dR}(G)$ (`ws-dmaa.tex:77`), and $[k]$-Roman dominating functions ($k$RDF)
  and $\gamma_{[kR]}(G)$ (`ws-dmaa.tex:83–97`).

## Formalization Notes

In `ws-dmaa.tex:86–95` (`arXiv:2305.00730v1`), the display for $[k]$-Roman domination defines
$AN(u) = \{z : z \in N(u) \text{ and } f(v) \ne 0\}$ and $AN[u] = AN(u) \cap \{u\}$ with condition
$h(AN[u]) \ge |AN(u)| + k$. Because $u \notin N(u)$ in any simple graph, the literal intersection
$AN(u) \cap \{u\}$ is always empty (`literalActiveIntersectionFinset_eq_empty`), forcing every
literal $k$RDF with $k \ge 1$ to be identically $k + 1$
(`eq_succ_of_isLiteralKRomanDominatingFunction`). Following the cited definition of Abdollahzadeh
Ahangar et al. (2021) and line 71 ($N[v] = N(v) \cup \{v\}$), `activeClosedNeighborFinset` models
the active closed neighborhood $AN[u] = AN(u) \cup \{u\}$ with
$AN(u) = \{z \in N(u) \mid f(z) \ne 0\}$.
-/

@[expose] public section

namespace Papers.arxiv_2305_00730

open SimpleGraph

/-! ### 1. Vertex Labeling Weights and Neighborhood Label Counts -/

section Counts

variable {V : Type*} [Fintype V]

/-- Total weight $w(f) = \sum_{v \in V} f(v)$ of a vertex labeling $f : V \to \mathbb{N}$. -/
def labelingWeight (f : V → ℕ) : ℕ :=
  ∑ v : V, f v

lemma labelingWeight_def (f : V → ℕ) : labelingWeight f = ∑ v : V, f v := rfl

@[simp]
lemma labelingWeight_const (c : ℕ) : labelingWeight (fun _ : V ↦ c) = Fintype.card V * c := by
  simp [labelingWeight]

/-- Number of vertices assigned label $1$ by $f$. -/
noncomputable def oneCount (f : V → ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun v : V ↦ f v = 1).card

lemma oneCount_def (f : V → ℕ) :
    oneCount f = by classical exact (Finset.univ.filter fun v : V ↦ f v = 1).card := rfl

lemma oneCount_eq_zero_iff (f : V → ℕ) : oneCount f = 0 ↔ ∀ v : V, f v ≠ 1 := by
  classical simp [oneCount, Finset.filter_eq_empty_iff]

lemma exists_eq_one_of_oneCount_pos {f : V → ℕ} (h : 0 < oneCount f) : ∃ v : V, f v = 1 := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Number of neighbors $u \in N(v)$ of vertex $v$ assigned exact value $f(u) = k$. -/
noncomputable def neighborCountEq (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ f u = k).card

/-- Number of neighbors $u \in N(v)$ of vertex $v$ assigned value $f(u) \ge k$. -/
noncomputable def neighborCountGe (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ k ≤ f u).card

lemma neighborCountEq_def (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) :
    neighborCountEq G f v k =
      by classical exact (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ f u = k).card := rfl

lemma neighborCountGe_def (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) :
    neighborCountGe G f v k =
      by classical exact (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ k ≤ f u).card := rfl

lemma one_le_neighborCountEq_iff (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) :
    1 ≤ neighborCountEq G f v k ↔ ∃ u : V, G.Adj v u ∧ f u = k := by
  classical
  rw [neighborCountEq, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos,
    Finset.Nonempty]
  simp

lemma one_le_neighborCountGe_iff (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) :
    1 ≤ neighborCountGe G f v k ↔ ∃ u : V, G.Adj v u ∧ k ≤ f u := by
  classical
  rw [neighborCountGe, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos,
    Finset.Nonempty]
  simp

lemma two_le_neighborCountEq_iff (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) :
    2 ≤ neighborCountEq G f v k ↔
      ∃ u₁ u₂ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ ∧ f u₁ = k ∧ f u₂ = k := by
  classical
  change 1 < (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ f u = k).card ↔ _
  rw [Finset.one_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u₁, u₂, ⟨h₁, hf₁⟩, ⟨h₂, hf₂⟩, hne⟩ ↦ ⟨u₁, u₂, h₁, h₂, hne, hf₁, hf₂⟩,
    fun ⟨u₁, u₂, h₁, h₂, hne, hf₁, hf₂⟩ ↦ ⟨u₁, u₂, ⟨h₁, hf₁⟩, ⟨h₂, hf₂⟩, hne⟩⟩

lemma two_le_neighborCountGe_iff (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) :
    2 ≤ neighborCountGe G f v k ↔
      ∃ u₁ u₂ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ ∧ k ≤ f u₁ ∧ k ≤ f u₂ := by
  classical
  change 1 < (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ k ≤ f u).card ↔ _
  rw [Finset.one_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u₁, u₂, ⟨h₁, hf₁⟩, ⟨h₂, hf₂⟩, hne⟩ ↦ ⟨u₁, u₂, h₁, h₂, hne, hf₁, hf₂⟩,
    fun ⟨u₁, u₂, h₁, h₂, hne, hf₁, hf₂⟩ ↦ ⟨u₁, u₂, ⟨h₁, hf₁⟩, ⟨h₂, hf₂⟩, hne⟩⟩

lemma one_le_neighborCountEq_and_two_le_neighborCountGe_iff (G : SimpleGraph V) (f : V → ℕ)
    (v : V) {k m : ℕ} (hkm : k ≤ m) :
    (1 ≤ neighborCountEq G f v m ∧ 2 ≤ neighborCountGe G f v k) ↔
      ∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ k ≤ f u ∧ f w = m := by
  rw [one_le_neighborCountEq_iff, two_le_neighborCountGe_iff]
  refine ⟨fun ⟨⟨w, hvw, hfw⟩, ⟨u₁, u₂, hv1, hv2, h12, hf1, hf2⟩⟩ ↦ ?_,
    fun ⟨u, w, hvu, hvw, huw, hfu, hfw⟩ ↦
      ⟨⟨w, hvw, hfw⟩, ⟨u, w, hvu, hvw, huw, hfu, hkm.trans (by omega)⟩⟩⟩
  by_cases h1w : u₁ = w
  · exact ⟨u₂, w, hv2, hvw, fun h2w ↦ h12 (h1w.trans h2w.symm), hf2, hfw⟩
  · exact ⟨u₁, w, hv1, hvw, h1w, hf1, hfw⟩

lemma neighborCountEq_le_neighborCountGe (G : SimpleGraph V) (f : V → ℕ) (v : V) {k m : ℕ}
    (hkm : k ≤ m) : neighborCountEq G f v m ≤ neighborCountGe G f v k := by
  classical
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact ⟨hu.1, by omega⟩

lemma neighborCountGe_anti (G : SimpleGraph V) (f : V → ℕ) (v : V) {k m : ℕ} (hkm : k ≤ m) :
    neighborCountGe G f v m ≤ neighborCountGe G f v k := by
  classical
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact ⟨hu.1, by omega⟩

lemma neighborCountEq_add_neighborCountGe_succ (G : SimpleGraph V) (f : V → ℕ) (v : V) (k : ℕ) :
    neighborCountEq G f v k + neighborCountGe G f v (k + 1) = neighborCountGe G f v k := by
  classical
  simp only [neighborCountEq, neighborCountGe]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun ⟨ha, he⟩ ↦ ⟨ha, by omega⟩) (fun ⟨ha, hle⟩ ↦ ⟨ha, by omega⟩),
      fun ⟨ha, hle⟩ ↦ by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl ⟨ha, rfl⟩
        · exact Or.inr ⟨ha, hlt⟩⟩
  · rw [Finset.disjoint_filter]
    intro u _ ⟨_, h1⟩ ⟨_, h2⟩
    omega

lemma neighborCountGe_eq_zero_of_forall_lt (G : SimpleGraph V) {f : V → ℕ} (v : V) {k : ℕ}
    (h : ∀ u, f u < k) : neighborCountGe G f v k = 0 := by
  classical
  simp only [neighborCountGe, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_imp_iff, not_and]
  intro u _
  have := h u
  omega

end Counts

/-! ### 2. Dominating Functions and Domination Number $\gamma(G)$ -/

section DominatingFunction

variable {V : Type*}

/-- A function $f : V \to \{0, 1\}$ is a **dominating function** of $G$ if
$f(v) \le 1$ for every vertex $v \in V$ and every vertex with $f(v) = 0$ has a neighbor $u$
with $f(u) = 1$. -/
def IsDominatingFunction (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 1) ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 1

lemma isDominatingFunction_def (G : SimpleGraph V) (f : V → ℕ) :
    IsDominatingFunction G f ↔
      (∀ v, f v ≤ 1) ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 1 := Iff.rfl

/-- A $\{0, 1\}$-valued function $f$ is a dominating function of $G$ if and only if its support
$\{v \in V \mid f(v) = 1\}$ is a dominating set of $G$ in the sense of
`SimpleGraph.IsDominatingSet`. -/
theorem isDominatingFunction_iff_isDominatingSet (G : SimpleGraph V) (f : V → ℕ) :
    IsDominatingFunction G f ↔
      (∀ v, f v ≤ 1) ∧ G.IsDominatingSet {v : V | f v = 1} := by
  refine and_congr_right fun hle ↦ ⟨fun h v hv ↦ ?_, fun h v hv0 ↦ ?_⟩
  · have hv0 : f v = 0 := by
      have := hle v
      simp only [Set.mem_ofPred_eq] at hv
      omega
    obtain ⟨u, hvu, hfu⟩ := h v hv0
    exact ⟨u, hfu, hvu⟩
  · obtain ⟨u, hfu, hvu⟩ := h v (by simp [hv0])
    exact ⟨u, hvu, hfu⟩

/-- On a finite graph $G$, the minimum weight $\sum_{v \in V} f(v)$ over all dominating functions
$f : V \to \{0, 1\}$ coincides with the canonical domination number `G.dominationNumber`. -/
theorem sInf_labelingWeight_isDominatingFunction_eq_dominationNumber [Fintype V]
    (G : SimpleGraph V) :
    sInf {w : ℕ | ∃ f : V → ℕ, IsDominatingFunction G f ∧ labelingWeight f = w} =
      G.dominationNumber := by
  classical
  rw [SimpleGraph.dominationNumber_def]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨f, hf, hw⟩ ↦ ?_, fun ⟨S, hS, hw⟩ ↦ ?_⟩
  · rw [isDominatingFunction_iff_isDominatingSet] at hf
    refine ⟨Finset.univ.filter fun v ↦ f v = 1, ?_, ?_⟩
    · convert hf.2 using 1
      ext v
      simp
    · rw [← hw, labelingWeight]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        exact (Finset.mem_filter.mp hv).2.symm
      · intro v _ hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have := hf.1 v
        omega
  · refine ⟨fun v ↦ if v ∈ S then 1 else 0, ?_, ?_⟩
    · rw [isDominatingFunction_iff_isDominatingSet]
      refine ⟨fun v ↦ by split_ifs <;> omega, ?_⟩
      convert hS using 1
      ext v
      simp
    · simp [labelingWeight, hw]

end DominatingFunction

/-! ### 3. Roman and Double Roman Dominating Functions ($\gamma_R(G)$ and $\gamma_{dR}(G)$) -/

section RomanAndDoubleRoman

variable {V : Type*}

/-- A function $f : V \to \{0, 1, 2\}$ is a **Roman dominating function** of $G$ if
$f(v) \le 2$ for every $v \in V$ and every vertex with $f(v) = 0$ has at least one neighbor $u$
with $f(u) = 2$. -/
def IsRomanDominatingFunction (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 2

lemma isRomanDominatingFunction_def (G : SimpleGraph V) (f : V → ℕ) :
    IsRomanDominatingFunction G f ↔
      (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 2 := Iff.rfl

@[simp]
lemma isRomanDominatingFunction_const_one (G : SimpleGraph V) :
    IsRomanDominatingFunction G (fun _ ↦ 1) :=
  ⟨fun _ ↦ by norm_num, fun _ h ↦ by simp at h⟩

/-- The **Roman domination number** $\gamma_R(G)$: the minimum weight of a Roman dominating
function on $G$. -/
noncomputable def romanDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ f : V → ℕ, IsRomanDominatingFunction G f ∧ labelingWeight f = w}

lemma romanDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    romanDominationNumber G =
      sInf {w : ℕ | ∃ f : V → ℕ, IsRomanDominatingFunction G f ∧ labelingWeight f = w} := rfl

/-- Every finite graph admits a Roman dominating function achieving $\gamma_R(G)$. -/
theorem exists_isRomanDominatingFunction_eq_romanDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsRomanDominatingFunction G f ∧ labelingWeight f = romanDominationNumber G := by
  rw [romanDominationNumber_def]
  exact Nat.sInf_mem
    (s := {w : ℕ | ∃ f : V → ℕ, IsRomanDominatingFunction G f ∧ labelingWeight f = w})
    ⟨Fintype.card V, fun _ ↦ 1, isRomanDominatingFunction_const_one G, by simp⟩

lemma romanDominationNumber_le_of_isRomanDominatingFunction [Fintype V] {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsRomanDominatingFunction G f) :
    romanDominationNumber G ≤ labelingWeight f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- Classical lower bound $\gamma(G) \le \gamma_R(G)$: the positive support of any Roman
dominating function is a dominating set of cardinality at most its weight. -/
theorem dominationNumber_le_romanDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ romanDominationNumber G := by
  classical
  obtain ⟨f, hf, hfw⟩ := exists_isRomanDominatingFunction_eq_romanDominationNumber G
  rw [← hfw]
  let S : Finset V := Finset.univ.filter fun v ↦ 1 ≤ f v
  have hdom : G.IsDominatingSet (S : Set V) := by
    intro v hv
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
      Nat.lt_one_iff] at hv
    obtain ⟨u, hvu, hfu⟩ := hf.2 v hv
    exact ⟨u, by simp [S, hfu], hvu⟩
  refine (G.dominationNumber_le_of_isDominatingSet hdom).trans ?_
  rw [Finset.card_eq_sum_ones, labelingWeight]
  refine (Finset.sum_le_sum (g := f) fun v hv ↦ (Finset.mem_filter.mp hv).2).trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

/-- Classical upper bound $\gamma_R(G) \le 2\gamma(G)$: doubling the indicator of a minimum
dominating set yields a Roman dominating function of weight $2\gamma(G)$. -/
theorem romanDominationNumber_le_two_mul_dominationNumber [Fintype V] (G : SimpleGraph V) :
    romanDominationNumber G ≤ 2 * G.dominationNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  let f : V → ℕ := fun v ↦ if v ∈ S then 2 else 0
  have hf : IsRomanDominatingFunction G f := by
    refine ⟨fun v ↦ by dsimp [f]; split_ifs <;> decide, fun v hv0 ↦ ?_⟩
    have hvS : v ∉ (S : Set V) := by
      intro hmem
      simp [f, Finset.mem_coe.mp hmem] at hv0
    obtain ⟨u, huS, hvu⟩ := hS v hvS
    exact ⟨u, hvu, by simp [f, Finset.mem_coe.mp huS]⟩
  refine (romanDominationNumber_le_of_isRomanDominatingFunction hf).trans ?_
  simp [labelingWeight, f, ← hcard, mul_comm]

/-- A function $f : V \to \{0, 1, 2, 3\}$ is a **double Roman dominating function** of $G$ if
$f(v) \le 3$ for every $v \in V$, every vertex with $f(v) = 0$ has at least one neighbor with
label $3$ or at least two distinct neighbors with label $2$, and every vertex with $f(v) = 1$ has
at least one neighbor with label $\ge 2$. -/
def IsDoubleRomanDominatingFunction (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 3) ∧
  (∀ v, f v = 0 →
    (∃ u, G.Adj v u ∧ f u = 3) ∨
      ∃ u w, G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ f u = 2 ∧ f w = 2) ∧
  (∀ v, f v = 1 → ∃ w, G.Adj v w ∧ 2 ≤ f w)

lemma isDoubleRomanDominatingFunction_def (G : SimpleGraph V) (f : V → ℕ) :
    IsDoubleRomanDominatingFunction G f ↔
      (∀ v, f v ≤ 3) ∧
      (∀ v, f v = 0 →
        (∃ u, G.Adj v u ∧ f u = 3) ∨
          ∃ u w, G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ f u = 2 ∧ f w = 2) ∧
      (∀ v, f v = 1 → ∃ w, G.Adj v w ∧ 2 ≤ f w) := Iff.rfl

@[simp]
lemma isDoubleRomanDominatingFunction_const_two (G : SimpleGraph V) :
    IsDoubleRomanDominatingFunction G (fun _ ↦ 2) :=
  ⟨fun _ ↦ by norm_num, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- The **double Roman domination number** $\gamma_{dR}(G)$: the minimum weight of a double Roman
dominating function on $G$. -/
noncomputable def doubleRomanDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ f : V → ℕ, IsDoubleRomanDominatingFunction G f ∧ labelingWeight f = w}

lemma doubleRomanDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    doubleRomanDominationNumber G =
      sInf {w : ℕ | ∃ f : V → ℕ, IsDoubleRomanDominatingFunction G f ∧ labelingWeight f = w} := rfl

/-- Every finite graph admits a double Roman dominating function achieving $\gamma_{dR}(G)$. -/
theorem exists_isDoubleRomanDominatingFunction_eq_doubleRomanDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsDoubleRomanDominatingFunction G f ∧
      labelingWeight f = doubleRomanDominationNumber G := by
  rw [doubleRomanDominationNumber_def]
  exact Nat.sInf_mem
    (s := {w : ℕ | ∃ f : V → ℕ, IsDoubleRomanDominatingFunction G f ∧ labelingWeight f = w})
    ⟨Fintype.card V * 2, fun _ ↦ 2, isDoubleRomanDominatingFunction_const_two G, by simp⟩

lemma doubleRomanDominationNumber_le_of_isDoubleRomanDominatingFunction [Fintype V]
    {G : SimpleGraph V} {f : V → ℕ} (hf : IsDoubleRomanDominatingFunction G f) :
    doubleRomanDominationNumber G ≤ labelingWeight f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

end RomanAndDoubleRoman

/-! ### 4. General $[k]$-Roman Dominating Functions ($k$RDF) and $\gamma_{[kR]}(G)$ -/

section KRoman

variable {V : Type*} [Fintype V]

/-- The active open neighborhood $AN(u) = \{z \in N(u) \mid f(z) \ne 0\}$ of a vertex $u$ under
labeling $f$. -/
noncomputable def activeNeighborFinset (G : SimpleGraph V) (f : V → ℕ) (u : V) : Finset V := by
  classical exact Finset.univ.filter fun z : V ↦ G.Adj u z ∧ f z ≠ 0

lemma activeNeighborFinset_def (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    activeNeighborFinset G f u = by
      classical exact Finset.univ.filter fun z : V ↦ G.Adj u z ∧ f z ≠ 0 := rfl

@[simp] lemma mem_activeNeighborFinset {G : SimpleGraph V} {f : V → ℕ} {u z : V} :
    z ∈ activeNeighborFinset G f u ↔ G.Adj u z ∧ f z ≠ 0 := by
  classical simp [activeNeighborFinset]

/-- The active closed neighborhood $AN[u] = AN(u) \cup \{u\}$ of a vertex $u$ under labeling $f$. -/
noncomputable def activeClosedNeighborFinset (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    Finset V := by
  classical exact insert u (activeNeighborFinset G f u)

/-- The literal intersection $AN(u) \cap \{u\}$ of the active open neighborhood and $\{u\}$. -/
noncomputable def literalActiveIntersectionFinset (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    Finset V := by
  classical exact activeNeighborFinset G f u ∩ {u}

/-- Because a simple graph has no self-loops ($u \notin N(u)$), the intersection
$AN(u) \cap \{u\}$ is always empty. -/
@[simp]
theorem literalActiveIntersectionFinset_eq_empty (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    literalActiveIntersectionFinset G f u = ∅ := by
  classical
  ext z
  simp only [literalActiveIntersectionFinset, activeNeighborFinset, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  rintro ⟨huz, _⟩ rfl
  exact G.ne_of_adj huz rfl

/-- The literal $[k]$-Roman domination condition evaluated over the empty intersection
$AN(u) \cap \{u\}$. -/
def IsLiteralKRomanDominatingFunction (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ u, f u ≤ k + 1) ∧
  ∀ u, f u ≤ k →
    (activeNeighborFinset G f u).card + k ≤ ∑ z ∈ literalActiveIntersectionFinset G f u, f z

/-- Under the literal intersection $AN(u) \cap \{u\}$, every $[k]$-Roman dominating function
with $k \ge 1$ is forced to equal $k + 1$ at every vertex. -/
theorem eq_succ_of_isLiteralKRomanDominatingFunction {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    {f : V → ℕ} (hf : IsLiteralKRomanDominatingFunction G k f) (u : V) : f u = k + 1 := by
  have hle := hf.1 u
  by_contra hne
  have hcond := hf.2 u (by omega)
  rw [literalActiveIntersectionFinset_eq_empty, Finset.sum_empty] at hcond
  omega

@[simp]
lemma card_activeClosedNeighborFinset (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    (activeClosedNeighborFinset G f u).card = (activeNeighborFinset G f u).card + 1 := by
  classical
  rw [activeClosedNeighborFinset, Finset.card_insert_of_notMem]
  simp only [activeNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  intro huz
  exact absurd rfl (G.ne_of_adj huz)

@[simp]
lemma sum_activeClosedNeighborFinset (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    ∑ z ∈ activeClosedNeighborFinset G f u, f z =
      f u + ∑ z ∈ activeNeighborFinset G f u, f z := by
  classical
  rw [activeClosedNeighborFinset, Finset.sum_insert]
  simp only [activeNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  intro huz
  exact absurd rfl (G.ne_of_adj huz)

/-- A $[k]$-Roman dominating function ($k$RDF) on $G$: a function
$f : V \to \{0, 1, \dots, k + 1\}$ such that every vertex $u \in V$ with $f(u) \le k$ satisfies
$\sum_{z \in AN[u]} f(z) \ge |AN(u)| + k$. -/
def IsKRomanDominatingFunction (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ u, f u ≤ k + 1) ∧
  ∀ u, f u ≤ k →
    (activeNeighborFinset G f u).card + k ≤ ∑ z ∈ activeClosedNeighborFinset G f u, f z

lemma isKRomanDominatingFunction_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsKRomanDominatingFunction G k f ↔
      (∀ u, f u ≤ k + 1) ∧
      ∀ u, f u ≤ k →
        (activeNeighborFinset G f u).card + k ≤ ∑ z ∈ activeClosedNeighborFinset G f u, f z :=
  Iff.rfl

@[simp]
lemma isKRomanDominatingFunction_const_succ (G : SimpleGraph V) (k : ℕ) :
    IsKRomanDominatingFunction G k (fun _ ↦ k + 1) :=
  ⟨fun _ ↦ le_rfl, fun _ h ↦ absurd h (Nat.not_le_of_gt (Nat.lt_succ_self k))⟩

/-- Excess-weight reformulation of the $[k]$-Roman domination condition: for every $u$ with
$f(u) \le k$, $f(u) + \sum_{z \in AN(u)} (f(z) - 1) \ge k$. -/
theorem isKRomanDominatingFunction_iff_sum_sub_one (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsKRomanDominatingFunction G k f ↔
      (∀ u, f u ≤ k + 1) ∧
      ∀ u, f u ≤ k → k ≤ f u + ∑ z ∈ activeNeighborFinset G f u, (f z - 1) := by
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  rw [sum_activeClosedNeighborFinset]
  have hsum : ∑ z ∈ activeNeighborFinset G f u, f z =
      (activeNeighborFinset G f u).card + ∑ z ∈ activeNeighborFinset G f u, (f z - 1) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hne : f z ≠ 0 := by
      classical
      exact (Finset.mem_filter.mp hz).2.2
    omega
  omega

/-- Fiberwise decomposition of the active-neighbor excess sum
$\sum_{z \in AN(u)} (f(z) - 1) = \sum_{j=0}^{m} (j - 1) \cdot |N_j(u)|$ for any bounded labeling
$f \le m$. -/
theorem sum_activeNeighborFinset_sub_one_eq_sum_range (G : SimpleGraph V) {f : V → ℕ} {m : ℕ}
    (hfm : ∀ z, f z ≤ m) (u : V) :
    ∑ z ∈ activeNeighborFinset G f u, (f z - 1) =
      ∑ j ∈ Finset.range (m + 1), (j - 1) * neighborCountEq G f u j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.range (m + 1))
    (fun z _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hfm z)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = 0
  · subst hj
    simp only [Nat.zero_sub, zero_mul]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    simp only [Finset.mem_filter, activeNeighborFinset, Finset.mem_univ, true_and] at hz
    exact absurd hz.2 hz.1.2
  · have hfilter : (activeNeighborFinset G f u).filter (fun z ↦ f z = j) =
        Finset.univ.filter (fun z : V ↦ G.Adj u z ∧ f z = j) := by
      ext z
      simp only [Finset.mem_filter, activeNeighborFinset, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hadj, _⟩, hfz⟩ ↦ ⟨hadj, hfz⟩, fun ⟨hadj, hfz⟩ ↦ ⟨⟨hadj, hfz ▸ hj⟩, hfz⟩⟩
    rw [hfilter, Finset.sum_congr rfl (fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2.2]),
      Finset.sum_const, smul_eq_mul, mul_comm, neighborCountEq_def]

/-- The **$[k]$-Roman domination number** $\gamma_{[kR]}(G)$: the minimum weight of a
$[k]$-Roman dominating function on $G$. -/
noncomputable def kRomanDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {w : ℕ | ∃ f : V → ℕ, IsKRomanDominatingFunction G k f ∧ labelingWeight f = w}

lemma kRomanDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    kRomanDominationNumber G k =
      sInf {w : ℕ | ∃ f : V → ℕ, IsKRomanDominatingFunction G k f ∧ labelingWeight f = w} := rfl

/-- Every finite graph admits a $[k]$-Roman dominating function achieving $\gamma_{[kR]}(G)$. -/
theorem exists_isKRomanDominatingFunction_eq_kRomanDominationNumber (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, IsKRomanDominatingFunction G k f ∧
      labelingWeight f = kRomanDominationNumber G k := by
  rw [kRomanDominationNumber_def]
  exact Nat.sInf_mem
    (s := {w : ℕ | ∃ f : V → ℕ, IsKRomanDominatingFunction G k f ∧ labelingWeight f = w})
    ⟨Fintype.card V * (k + 1), fun _ ↦ k + 1, isKRomanDominatingFunction_const_succ G k, by simp⟩

lemma kRomanDominationNumber_le_of_isKRomanDominatingFunction {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : IsKRomanDominatingFunction G k f) :
    kRomanDominationNumber G k ≤ labelingWeight f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- A $[1]$-Roman dominating function is equivalent to a Roman dominating function. -/
theorem isKRomanDominatingFunction_one_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsKRomanDominatingFunction G 1 f ↔ IsRomanDominatingFunction G f := by
  rw [isKRomanDominatingFunction_iff_sum_sub_one, isRomanDominatingFunction_def]
  refine and_congr_right fun hf2 ↦ ?_
  have hsum (u : V) : ∑ z ∈ activeNeighborFinset G f u, (f z - 1) = neighborCountEq G f u 2 := by
    rw [sum_activeNeighborFinset_sub_one_eq_sum_range G hf2 u, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp
  refine ⟨fun h v hv0 ↦ ?_, fun h u hu1 ↦ ?_⟩
  · have h1 := h v (by omega)
    rw [hv0, hsum v, zero_add] at h1
    exact (one_le_neighborCountEq_iff G f v 2).mp h1
  · rw [hsum u]
    rcases (by omega : f u = 0 ∨ f u = 1) with hu0 | hu1'
    · rw [hu0, zero_add]
      exact (one_le_neighborCountEq_iff G f u 2).mpr (h u hu0)
    · omega

/-- $\gamma_{[1R]}(G)$ equals the Roman domination number $\gamma_R(G)$. -/
theorem kRomanDominationNumber_one (G : SimpleGraph V) :
    kRomanDominationNumber G 1 = romanDominationNumber G := by
  simp only [kRomanDominationNumber_def, romanDominationNumber_def,
    isKRomanDominatingFunction_one_iff]

/-- A $[2]$-Roman dominating function is equivalent to a double Roman dominating function. -/
theorem isKRomanDominatingFunction_two_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsKRomanDominatingFunction G 2 f ↔ IsDoubleRomanDominatingFunction G f := by
  rw [isKRomanDominatingFunction_iff_sum_sub_one, isDoubleRomanDominatingFunction_def]
  refine and_congr_right fun hf3 ↦ ?_
  have hsum (u : V) : ∑ z ∈ activeNeighborFinset G f u, (f z - 1) =
      neighborCountEq G f u 2 + 2 * neighborCountEq G f u 3 := by
    rw [sum_activeNeighborFinset_sub_one_eq_sum_range G hf3 u, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hge2 (u : V) : neighborCountEq G f u 2 + neighborCountEq G f u 3 =
      neighborCountGe G f u 2 := by
    have hsplit : neighborCountEq G f u 2 + neighborCountGe G f u 3 = neighborCountGe G f u 2 :=
      neighborCountEq_add_neighborCountGe_succ G f u 2
    have hsplit3 : neighborCountEq G f u 3 + neighborCountGe G f u 4 = neighborCountGe G f u 3 :=
      neighborCountEq_add_neighborCountGe_succ G f u 3
    have hge4 : neighborCountGe G f u 4 = 0 :=
      neighborCountGe_eq_zero_of_forall_lt G u fun z ↦ by have := hf3 z; omega
    omega
  refine ⟨fun h ↦ ⟨fun v hv0 ↦ ?_, fun v hv1 ↦ ?_⟩, fun ⟨h0, h1⟩ u hu2 ↦ ?_⟩
  · have hv := h v (by omega)
    rw [hv0, hsum v, zero_add] at hv
    by_cases h3 : 1 ≤ neighborCountEq G f v 3
    · exact Or.inl ((one_le_neighborCountEq_iff G f v 3).mp h3)
    · exact Or.inr ((two_le_neighborCountEq_iff G f v 2).mp (by omega))
  · have hv := h v (by omega)
    rw [hv1, hsum v] at hv
    have := hge2 v
    exact (one_le_neighborCountGe_iff G f v 2).mp (by omega)
  · rw [hsum u]
    rcases (by omega : f u = 0 ∨ f u = 1 ∨ f u = 2) with hu0 | hu1 | hu2'
    · rcases h0 u hu0 with h3 | h22
      · have := (one_le_neighborCountEq_iff G f u 3).mpr h3; omega
      · have := (two_le_neighborCountEq_iff G f u 2).mpr h22; omega
    · have := (one_le_neighborCountGe_iff G f u 2).mpr (h1 u hu1)
      have := hge2 u; omega
    · omega

/-- $\gamma_{[2R]}(G)$ equals the double Roman domination number $\gamma_{dR}(G)$. -/
theorem kRomanDominationNumber_two (G : SimpleGraph V) :
    kRomanDominationNumber G 2 = doubleRomanDominationNumber G := by
  simp only [kRomanDominationNumber_def, doubleRomanDominationNumber_def,
    isKRomanDominatingFunction_two_iff]

end KRoman

end Papers.arxiv_2305_00730
