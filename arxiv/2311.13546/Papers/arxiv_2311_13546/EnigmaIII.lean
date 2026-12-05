module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Ayanzadeh, Ahmad Mousavi, Amirhossein
   Basareh, Narges Alavisamani, Kazem Taram, "Enigma: Application-Layer Privacy for Quantum
   Optimization on Untrusted Computers", arXiv:2311.13546, https://arxiv.org/abs/2311.13546.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import Papers.arxiv_2311_13546.EnigmaII

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enigma-III: Regularizing Qubits via Erdős–Kelly (arXiv:2311.13546, Section 6)

Formalizes Section 6 (`sect:enigma_3`, `main.tex:1066-1220`) of `arXiv:2311.13546`:
the Erdős–Kelly (1963) necessary and sufficient conditions for embedding any finite simple graph
`G` as an induced subgraph of a `d*`-regular simple graph by adding `m` decoy vertices (proved
unconditionally under standard Lean axioms by reusing
`PaperLib.Combinatorics.SimpleGraph.ErdosGallai`), existence and linear search upper bound `m ≤ n`
for `d* < n` (in particular `d* = Δ(G)`), the sharpness example when `d* ≥ n`, the residual-risk
bound `Δ(G) ≤ d*` (`main.tex:1218`), the full end-to-end Enigma-III regularization-and-recovery
theorem, and concrete non-degenerate benchmark witnesses (including the 4-vertex Dragon graph from
`fig:e3_example`, `main.tex:1090`).

## Main definitions

* `deficiency`, `totalDeficiency`: vertex deficiency `eᵢ = d* - dᵢ` (`eqn:e_i`) and total
  deficiency `s = ∑ eᵢ` (`main.tex:1100-1108`).
* `IsErdosKellyAdmissible`: the four Erdős–Kelly conditions (`main.tex:1111-1117`).
* `HasRegularExtension`: existence of a `d*`-regular simple graph on `V ⊕ Fin m` containing `G`
  as its induced subgraph on `V`.
* `minRegularizationDecoys`: the minimum admissible decoy count `m` (`main.tex:1119`).
* `dragonGraph`, `dragonIsing`: concrete 4-qubit Dragon-graph benchmark (`fig:e3_example`).

## Main results

* `erdos_kelly_regularization_iff`:
  `HasRegularExtension G dStar m ↔ IsErdosKellyAdmissible G dStar m`
  (`main.tex:1111-1117`, citing Erdős–Kelly 1963).
* `minRegularizationDecoys_le_card`, `minRegularizationDecoys_maxDegree_le_card`:
  when `d* < n` (in particular `d* = Δ(G)`), the minimal `m` satisfies `m ≤ n` (`main.tex:1121`).
* `degree_le_of_hasRegularExtension`, `maxDegree_le_of_hasRegularExtension`: residual-risk degree
  upper bound (`main.tex:1218`).
* `enigmaIII_regular_and_recovery`: end-to-end Enigma-III theorem achieving both `d*`-regularity
  of the obfuscated problem graph and guaranteed global-minimum recovery.
* `enigma_nonvacuity_witness`: unconditional joint non-vacuity witness on the 4-qubit Dragon
  graph Hamiltonian exercising `AR ≤ 1`, Enigma-I, Enigma-II, and Enigma-III.
-/

public section

namespace Papers.arxiv_2311_13546

open Finset Matrix SimpleGraph

/-! ### Erdős–Kelly deficiency and admissibility definitions -/

/-- Vertex deficiency `eᵢ = d* - dᵢ` (`eqn:e_i`, `main.tex:1102`). -/
def deficiency {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dStar : ℕ) (v : V) : ℕ :=
  dStar - G.degree v

/-- Total graph deficiency `s = ∑ v, e_v` (`main.tex:1107`). -/
def totalDeficiency {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dStar : ℕ) : ℕ :=
  ∑ v : V, deficiency G dStar v

/-- The four Erdős–Kelly (1963) conditions for `d*`-regularizing a simple graph `G` with `m`
decoy vertices (`main.tex:1111-1117`):
1. `s ≤ m * d*` (`m d* ≥ s`);
2. `(d* + 1) * m ≤ m * m + s` (equivalently `m² - (d* + 1)m + s ≥ 0` in `ℤ`);
3. `∀ v, e_v ≤ m` (`m ≥ max(eᵢ)`);
4. `Even ((m + |V|) * d*)`. -/
def IsErdosKellyAdmissible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dStar m : ℕ) : Prop :=
  totalDeficiency G dStar ≤ m * dStar ∧
    (dStar + 1) * m ≤ m * m + totalDeficiency G dStar ∧
    (∀ v : V, deficiency G dStar v ≤ m) ∧
    Even ((m + Fintype.card V) * dStar)

/-- Characterization of `IsErdosKellyAdmissible` with Condition 2 written in its signed integer
form `m² - (d* + 1)m + s ≥ 0` (`main.tex:1114`). -/
theorem isErdosKellyAdmissible_int_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dStar m : ℕ) :
    IsErdosKellyAdmissible G dStar m ↔
      totalDeficiency G dStar ≤ m * dStar ∧
        (0 : ℤ) ≤ (m : ℤ) ^ 2 - ((dStar : ℤ) + 1) * (m : ℤ) + (totalDeficiency G dStar : ℤ) ∧
        (∀ v : V, deficiency G dStar v ≤ m) ∧
        Even ((m + Fintype.card V) * dStar) := by
  unfold IsErdosKellyAdmissible
  have h2 :
      (dStar + 1) * m ≤ m * m + totalDeficiency G dStar ↔
        (0 : ℤ) ≤ (m : ℤ) ^ 2 - ((dStar : ℤ) + 1) * (m : ℤ) + (totalDeficiency G dStar : ℤ) := by
    constructor <;> intro h <;> zify at h ⊢ <;> nlinarith
  tauto

/-- `G` admits a `d*`-regular extension with `m` decoy vertices if there exists a `d*`-regular
simple graph `G'` on `V ⊕ Fin m` whose induced subgraph on `V` is `G` (`main.tex:1069`). -/
def HasRegularExtension {V : Type*} [Fintype V] (G : SimpleGraph V) (dStar m : ℕ) : Prop :=
  ∃ (G' : SimpleGraph (V ⊕ Fin m)) (_ : DecidableRel G'.Adj),
    (∀ u v : V, G'.Adj (.inl u) (.inl v) ↔ G.Adj u v) ∧
    G'.IsRegularOfDegree dStar

/-! ### Degree-splitting helpers on `V ⊕ Fin m` -/

/-- Degree of an original vertex `Sum.inl v` in a graph `G'` on `V ⊕ Fin m` equals the count of
its `V`-neighbors plus the count of its `Fin m`-neighbors. -/
private theorem degree_inl_eq_add {V : Type*} [Fintype V] {m : ℕ}
    (G' : SimpleGraph (V ⊕ Fin m)) [DecidableRel G'.Adj] (v : V) :
    G'.degree (.inl v) =
      #(Finset.univ.filter fun u : V ↦ G'.Adj (.inl v) (.inl u)) +
        #(Finset.univ.filter fun y : Fin m ↦ G'.Adj (.inl v) (.inr y)) := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hcard :=
    Fintype.card_sum (α := {u : V // G'.Adj (.inl v) (.inl u)})
      (β := {y : Fin m // G'.Adj (.inl v) (.inr y)})
  have heq :
      {w : V ⊕ Fin m // G'.Adj (.inl v) w} ≃
        {u : V // G'.Adj (.inl v) (.inl u)} ⊕ {y : Fin m // G'.Adj (.inl v) (.inr y)} :=
    { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
        | .inl u, hw => .inl ⟨u, hw⟩
        | .inr y, hw => .inr ⟨y, hw⟩
      invFun := fun s ↦ match s with
        | .inl ⟨u, hw⟩ => ⟨.inl u, hw⟩
        | .inr ⟨y, hw⟩ => ⟨.inr y, hw⟩
      left_inv := fun ⟨w, hw⟩ ↦ by cases w <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨u, hw⟩ | ⟨y, hw⟩ <;> rfl }
  have hc1 := Fintype.card_congr heq
  rw [hcard, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype] at hc1
  exact hc1

/-- Degree of a decoy vertex `Sum.inr y` in a graph `G'` on `V ⊕ Fin m` equals the count of
its `V`-neighbors plus the count of its `Fin m`-neighbors. -/
private theorem degree_inr_eq_add {V : Type*} [Fintype V] {m : ℕ}
    (G' : SimpleGraph (V ⊕ Fin m)) [DecidableRel G'.Adj] (y : Fin m) :
    G'.degree (.inr y) =
      #(Finset.univ.filter fun u : V ↦ G'.Adj (.inr y) (.inl u)) +
        #(Finset.univ.filter fun y' : Fin m ↦ G'.Adj (.inr y) (.inr y')) := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hcard :=
    Fintype.card_sum (α := {u : V // G'.Adj (.inr y) (.inl u)})
      (β := {y' : Fin m // G'.Adj (.inr y) (.inr y')})
  have heq :
      {w : V ⊕ Fin m // G'.Adj (.inr y) w} ≃
        {u : V // G'.Adj (.inr y) (.inl u)} ⊕ {y' : Fin m // G'.Adj (.inr y) (.inr y')} :=
    { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
        | .inl u, hw => .inl ⟨u, hw⟩
        | .inr y', hw => .inr ⟨y', hw⟩
      invFun := fun s ↦ match s with
        | .inl ⟨u, hw⟩ => ⟨.inl u, hw⟩
        | .inr ⟨y', hw⟩ => ⟨.inr y', hw⟩
      left_inv := fun ⟨w, hw⟩ ↦ by cases w <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨u, hw⟩ | ⟨y', hw⟩ <;> rfl }
  have hc1 := Fintype.card_congr heq
  rw [hcard, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype] at hc1
  exact hc1

/-! ### Residual-risk degree bound and necessity of Erdős–Kelly conditions -/

/-- **Residual-risk upper bound** (`main.tex:1218`): if `G` admits a `d*`-regular extension, then
every vertex degree of `G` is at most `d*`. -/
theorem degree_le_of_hasRegularExtension {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {dStar m : ℕ} (h : HasRegularExtension G dStar m) (v : V) :
    G.degree v ≤ dStar := by
  rcases h with ⟨G', hdec, hext, hreg⟩
  have hdeg := degree_inl_eq_add G' v
  have hGv : #(Finset.univ.filter fun u : V ↦ G'.Adj (.inl v) (.inl u)) = G.degree v := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    congr 1
    ext u
    simp [hext]
  have hregv : G'.degree (.inl v) = dStar := hreg (.inl v)
  omega

/-- Residual-risk upper bound on the maximum degree: `G.maxDegree ≤ d*` (`main.tex:1218`). -/
theorem maxDegree_le_of_hasRegularExtension {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {dStar m : ℕ} (h : HasRegularExtension G dStar m) :
    G.maxDegree ≤ dStar := by
  by_cases hne : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact degree_le_of_hasRegularExtension G h v
  · rw [not_nonempty_iff] at hne
    have h0 : G.maxDegree = 0 := by simp [SimpleGraph.maxDegree]
    omega

/-- **Necessity of the four Erdős–Kelly conditions** (`main.tex:1111-1117`). -/
theorem hasRegularExtension_implies_isErdosKellyAdmissible {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {dStar m : ℕ}
    (h : HasRegularExtension G dStar m) :
    IsErdosKellyAdmissible G dStar m := by
  rcases h with ⟨G', hdec, hext, hreg⟩
  let c : V → ℕ := fun v ↦ #(Finset.univ.filter fun y : Fin m ↦ G'.Adj (.inl v) (.inr y))
  let b : Fin m → ℕ := fun y ↦ #(Finset.univ.filter fun v : V ↦ G'.Adj (.inr y) (.inl v))
  let a : Fin m → ℕ := fun y ↦ #(Finset.univ.filter fun y' : Fin m ↦ G'.Adj (.inr y) (.inr y'))
  have hc_eq : ∀ v : V, c v = deficiency G dStar v := by
    intro v
    have hdeg := degree_inl_eq_add G' v
    have hGv : #(Finset.univ.filter fun u : V ↦ G'.Adj (.inl v) (.inl u)) = G.degree v := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
      congr 1; ext u; simp [hext]
    have hregv : G'.degree (.inl v) = dStar := hreg (.inl v)
    change #(Finset.univ.filter fun y : Fin m ↦ G'.Adj (.inl v) (.inr y)) = dStar - G.degree v
    omega
  have hba : ∀ y : Fin m, b y + a y = dStar := by
    intro y
    have hdeg := degree_inr_eq_add G' y
    have hregy : G'.degree (.inr y) = dStar := hreg (.inr y)
    change #(Finset.univ.filter fun u : V ↦ G'.Adj (.inr y) (.inl u)) +
        #(Finset.univ.filter fun y' : Fin m ↦ G'.Adj (.inr y) (.inr y')) = dStar
    omega
  have hdouble : ∑ y : Fin m, b y = totalDeficiency G dStar := by
    have hsum1 : ∑ y : Fin m, b y =
        ∑ y : Fin m, ∑ v : V, if G'.Adj (.inl v) (.inr y) then 1 else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [b, Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [G'.adj_comm]
    have hsum2 : totalDeficiency G dStar =
        ∑ v : V, ∑ y : Fin m, if G'.Adj (.inl v) (.inr y) then 1 else 0 := by
      unfold totalDeficiency
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← hc_eq v]
      simp only [c, Finset.card_filter]
    rw [hsum1, hsum2, Finset.sum_comm]
  have hcond1 : totalDeficiency G dStar ≤ m * dStar := by
    rw [← hdouble]
    calc
      ∑ y : Fin m, b y ≤ ∑ _y : Fin m, dStar :=
        Finset.sum_le_sum fun y _ ↦ by have := hba y; omega
      _ = m * dStar := by simp
  have hcond2 : (dStar + 1) * m ≤ m * m + totalDeficiency G dStar := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have ha_lt : ∀ y : Fin m, a y + 1 ≤ m := by
        intro y
        have hnot : y ∉ Finset.univ.filter (fun y' : Fin m ↦ G'.Adj (.inr y) (.inr y')) := by
          simp
        have hlt : a y < #(Finset.univ : Finset (Fin m)) :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.filter_subset _ _, fun heq ↦ hnot (heq.symm ▸ Finset.mem_univ y)⟩)
        simpa using hlt
      have hstep : ∀ y : Fin m, dStar + 1 ≤ m + b y := by
        intro y
        have h1 := hba y
        have h2 := ha_lt y
        omega
      calc
        (dStar + 1) * m = ∑ _y : Fin m, (dStar + 1) := by simp [mul_comm]
        _ ≤ ∑ y : Fin m, (m + b y) := Finset.sum_le_sum fun y _ ↦ hstep y
        _ = m * m + totalDeficiency G dStar := by
          rw [Finset.sum_add_distrib, hdouble]
          simp
  have hcond3 : ∀ v : V, deficiency G dStar v ≤ m := by
    intro v
    rw [← hc_eq v]
    have hle := Finset.card_le_univ (Finset.univ.filter fun y : Fin m ↦ G'.Adj (.inl v) (.inr y))
    simpa [c] using hle
  have hcond4 : Even ((m + Fintype.card V) * dStar) := by
    have hhand := G'.sum_degrees_eq_twice_card_edges
    have hsum : ∑ u : V ⊕ Fin m, G'.degree u = (m + Fintype.card V) * dStar := by
      calc
        ∑ u : V ⊕ Fin m, G'.degree u = ∑ _u : V ⊕ Fin m, dStar :=
          Finset.sum_congr rfl fun u _ ↦ hreg u
        _ = Fintype.card (V ⊕ Fin m) * dStar := by simp
        _ = (m + Fintype.card V) * dStar := by rw [Fintype.card_sum, Fintype.card_fin, add_comm]
    rw [hsum] at hhand
    exact ⟨#G'.edgeFinset, by omega⟩
  exact ⟨hcond1, hcond2, hcond3, hcond4⟩

/-! ### Sufficiency of Erdős–Kelly conditions via cyclic bipartite assignment and Erdős–Gallai -/

/-- Prefix sum `∑_{j < i} e j` for a sequence `e : Fin n → ℕ`. -/
private def prefixSum {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin n with j < i, e j

/-- Prefix sums partition `[0, ∑ e)` into disjoint half-open intervals
`[prefixSum e i, prefixSum e i + e i)`. -/
private theorem prefixSum_add_le_sum {n : ℕ} (e : Fin n → ℕ) (i : Fin n) :
    prefixSum e i + e i ≤ ∑ j : Fin n, e j := by
  have hle : ∑ j : Fin n with j ≤ i, e j = prefixSum e i + e i := by
    unfold prefixSum
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j < i) {i} := by
      rw [Finset.disjoint_singleton_right]
      simp
    have hunion : (Finset.univ.filter fun j : Fin n ↦ j ≤ i) =
        (Finset.univ.filter fun j : Fin n ↦ j < i) ∪ {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      exact le_iff_lt_or_eq
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  rw [← hle]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Prefix-sum monotonicity: if `i < j`, then `prefixSum e i + e i ≤ prefixSum e j`. -/
private theorem prefixSum_add_le_prefixSum_of_lt {n : ℕ} (e : Fin n → ℕ) {i j : Fin n}
    (hij : i < j) : prefixSum e i + e i ≤ prefixSum e j := by
  have hle : ∑ k : Fin n with k ≤ i, e k = prefixSum e i + e i := by
    unfold prefixSum
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ k < i) {i} := by
      rw [Finset.disjoint_singleton_right]
      simp
    have hunion : (Finset.univ.filter fun k : Fin n ↦ k ≤ i) =
        (Finset.univ.filter fun k : Fin n ↦ k < i) ∪ {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      exact le_iff_lt_or_eq
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  rw [← hle]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨Finset.mem_univ k, lt_of_le_of_lt hk.2 hij⟩

/-- Every `t < ∑ i, e i` lies in a unique interval `[prefixSum e i, prefixSum e i + e i)`. -/
private theorem existsUnique_prefixSum_interval {n : ℕ} (e : Fin n → ℕ) {t : ℕ}
    (ht : t < ∑ i : Fin n, e i) :
    ∃! i : Fin n, prefixSum e i ≤ t ∧ t < prefixSum e i + e i := by
  have hex : ∃ i : Fin n, prefixSum e i ≤ t ∧ t < prefixSum e i + e i := by
    induction n with
    | zero =>
      simp at ht
    | succ n ih =>
      have hsplit : ∑ i : Fin (n + 1), e i = (∑ i : Fin n, e i.castSucc) + e (Fin.last n) :=
        Fin.sum_univ_castSucc e
      have hpref_last : prefixSum e (Fin.last n) = ∑ i : Fin n, e i.castSucc := by
        unfold prefixSum
        have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ j < Fin.last n) =
            Finset.univ.map Fin.castSuccEmb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          constructor
          · intro hj
            exact ⟨⟨j.val, hj⟩, rfl⟩
          · rintro ⟨k, rfl⟩
            exact k.isLt
        rw [hfilt, Finset.sum_map]
        rfl
      by_cases hlt : t < ∑ i : Fin n, e i.castSucc
      · obtain ⟨i, hi1, hi2⟩ := ih (fun k ↦ e k.castSucc) hlt
        refine ⟨i.castSucc, ?_, ?_⟩
        · have hpeq : prefixSum e i.castSucc = prefixSum (fun k ↦ e k.castSucc) i := by
            unfold prefixSum
            have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ j < i.castSucc) =
                (Finset.univ.filter fun k : Fin n ↦ k < i).map Fin.castSuccEmb := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Fin.castSuccEmb_apply]
              constructor
              · intro hj
                have hjlt : j.val < n := lt_trans hj i.isLt
                exact ⟨⟨j.val, hjlt⟩, hj, rfl⟩
              · rintro ⟨k, hk, rfl⟩
                exact hk
            rw [hfilt, Finset.sum_map]
            rfl
          rw [hpeq]
          exact hi1
        · have hpeq : prefixSum e i.castSucc = prefixSum (fun k ↦ e k.castSucc) i := by
            unfold prefixSum
            have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ j < i.castSucc) =
                (Finset.univ.filter fun k : Fin n ↦ k < i).map Fin.castSuccEmb := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Fin.castSuccEmb_apply]
              constructor
              · intro hj
                have hjlt : j.val < n := lt_trans hj i.isLt
                exact ⟨⟨j.val, hjlt⟩, hj, rfl⟩
              · rintro ⟨k, hk, rfl⟩
                exact hk
            rw [hfilt, Finset.sum_map]
            rfl
          rw [hpeq]
          exact hi2
      · refine ⟨Fin.last n, ?_, ?_⟩
        · rw [hpref_last]; omega
        · rw [hpref_last, ← hsplit]; exact ht
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  rcases lt_trichotomy j i with hji | rfl | hij
  · have := prefixSum_add_le_prefixSum_of_lt e hji
    omega
  · rfl
  · have := prefixSum_add_le_prefixSum_of_lt e hij
    omega

/-- Cyclic bipartite adjacency between `Fin n` and `Fin m` realizing left degrees `e i` and
nearly-equal right degrees `⌊s/m⌋` or `⌊s/m⌋ + 1`. -/
private def cyclicCrossAdj {n m : ℕ} (e : Fin n → ℕ) (i : Fin n) (y : Fin m) : Prop :=
  ∃ k : ℕ, k < e i ∧ (prefixSum e i + k) % m = y.val

/-- Injectivity of `k ↦ (a + k) % m` on `{0, …, m - 1}`. -/
private theorem nat_add_mod_inj {a k₁ k₂ m : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m)
    (h : (a + k₁) % m = (a + k₂) % m) : k₁ = k₂ := by
  have hle : ∀ x y : ℕ, x < m → y < m → x ≤ y → (a + x) % m = (a + y) % m → x = y := by
    intro x y hx hy hxy hmod
    have hdvd : m ∣ (a + y) - (a + x) := (Nat.modEq_iff_dvd' (by omega)).1 hmod
    have hsub : (a + y) - (a + x) = y - x := by omega
    rw [hsub] at hdvd
    have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rcases le_total k₁ k₂ with h12 | h21
  · exact hle k₁ k₂ hk₁ hk₂ h12 h
  · exact (hle k₂ k₁ hk₂ hk₁ h21 h.symm).symm

private theorem cyclicCrossAdj_left_degree {n m : ℕ} (hm : 0 < m) {e : Fin n → ℕ}
    (he : ∀ i, e i ≤ m) (i : Fin n) [DecidablePred fun y : Fin m ↦ cyclicCrossAdj e i y] :
    #(Finset.univ.filter fun y : Fin m ↦ cyclicCrossAdj e i y) = e i := by
  let f : Fin (e i) → Fin m := fun k ↦ ⟨(prefixSum e i + k.val) % m, Nat.mod_lt _ hm⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hval : (prefixSum e i + k₁.val) % m = (prefixSum e i + k₂.val) % m :=
      congrArg (Fin.val : Fin m → ℕ) h
    have hk₁ : k₁.val < m := lt_of_lt_of_le k₁.isLt (he i)
    have hk₂ : k₂.val < m := lt_of_lt_of_le k₂.isLt (he i)
    exact Fin.ext (nat_add_mod_inj hk₁ hk₂ hval)
  have himg : Finset.univ.image f = Finset.univ.filter fun y : Fin m ↦ cyclicCrossAdj e i y := by
    ext y
    rw [Finset.mem_image, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, cyclicCrossAdj]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, k.isLt, rfl⟩
    · rintro ⟨k, hk, hmod⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      ext
      exact hmod
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private theorem cyclicCrossAdj_right_degree {n m : ℕ} (hm : 0 < m) {e : Fin n → ℕ}
    (he : ∀ i, e i ≤ m) (y : Fin m) [DecidablePred (fun i : Fin n ↦ cyclicCrossAdj e i y)] :
    #(Finset.univ.filter fun i : Fin n ↦ cyclicCrossAdj e i y) =
      if y.val < (∑ i : Fin n, e i) % m then (∑ i : Fin n, e i) / m + 1
      else (∑ i : Fin n, e i) / m := by
  set s := ∑ i : Fin n, e i
  set target := if y.val < s % m then s / m + 1 else s / m
  have hcard_t : #(Finset.univ.filter fun t : Fin s ↦ t.val % m = y.val) = target := by
    let g : Fin target → Fin s := fun q ↦ ⟨q.val * m + y.val, by
      have hq := q.isLt
      have hdiv := Nat.div_add_mod s m
      have hy_lt : y.val < m := y.isLt
      by_cases hy : y.val < s % m
      · simp only [target, hy, ↓reduceIte] at hq
        have hqle : q.val ≤ s / m := by omega
        have hmul : q.val * m ≤ (s / m) * m := Nat.mul_le_mul_right m hqle
        linarith
      · simp only [target, hy, ↓reduceIte] at hq
        have hqle : q.val + 1 ≤ s / m := hq
        have hmul : (q.val + 1) * m ≤ (s / m) * m := Nat.mul_le_mul_right m hqle
        have hdist : (q.val + 1) * m = q.val * m + m := by ring
        have hcomm : (s / m) * m = m * (s / m) := Nat.mul_comm (s / m) m
        omega⟩
    have hg_inj : Function.Injective g := by
      intro q₁ q₂ h
      have hval : q₁.val * m + y.val = q₂.val * m + y.val := congrArg Fin.val h
      ext
      have hmul : q₁.val * m = q₂.val * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm hmul
    have himg : Finset.univ.image g = Finset.univ.filter fun t : Fin s ↦ t.val % m = y.val := by
      ext t
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨q, rfl⟩
        change (q.val * m + y.val) % m = y.val
        rw [Nat.mul_add_mod_of_lt y.isLt]
      · intro hmod
        have hq_lt : t.val / m < target := by
          have ht := t.isLt
          have hdiv := Nat.div_add_mod t.val m
          have hsdiv := Nat.div_add_mod s m
          by_cases hy : y.val < s % m
          · simp only [target, hy, ↓reduceIte]
            by_contra hge
            have hle : s / m + 1 ≤ t.val / m := by omega
            have hmul : m * (s / m + 1) ≤ m * (t.val / m) := Nat.mul_le_mul_left m hle
            have hy_lt : y.val < m := y.isLt
            have hrem_lt : s % m < m := Nat.mod_lt s hm
            linarith
          · simp only [target, hy, ↓reduceIte]
            by_contra hge
            have hle : s / m ≤ t.val / m := by omega
            have hmul : m * (s / m) ≤ m * (t.val / m) := Nat.mul_le_mul_left m hle
            linarith
        refine ⟨⟨t.val / m, hq_lt⟩, ?_⟩
        ext
        change (t.val / m) * m + y.val = t.val
        have hdiv := Nat.div_add_mod t.val m
        rw [hmod] at hdiv
        linarith
    rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_t]
  refine Finset.card_bij
    (fun i hi ↦
      have hci : cyclicCrossAdj e i y := (Finset.mem_filter.mp hi).2
      ⟨prefixSum e i + Classical.choose hci,
        lt_of_lt_of_le (Nat.add_lt_add_left (Classical.choose_spec hci).1 _)
          (prefixSum_add_le_sum e i)⟩)
    ?_ ?_ ?_
  · intro i hi
    have hci : cyclicCrossAdj e i y := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Classical.choose_spec hci).2
  · intro i₁ hi₁ i₂ hi₂ heq
    have hc₁ : cyclicCrossAdj e i₁ y := (Finset.mem_filter.mp hi₁).2
    have hc₂ : cyclicCrossAdj e i₂ y := (Finset.mem_filter.mp hi₂).2
    have hval : prefixSum e i₁ + Classical.choose hc₁ = prefixSum e i₂ + Classical.choose hc₂ :=
      congrArg Fin.val heq
    have ht_lt : prefixSum e i₁ + Classical.choose hc₁ < s :=
      lt_of_lt_of_le (Nat.add_lt_add_left (Classical.choose_spec hc₁).1 _)
        (prefixSum_add_le_sum e i₁)
    obtain ⟨_, _, huniq⟩ := existsUnique_prefixSum_interval e ht_lt
    have hi₁_in : prefixSum e i₁ ≤ prefixSum e i₁ + Classical.choose hc₁ ∧
        prefixSum e i₁ + Classical.choose hc₁ < prefixSum e i₁ + e i₁ :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Classical.choose_spec hc₁).1 _⟩
    have hi₂_in : prefixSum e i₂ ≤ prefixSum e i₁ + Classical.choose hc₁ ∧
        prefixSum e i₁ + Classical.choose hc₁ < prefixSum e i₂ + e i₂ := by
      rw [hval]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Classical.choose_spec hc₂).1 _⟩
    exact (huniq i₁ hi₁_in).trans (huniq i₂ hi₂_in).symm
  · intro t ht
    have hmod : t.val % m = y.val := (Finset.mem_filter.mp ht).2
    obtain ⟨i, ⟨hi1, hi2⟩, _⟩ := existsUnique_prefixSum_interval e t.isLt
    have hci : cyclicCrossAdj e i y :=
      ⟨t.val - prefixSum e i, by omega, by
        have hadd : prefixSum e i + (t.val - prefixSum e i) = t.val := by omega
        rw [hadd, hmod]⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩, ?_⟩
    ext
    dsimp only
    have hspec := Classical.choose_spec hci
    have hk1 : Classical.choose hci < m := lt_of_lt_of_le hspec.1 (he i)
    have hk2 : t.val - prefixSum e i < m := lt_of_lt_of_le (by omega) (he i)
    have hmod2 : (prefixSum e i + (t.val - prefixSum e i)) % m = y.val := by
      have hadd : prefixSum e i + (t.val - prefixSum e i) = t.val := by omega
      rw [hadd, hmod]
    have hmod_eq : (prefixSum e i + Classical.choose hci) % m =
        (prefixSum e i + (t.val - prefixSum e i)) % m := hspec.2.trans hmod2.symm
    have hkeq : Classical.choose hci = t.val - prefixSum e i :=
      nat_add_mod_inj hk1 hk2 hmod_eq
    omega

/-- Every nearly-regular sequence `d j = if j < p then t + 1 else t` on `Fin m` with even sum
and `d j < m` satisfies the Erdős–Gallai criterion (hence is graphical via `PaperLib`). -/
private theorem isErdosGallai_nearlyRegular {m t p : ℕ} (hp : p ≤ m)
    (d : Fin m → ℕ) (hd : ∀ j : Fin m, d j = if j.val < p then t + 1 else t)
    (heven : Even (∑ j : Fin m, d j)) (hlt : ∀ j : Fin m, d j < m) :
    SimpleGraph.IsErdosGallai d := by
  have hanti : Antitone d := by
    intro i j hij
    rw [hd i, hd j]
    split_ifs with h1 h2 <;> omega
  have hcard_lt : ∀ a : ℕ, a ≤ m → #(Finset.univ.filter fun j : Fin m ↦ j.val < a) = a := by
    intro a ha
    let f : Fin a → Fin m := fun x ↦ ⟨x.val, lt_of_lt_of_le x.isLt ha⟩
    have hinj : Function.Injective f := fun x y h ↦
      Fin.ext (show x.val = y.val from congrArg (Fin.val : Fin m → ℕ) h)
    have himg : Finset.univ.image f = Finset.univ.filter fun j : Fin m ↦ j.val < a := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨x, rfl⟩; exact x.isLt
      · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : ∀ a : ℕ, a ≤ m → #(Finset.univ.filter fun j : Fin m ↦ a ≤ j.val) = m - a := by
    intro a ha
    have hadd := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j : Fin m ↦ j.val < a) (f := fun _ ↦ (1 : ℕ))
    have hneg : (Finset.univ.filter fun j : Fin m ↦ ¬ j.val < a) =
        Finset.univ.filter fun j : Fin m ↦ a ≤ j.val := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hneg, Finset.sum_const, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, mul_one, hcard_lt a ha, Finset.card_univ,
      Fintype.card_fin] at hadd
    omega
  have hsum_all : ∑ j : Fin m, d j = m * t + p := by
    calc
      ∑ j : Fin m, d j = ∑ j : Fin m, (t + if j.val < p then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hd j]; split_ifs <;> omega
      _ = m * t + #(Finset.univ.filter fun j : Fin m ↦ j.val < p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.sum_boole]
        simp
      _ = m * t + p := by rw [hcard_lt p hp]
  rw [SimpleGraph.isErdosGallai_iff]
  refine ⟨hanti, heven, hlt, fun k hk1 hkm ↦ ?_⟩
  have hLHS : ∑ i : Fin m with i.val < k, d i = k * t + min k p := by
    have hfilt_and :
        ((Finset.univ.filter fun i : Fin m ↦ i.val < k).filter fun i : Fin m ↦ i.val < p) =
          Finset.univ.filter fun i : Fin m ↦ i.val < min k p := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff]
    calc
      ∑ i : Fin m with i.val < k, d i
          = ∑ i : Fin m with i.val < k, (t + if i.val < p then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hd i]; split_ifs <;> omega
      _ = #(Finset.univ.filter fun i : Fin m ↦ i.val < k) * t +
            #((Finset.univ.filter fun i : Fin m ↦ i.val < k).filter fun i : Fin m ↦ i.val < p) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole]
            simp
      _ = k * t + min k p := by
            rw [hcard_lt k hkm, hfilt_and, hcard_lt (min k p) (le_trans (min_le_left _ _) hkm)]
  rw [hLHS]
  by_cases hkt : k ≤ t
  · have hmin_eq : ∑ i : Fin m with k ≤ i.val, min k (d i) = (m - k) * k := by
      calc
        ∑ i : Fin m with k ≤ i.val, min k (d i) = ∑ _i : Fin m with k ≤ _i.val, k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hd i]
          split_ifs <;> omega
        _ = (m - k) * k := by rw [Finset.sum_const, smul_eq_mul, hcard_ge k hkm]
    rw [hmin_eq]
    have h0 : 0 < m := by omega
    have hd0 := hlt ⟨0, h0⟩
    rw [hd ⟨0, h0⟩] at hd0
    by_cases hp0 : p = 0
    · simp only [hp0, lt_self_iff_false, ↓reduceIte] at hd0
      simp only [hp0, _root_.min_zero, add_zero]
      have h1 : k * (k - 1) + (m - k) * k = k * (m - 1) := by
        zify [hk1, hkm, h0]; ring
      rw [h1]
      have htm : t ≤ m - 1 := by omega
      exact Nat.mul_le_mul_left k htm
    · have hppos : 0 < p := Nat.pos_of_ne_zero hp0
      simp only [hppos, ↓reduceIte] at hd0
      have h1 : k * (k - 1) + (m - k) * k = k * (m - 1) := by
        zify [hk1, hkm, h0]; ring
      rw [h1]
      have hle1 : k * t + min k p ≤ k * (t + 1) := by
        have := min_le_left k p
        nlinarith
      exact le_trans hle1 (Nat.mul_le_mul_left k (by omega))
  · by_cases hkt2 : t + 2 ≤ k
    · have hle1 : k * t + min k p ≤ k * (t + 1) := by
        have := min_le_left k p
        nlinarith
      have hle2 : k * (t + 1) ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
      omega
    · have hkeq : k = t + 1 := by omega
      have htail : ∑ i : Fin m with k ≤ i.val, min k (d i) =
          (m - k) * t + (p - min k p) := by
        have hmin_id : ∑ i : Fin m with k ≤ i.val, min k (d i) =
            ∑ i : Fin m with k ≤ i.val, d i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hd i]
          split_ifs <;> omega
        rw [hmin_id]
        have hsplit : (∑ i : Fin m with i.val < k, d i) +
            (∑ i : Fin m with k ≤ i.val, d i) = ∑ i : Fin m, d i := by
          have hneg : (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val) =
              Finset.univ.filter fun i : Fin m ↦ ¬ i.val < k := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          rw [hneg, Finset.sum_filter_add_sum_filter_not]
        rw [hLHS, hsum_all] at hsplit
        have hmin_le : min k p ≤ p := min_le_right k p
        have hkt_le : k * t ≤ m * t := Nat.mul_le_mul_right t hkm
        zify [hkm, hmin_le] at hsplit ⊢
        linarith
      rw [htail, hkeq]
      have hkk : (t + 1) * (t + 1 - 1) = (t + 1) * t := by simp
      rw [hkk]
      rcases Nat.eq_zero_or_pos p with rfl | hppos
      · simp
      · have h0 : 0 < m := by omega
        have hd0 := hlt ⟨0, h0⟩
        rw [hd ⟨0, h0⟩] at hd0
        simp only [hppos, ↓reduceIte] at hd0
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · rw [hsum_all] at heven
          simp only [mul_zero, zero_add] at heven
          obtain ⟨q, hq⟩ := heven
          have hp2 : 2 ≤ p := by omega
          omega
        · by_cases hm3 : t + 3 ≤ m
          · have h1 : 2 * t ≤ (m - (t + 1)) * t := Nat.mul_le_mul_right t (by omega)
            have h2 : min (t + 1) p ≤ t + 1 := min_le_left _ _
            omega
          · have hmeq : m = t + 2 := by omega
            by_cases hp_eq : p = t + 1
            · rw [hsum_all, hmeq, hp_eq] at heven
              obtain ⟨q, hq⟩ := heven
              have hpar : (t + 2) * t + (t + 1) = t * (t + 3) + 1 := by ring
              have ht_even : Even (t * (t + 3)) := by
                rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
                · exact ⟨r * (r + r + 3), by ring⟩
                · exact ⟨(2 * r + 1) * (r + 2), by ring⟩
              obtain ⟨s, hs⟩ := ht_even
              omega
            · have hm1 : (m - (t + 1)) * t = t := by
                rw [hmeq]; simp
              rw [hm1]
              omega

/-- **Sufficiency of the four Erdős–Kelly conditions** (`main.tex:1111-1117`). -/
theorem isErdosKellyAdmissible_implies_hasRegularExtension {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {dStar m : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ dStar)
    (hadm : IsErdosKellyAdmissible G dStar m) :
    HasRegularExtension G dStar m := by
  classical
  rcases hadm with ⟨hcond1, hcond2, hcond3, hcond4⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hs0 : totalDeficiency G dStar = 0 := by omega
    have hdef0 : ∀ v : V, deficiency G dStar v = 0 := by
      intro v
      exact (Finset.sum_eq_zero_iff.1 hs0) v (Finset.mem_univ v)
    have hregG : G.IsRegularOfDegree dStar := by
      intro v
      have h1 := hdeg v
      have h2 := hdef0 v
      unfold deficiency at h2
      omega
    let G' : SimpleGraph (V ⊕ Fin 0) :=
      { Adj := fun u w ↦ match u, w with
          | .inl a, .inl b => G.Adj a b
          | _, _ => False
        symm := ⟨fun u w h ↦ by
          cases u with
          | inl a => cases w with
            | inl b => exact (G.adj_comm a b).1 h
            | inr y => exact Fin.elim0 y
          | inr y => exact Fin.elim0 y⟩
        loopless := ⟨fun u h ↦ by
          cases u with
          | inl a => exact G.loopless.irrefl a h
          | inr y => exact Fin.elim0 y⟩ }
    let hdecG' : DecidableRel G'.Adj := Classical.decRel G'.Adj
    refine ⟨G', hdecG', fun u v ↦ Iff.rfl, fun w ↦ ?_⟩
    cases w with
    | inl v =>
      rw [degree_inl_eq_add G' v]
      have h1 : #(Finset.univ.filter fun u : V ↦ G'.Adj (.inl v) (.inl u)) = G.degree v := by
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        exact Finset.card_bij (fun u _ ↦ u) (fun u hu ↦ by simpa [G'] using hu)
          (fun _ _ _ _ h ↦ h) (fun u hu ↦ ⟨u, by simpa [G'] using hu, rfl⟩)
      have h2 : #(Finset.univ.filter fun y : Fin 0 ↦ G'.Adj (.inl v) (.inr y)) = 0 := by simp
      rw [h1, h2, add_zero, hregG v]
    | inr y => exact Fin.elim0 y
  · let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let eSeq : Fin (Fintype.card V) → ℕ := fun i ↦ deficiency G dStar (eV i)
    have heSeq_le : ∀ i, eSeq i ≤ m := fun i ↦ hcond3 (eV i)
    have hsum_eSeq : ∑ i : Fin (Fintype.card V), eSeq i = totalDeficiency G dStar :=
      Equiv.sum_comp eV (deficiency G dStar)
    set s := totalDeficiency G dStar
    set q := s / m
    set r := s % m
    have hr_lt : r < m := Nat.mod_lt s hm
    have hs_div : m * q + r = s := Nat.div_add_mod s m
    let b : Fin m → ℕ := fun y ↦ if y.val < r then q + 1 else q
    let a : Fin m → ℕ := fun y ↦ dStar - b y
    have hb_le : ∀ y : Fin m, b y ≤ dStar := by
      intro y
      simp only [b]
      by_cases hy : y.val < r
      · simp only [hy, ↓reduceIte]
        have hr_pos : 0 < r := by omega
        have hmq : m * q < m * dStar := by omega
        have hq_lt : q < dStar := (Nat.mul_lt_mul_left hm).1 hmq
        omega
      · simp only [hy, ↓reduceIte]
        have hmq : m * q ≤ m * dStar := by omega
        exact Nat.le_of_mul_le_mul_left hmq hm
    have ha_lt : ∀ y : Fin m, a y < m := by
      intro y
      have h1 : (dStar + 1) * m < m * (m + q + 1) := by
        calc
          (dStar + 1) * m ≤ m * m + s := hcond2
          _ = m * m + (m * q + r) := by rw [hs_div]
          _ < m * m + (m * q + m) := by omega
          _ = m * (m + q + 1) := by ring
      have h2 : dStar + 1 < m + q + 1 := by
        have h1' : m * (dStar + 1) < m * (m + q + 1) := by linarith
        exact (Nat.mul_lt_mul_left hm).1 h1'
      have hby : q ≤ b y := by simp only [b]; split_ifs <;> omega
      simp only [a]
      omega
    have hsum_b : ∑ y : Fin m, b y = s := by
      have hcard_r : #(Finset.univ.filter fun y : Fin m ↦ y.val < r) = r := by
        let f : Fin r → Fin m := fun x ↦ ⟨x.val, lt_trans x.isLt hr_lt⟩
        have hinj : Function.Injective f := fun x y h ↦
          Fin.ext (show x.val = y.val from congrArg (Fin.val : Fin m → ℕ) h)
        have himg : Finset.univ.image f = Finset.univ.filter fun y : Fin m ↦ y.val < r := by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨x, rfl⟩; exact x.isLt
          · intro hy; exact ⟨⟨y.val, hy⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      calc
        ∑ y : Fin m, b y = ∑ y : Fin m, (q + if y.val < r then 1 else 0) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [b]; split_ifs <;> omega
        _ = m * q + #(Finset.univ.filter fun y : Fin m ↦ y.val < r) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, Finset.sum_boole]
          simp
        _ = s := by rw [hcard_r, hs_div]
    have hsum_a_add : ∑ y : Fin m, a y + s = m * dStar := by
      rw [← hsum_b, ← Finset.sum_add_distrib]
      calc
        ∑ y : Fin m, (a y + b y) = ∑ _y : Fin m, dStar :=
          Finset.sum_congr rfl fun y _ ↦ by have := hb_le y; simp only [a]; omega
        _ = m * dStar := by simp
    have hsum_a_even : Even (∑ y : Fin m, a y) := by
      have hG_sum : s + ∑ v : V, G.degree v = Fintype.card V * dStar := by
        unfold s totalDeficiency deficiency
        rw [← Finset.sum_add_distrib]
        calc
          ∑ v : V, (dStar - G.degree v + G.degree v) = ∑ _v : V, dStar :=
            Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg v)
          _ = Fintype.card V * dStar := by simp
      have hhand := G.sum_degrees_eq_twice_card_edges
      obtain ⟨k, hk⟩ := hcond4
      have htot : ∑ y : Fin m, a y + 2 * s + 2 * #G.edgeFinset = (m + Fintype.card V) * dStar := by
        rw [← hhand, add_mul]
        omega
      refine ⟨k - s - #G.edgeFinset, ?_⟩
      omega
    -- Reverse `Fin m` to make `a` antitone and apply Erdős–Gallai from `PaperLib`.
    let rev : Equiv.Perm (Fin m) := Equiv.ofBijective
      (fun j : Fin m ↦ ⟨m - 1 - j.val, by omega⟩)
      ⟨fun i j h ↦ Fin.ext (by
          have hval : m - 1 - i.val = m - 1 - j.val := congrArg Fin.val h
          omega),
       fun j ↦ ⟨⟨m - 1 - j.val, by omega⟩, Fin.ext (by
          change m - 1 - (m - 1 - j.val) = j.val
          omega)⟩⟩
    let aRev : Fin m → ℕ := a ∘ rev
    have hsum_aRev : ∑ j : Fin m, aRev j = ∑ y : Fin m, a y := Equiv.sum_comp rev a
    have haRev_graphical : SimpleGraph.IsGraphical aRev := by
      have haRev_eg : SimpleGraph.IsErdosGallai aRev := by
        by_cases hr0 : r = 0
        · refine isErdosGallai_nearlyRegular (t := dStar - q) (p := 0) (Nat.zero_le m) aRev
            (fun j ↦ ?_) (hsum_aRev ▸ hsum_a_even) (fun j ↦ ha_lt (rev j))
          simp [aRev, a, b, hr0]
        · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          have hq_lt : q < dStar := by
            have hmq : m * q < m * dStar := by omega
            exact (Nat.mul_lt_mul_left hm).1 hmq
          refine isErdosGallai_nearlyRegular (t := dStar - (q + 1)) (p := m - r) (Nat.sub_le m r)
            aRev (fun j ↦ ?_) (hsum_aRev ▸ hsum_a_even) (fun j ↦ ha_lt (rev j))
          have hrev_val : (rev j).val = m - 1 - j.val := rfl
          simp only [aRev, Function.comp_apply, a, b, hrev_val]
          by_cases hj : j.val < m - r
          · have hnot : ¬ m - 1 - j.val < r := by omega
            simp only [hj, hnot, ↓reduceIte]
            omega
          · have hlt_r : m - 1 - j.val < r := by omega
            simp only [hj, hlt_r, ↓reduceIte]
      have hanti : Antitone aRev := (SimpleGraph.isErdosGallai_iff aRev).1 haRev_eg |>.1
      exact (SimpleGraph.isErdosGallai_iff_isGraphical hanti).1 haRev_eg
    have ha_graphical : SimpleGraph.IsGraphical a :=
      (SimpleGraph.isGraphical_comp_equiv rev a).1 haRev_graphical
    obtain ⟨HY, hdecHY, hdegHY⟩ := (SimpleGraph.isGraphical_iff_exists_degree a).1 ha_graphical
    -- Assemble `G'` from `G`, `cyclicCrossAdj eSeq`, and `HY`.
    let G' : SimpleGraph (V ⊕ Fin m) :=
      { Adj := fun u w ↦ match u, w with
          | .inl v₁, .inl v₂ => G.Adj v₁ v₂
          | .inl v, .inr y => cyclicCrossAdj eSeq (eV.symm v) y
          | .inr y, .inl v => cyclicCrossAdj eSeq (eV.symm v) y
          | .inr y₁, .inr y₂ => HY.Adj y₁ y₂
        symm := ⟨fun u w h ↦ by
          cases u with
          | inl v₁ => cases w with
            | inl v₂ => exact (G.adj_comm v₁ v₂).1 h
            | inr y => exact h
          | inr y₁ => cases w with
            | inl v₂ => exact h
            | inr y₂ => exact (HY.adj_comm y₁ y₂).1 h⟩
        loopless := ⟨fun u h ↦ by
          cases u with
          | inl v => exact G.loopless.irrefl v h
          | inr y => exact HY.loopless.irrefl y h⟩ }
    let hdecG' : DecidableRel G'.Adj := Classical.decRel G'.Adj
    refine ⟨G', hdecG', fun u v ↦ Iff.rfl, fun w ↦ ?_⟩
    cases w with
    | inl v =>
      rw [degree_inl_eq_add G' v]
      have h1 : #(Finset.univ.filter fun u : V ↦ G'.Adj (.inl v) (.inl u)) = G.degree v := by
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        exact Finset.card_bij (fun u _ ↦ u) (fun u hu ↦ by simpa [G'] using hu)
          (fun _ _ _ _ h ↦ h) (fun u hu ↦ ⟨u, by simpa [G'] using hu, rfl⟩)
      have h2 : #(Finset.univ.filter fun y : Fin m ↦ G'.Adj (.inl v) (.inr y)) =
          deficiency G dStar v := by
        have hleft := cyclicCrossAdj_left_degree hm heSeq_le (eV.symm v)
        have heq_card : #(Finset.univ.filter fun y : Fin m ↦ G'.Adj (.inl v) (.inr y)) =
            #(Finset.univ.filter fun y : Fin m ↦ cyclicCrossAdj eSeq (eV.symm v) y) :=
          Finset.card_bij (fun y _ ↦ y) (fun y hy ↦ by simpa [G'] using hy)
            (fun _ _ _ _ h ↦ h) (fun y hy ↦ ⟨y, by simpa [G'] using hy, rfl⟩)
        rw [heq_card, hleft]
        simp [eSeq]
      rw [h1, h2, deficiency, Nat.add_sub_of_le (hdeg v)]
    | inr y =>
      rw [degree_inr_eq_add G' y]
      have h1 : #(Finset.univ.filter fun v : V ↦ G'.Adj (.inr y) (.inl v)) = b y := by
        have hright := cyclicCrossAdj_right_degree hm heSeq_le y
        have hbij : #(Finset.univ.filter fun v : V ↦ G'.Adj (.inr y) (.inl v)) =
            #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦ cyclicCrossAdj eSeq i y) := by
          refine Finset.card_bij (fun v _ ↦ eV.symm v) ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, G'] at hv ⊢
            exact hv
          · intro v₁ _ v₂ _ h; exact eV.symm.injective h
          · intro i hi
            refine ⟨eV i, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, G'] at hi ⊢
            simpa using hi
        rw [hbij, hright, hsum_eSeq]
      have h2 : #(Finset.univ.filter fun y' : Fin m ↦ G'.Adj (.inr y) (.inr y')) = a y := by
        rw [← hdegHY y, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        exact Finset.card_bij (fun y' _ ↦ y') (fun y' hy' ↦ by simpa [G'] using hy')
          (fun _ _ _ _ h ↦ h) (fun y' hy' ↦ ⟨y', by simpa [G'] using hy', rfl⟩)
      rw [h1, h2]
      have := hb_le y
      simp only [a]
      omega

/-- **Erdős–Kelly (1963) Graph Regularization Theorem** (`main.tex:1111-1117`):
for any finite simple graph `G` and target degree `d* ≥ max_v deg_G(v)`, `G` can be embedded as
an induced subgraph of a `d*`-regular simple graph by adding `m` decoy vertices if and only if
`m` satisfies the four Erdős–Kelly conditions. -/
theorem erdos_kelly_regularization_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {dStar : ℕ} (hdeg : ∀ v : V, G.degree v ≤ dStar) (m : ℕ) :
    HasRegularExtension G dStar m ↔ IsErdosKellyAdmissible G dStar m :=
  ⟨hasRegularExtension_implies_isErdosKellyAdmissible G,
    isErdosKellyAdmissible_implies_hasRegularExtension G hdeg⟩

/-! ### Minimal decoy count and linear-search bound `m ≤ n` -/

/-- Whenever `d* < |V|` (for example `d* = Δ(G)` on any nonempty graph), `m = |V|` satisfies all
four Erdős–Kelly conditions (`main.tex:1121`). -/
theorem isErdosKellyAdmissible_card_of_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {dStar : ℕ} (hlt : dStar < Fintype.card V) :
    IsErdosKellyAdmissible G dStar (Fintype.card V) := by
  have hs_le : totalDeficiency G dStar ≤ Fintype.card V * dStar := by
    unfold totalDeficiency deficiency
    calc
      ∑ v : V, (dStar - G.degree v) ≤ ∑ _v : V, dStar :=
        Finset.sum_le_sum fun v _ ↦ Nat.sub_le dStar (G.degree v)
      _ = Fintype.card V * dStar := by simp
  refine ⟨hs_le, ?_, ?_, ?_⟩
  · have h1 : (dStar + 1) * Fintype.card V ≤ Fintype.card V * Fintype.card V :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · intro v
    unfold deficiency
    omega
  · refine ⟨Fintype.card V * dStar, ?_⟩
    ring

/-- For *any* finite simple graph `G` and *any* target degree `d*`, an admissible decoy count `m`
always exists (with explicit upper bound `max |V| (d* + 1) + 1`). -/
theorem exists_isErdosKellyAdmissible {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dStar : ℕ) :
    ∃ m : ℕ, m ≤ max (Fintype.card V) (dStar + 1) + 1 ∧ IsErdosKellyAdmissible G dStar m := by
  set M := max (Fintype.card V) (dStar + 1)
  have hs_le : totalDeficiency G dStar ≤ Fintype.card V * dStar := by
    unfold totalDeficiency deficiency
    calc
      ∑ v : V, (dStar - G.degree v) ≤ ∑ _v : V, dStar :=
        Finset.sum_le_sum fun v _ ↦ Nat.sub_le dStar (G.degree v)
      _ = Fintype.card V * dStar := by simp
  have hadm_of : ∀ m : ℕ, M ≤ m → Even ((m + Fintype.card V) * dStar) →
      IsErdosKellyAdmissible G dStar m := by
    intro m hm hev
    have hm_card : Fintype.card V ≤ m := le_trans (le_max_left _ _) hm
    have hm_d : dStar + 1 ≤ m := le_trans (le_max_right _ _) hm
    refine ⟨le_trans hs_le (Nat.mul_le_mul_right dStar hm_card), ?_, ?_, hev⟩
    · have h1 : (dStar + 1) * m ≤ m * m := Nat.mul_le_mul_right m hm_d
      omega
    · intro v
      unfold deficiency
      omega
  by_cases hev : Even ((M + Fintype.card V) * dStar)
  · exact ⟨M, Nat.le_succ M, hadm_of M le_rfl hev⟩
  · refine ⟨M + 1, le_rfl, hadm_of (M + 1) (Nat.le_succ M) ?_⟩
    have hodd : Odd (M + Fintype.card V) := by
      rcases Nat.even_or_odd (M + Fintype.card V) with hE | hO
      · exact False.elim (hev (hE.mul_right dStar))
      · exact hO
    have hev' : Even (M + 1 + Fintype.card V) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    exact hev'.mul_right dStar

/-- The minimal number of decoy qubits `m` required to `d*`-regularize `G` (`main.tex:1119`). -/
noncomputable def minRegularizationDecoys {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dStar : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (show ∃ m, IsErdosKellyAdmissible G dStar m from
      let ⟨m, _, hm⟩ := exists_isErdosKellyAdmissible G dStar; ⟨m, hm⟩)

/-- `minRegularizationDecoys G dStar` is admissible. -/
theorem minRegularizationDecoys_admissible {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dStar : ℕ) :
    IsErdosKellyAdmissible G dStar (minRegularizationDecoys G dStar) := by
  classical
  exact Nat.find_spec (show ∃ m, IsErdosKellyAdmissible G dStar m from
    let ⟨m, _, hm⟩ := exists_isErdosKellyAdmissible G dStar; ⟨m, hm⟩)

/-- `minRegularizationDecoys G dStar` is minimal among all admissible decoy counts. -/
theorem minRegularizationDecoys_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {dStar m : ℕ} (hm : IsErdosKellyAdmissible G dStar m) :
    minRegularizationDecoys G dStar ≤ m := by
  classical
  exact Nat.find_min' (show ∃ m, IsErdosKellyAdmissible G dStar m from
    let ⟨k, _, hk⟩ := exists_isErdosKellyAdmissible G dStar; ⟨k, hk⟩) hm

/-- **Linear search bound (`main.tex:1121`)**: whenever `d* < |V|`, the minimal decoy count
satisfies `minRegularizationDecoys G dStar ≤ |V|`, guaranteeing that linear search over
`0, 1, …, n` finds the exact optimum. -/
theorem minRegularizationDecoys_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {dStar : ℕ} (hlt : dStar < Fintype.card V) :
    minRegularizationDecoys G dStar ≤ Fintype.card V :=
  minRegularizationDecoys_le G (isErdosKellyAdmissible_card_of_lt G hlt)

/-- For any nonempty simple graph `G` with canonical target degree `d* = G.maxDegree`, the
minimal decoy count satisfies `minRegularizationDecoys G G.maxDegree ≤ |V|`. -/
theorem minRegularizationDecoys_maxDegree_le_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    minRegularizationDecoys G G.maxDegree ≤ Fintype.card V := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hlt : G.maxDegree < Fintype.card V := by
    rw [hv]
    exact G.degree_lt_card_verts v
  exact minRegularizationDecoys_le_card G hlt

/-- **Sharpness note for `main.tex:1121`**: if `d* ≥ n` is chosen strictly larger than `n - 1`
(e.g., `n = 1`, `G = ⊥`, `d* = 2`), then the minimal admissible decoy count is `2 > 1 = n`,
showing that the `[0, n]` search range requires `d* < n` (such as `d* = Δ(G)`). -/
theorem minRegularizationDecoys_gt_card_example :
    ¬ IsErdosKellyAdmissible (⊥ : SimpleGraph (Fin 1)) 2 0 ∧
    ¬ IsErdosKellyAdmissible (⊥ : SimpleGraph (Fin 1)) 2 1 ∧
    IsErdosKellyAdmissible (⊥ : SimpleGraph (Fin 1)) 2 2 ∧
    minRegularizationDecoys (⊥ : SimpleGraph (Fin 1)) 2 = 2 := by
  have hdef : ∀ v : Fin 1, deficiency (⊥ : SimpleGraph (Fin 1)) 2 v = 2 := fun v ↦ by
    simp [deficiency]
  have htot : totalDeficiency (⊥ : SimpleGraph (Fin 1)) 2 = 2 := by
    simp [totalDeficiency, deficiency]
  have h0 : ¬ IsErdosKellyAdmissible (⊥ : SimpleGraph (Fin 1)) 2 0 := by
    intro h
    have := h.1
    rw [htot] at this
    omega
  have h1 : ¬ IsErdosKellyAdmissible (⊥ : SimpleGraph (Fin 1)) 2 1 := by
    intro h
    have := h.2.2.1 0
    rw [hdef 0] at this
    omega
  have h2 : IsErdosKellyAdmissible (⊥ : SimpleGraph (Fin 1)) 2 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htot]; omega
    · rw [htot]
    · intro v; rw [hdef v]
    · exact ⟨3, by norm_num⟩
  refine ⟨h0, h1, h2, le_antisymm (minRegularizationDecoys_le _ h2) ?_⟩
  by_contra hlt
  have hm := minRegularizationDecoys_admissible (⊥ : SimpleGraph (Fin 1)) 2
  set m := minRegularizationDecoys (⊥ : SimpleGraph (Fin 1)) 2
  have : m = 0 ∨ m = 1 := by omega
  rcases this with heq | heq <;> rw [heq] at hm
  · exact h0 hm
  · exact h1 hm

/-! ### End-to-end Enigma-III Regularization and Recovery Theorem -/

/-- Graph isomorphism preserves `IsRegularOfDegree`. -/
private theorem isRegularOfDegree_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {d : ℕ} (hH : H.IsRegularOfDegree d) :
    G.IsRegularOfDegree d := by
  intro v
  have hcard : G.degree v = H.degree (e v) := by
    rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
      SimpleGraph.neighborFinset_eq_filter]
    refine Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact e.map_rel_iff.2 hu
    · intro u₁ _ u₂ _ h; exact e.injective h
    · intro w hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact (e.map_rel_iff).1 (by simpa using hw)
  rw [hcard, hH (e v)]

/-- **End-to-end Enigma-III Regularization and Recovery Theorem** (`sect:enigma_3`,
`main.tex:1066-1130`, `1218`):
for any `n`-qubit Ising Hamiltonian `H`, target degree `d* ≥ max_i deg(i)`, Erdős–Kelly
admissible decoy count `m`, permutation `σ`, target set `T`, scale `τ > 0`, and positive decoy
weight `w > 0`, there exist nonnegative decoy interaction matrices `B ≥ 0` and symmetric `C ≥ 0`
such that the Enigma-II/III obfuscated Hamiltonian `H_enc = enigmaIIEncode H B C σ T τ` satisfies:
1. Its problem graph `H_enc.problemGraph` is `d*`-regular;
2. Every global minimizer of `H_enc` decodes via `enigmaIIDecode σ T` to a global minimizer of `H`;
3. Every global minimizer of `H` encodes via `enigmaIIEncodeSpin σ T` to a global minimizer of
   `H_enc`. -/
theorem enigmaIII_regular_and_recovery {n m dStar : ℕ} (H : IsingHamiltonian n)
    [DecidableRel H.problemGraph.Adj]
    (hdeg : ∀ i : Fin n, H.problemGraph.degree i ≤ dStar)
    (hadm : IsErdosKellyAdmissible H.problemGraph dStar m)
    (σ : Equiv.Perm (Fin (n + m))) (T : Finset (Fin (n + m)))
    {τ w : ℝ} (hτ : 0 < τ) (hw : 0 < w) :
    ∃ (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, 0 ≤ B i j) ∧ (∀ i j, 0 ≤ C i j) ∧ C.IsSymm ∧
      (let Henc := enigmaIIEncode H B C σ T τ
       (∀ [DecidableRel Henc.problemGraph.Adj], Henc.problemGraph.IsRegularOfDegree dStar) ∧
       (∀ zStar, Henc.IsGlobalMin zStar → H.IsGlobalMin (enigmaIIDecode σ T zStar)) ∧
       (∀ z, H.IsGlobalMin z → Henc.IsGlobalMin (enigmaIIEncodeSpin σ T z))) := by
  classical
  obtain ⟨G', hdecG', hext, hreg⟩ :=
    (erdos_kelly_regularization_iff H.problemGraph hdeg m).2 hadm
  let B : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if G'.Adj (.inl i) (.inr j) then w else 0
  let C : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun j₁ j₂ ↦ if G'.Adj (.inr j₁) (.inr j₂) then w else 0
  have hB : ∀ i j, 0 ≤ B i j := by
    intro i j; simp only [B, Matrix.of_apply]; split_ifs <;> linarith
  have hC : ∀ i j, 0 ≤ C i j := by
    intro i j; simp only [C, Matrix.of_apply]; split_ifs <;> linarith
  have hCsym : C.IsSymm := by
    ext j₁ j₂
    simp only [Matrix.transpose_apply, C, Matrix.of_apply, G'.adj_comm]
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have haug_symm : (augmentMatrix (isingToQuboMatrix H) B C).IsSymm :=
    augmentMatrix_isSymm (isingToQuboMatrix_isSymm H) hCsym
  have hfin_symm : (augmentMatrixFin (isingToQuboMatrix H) B C).IsSymm :=
    augmentMatrixFin_isSymm (isingToQuboMatrix_isSymm H) hCsym
  have hperm_symm : (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C)).IsSymm :=
    permuteQubo_isSymm σ hfin_symm
  have hsupp_eq : matrixSupportGraph (augmentMatrix (isingToQuboMatrix H) B C) = G' := by
    ext u v
    rw [matrixSupportGraph_adj_of_isSymm haug_symm]
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        rw [augmentMatrix_apply_inl_inl, hext i j, problemGraph_eq_matrixSupportGraph_isingToQubo,
          matrixSupportGraph_adj_of_isSymm (isingToQuboMatrix_isSymm H)]
        simp
      | inr j =>
        rw [augmentMatrix_apply_inl_inr]
        simp only [B, Matrix.of_apply, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        split_ifs with hadj
        · simp [hw_ne, hadj]
        · simp [hadj]
    | inr i =>
      cases v with
      | inl j =>
        rw [augmentMatrix_apply_inr_inl, G'.adj_comm]
        simp only [B, Matrix.of_apply, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        split_ifs with hadj
        · simp [hw_ne, hadj]
        · simp [hadj]
      | inr j =>
        rw [augmentMatrix_apply_inr_inr]
        simp only [C, Matrix.of_apply, ne_eq, Sum.inr.injEq]
        split_ifs with hadj
        · refine ⟨fun _ ↦ hadj, fun _ ↦ ⟨?_, hw_ne⟩⟩
          intro hij
          rw [hij] at hadj
          exact G'.loopless.irrefl (.inr j) hadj
        · simp [hadj]
  have hfin_iso : matrixSupportGraph (augmentMatrixFin (isingToQuboMatrix H) B C) ≃g
      matrixSupportGraph (augmentMatrix (isingToQuboMatrix H) B C) :=
    { toEquiv := finSumFinEquiv.symm
      map_rel_iff' := by
        intro a b
        simp only [matrixSupportGraph_adj_iff, augmentMatrixFin_apply, ne_eq,
          EmbeddingLike.apply_eq_iff_eq] }
  have hgraph_eq : (enigmaIIEncode H B C σ T τ).problemGraph =
      matrixSupportGraph (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C)) :=
    problemGraph_enigmaIIEncode H B hCsym σ T (ne_of_gt hτ)
  have hiso : (enigmaIIEncode H B C σ T τ).problemGraph ≃g G' := by
    rw [hgraph_eq, ← hsupp_eq]
    exact (permuteQuboSupportIso σ _).trans hfin_iso
  refine ⟨B, C, hB, hC, hCsym, ?_, ?_, ?_⟩
  · intro hdecEnc
    exact isRegularOfDegree_of_iso hiso hreg
  · intro zStar hzStar
    exact enigmaII_recovery H hB hC σ T hτ hzStar
  · intro z hz
    exact (enigmaII_encode_isGlobalMin H hB hC σ T hτ hz).1

/-! ### Concrete non-vacuity witnesses (4-qubit Dragon graph, `fig:e3_example`) -/

/-- The 4-vertex Dragon graph (`fig:e3_example`, `main.tex:1090`): triangle `{0, 1, 2}` plus
pendant edge `{2, 3}`, with vertex degrees `(2, 2, 3, 1)`. -/
def dragonGraph : SimpleGraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun i j h ↦ by omega⟩
  loopless := ⟨fun i h ↦ by omega⟩

instance instDecidableRelDragonGraph : DecidableRel dragonGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

/-- Concrete 4-qubit Ising Hamiltonian whose problem graph is `dragonGraph` (`fig:e3_example`),
with linear field `h = (-1, 0, 0, 0)` and antiferromagnetic/ferromagnetic couplings
`J₀₁ = J₀₂ = J₁₂ = J₂₃ = -1`. -/
def dragonIsing : IsingHamiltonian 4 where
  h := fun i ↦ if i = 0 then -1 else 0
  J := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then -1 else 0
  offset := 0

/-- The problem graph of `dragonIsing` equals `dragonGraph`. -/
theorem dragonIsing_problemGraph : dragonIsing.problemGraph = dragonGraph := by
  ext i j
  rw [IsingHamiltonian.problemGraph_adj_iff]
  fin_cases i <;> fin_cases j <;> simp [dragonIsing, dragonGraph]

/-- For the 4-vertex Dragon graph with target degree `d* = 3`, the Erdős–Kelly minimal decoy count
is exactly `m = 2` (`fig:e3_example`, `main.tex:1090`). -/
theorem dragonGraph_minRegularizationDecoys :
    (∀ v : Fin 4, dragonGraph.degree v ≤ 3) ∧
    ¬ IsErdosKellyAdmissible dragonGraph 3 0 ∧
    ¬ IsErdosKellyAdmissible dragonGraph 3 1 ∧
    IsErdosKellyAdmissible dragonGraph 3 2 ∧
    minRegularizationDecoys dragonGraph 3 = 2 := by
  have hd0 : dragonGraph.degree 0 = 2 := by decide
  have hd1 : dragonGraph.degree 1 = 2 := by decide
  have hd2 : dragonGraph.degree 2 = 3 := by decide
  have hd3 : dragonGraph.degree 3 = 1 := by decide
  have hdeg : ∀ v : Fin 4, dragonGraph.degree v ≤ 3 := fun v ↦ by
    fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  have htot : totalDeficiency dragonGraph 3 = 4 := by
    simp [totalDeficiency, deficiency, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
  have hdef3 : deficiency dragonGraph 3 3 = 2 := by simp [deficiency, hd3]
  have h0 : ¬ IsErdosKellyAdmissible dragonGraph 3 0 := by
    intro h; have := h.1; rw [htot] at this; omega
  have h1 : ¬ IsErdosKellyAdmissible dragonGraph 3 1 := by
    intro h; have := h.2.2.1 3; rw [hdef3] at this; omega
  have h2 : IsErdosKellyAdmissible dragonGraph 3 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htot]; omega
    · rw [htot]
    · intro v; fin_cases v <;> simp [deficiency, hd0, hd1, hd2, hd3]
    · exact ⟨9, by norm_num⟩
  refine ⟨hdeg, h0, h1, h2, le_antisymm (minRegularizationDecoys_le _ h2) ?_⟩
  by_contra hlt
  have hm := minRegularizationDecoys_admissible dragonGraph 3
  set m := minRegularizationDecoys dragonGraph 3
  have : m = 0 ∨ m = 1 := by omega
  rcases this with heq | heq <;> rw [heq] at hm
  · exact h0 hm
  · exact h1 hm

/-- **Unconditional joint non-vacuity witness** on the non-degenerate 4-qubit Dragon graph Ising
Hamiltonian (`fig:e3_example`, `main.tex:1090`), simultaneously certifying:
1. `dragonIsing` attains global minimum `-5 < 0` at `(+1, +1, +1, +1)` and has an excited state;
2. A nontrivial probability distribution achieves `AR ≤ 1` (`approxRatio_le_one`);
3. Enigma-I with `T = {0, 1}` and `τ = 2` strictly stretches the spectral gap and recovers the
   global minimum;
4. Enigma-III produces a `3`-regular 6-qubit obfuscated Ising Hamiltonian (`n = 4, m = 2`)
   whose global minimizers decode back to global minimizers of `dragonIsing`. -/
theorem enigma_nonvacuity_witness :
    dragonIsing.IsGlobalMin (fun _ ↦ 1) ∧
    dragonIsing.globalMinVal = -5 ∧
    dragonIsing.HasExcitedState ∧
    (let p : (Fin 4 → Bool) → ℝ := fun b ↦
       if b = (fun _ : Fin 4 ↦ true) then 3 / 4
       else if b = (fun _ : Fin 4 ↦ false) then 1 / 4 else 0
     IsProbDist p ∧ approxRatio dragonIsing p ≤ 1) ∧
    (dragonIsing.spectralGap < (enigmaI ({0, 1} : Finset (Fin 4)) 2 dragonIsing).spectralGap) ∧
    (∃ (B : Matrix (Fin 4) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, 0 ≤ B i j) ∧ (∀ i j, 0 ≤ C i j) ∧ C.IsSymm ∧
      let Henc := enigmaIIEncode dragonIsing B C (Equiv.swap (0 : Fin 6) 4) {0, 2, 5} (3 / 2)
      (∀ [DecidableRel Henc.problemGraph.Adj], Henc.problemGraph.IsRegularOfDegree 3) ∧
      (∀ zStar, Henc.IsGlobalMin zStar →
        dragonIsing.IsGlobalMin (enigmaIIDecode (Equiv.swap (0 : Fin 6) 4) {0, 2, 5} zStar))) := by
  have heval_formula : ∀ z : Fin 4 → ℝ,
      dragonIsing.eval z =
        -z 0 - z 0 * z 1 - z 0 * z 2 - z 1 * z 2 - z 2 * z 3 := by
    intro z
    rw [IsingHamiltonian.eval_eq]
    simp [dragonIsing, Fin.sum_univ_four, Finset.sum_filter]
    ring
  have h1_spin : IsSpinVec (fun _ : Fin 4 ↦ (1 : ℝ)) := isSpinVec_iff.2 (fun _ ↦ Or.inr rfl)
  have h1_eval : dragonIsing.eval (fun _ ↦ 1) = -5 := by
    rw [heval_formula]; norm_num
  have hmin : dragonIsing.IsGlobalMin (fun _ ↦ 1) := by
    rw [IsingHamiltonian.isGlobalMin_iff]
    refine ⟨h1_spin, fun w hw ↦ ?_⟩
    rw [h1_eval, heval_formula]
    have hwf := isSpinVec_iff.1 hw
    have h0 : w 0 ≤ 1 := by rcases hwf 0 with h | h <;> linarith
    have h01 : w 0 * w 1 ≤ 1 := by
      rcases hwf 0 with h | h <;> rcases hwf 1 with k | k <;> simp [h, k]
    have h02 : w 0 * w 2 ≤ 1 := by
      rcases hwf 0 with h | h <;> rcases hwf 2 with k | k <;> simp [h, k]
    have h12 : w 1 * w 2 ≤ 1 := by
      rcases hwf 1 with h | h <;> rcases hwf 2 with k | k <;> simp [h, k]
    have h23 : w 2 * w 3 ≤ 1 := by
      rcases hwf 2 with h | h <;> rcases hwf 3 with k | k <;> simp [h, k]
    linarith
  have hminVal : dragonIsing.globalMinVal = -5 := by
    have := ((dragonIsing.isGlobalMin_iff_eval_eq_globalMinVal).1 hmin).2
    linarith
  have hex : dragonIsing.HasExcitedState := by
    rw [IsingHamiltonian.hasExcitedState_iff]
    refine ⟨fun _ ↦ -1, isSpinVec_iff.2 (fun _ ↦ Or.inl rfl), ?_⟩
    rw [heval_formula, hminVal]
    norm_num
  have hp_dist : IsProbDist (fun b : Fin 4 → Bool ↦
      if b = (fun _ : Fin 4 ↦ true) then (3 / 4 : ℝ)
      else if b = (fun _ : Fin 4 ↦ false) then 1 / 4 else 0) := by
    rw [isProbDist_iff]
    refine ⟨fun b ↦ by split_ifs <;> norm_num, ?_⟩
    have hne : (fun _ : Fin 4 ↦ true) ≠ (fun _ : Fin 4 ↦ false) := by
      intro h
      have := congr_fun h 0
      simp at this
    have hsum1 :
        ∑ b : Fin 4 → Bool,
          (if b = (fun _ : Fin 4 ↦ true) then (3 / 4 : ℝ)
           else if b = (fun _ : Fin 4 ↦ false) then 1 / 4 else 0) =
          (3 / 4 : ℝ) + ∑ b ∈ Finset.univ.erase (fun _ : Fin 4 ↦ true),
            (if b = (fun _ : Fin 4 ↦ false) then (1 / 4 : ℝ) else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin 4 ↦ true))]
      simp only [↓reduceIte]
      refine congrArg ((3 / 4 : ℝ) + ·) (Finset.sum_congr rfl fun b hb ↦ ?_)
      have hbt : b ≠ (fun _ : Fin 4 ↦ true) := (Finset.mem_erase.mp hb).1
      simp [hbt]
    rw [hsum1, Finset.sum_ite_eq']
    have hmem : (fun _ : Fin 4 ↦ false) ∈ Finset.univ.erase (fun _ : Fin 4 ↦ true) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    simp only [hmem, ↓reduceIte]
    norm_num
  have hAR : approxRatio dragonIsing (fun b : Fin 4 → Bool ↦
      if b = (fun _ : Fin 4 ↦ true) then 3 / 4
      else if b = (fun _ : Fin 4 ↦ false) then 1 / 4 else 0) ≤ 1 :=
    approxRatio_le_one dragonIsing hp_dist (by linarith)
  have hgap : dragonIsing.spectralGap <
      (enigmaI ({0, 1} : Finset (Fin 4)) 2 dragonIsing).spectralGap :=
    spectralGap_enigmaI_gt_of_one_lt {0, 1} (by norm_num) hex
  classical
  have hdragon := dragonGraph_minRegularizationDecoys
  have hdeg' : ∀ i : Fin 4, dragonIsing.problemGraph.degree i ≤ 3 := by
    intro i
    have h1 : dragonIsing.problemGraph.degree i = dragonGraph.degree i := by
      rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
        SimpleGraph.neighborFinset_eq_filter]
      exact Finset.card_bij (fun u _ ↦ u)
        (fun u hu ↦ by simpa [dragonIsing_problemGraph] using hu)
        (fun _ _ _ _ h ↦ h)
        (fun u hu ↦ ⟨u, by simpa [dragonIsing_problemGraph] using hu, rfl⟩)
    rw [h1]
    exact hdragon.1 i
  have hadm' : IsErdosKellyAdmissible dragonIsing.problemGraph 3 2 := by
    have heq := dragonIsing_problemGraph
    convert hdragon.2.2.2.1 using 1
  obtain ⟨B, C, hB, hC, hCsym, hreg, hrec, _⟩ :=
    enigmaIII_regular_and_recovery dragonIsing hdeg' hadm' (Equiv.swap (0 : Fin 6) 4)
      {0, 2, 5} (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1)
  exact ⟨hmin, hminVal, hex, ⟨hp_dist, hAR⟩, hgap, ⟨B, C, hB, hC, hCsym, hreg, hrec⟩⟩

end Papers.arxiv_2311_13546
