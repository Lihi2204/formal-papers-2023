module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.InapproxGraph
import Papers.arxiv_2310_12269.WeakPopGadget
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 5: $(3/4 + \varepsilon)$-Inapproximability of `MAX-WEAK-PM` (Theorem 5)

This module completes Section 5 (`main.tex:476-550`) of `arXiv:2310.12269` (`thm:wpopinappr`):
assuming either the strong Unique Games Conjecture (strong-UGC) or the Small Set Expansion
Hypothesis (SSEH)—via the balanced bipartite Edge-Minimum Maximal Matching gap hardness of
Dudycz et al. (Theorem 4, `thm:EMM-inappr`, `main.tex:480-486`)—it is NP-hard to approximate
`MAX-WEAK-PM` within a factor of $3/4 + \varepsilon$ for any $\varepsilon > 0$.

## Main definitions

* `Papers.arxiv_2310_12269.inapproxDiscrete`: discrete `DiscretePrefInstance` implementing
  Figure 1 (`inapproxGadget`, `main.tex:496-509`).
* `Papers.arxiv_2310_12269.yesWeakPMInstance`: constant YES-instance of `GapMaxWeakPM r`.
* `Papers.arxiv_2310_12269.inapproxReduce`: concrete polynomial-time promise reduction from
  `GapBipartiteEMM (1 / k)` to `GapMaxWeakPM (3 / 4 + ε)`.

## Main results

* `Papers.arxiv_2310_12269.computableInPolyTime_inapproxReduce`: polynomial-time computability
  of `inapproxReduce k` using `Cslib.Complexity.Graph.maximumMatching`.
* `Papers.arxiv_2310_12269.theorem_inapprox_gap_reduction`: unconditional polynomial-time
  promise reduction from `GapBipartiteEMM δ` to `GapMaxWeakPM (3/4 + ε)` for every
  $0 < \varepsilon < 1/4$.
* `Papers.arxiv_2310_12269.theorem_inapprox_gap_npHard`: conditional NP-hardness of
  `GapMaxWeakPM (3/4 + ε)` under `DudyczEMMInapproxHypothesis`.
* `Papers.arxiv_2310_12269.theorem_weak_pop_inapprox`: **Theorem 5** (`thm:wpopinappr`,
  `main.tex:489-550`): under `DudyczEMMInapproxHypothesis`, for every $\varepsilon > 0$, no
  polynomial-time $(3/4 + \varepsilon)$-approximation algorithm for `MAX-WEAK-PM` exists unless
  `P = NP`.
-/

open Finset Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2310_12269

public section

/-! ### Discrete Section 5 gadget `inapproxDiscrete` and order-isomorphism -/

/-- Discrete `DiscretePrefInstance` implementing Figure 1 (`inapproxGadget`, `main.tex:496-509`)
for a balanced bipartite graph `G` with `G.n = 2 * m`. -/
@[expose] def inapproxDiscrete (G : BalancedBipGraph) (m : ℕ) : DiscretePrefInstance where
  nU := 5 * m
  nW := 4 * m
  edges :=
    (G.edges.map fun e => (e.1, e.2, 2, 2)) ++
    ((List.range (2 * m)).map fun i => (2 * m + i, i, 1, 1)) ++
    ((List.range (2 * m)).flatMap fun i => (List.range m).map fun j => (i, 2 * m + j, 1, 1)) ++
    ((List.range m).map fun j => (4 * m + j, 2 * m + j, 2, 2)) ++
    ((List.range m).map fun j => (4 * m + j, 3 * m + j, 1, 1))

private lemma uuBlock_length (m : ℕ) :
    ((List.range (2 * m)).flatMap fun i =>
      (List.range m).map fun j => (i, 2 * m + j, 1, 1)).length = 2 * m * m := by
  rw [list_flatMap_length_const _ _ m (fun _ _ => by simp), List.length_range]

private lemma uuBlock_getElem (m i j : ℕ) (hi : i < 2 * m) (hj : j < m) :
    ((List.range (2 * m)).flatMap fun i' =>
      (List.range m).map fun j' => (i', 2 * m + j', 1, 1))[i * m + j]'(by
        rw [uuBlock_length]; have : i + 1 ≤ 2 * m := hi; nlinarith) = (i, 2 * m + j, 1, 1) := by
  have haux : ∀ (k : ℕ) (hik : i < k),
      ((List.range k).flatMap fun i' =>
        (List.range m).map fun j' => (i', 2 * m + j', 1, 1))[i * m + j]'(by
          rw [list_flatMap_length_const _ _ m (fun _ _ => by simp), List.length_range]
          have : i + 1 ≤ k := hik; nlinarith) = (i, 2 * m + j, 1, 1) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hik
      have hsplit : (List.range (k + 1)).flatMap (fun i' =>
          (List.range m).map fun j' => (i', 2 * m + j', 1, 1)) =
          ((List.range k).flatMap fun i' =>
            (List.range m).map fun j' => (i', 2 * m + j', 1, 1)) ++
          ((List.range m).map fun j' => (k, 2 * m + j', 1, 1)) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
      have hlenK : ((List.range k).flatMap fun i' =>
          (List.range m).map fun j' => (i', 2 * m + j', 1, 1)).length = k * m := by
        rw [list_flatMap_length_const _ _ m (fun _ _ => by simp), List.length_range]
      by_cases hlt : i < k
      · simp only [hsplit]
        rw [List.getElem_append_left (by rw [hlenK]; have : i + 1 ≤ k := hlt; nlinarith)]
        exact ih hlt
      · have heq : i = k := by omega
        subst heq
        simp only [hsplit]
        rw [List.getElem_append_right (by rw [hlenK]; omega)]
        have hsub : i * m + j - ((List.range i).flatMap fun i' =>
            (List.range m).map fun j' => (i', 2 * m + j', 1, 1)).length = j := by
          rw [hlenK]; omega
        simp only [hsub, List.getElem_map, List.getElem_range]
  exact haux (2 * m) hi

private lemma inapproxDiscrete_wellFormed {G : BalancedBipGraph} {m : ℕ}
    (hS : G.Simple) (hN : G.n = 2 * m) :
    (inapproxDiscrete G m).WellFormed := by
  intro e he
  dsimp only [inapproxDiscrete] at he ⊢
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he
  rcases he with (((⟨⟨u, w⟩, huw, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) |
      ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · obtain ⟨hu, hw⟩ := hS.1 _ huw; dsimp only at *; exact ⟨by omega, by omega⟩
  · dsimp only; exact ⟨by omega, by omega⟩
  · dsimp only; exact ⟨by omega, by omega⟩
  · dsimp only; exact ⟨by omega, by omega⟩
  · dsimp only; exact ⟨by omega, by omega⟩

private lemma inapproxDiscrete_edges_length (G : BalancedBipGraph) (m : ℕ) :
    (inapproxDiscrete G m).edges.length = G.edges.length + 2 * m + 2 * m * m + m + m := by
  simp only [inapproxDiscrete, List.length_append, List.length_map, List.length_range,
    uuBlock_length]

/-- Edge bijection between `InapproxEdge (Fin G.n) (Fin G.n) G.Edge m` and
`(inapproxDiscrete G m).Edge` when `G.Simple` and `G.n = 2 * m`. -/
private def inapproxEdgeEquiv {G : BalancedBipGraph} {m : ℕ}
    (hS : G.Simple) (hN : G.n = 2 * m) :
    InapproxEdge (Fin G.n) (Fin G.n) G.Edge m ≃ (inapproxDiscrete G m).Edge :=
  let L₀ := G.edges.length
  let L₁ := L₀ + 2 * m
  let L₂ := L₁ + 2 * m * m
  let L₃ := L₂ + m
  let hLen := inapproxDiscrete_edges_length G m
  let hWF := inapproxDiscrete_wellFormed hS hN
  { toFun := fun d => match d with
      | .orig e => ⟨⟨e.1.val, by rw [hLen]; omega⟩, hWF _ (List.getElem_mem _)⟩
      | .ww' w => ⟨⟨L₀ + w.val, by rw [hLen]; omega⟩, hWF _ (List.getElem_mem _)⟩
      | .uu' u j => ⟨⟨L₁ + u.val * m + j.val, by
          rw [hLen]; dsimp only [L₁, L₀]; have hu2 : u.val + 1 ≤ 2 * m := by omega
          nlinarith [j.isLt]⟩, hWF _ (List.getElem_mem _)⟩
      | .u'z j => ⟨⟨L₂ + j.val, by rw [hLen]; omega⟩, hWF _ (List.getElem_mem _)⟩
      | .zz' j => ⟨⟨L₃ + j.val, by rw [hLen]; omega⟩, hWF _ (List.getElem_mem _)⟩
    invFun := fun idx =>
      if h0 : idx.1.val < L₀ then
        .orig ⟨⟨idx.1.val, h0⟩, hS.1 _ (List.getElem_mem h0)⟩
      else if h1 : idx.1.val < L₁ then
        .ww' ⟨idx.1.val - L₀, by omega⟩
      else if h2 : idx.1.val < L₂ then
        have hmPos : 0 < m := by
          by_contra hm0; push Not at hm0
          have hmZ : m = 0 := Nat.eq_zero_of_le_zero hm0
          simp only [L₂, L₁, hmZ, mul_zero, add_zero] at h2; omega
        .uu' ⟨(idx.1.val - L₁) / m, by
            have : idx.1.val - L₁ < 2 * m * m := by omega
            have := Nat.div_lt_of_lt_mul (by rwa [mul_comm] : idx.1.val - L₁ < m * (2 * m))
            omega⟩
          ⟨(idx.1.val - L₁) % m, Nat.mod_lt _ hmPos⟩
      else if h3 : idx.1.val < L₃ then
        .u'z ⟨idx.1.val - L₂, by omega⟩
      else
        .zz' ⟨idx.1.val - L₃, by have := idx.1.isLt; omega⟩
    left_inv := fun d => by
      cases d with
      | orig e =>
        have h0 : e.1.val < L₀ := e.1.isLt
        simp only [h0, ↓reduceDIte]
      | ww' w =>
        have h0 : ¬ L₀ + w.val < L₀ := by omega
        have h1 : L₀ + w.val < L₁ := by omega
        simp only [h0, h1, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      | uu' u j =>
        have hmPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have hu2 : u.val + 1 ≤ 2 * m := by omega
        have h0 : ¬ L₁ + u.val * m + j.val < L₀ := by omega
        have h1 : ¬ L₁ + u.val * m + j.val < L₁ := by omega
        have h2 : L₁ + u.val * m + j.val < L₂ := by dsimp only [L₂, L₁, L₀]; nlinarith [j.isLt]
        simp only [h0, h1, h2, ↓reduceDIte]
        have hsub : L₁ + u.val * m + j.val - L₁ = u.val * m + j.val := by omega
        congr 1
        · apply Fin.ext; dsimp only
          rw [hsub, mul_comm u.val m, Nat.mul_add_div hmPos, Nat.div_eq_of_lt j.isLt, add_zero]
        · apply Fin.ext; dsimp only
          rw [hsub, mul_comm u.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      | u'z j =>
        have h0 : ¬ L₂ + j.val < L₀ := by omega
        have h1 : ¬ L₂ + j.val < L₁ := by omega
        have h2 : ¬ L₂ + j.val < L₂ := by omega
        have h3 : L₂ + j.val < L₃ := by omega
        simp only [h0, h1, h2, h3, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      | zz' j =>
        have h0 : ¬ L₃ + j.val < L₀ := by omega
        have h1 : ¬ L₃ + j.val < L₁ := by omega
        have h2 : ¬ L₃ + j.val < L₂ := by omega
        have h3 : ¬ L₃ + j.val < L₃ := by omega
        simp only [h0, h1, h2, h3, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
    right_inv := fun idx => by
      apply Subtype.ext; apply Fin.ext; dsimp only
      split_ifs with h0 h1 h2 h3
      · rfl
      · dsimp only; omega
      · dsimp only
        have hmPos : 0 < m := by
          by_contra hm0; push Not at hm0
          have hmZ : m = 0 := Nat.eq_zero_of_le_zero hm0
          simp only [L₂, L₁, hmZ, mul_zero, add_zero] at h2; omega
        have hdm := Nat.div_add_mod (idx.1.val - L₁) m
        rw [mul_comm] at hdm; omega
      · dsimp only; omega
      · dsimp only; omega }

private lemma inapproxEdgeEquiv_getElem {G : BalancedBipGraph} {m : ℕ}
    (hS : G.Simple) (hN : G.n = 2 * m) :
    (∀ e : G.Edge, (inapproxDiscrete G m).edges[(inapproxEdgeEquiv hS hN (.orig e)).1] =
        (G.edges[e.1].1, G.edges[e.1].2, 2, 2)) ∧
    (∀ w : Fin G.n, (inapproxDiscrete G m).edges[(inapproxEdgeEquiv hS hN (.ww' w)).1] =
        (2 * m + w.val, w.val, 1, 1)) ∧
    (∀ (u : Fin G.n) (j : Fin m),
        (inapproxDiscrete G m).edges[(inapproxEdgeEquiv hS hN (.uu' u j)).1] =
        (u.val, 2 * m + j.val, 1, 1)) ∧
    (∀ j : Fin m, (inapproxDiscrete G m).edges[(inapproxEdgeEquiv hS hN (.u'z j)).1] =
        (4 * m + j.val, 2 * m + j.val, 2, 2)) ∧
    (∀ j : Fin m, (inapproxDiscrete G m).edges[(inapproxEdgeEquiv hS hN (.zz' j)).1] =
        (4 * m + j.val, 3 * m + j.val, 1, 1)) := by
  let B0 := G.edges.map fun e => (e.1, e.2, 2, 2)
  let B1 := (List.range (2 * m)).map fun i => (2 * m + i, i, 1, 1)
  let B2 := (List.range (2 * m)).flatMap fun i => (List.range m).map fun j => (i, 2 * m + j, 1, 1)
  let B3 := (List.range m).map fun j => (4 * m + j, 2 * m + j, 2, 2)
  let B4 := (List.range m).map fun j => (4 * m + j, 3 * m + j, 1, 1)
  have hB0 : B0.length = G.edges.length := List.length_map _
  have hB1 : B1.length = 2 * m := by simp [B1]
  have hB2 : B2.length = 2 * m * m := uuBlock_length m
  have hB3 : B3.length = m := by simp [B3]
  have hB4 : B4.length = m := by simp [B4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have hV : ((inapproxEdgeEquiv hS hN (.orig e)).1 : ℕ) = e.1.val := rfl
    rw [Fin.getElem_fin]; simp only [hV]
    change ((((B0 ++ B1) ++ B2) ++ B3) ++ B4)[e.1.val]'(by
        simp [hB0, hB1, hB2, hB3, hB4]; omega) = _
    rw [List.getElem_append_left (by simp [hB0, hB1, hB2, hB3]; omega),
        List.getElem_append_left (by simp [hB0, hB1, hB2]; omega),
        List.getElem_append_left (by simp [hB0, hB1]; omega),
        List.getElem_append_left (by rw [hB0]; exact e.1.isLt)]
    simp [B0]
  · intro w
    have hV : ((inapproxEdgeEquiv hS hN (.ww' w)).1 : ℕ) = G.edges.length + w.val := rfl
    rw [Fin.getElem_fin]; simp only [hV]
    change ((((B0 ++ B1) ++ B2) ++ B3) ++ B4)[G.edges.length + w.val]'(by
        simp [hB0, hB1, hB2, hB3, hB4]; omega) = _
    rw [List.getElem_append_left (by simp [hB0, hB1, hB2, hB3]; omega),
        List.getElem_append_left (by simp [hB0, hB1, hB2]; omega),
        List.getElem_append_left (by simp [hB0, hB1]; omega),
        List.getElem_append_right (by rw [hB0]; omega)]
    have hsub : G.edges.length + w.val - B0.length = w.val := by rw [hB0]; omega
    simp only [hsub, B1, List.getElem_map, List.getElem_range]
  · intro u j
    have hu2 : u.val + 1 ≤ 2 * m := by omega
    have hV : ((inapproxEdgeEquiv hS hN (.uu' u j)).1 : ℕ) =
        G.edges.length + 2 * m + u.val * m + j.val := rfl
    rw [Fin.getElem_fin]; simp only [hV]
    change ((((B0 ++ B1) ++ B2) ++ B3) ++ B4)[G.edges.length + 2 * m + u.val * m + j.val]'(by
        simp [hB0, hB1, hB2, hB3, hB4]; nlinarith [j.isLt]) = _
    rw [List.getElem_append_left (by simp [hB0, hB1, hB2, hB3]; nlinarith [j.isLt]),
        List.getElem_append_left (by simp [hB0, hB1, hB2]; nlinarith [j.isLt]),
        List.getElem_append_right (by simp [hB0, hB1]; omega)]
    have hsub : G.edges.length + 2 * m + u.val * m + j.val - (B0 ++ B1).length =
        u.val * m + j.val := by simp [hB0, hB1]; omega
    simp only [hsub]
    exact uuBlock_getElem m u.val j.val (by omega) j.isLt
  · intro j
    have hV : ((inapproxEdgeEquiv hS hN (.u'z j)).1 : ℕ) =
        G.edges.length + 2 * m + 2 * m * m + j.val := rfl
    rw [Fin.getElem_fin]; simp only [hV]
    change ((((B0 ++ B1) ++ B2) ++ B3) ++ B4)[G.edges.length + 2 * m + 2 * m * m + j.val]'(by
        simp [hB0, hB1, hB2, hB3, hB4]; omega) = _
    rw [List.getElem_append_left (by simp [hB0, hB1, hB2, hB3]; omega),
        List.getElem_append_right (by simp [hB0, hB1, hB2]; omega)]
    have hsub : G.edges.length + 2 * m + 2 * m * m + j.val - ((B0 ++ B1) ++ B2).length = j.val := by
      simp [hB0, hB1, hB2]; omega
    simp only [hsub, B3, List.getElem_map, List.getElem_range]
  · intro j
    have hV : ((inapproxEdgeEquiv hS hN (.zz' j)).1 : ℕ) =
        G.edges.length + 2 * m + 2 * m * m + m + j.val := rfl
    rw [Fin.getElem_fin]; simp only [hV]
    change ((((B0 ++ B1) ++ B2) ++ B3) ++ B4)[G.edges.length + 2 * m + 2 * m * m + m + j.val]'(by
        simp [hB0, hB1, hB2, hB3, hB4]; omega) = _
    rw [List.getElem_append_right (by simp [hB0, hB1, hB2, hB3]; omega)]
    have hsub : G.edges.length + 2 * m + 2 * m * m + m + j.val -
        (((B0 ++ B1) ++ B2) ++ B3).length = j.val := by
      simp [hB0, hB1, hB2, hB3]; omega
    simp only [hsub, B4, List.getElem_map, List.getElem_range]

/-- Order-preserving isomorphism between `inapproxGadget G.toBipGraph m` and
`(inapproxDiscrete G m).toPrefInstance` when `G.Simple` and `G.n = 2 * m`. -/
private def inapproxDiscreteIso {G : BalancedBipGraph} {m : ℕ}
    (hS : G.Simple) (hN : G.n = 2 * m) :
    PrefInstanceIso (inapproxGadget G.toBipGraph m) (inapproxDiscrete G m).toPrefInstance := by
  let eU : Fin G.n ⊕ Fin G.n ⊕ Fin m ≃ Fin (5 * m) :=
    { toFun := fun x => match x with
        | .inl u => ⟨u.val, by omega⟩
        | .inr (.inl w) => ⟨2 * m + w.val, by omega⟩
        | .inr (.inr j) => ⟨4 * m + j.val, by omega⟩
      invFun := fun i =>
        if h1 : i.val < 2 * m then .inl ⟨i.val, by omega⟩
        else if h2 : i.val < 4 * m then .inr (.inl ⟨i.val - 2 * m, by omega⟩)
        else .inr (.inr ⟨i.val - 4 * m, by omega⟩)
      left_inv := fun x => by
        rcases x with u | w | j
        · have h1 : u.val < 2 * m := by omega
          simp only [h1, ↓reduceDIte]
        · have h1 : ¬ 2 * m + w.val < 2 * m := by omega
          have h2 : 2 * m + w.val < 4 * m := by omega
          simp only [h1, h2, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
        · have h1 : ¬ 4 * m + j.val < 2 * m := by omega
          have h2 : ¬ 4 * m + j.val < 4 * m := by omega
          simp only [h1, h2, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
      right_inv := fun i => by
        apply Fin.ext; dsimp only; split_ifs <;> dsimp only <;> omega }
  let eW : Fin G.n ⊕ Fin m ⊕ Fin m ≃ Fin (4 * m) :=
    { toFun := fun x => match x with
        | .inl w => ⟨w.val, by omega⟩
        | .inr (.inl j) => ⟨2 * m + j.val, by omega⟩
        | .inr (.inr j) => ⟨3 * m + j.val, by omega⟩
      invFun := fun i =>
        if h1 : i.val < 2 * m then .inl ⟨i.val, by omega⟩
        else if h2 : i.val < 3 * m then .inr (.inl ⟨i.val - 2 * m, by omega⟩)
        else .inr (.inr ⟨i.val - 3 * m, by omega⟩)
      left_inv := fun x => by
        rcases x with w | j | j
        · have h1 : w.val < 2 * m := by omega
          simp only [h1, ↓reduceDIte]
        · have h1 : ¬ 2 * m + j.val < 2 * m := by omega
          have h2 : 2 * m + j.val < 3 * m := by omega
          simp only [h1, h2, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
        · have h1 : ¬ 3 * m + j.val < 2 * m := by omega
          have h2 : ¬ 3 * m + j.val < 3 * m := by omega
          simp only [h1, h2, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
      right_inv := fun i => by
        apply Fin.ext; dsimp only; split_ifs <;> dsimp only <;> omega }
  have ⟨hG0, hG1, hG2, hG3, hG4⟩ := inapproxEdgeEquiv_getElem hS hN
  let eE := inapproxEdgeEquiv hS hN
  refine
    { eU := eU
      eW := eW
      eE := eE
      uEnd_map := fun d => by
        apply Fin.ext
        cases d with
        | orig e =>
          change ((inapproxDiscrete G m).edges[(eE (.orig e)).1]).1 = (G.edges[e.1]).1
          rw [hG0]
        | ww' w =>
          change ((inapproxDiscrete G m).edges[(eE (.ww' w)).1]).1 = 2 * m + w.val
          rw [hG1]
        | uu' u j =>
          change ((inapproxDiscrete G m).edges[(eE (.uu' u j)).1]).1 = u.val
          rw [hG2]
        | u'z j =>
          change ((inapproxDiscrete G m).edges[(eE (.u'z j)).1]).1 = 4 * m + j.val
          rw [hG3]
        | zz' j =>
          change ((inapproxDiscrete G m).edges[(eE (.zz' j)).1]).1 = 4 * m + j.val
          rw [hG4]
      wEnd_map := fun d => by
        apply Fin.ext
        cases d with
        | orig e =>
          change ((inapproxDiscrete G m).edges[(eE (.orig e)).1]).2.1 = (G.edges[e.1]).2
          rw [hG0]
        | ww' w =>
          change ((inapproxDiscrete G m).edges[(eE (.ww' w)).1]).2.1 = w.val
          rw [hG1]
        | uu' u j =>
          change ((inapproxDiscrete G m).edges[(eE (.uu' u j)).1]).2.1 = 2 * m + j.val
          rw [hG2]
        | u'z j =>
          change ((inapproxDiscrete G m).edges[(eE (.u'z j)).1]).2.1 = 2 * m + j.val
          rw [hG3]
        | zz' j =>
          change ((inapproxDiscrete G m).edges[(eE (.zz' j)).1]).2.1 = 3 * m + j.val
          rw [hG4]
      valU_lt_iff := fun d₁ d₂ _ => by
        have hv : ∀ d, (inapproxDiscrete G m).toPrefInstance.valU (eE d) =
            (inapproxGadget G.toBipGraph m).valU d := fun d => by
          cases d with
          | orig e =>
            change (((inapproxDiscrete G m).edges[(eE (.orig e)).1]).2.2.1 : ℝ) = 2
            rw [hG0]; norm_num
          | ww' w =>
            change (((inapproxDiscrete G m).edges[(eE (.ww' w)).1]).2.2.1 : ℝ) = 1
            rw [hG1]; norm_num
          | uu' u j =>
            change (((inapproxDiscrete G m).edges[(eE (.uu' u j)).1]).2.2.1 : ℝ) = 1
            rw [hG2]; norm_num
          | u'z j =>
            change (((inapproxDiscrete G m).edges[(eE (.u'z j)).1]).2.2.1 : ℝ) = 2
            rw [hG3]; norm_num
          | zz' j =>
            change (((inapproxDiscrete G m).edges[(eE (.zz' j)).1]).2.2.1 : ℝ) = 1
            rw [hG4]; norm_num
        rw [hv d₁, hv d₂]
      valW_lt_iff := fun d₁ d₂ _ => by
        have hv : ∀ d, (inapproxDiscrete G m).toPrefInstance.valW (eE d) =
            (inapproxGadget G.toBipGraph m).valW d := fun d => by
          cases d with
          | orig e =>
            change (((inapproxDiscrete G m).edges[(eE (.orig e)).1]).2.2.2 : ℝ) = 2
            rw [hG0]; norm_num
          | ww' w =>
            change (((inapproxDiscrete G m).edges[(eE (.ww' w)).1]).2.2.2 : ℝ) = 1
            rw [hG1]; norm_num
          | uu' u j =>
            change (((inapproxDiscrete G m).edges[(eE (.uu' u j)).1]).2.2.2 : ℝ) = 1
            rw [hG2]; norm_num
          | u'z j =>
            change (((inapproxDiscrete G m).edges[(eE (.u'z j)).1]).2.2.2 : ℝ) = 2
            rw [hG3]; norm_num
          | zz' j =>
            change (((inapproxDiscrete G m).edges[(eE (.zz' j)).1]).2.2.2 : ℝ) = 1
            rw [hG4]; norm_num
        rw [hv d₁, hv d₂]
      emptyU_lt_iff := fun d =>
        iff_of_true ((strictAcceptable_inapproxGadget G.toBipGraph m).1 d)
          ((DiscretePrefInstance.strictAcceptable_toPrefInstance _).1 _)
      emptyW_lt_iff := fun d =>
        iff_of_true ((strictAcceptable_inapproxGadget G.toBipGraph m).2 d)
          ((DiscretePrefInstance.strictAcceptable_toPrefInstance _).2 _) }

private lemma inapproxDiscrete_simple {G : BalancedBipGraph} {m : ℕ}
    (hS : G.Simple) (hN : G.n = 2 * m) :
    (inapproxDiscrete G m).Simple := by
  let φ := inapproxDiscreteIso hS hN
  intro d₁ d₂ hu hw
  have hu' : (inapproxGadget G.toBipGraph m).graph.uEnd (φ.eE.symm d₁) =
      (inapproxGadget G.toBipGraph m).graph.uEnd (φ.eE.symm d₂) := by
    apply φ.eU.injective
    rw [← φ.uEnd_map, ← φ.uEnd_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hu
  have hw' : (inapproxGadget G.toBipGraph m).graph.wEnd (φ.eE.symm d₁) =
      (inapproxGadget G.toBipGraph m).graph.wEnd (φ.eE.symm d₂) := by
    apply φ.eW.injective
    rw [← φ.wEnd_map, ← φ.wEnd_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hw
  suffices h : φ.eE.symm d₁ = φ.eE.symm d₂ from φ.eE.symm.injective h
  generalize ha : φ.eE.symm d₁ = a at hu' hw' ⊢
  generalize hb : φ.eE.symm d₂ = b at hu' hw' ⊢
  rcases a with e₁ | w₁ | ⟨u₁, j₁⟩ | j₁ | j₁ <;>
    rcases b with e₂ | w₂ | ⟨u₂, j₂⟩ | j₂ | j₂ <;>
    simp only [inapproxGadget_uEnd_orig, inapproxGadget_uEnd_ww', inapproxGadget_uEnd_uu',
      inapproxGadget_uEnd_u'z, inapproxGadget_uEnd_zz', inapproxGadget_wEnd_orig,
      inapproxGadget_wEnd_ww', inapproxGadget_wEnd_uu', inapproxGadget_wEnd_u'z,
      inapproxGadget_wEnd_zz', Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hu' hw'
  · congr 1
    have hPair : G.edges[e₁.1] = G.edges[e₂.1] :=
      Prod.ext (congrArg Fin.val hu') (congrArg Fin.val hw')
    exact Subtype.ext (List.nodup_iff_injective_getElem.1 hS.2 hPair)
  · exact congrArg InapproxEdge.ww' hw'
  · exact congrArg₂ InapproxEdge.uu' hu' hw'
  · exact congrArg InapproxEdge.u'z hu'
  · exact congrArg InapproxEdge.zz' hu'

/-! ### Polynomial-time reduction `inapproxReduce` and Theorem 5 (`thm:wpopinappr`) -/

/-- Constant YES-instance of `GapMaxWeakPM r` (a single edge `(0, 0)` with threshold `1`). -/
@[expose] def yesWeakPMInstance : DiscretePrefInstance × ℕ :=
  (⟨1, 1, [(0, 0, 1, 1)]⟩, 1)

private lemma yesWeakPMInstance_mem_yes (r : ℝ) :
    yesWeakPMInstance ∈ (GapMaxWeakPM r).yes := by
  have hS : yesWeakPMInstance.1.Simple := fun e₁ e₂ _ _ =>
    Subtype.ext (Fin.ext (by
      have := e₁.1.isLt; have := e₂.1.isLt; simp [yesWeakPMInstance] at *))
  rw [mem_yes_gapMaxWeakPM_iff]
  refine ⟨?_, hS, by norm_num [yesWeakPMInstance]⟩
  have hM : yesWeakPMInstance.1.toPrefInstance.IsWeaklyPopular Finset.univ := by
    have hMatch : yesWeakPMInstance.1.toPrefInstance.graph.IsMatching Finset.univ :=
      ⟨fun e₁ _ e₂ _ _ => Subtype.ext (Fin.ext (by
          have := e₁.1.isLt; have := e₂.1.isLt; simp [yesWeakPMInstance] at *)),
       fun e₁ _ e₂ _ _ => Subtype.ext (Fin.ext (by
          have := e₁.1.isLt; have := e₂.1.isLt; simp [yesWeakPMInstance] at *))⟩
    refine ⟨hMatch, fun N hN => ?_⟩
    by_cases hNE : N = Finset.univ
    · subst hNE
      rw [PrefInstance.deltaVoteWeak_eq_sum_add]
      have h0u : ∀ u,
          yesWeakPMInstance.1.toPrefInstance.voteWeakU Finset.univ Finset.univ u = 0 :=
        fun u => PrefInstance.voteWeakU_eq_zero_of_eq rfl
      have h0w : ∀ w,
          yesWeakPMInstance.1.toPrefInstance.voteWeakW Finset.univ Finset.univ w = 0 :=
        fun w => PrefInstance.voteWeakW_eq_zero_of_eq rfl
      simp [h0u, h0w]
    · let e0 : yesWeakPMInstance.1.Edge :=
        ⟨⟨0, by simp [yesWeakPMInstance]⟩, by simp [yesWeakPMInstance]⟩
      have hNempty : N = ∅ := by
        ext e
        have he : e = e0 := Subtype.ext (Fin.ext (by
          have := e.1.isLt; simp [yesWeakPMInstance] at *))
        subst he
        simp only [Finset.notMem_empty, iff_false]
        intro hmem
        apply hNE; ext x
        have hx : x = e0 := Subtype.ext (Fin.ext (by
          have := x.1.isLt; simp [yesWeakPMInstance] at *))
        subst hx; simpa using hmem
      subst hNempty
      rw [PrefInstance.deltaVoteWeak_eq_sum_add]
      have hpu : yesWeakPMInstance.1.toPrefInstance.graph.partnerU Finset.univ
          ⟨0, by simp [yesWeakPMInstance]⟩ = some e0 :=
        (yesWeakPMInstance.1.toPrefInstance.graph.partnerU_eq_some_iff hMatch).2
          ⟨Finset.mem_univ _, rfl⟩
      have hpw : yesWeakPMInstance.1.toPrefInstance.graph.partnerW Finset.univ
          ⟨0, by simp [yesWeakPMInstance]⟩ = some e0 :=
        (yesWeakPMInstance.1.toPrefInstance.graph.partnerW_eq_some_iff hMatch).2
          ⟨Finset.mem_univ _, rfl⟩
      have hnu : yesWeakPMInstance.1.toPrefInstance.graph.partnerU ∅
          ⟨0, by simp [yesWeakPMInstance]⟩ = none := by
        rw [BipartiteGraph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨_, h, _⟩; cases h
      have hnw : yesWeakPMInstance.1.toPrefInstance.graph.partnerW ∅
          ⟨0, by simp [yesWeakPMInstance]⟩ = none := by
        rw [BipartiteGraph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨_, h, _⟩; cases h
      have hvu : yesWeakPMInstance.1.toPrefInstance.voteWeakU Finset.univ ∅
          ⟨0, by simp [yesWeakPMInstance]⟩ = 1 := by
        apply PrefInstance.voteWeakU_eq_one
        · rw [hpu, hnu]; simp
        · rw [hpu, hnu, PrefInstance.valOptU_some, PrefInstance.valOptU_none]
          change (-1 : ℝ) ≤ (1 : ℕ); norm_num
      have hvw : yesWeakPMInstance.1.toPrefInstance.voteWeakW Finset.univ ∅
          ⟨0, by simp [yesWeakPMInstance]⟩ = 1 := by
        apply PrefInstance.voteWeakW_eq_one
        · rw [hpw, hnw]; simp
        · rw [hpw, hnw, PrefInstance.valOptW_some, PrefInstance.valOptW_none]
          change (-1 : ℝ) ≤ (1 : ℕ); norm_num
      have hsu : ∑ u : Fin yesWeakPMInstance.1.nU,
          yesWeakPMInstance.1.toPrefInstance.voteWeakU Finset.univ ∅ u = 1 := by
        rw [Finset.sum_eq_single ⟨0, by simp [yesWeakPMInstance]⟩]
        · exact hvu
        · intro u _ hu
          exact False.elim (hu (Fin.ext (Nat.lt_one_iff.mp u.isLt)))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hsw : ∑ w : Fin yesWeakPMInstance.1.nW,
          yesWeakPMInstance.1.toPrefInstance.voteWeakW Finset.univ ∅ w = 1 := by
        rw [Finset.sum_eq_single ⟨0, by simp [yesWeakPMInstance]⟩]
        · exact hvw
        · intro w _ hw
          exact False.elim (hw (Fin.ext (Nat.lt_one_iff.mp w.isLt)))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      omega
  have hCard : (Finset.univ : Finset yesWeakPMInstance.1.Edge).card = 1 := by
    let e0 : yesWeakPMInstance.1.Edge :=
      ⟨⟨0, by simp [yesWeakPMInstance]⟩, by simp [yesWeakPMInstance]⟩
    change Fintype.card yesWeakPMInstance.1.Edge = 1
    rw [Fintype.card_eq_one_iff]
    exact ⟨e0, fun e => Subtype.ext (Fin.ext (by
      have := e.1.isLt; simp [yesWeakPMInstance] at *))⟩
  have hLe := DiscretePrefInstance.card_le_maxWeakPMCard hM
  rw [hCard] at hLe
  exact_mod_cast hLe

/-- Concrete polynomial-time reduction `inapproxReduce k` from `GapBipartiteEMM (1 / k)` to
`GapMaxWeakPM (3 / 4 + ε)` (for `k ≥ 8`, `1 / k ≤ ε < 1 / 4`). -/
def inapproxReduce (k : ℕ) (G : BalancedBipGraph) : DiscretePrefInstance × ℕ :=
  if decide (2 * (toCslibGraph G).maximumMatching.length < G.n) then
    yesWeakPMInstance
  else
    (inapproxDiscrete (dupBalanced (2 * k) G) (k * G.n), (4 * k - 2) * G.n)

private lemma computableInPolyTime_binary_const_mul {α : Type} {enc : α ↪ List Bool}
    (c : ℕ) {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => c * f a) enc encNat := by
  induction c with
  | zero =>
    have h0 : ComputableInPolyTime (fun _ : α => (0 : ℕ)) enc encNat :=
      ComputableInPolyTime.const 0
    have heq : (fun _ : α => (0 : ℕ)) = (fun a => 0 * f a) := by funext a; simp
    rwa [heq] at h0
  | succ c ih =>
    have hadd := ComputableInPolyTime.binary_add' ih hf
    have heq : (fun a => c * f a + f a) = (fun a => (c + 1) * f a) := by
      funext a; ring
    rwa [heq] at hadd

private lemma computableInPolyTime_inapproxDiscrete_dup (k : ℕ) :
    ComputableInPolyTime
      (fun G : BalancedBipGraph => inapproxDiscrete (dupBalanced (2 * k) G) (k * G.n))
      encBalancedBipGraph encDiscretePrefInstance := by
  unfold inapproxDiscrete
  simp only [dupBalanced_edges]
  have hn : ComputableInPolyTime (fun G : BalancedBipGraph => G.n)
      encBalancedBipGraph encUnary :=
    computableInPolyTime_balancedBip_n ComputableInPolyTime.id'
  have hE : ComputableInPolyTime (fun G : BalancedBipGraph => G.edges)
      encBalancedBipGraph (encList (encPair encNat encNat)) :=
    computableInPolyTime_balancedBip_edges ComputableInPolyTime.id'
  have hm : ComputableInPolyTime (fun G : BalancedBipGraph => k * G.n)
      encBalancedBipGraph encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hn
  have h2m : ComputableInPolyTime (fun G : BalancedBipGraph => 2 * (k * G.n))
      encBalancedBipGraph encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm
  have h5m : ComputableInPolyTime (fun G : BalancedBipGraph => 5 * (k * G.n))
      encBalancedBipGraph encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hm
  have h4m : ComputableInPolyTime (fun G : BalancedBipGraph => 4 * (k * G.n))
      encBalancedBipGraph encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hm
  have hB0 : ComputableInPolyTime
      (fun G : BalancedBipGraph =>
        ((List.range (2 * k)).flatMap fun r =>
            G.edges.map fun e => (r * G.n + e.1, r * G.n + e.2)).map
          fun e => (e.1, e.2, 2, 2))
      encBalancedBipGraph (encList encDiscreteEdge) := by
    have hDupE : ComputableInPolyTime
        (fun G : BalancedBipGraph =>
          (List.range (2 * k)).flatMap fun r =>
            G.edges.map fun e => (r * G.n + e.1, r * G.n + e.2))
        encBalancedBipGraph (encList (encPair encNat encNat)) := by
      apply ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.const (List.range (2 * k)) :
          ComputableInPolyTime (fun _ : BalancedBipGraph => List.range (2 * k))
            encBalancedBipGraph (encList encUnary))
      have hG1 : ComputableInPolyTime (fun p : BalancedBipGraph × ℕ => p.1)
          (encPair encBalancedBipGraph encUnary) encBalancedBipGraph :=
        ComputableInPolyTime.fst' ComputableInPolyTime.id'
      have hE1 : ComputableInPolyTime (fun p : BalancedBipGraph × ℕ => p.1.edges)
          (encPair encBalancedBipGraph encUnary) (encList (encPair encNat encNat)) :=
        hE.comp' hG1
      apply ComputableInPolyTime.mapWithInput hE1
      let enc2 := encPair (encPair encBalancedBipGraph encUnary) (encPair encNat encNat)
      have hG2 : ComputableInPolyTime (fun q : (BalancedBipGraph × ℕ) × (ℕ × ℕ) => q.1.1)
          enc2 encBalancedBipGraph :=
        ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
      have hr2 : ComputableInPolyTime (fun q : (BalancedBipGraph × ℕ) × (ℕ × ℕ) => q.1.2)
          enc2 encUnary :=
        ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
      have hrn : ComputableInPolyTime
          (fun q : (BalancedBipGraph × ℕ) × (ℕ × ℕ) => q.1.2 * q.1.1.n) enc2 encNat :=
        ComputableInPolyTime.unary_to_binary.comp'
          (ComputableInPolyTime.unary_mul' hr2 (hn.comp' hG2))
      have he2 : ComputableInPolyTime (fun q : (BalancedBipGraph × ℕ) × (ℕ × ℕ) => q.2)
          enc2 (encPair encNat encNat) :=
        ComputableInPolyTime.snd' ComputableInPolyTime.id'
      exact (ComputableInPolyTime.binary_add' hrn (ComputableInPolyTime.fst' he2)).prod
        (ComputableInPolyTime.binary_add' hrn (ComputableInPolyTime.snd' he2))
    apply ComputableInPolyTime.mapWithInput hDupE
    have he := ComputableInPolyTime.snd'
      (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph (encPair encNat encNat)))
    exact (ComputableInPolyTime.fst' he).prod
      ((ComputableInPolyTime.snd' he).prod
        ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.const 2)))
  have hB1 : ComputableInPolyTime
      (fun G : BalancedBipGraph =>
        (List.range (2 * (k * G.n))).map fun i => (2 * (k * G.n) + i, i, 1, 1))
      encBalancedBipGraph (encList encDiscreteEdge) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' h2m)
    have h2mB := ComputableInPolyTime.unary_to_binary.comp'
      (h2m.comp' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph encUnary))))
    have hiB := ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.snd'
        (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph encUnary)))
    exact (ComputableInPolyTime.binary_add' h2mB hiB).prod
      (hiB.prod ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.const 1)))
  have hB2 : ComputableInPolyTime
      (fun G : BalancedBipGraph =>
        (List.range (2 * (k * G.n))).flatMap fun i =>
          (List.range (k * G.n)).map fun j => (i, 2 * (k * G.n) + j, 1, 1))
      encBalancedBipGraph (encList encDiscreteEdge) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' h2m)
    have hm1 : ComputableInPolyTime (fun p : BalancedBipGraph × ℕ => List.range (k * p.1.n))
        (encPair encBalancedBipGraph encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp'
        (hm.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    apply ComputableInPolyTime.mapWithInput hm1
    let enc2 := encPair (encPair encBalancedBipGraph encUnary) encUnary
    have hG2 : ComputableInPolyTime (fun q : (BalancedBipGraph × ℕ) × ℕ => q.1.1)
        enc2 encBalancedBipGraph :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have hiB : ComputableInPolyTime (fun q : (BalancedBipGraph × ℕ) × ℕ => q.1.2) enc2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    have hjB : ComputableInPolyTime (fun q : (BalancedBipGraph × ℕ) × ℕ => q.2) enc2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have h2mB : ComputableInPolyTime (fun q : (BalancedBipGraph × ℕ) × ℕ => 2 * (k * q.1.1.n))
        enc2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp' (h2m.comp' hG2)
    exact hiB.prod
      ((ComputableInPolyTime.binary_add' h2mB hjB).prod
        ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.const 1)))
  have hB3 : ComputableInPolyTime
      (fun G : BalancedBipGraph =>
        (List.range (k * G.n)).map fun j => (4 * (k * G.n) + j, 2 * (k * G.n) + j, 2, 2))
      encBalancedBipGraph (encList encDiscreteEdge) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hm)
    have h4mB := ComputableInPolyTime.unary_to_binary.comp'
      (h4m.comp' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph encUnary))))
    have h2mB := ComputableInPolyTime.unary_to_binary.comp'
      (h2m.comp' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph encUnary))))
    have hjB := ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.snd'
        (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph encUnary)))
    exact (ComputableInPolyTime.binary_add' h4mB hjB).prod
      ((ComputableInPolyTime.binary_add' h2mB hjB).prod
        ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.const 2)))
  have hB4 : ComputableInPolyTime
      (fun G : BalancedBipGraph =>
        (List.range (k * G.n)).map fun j => (4 * (k * G.n) + j, 3 * (k * G.n) + j, 1, 1))
      encBalancedBipGraph (encList encDiscreteEdge) := by
    have h3m : ComputableInPolyTime (fun G : BalancedBipGraph => 3 * (k * G.n))
        encBalancedBipGraph encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hm
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hm)
    have h4mB := ComputableInPolyTime.unary_to_binary.comp'
      (h4m.comp' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph encUnary))))
    have h3mB := ComputableInPolyTime.unary_to_binary.comp'
      (h3m.comp' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph encUnary))))
    have hjB := ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.snd'
        (ComputableInPolyTime.id' (encIn := encPair encBalancedBipGraph encUnary)))
    exact (ComputableInPolyTime.binary_add' h4mB hjB).prod
      ((ComputableInPolyTime.binary_add' h3mB hjB).prod
        ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.const 1)))
  have hAll := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hB0 hB1) hB2) hB3) hB4
  exact computableInPolyTime_discretePref_mk h5m h4m hAll

theorem computableInPolyTime_inapproxReduce (k : ℕ) :
    ComputableInPolyTime (inapproxReduce k) encBalancedBipGraph
      (encPair encDiscretePrefInstance encNat) := by
  unfold inapproxReduce
  have hn : ComputableInPolyTime (fun G : BalancedBipGraph => G.n)
      encBalancedBipGraph encUnary :=
    computableInPolyTime_balancedBip_n ComputableInPolyTime.id'
  have hnB : ComputableInPolyTime (fun G : BalancedBipGraph => G.n)
      encBalancedBipGraph encNat :=
    ComputableInPolyTime.unary_to_binary.comp' hn
  have hMM : ComputableInPolyTime (fun G : BalancedBipGraph => (toCslibGraph G).maximumMatching)
      encBalancedBipGraph Cslib.Complexity.Graph.encMatching :=
    Cslib.Complexity.Graph.computableInPolyTime_maximumMatching.comp'
      computableInPolyTime_toCslibGraph
  have hLen : ComputableInPolyTime
      (fun G : BalancedBipGraph => (toCslibGraph G).maximumMatching.length)
      encBalancedBipGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp' hMM
  have h2LenB : ComputableInPolyTime
      (fun G : BalancedBipGraph => 2 * (toCslibGraph G).maximumMatching.length)
      encBalancedBipGraph encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hLen)
  have hCond : ComputableInPolyTime
      (fun G : BalancedBipGraph => decide (2 * (toCslibGraph G).maximumMatching.length < G.n))
      encBalancedBipGraph encBool :=
    ComputableInPolyTime.binary_lt' h2LenB hnB
  have hThr : ComputableInPolyTime (fun G : BalancedBipGraph => (4 * k - 2) * G.n)
      encBalancedBipGraph encNat :=
    computableInPolyTime_binary_const_mul (4 * k - 2) hnB
  exact ComputableInPolyTime.ite' hCond
    (ComputableInPolyTime.const yesWeakPMInstance)
    ((computableInPolyTime_inapproxDiscrete_dup k).prod hThr)

/-- Unconditional polynomial-time promise reduction from `GapBipartiteEMM δ` to
`GapMaxWeakPM (3 / 4 + ε)` for every `0 < ε < 1 / 4` (`main.tex:489-550`). -/
theorem theorem_inapprox_gap_reduction {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧
      PromiseProblem.PolyTimeReducible encBalancedBipGraph
        (encPair encDiscretePrefInstance encNat)
        (GapBipartiteEMM δ) (GapMaxWeakPM (3 / 4 + ε)) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
  let k : ℕ := max 8 k₀
  have hk8 : 8 ≤ k := le_max_left 8 k₀
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hδ0 : (0 : ℝ) < 1 / (k : ℝ) := div_pos zero_lt_one hkPos
  have hδ4 : (1 : ℝ) / (k : ℝ) < 1 / 4 := by
    rw [div_lt_div_iff₀ hkPos (by norm_num : (0 : ℝ) < 4)]
    have : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    linarith
  have hδle : (1 : ℝ) / (k : ℝ) ≤ ε := by
    have hkgt : 1 / ε < (k : ℝ) := lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 8 k₀)
    have h1 : 1 < ε * (k : ℝ) := by
      have := (div_lt_iff₀ hε0).1 hkgt; linarith
    exact le_of_lt ((div_lt_iff₀ hkPos).2 (by linarith))
  refine ⟨1 / (k : ℝ), hδ0, inapproxReduce k, computableInPolyTime_inapproxReduce k, ?_, ?_⟩
  · -- YES-instances map to YES-instances (Claim 9 + `exists_maximalMatching_eq_of_le`).
    intro G hGyes
    rw [mem_yes_gapBipartiteEMM_iff] at hGyes
    obtain ⟨hMinLe, hS, hNpos⟩ := hGyes
    unfold inapproxReduce
    by_cases hSmall : 2 * (toCslibGraph G).maximumMatching.length < G.n
    · simp only [hSmall, decide_true, ↓reduceIte]
      exact yesWeakPMInstance_mem_yes _
    · simp only [hSmall, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hGdupS : (dupBalanced (2 * k) G).Simple := dupBalanced_simple hS
      have hGdupN : (dupBalanced (2 * k) G).n = 2 * (k * G.n) := by
        rw [dupBalanced_n]; ring
      let I' := inapproxDiscrete (dupBalanced (2 * k) G) (k * G.n)
      rw [mem_yes_gapMaxWeakPM_iff]
      refine ⟨?_, inapproxDiscrete_simple hGdupS hGdupN,
        Nat.mul_pos (by omega : 0 < 4 * k - 2) hNpos⟩
      obtain ⟨M₀, hM₀max, hM₀card⟩ := G.minMaximalMatchingCard_attained
      obtain ⟨M₁, _, hM₁card, hM₁maxFn⟩ :=
        dupBalanced_lift_matching (c := 2 * k) hS hM₀max.isMatching
      have hM₁max := hM₁maxFn hM₀max
      have hM₁le : M₁.card ≤ (k + 2) * G.n := by
        have hReal : (M₁.card : ℝ) ≤ ((k + 2) * G.n : ℝ) := by
          have h1 : (M₀.card : ℝ) ≤ (1 / 2 + 1 / (k : ℝ)) * (G.n : ℝ) := by
            rwa [hM₀card]
          have h2 : (M₁.card : ℝ) = (2 * (k : ℝ)) * (M₀.card : ℝ) := by
            rw [hM₁card]; push_cast; ring
          have h3 : (2 * (k : ℝ)) * ((1 / 2 + 1 / (k : ℝ)) * (G.n : ℝ)) =
              ((k : ℝ) + 2) * (G.n : ℝ) := by
            field_simp [ne_of_gt hkPos]
          have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
          rw [← h2, h3] at h4
          exact h4
        exact_mod_cast hReal
      obtain ⟨Mstar₀, hMstar₀, hMstar₀card⟩ := exists_matching_of_toCslibGraph hS
      obtain ⟨Mstar, hMstar, hMstarCard, _⟩ := dupBalanced_lift_matching (c := 2 * k) hS hMstar₀
      have hMstarGe : k * G.n ≤ Mstar.card := by
        rw [hMstarCard, hMstar₀card]
        have h2 : G.n ≤ 2 * (toCslibGraph G).maximumMatching.length := by omega
        calc k * G.n ≤ k * (2 * (toCslibGraph G).maximumMatching.length) :=
              Nat.mul_le_mul_left k h2
          _ = 2 * k * (toCslibGraph G).maximumMatching.length := by ring
      have hExistsM₂ : ∃ M₂ : Finset (dupBalanced (2 * k) G).Edge,
          (dupBalanced (2 * k) G).toBipGraph.IsMaximalMatching M₂ ∧
          k * G.n ≤ M₂.card ∧ M₂.card ≤ (k + 2) * G.n := by
        by_cases hGe : k * G.n ≤ M₁.card
        · exact ⟨M₁, hM₁max, hGe, hM₁le⟩
        · obtain ⟨M₂, hM₂max, hM₂card⟩ :=
            exists_maximalMatching_eq_of_le hM₁max hMstar (by omega) hMstarGe
          exact ⟨M₂, hM₂max, by omega, by nlinarith⟩
      obtain ⟨M₂, hM₂max, hM₂ge, hM₂le⟩ := hExistsM₂
      have hCardU : Fintype.card (Fin (dupBalanced (2 * k) G).n) = 2 * (k * G.n) := by
        rw [Fintype.card_fin]; exact hGdupN
      obtain ⟨M', hM'pop, hM'card⟩ :=
        inapprox_claim9 (G := (dupBalanced (2 * k) G).toBipGraph) (m := k * G.n)
          hCardU hCardU hM₂max hM₂ge
      let φ := inapproxDiscreteIso hGdupS hGdupN
      have hPopI' : I'.toPrefInstance.IsWeaklyPopular (φ.mapFinset M') :=
        φ.isWeaklyPopular_mapFinset hM'pop
      have hLeMax := DiscretePrefInstance.card_le_maxWeakPMCard hPopI'
      rw [φ.card_mapFinset, hM'card] at hLeMax
      have hBound : (4 * k - 2) * G.n ≤ I'.maxWeakPMCard := by
        have h1 : (4 * k - 2) * G.n ≤ 5 * (k * G.n) - M₂.card := by
          have : M₂.card + (4 * k - 2) * G.n ≤ 5 * (k * G.n) := by
            have h4k : (4 * k - 2) * G.n + 2 * G.n = 4 * k * G.n := by
              rw [← add_mul]; congr 1; omega
            nlinarith
          omega
        omega
      exact_mod_cast hBound
  · -- NO-instances map to NO-instances (Claim 8 + `inapprox_eps_threshold_valid`).
    intro G hGno
    rw [mem_no_gapBipartiteEMM_iff] at hGno
    obtain ⟨hMinGe, hS, hNpos⟩ := hGno
    have hGe := hMinGe.1
    have hNotSmall : ¬ 2 * (toCslibGraph G).maximumMatching.length < G.n := by
      obtain ⟨M₀, hM₀max, hM₀card⟩ := G.minMaximalMatchingCard_attained
      have hMM := toCslibGraph_matching_le hM₀max.isMatching
      have hM₀ge : (1 - 1 / (k : ℝ)) * (G.n : ℝ) ≤ (M₀.card : ℝ) := by rwa [hM₀card]
      have hNreal : (0 : ℝ) < (G.n : ℝ) := by exact_mod_cast hNpos
      have hHalf : (G.n : ℝ) < 2 * (M₀.card : ℝ) := by nlinarith
      have : G.n < 2 * M₀.card := by exact_mod_cast hHalf
      omega
    unfold inapproxReduce
    simp only [hNotSmall, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hGdupS : (dupBalanced (2 * k) G).Simple := dupBalanced_simple hS
    have hGdupN : (dupBalanced (2 * k) G).n = 2 * (k * G.n) := by rw [dupBalanced_n]; ring
    let I' := inapproxDiscrete (dupBalanced (2 * k) G) (k * G.n)
    let t := (4 * k - 2) * G.n
    have htPos : 0 < t := Nat.mul_pos (by omega : 0 < 4 * k - 2) hNpos
    rw [mem_no_gapMaxWeakPM_iff]
    refine ⟨⟨?_, by
      have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htPos
      nlinarith⟩, inapproxDiscrete_simple hGdupS hGdupN, htPos⟩
    have hAllLe : ∀ M : Finset I'.Edge, I'.toPrefInstance.IsWeaklyPopular M →
        M.card ≤ (3 * k + 2) * G.n := by
      intro M hMpop
      let φ := inapproxDiscreteIso hGdupS hGdupN
      have hPopG' := φ.symm.isWeaklyPopular_mapFinset hMpop
      have hCardU : Fintype.card (Fin (dupBalanced (2 * k) G).n) = 2 * (k * G.n) := by
        rw [Fintype.card_fin]; exact hGdupN
      obtain ⟨M₂, hM₂max, hSumLe⟩ :=
        inapprox_claim8 (G := (dupBalanced (2 * k) G).toBipGraph) (m := k * G.n)
          hCardU hCardU hPopG'
      rw [φ.symm.card_mapFinset] at hSumLe
      have hM₂ge : (2 * k - 2) * G.n ≤ M₂.card := by
        have hSplit := dupBalanced_maximalMatching_card_ge (c := 2 * k) hS hM₂max
        have hReal : (((2 * k - 2) * G.n : ℕ) : ℝ) ≤
            ((2 * k * G.minMaximalMatchingCard : ℕ) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hGe (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
          have h2 : (2 * (k : ℝ)) * ((1 - 1 / (k : ℝ)) * (G.n : ℝ)) =
              (2 * (k : ℝ) - 2) * (G.n : ℝ) := by
            field_simp [ne_of_gt hkPos]
          rw [h2] at h1
          have hSub : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [Nat.cast_mul, hSub, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
          linarith
        have hNat : (2 * k - 2) * G.n ≤ 2 * k * G.minMaximalMatchingCard := by
          exact_mod_cast hReal
        omega
      have h2k : (2 * k - 2) * G.n + (3 * k + 2) * G.n = 5 * (k * G.n) := by
        have : (2 * k - 2) + (3 * k + 2) = 5 * k := by omega
        calc (2 * k - 2) * G.n + (3 * k + 2) * G.n
            = ((2 * k - 2) + (3 * k + 2)) * G.n := (add_mul _ _ _).symm
          _ = (5 * k) * G.n := by rw [this]
          _ = 5 * (k * G.n) := mul_assoc 5 k G.n
      omega
    have hMaxLe : I'.maxWeakPMCard ≤ (3 * k + 2) * G.n :=
      (I'.maxWeakPMCard_le_iff _).2 hAllLe
    have hThresh := inapprox_eps_threshold_valid hδ0 hδ4 hδle
    have h2knPos : (0 : ℝ) < (2 * (k : ℝ) * (G.n : ℝ)) := by
      have : (0 : ℝ) < (G.n : ℝ) := by exact_mod_cast hNpos
      positivity
    have hMul := mul_lt_mul_of_pos_right hThresh h2knPos
    have hLHS : (3 / 2 + 1 / (k : ℝ)) * (2 * (k : ℝ) * (G.n : ℝ)) =
        ((3 * k + 2) * G.n : ℝ) := by
      field_simp [ne_of_gt hkPos]
    have hRHS : (2 - 1 / (k : ℝ)) * (3 / 4 + ε) * (2 * (k : ℝ) * (G.n : ℝ)) =
        (3 / 4 + ε) * (t : ℝ) := by
      have h4k : ((4 * k - 2 : ℕ) : ℝ) = 4 * (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      dsimp only [t]; push_cast; rw [h4k]; field_simp [ne_of_gt hkPos]; ring
    rw [hLHS, hRHS] at hMul
    exact le_trans (by exact_mod_cast hMaxLe) (le_of_lt hMul)

/-- Conditional NP-hardness of the promise gap problem `GapMaxWeakPM (3 / 4 + ε)` for every
`0 < ε < 1 / 4`, under `DudyczEMMInapproxHypothesis` (`main.tex:489-550`). -/
theorem theorem_inapprox_gap_npHard {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hEMM : DudyczEMMInapproxHypothesis) :
    PromiseProblem.NPHard (encPair encDiscretePrefInstance encNat) (GapMaxWeakPM (3 / 4 + ε)) := by
  obtain ⟨δ, hδ0, hRed⟩ := theorem_inapprox_gap_reduction hε0 hε4
  exact (hEMM δ hδ0).trans hRed

/-- **Theorem 5** (`thm:wpopinappr`, `main.tex:489-550`): under the balanced bipartite EMM
gap-hardness of Dudycz et al. (`DudyczEMMInapproxHypothesis`, assuming strong-UGC or SSEH), for
**every** $\varepsilon > 0$, any polynomial-time $(3/4 + \varepsilon)$-approximation algorithm for
`MAX-WEAK-PM` implies `P = NP`. -/
theorem theorem_weak_pop_inapprox {ε : ℝ} (hε0 : 0 < ε)
    (hEMM : DudyczEMMInapproxHypothesis)
    {A : DiscretePrefInstance → ℕ} (hA : IsApproxWeakPMAlg (3 / 4 + ε) A) :
    ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 / ε)
  let k : ℕ := max 8 k₀
  have hk8 : 8 ≤ k := le_max_left 8 k₀
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε'0 : (0 : ℝ) < 1 / (k : ℝ) := div_pos zero_lt_one hkPos
  have hε'4 : (1 : ℝ) / (k : ℝ) < 1 / 4 := by
    rw [div_lt_div_iff₀ hkPos (by norm_num : (0 : ℝ) < 4)]
    have : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    linarith
  have h2k_le : (2 : ℝ) / (k : ℝ) ≤ ε := by
    have hkgt : 2 / ε < (k : ℝ) := lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 8 k₀)
    have h1 : 2 < ε * (k : ℝ) := by
      have := (div_lt_iff₀ hε0).1 hkgt; linarith
    exact le_of_lt ((div_lt_iff₀ hkPos).2 (by linarith))
  have hHard := theorem_inapprox_gap_npHard hε'0 hε'4 hEMM
  have hMemP : GapMaxWeakPM (3 / 4 + 1 / (k : ℝ)) ∈
      PromiseP (encPair encDiscretePrefInstance encNat) := by
    rw [mem_PromiseP_iff]
    let dec : DiscretePrefInstance × ℕ → Bool :=
      fun p => decide ((3 * k + 6) * p.2 < 4 * k * A p.1 + 1)
    refine ⟨dec, ?_, ?_, ?_⟩
    · have hA1 : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => A p.1)
          (encPair encDiscretePrefInstance encNat) encNat :=
        hA.1.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
      have ht : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.2)
          (encPair encDiscretePrefInstance encNat) encNat :=
        ComputableInPolyTime.snd' ComputableInPolyTime.id'
      have hL := computableInPolyTime_binary_const_mul (3 * k + 6) ht
      have hR := ComputableInPolyTime.binary_add'
        (computableInPolyTime_binary_const_mul (4 * k) hA1) (ComputableInPolyTime.const 1)
      exact ComputableInPolyTime.binary_lt' hL hR
    · intro p hp
      rw [mem_yes_gapMaxWeakPM_iff] at hp
      obtain ⟨hVal, hS, _⟩ := hp
      have hAprx := (hA.2 p.1 hS).1
      have hIneq : ((3 * k + 6) * p.2 : ℝ) ≤ (4 * k * A p.1 : ℝ) := by
        have h1 : (3 / 4 + 2 / (k : ℝ)) * (p.2 : ℝ) ≤ (A p.1 : ℝ) := by
          have h2 : (3 / 4 + 2 / (k : ℝ)) * (p.2 : ℝ) ≤ (3 / 4 + ε) * (p.2 : ℝ) := by nlinarith
          have h3 : (3 / 4 + ε) * (p.2 : ℝ) ≤ (3 / 4 + ε) * (p.1.maxWeakPMCard : ℝ) := by nlinarith
          linarith
        have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
        have h5 : 4 * (k : ℝ) * ((3 / 4 + 2 / (k : ℝ)) * (p.2 : ℝ)) =
            (3 * (k : ℝ) + 8) * (p.2 : ℝ) := by
          field_simp [ne_of_gt hkPos]; ring
        rw [h5] at h4
        nlinarith
      have hNat : (3 * k + 6) * p.2 ≤ 4 * k * A p.1 := by exact_mod_cast hIneq
      simp only [dec, decide_eq_true_eq]; omega
    · intro p hp
      rw [mem_no_gapMaxWeakPM_iff] at hp
      obtain ⟨hVal, hS, htPos⟩ := hp
      have hAprx := (hA.2 p.1 hS).2
      have hIneq : (4 * k * A p.1 : ℝ) < ((3 * k + 6) * p.2 : ℝ) := by
        have h1 : (A p.1 : ℝ) ≤ (3 / 4 + 1 / (k : ℝ)) * (p.2 : ℝ) := le_trans hAprx hVal.1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
        have h3 : 4 * (k : ℝ) * ((3 / 4 + 1 / (k : ℝ)) * (p.2 : ℝ)) =
            (3 * (k : ℝ) + 4) * (p.2 : ℝ) := by
          field_simp [ne_of_gt hkPos]
        rw [h3] at h2
        have htR : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast htPos
        nlinarith
      have hNat : 4 * k * A p.1 < (3 * k + 6) * p.2 := by exact_mod_cast hIneq
      simp only [dec, decide_eq_false_iff_not]; omega
  intro α enc
  exact hHard.P_eq_NP_of_mem_PromiseP hMemP enc

end

end Papers.arxiv_2310_12269
