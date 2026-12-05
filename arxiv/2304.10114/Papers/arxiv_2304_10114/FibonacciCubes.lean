module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Elif Tan, "Edge general
   position sets in Fibonacci and Lucas cubes", arXiv:2304.10114,
   https://arxiv.org/abs/2304.10114v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10114.PartialCubes

/-!
# Edge General Position Sets in Fibonacci Cubes (Section 4, Part I)

This module formalizes the Fibonacci-cube results in Section 4 of
Klavžar and Tan, *"Edge general position sets in Fibonacci and Lucas cubes"*
(`arXiv:2304.10114v1`):

- Isometric embedding (`isIsometricEmbedding_fibonacciCube`) and partial-cube property
  (`isPartialCube_fibonacciCube`) of $\Gamma_n$ in $Q_n$.
- **Proposition 4.1(i)** (`ncard_coordThetaClass_fibonacciCube`,
  `ncard_coordThetaClass_fibonacciCube_oneBased`): $|\Theta_i(\Gamma_n)| = F_{i+1} F_{n-i}$
  (equivalently $F_i F_{n-i+1}$ in $1$-based indexing).
- **Proposition 4.2** (`ncard_coordThetaClass_fibonacciCube_le_fib`,
  `max_ncard_coordThetaClass_add_fibonacciCube`): for $n \ge 2$,
  $\max \{|\Theta_i(\Gamma_n)| + |\Theta_j(\Gamma_n)| : i \ne j\} = 2 F_n$.
- **Theorem 4.3** (`isMaximalEdgeGeneralPositionSet_fibonacciCube_endpoints`,
  `two_mul_fib_le_edgeGeneralPositionNum_fibonacciCube`): for $n \ge 2$,
  $\Theta_1(\Gamma_n) \cup \Theta_n(\Gamma_n)$ is a maximal edge general position set of
  $\Gamma_n$, and $\mathrm{gp}_e(\Gamma_n) \ge 2 F_n$.
- **Proposition 4.4** (`edgeGeneralPositionNum_fibonacciCube_five`,
  `edgeGeneralPositionNum_fibonacciCube_eq_of_le_five`): $\mathrm{gp}_e(\Gamma_5) = 10$ and
  $\mathrm{gp}_e(\Gamma_n) = 2 F_n$ for all $2 \le n \le 5$.
- **Conjecture 4.5** (`FibonacciCubeEdgeGeneralPositionConjecture`): for every $n \ge 2$,
  $\mathrm{gp}_e(\Gamma_n) = 2 F_n$.
-/

namespace Papers.arxiv_2304_10114

open SimpleGraph

public section

section ThetaSizes

/-- The Fibonacci cube $\Gamma_n$ is isometrically embedded into the hypercube $Q_n$ via
coordinate inclusion. -/
theorem isIsometricEmbedding_fibonacciCube (n : ℕ) :
    IsIsometricEmbedding (fibonacciCube n) (hypercubeGraph n) Subtype.val :=
  IsIsometricEmbedding.of_dist_eq
    (fun u v ↦ (connected_fibonacciCube n) u v)
    (fun u v ↦ (connected_hypercubeGraph n) u.1 v.1)
    (fun x y ↦ (dist_fibonacciCube x y).symm)

/-- Every Fibonacci cube $\Gamma_n$ is a partial cube. -/
theorem isPartialCube_fibonacciCube (n : ℕ) :
    IsPartialCube (fibonacciCube n) :=
  isPartialCube_iff.mpr
    ⟨connected_fibonacciCube n, n, Subtype.val, isIsometricEmbedding_fibonacciCube n⟩

/-- Cardinality of the $i$-th coordinate $\Theta$-class of the Fibonacci cube $\Gamma_n$ in
$0$-based indexing: $|\Theta_i(\Gamma_n)| = F_{i+1} F_{n-i}$ for $i \in \mathrm{Fin}\,n$. -/
theorem ncard_coordThetaClass_fibonacciCube (n : ℕ) (i : Fin n) :
    (coordThetaClass (fibonacciCube n) Subtype.val i).ncard =
      Nat.fib (i.val + 1) * Nat.fib (n - i.val) :=
  ncard_coordEdgeSet_fibonacciCube n i

/-- Cardinality of the $i$-th coordinate $\Theta$-class of the Fibonacci cube $\Gamma_n$ in
$1$-based indexing: $|\Theta_i(\Gamma_n)| = F_i F_{n-i+1}$ for $1 \le i \le n$. -/
theorem ncard_coordThetaClass_fibonacciCube_oneBased {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (coordThetaClass (fibonacciCube n) Subtype.val ⟨i - 1, by omega⟩).ncard =
      Nat.fib i * Nat.fib (n - i + 1) := by
  rw [ncard_coordThetaClass_fibonacciCube]
  congr 1 <;> congr 1 <;> (dsimp; omega)

/-- Each coordinate $\Theta$-class of $\Gamma_n$ ($n \ge 1$) has cardinality at most $F_n$. -/
theorem ncard_coordThetaClass_fibonacciCube_le_fib {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (coordThetaClass (fibonacciCube n) Subtype.val i).ncard ≤ Nat.fib n := by
  rw [ncard_coordThetaClass_fibonacciCube]
  have hi : i.val < n := i.isLt
  by_cases h1 : i.val + 1 ≤ n / 2
  · have h := hosoya_fib_ineq hn h1
    have hsub : n - (i.val + 1) + 1 = n - i.val := by omega
    rwa [hsub] at h
  · by_cases h2 : n - i.val ≤ n / 2
    · have h := hosoya_fib_ineq hn h2
      have hsub : n - (n - i.val) + 1 = i.val + 1 := by omega
      rw [hsub, mul_comm] at h
      exact h
    · have hfib := Nat.fib_add i.val (n - 1 - i.val)
      rw [show i.val + (n - 1 - i.val) + 1 = n by omega,
        show n - 1 - i.val + 1 = n - i.val by omega] at hfib
      rw [hfib]
      exact Nat.le_add_left _ _

/-- For $n \ge 2$, the maximum of $|\Theta_i(\Gamma_n)| + |\Theta_j(\Gamma_n)|$ over distinct
$i \ne j$ equals $2 F_n$. -/
theorem max_ncard_coordThetaClass_add_fibonacciCube {n : ℕ} (hn : 2 ≤ n) :
    sSup {m : ℕ | ∃ (i j : Fin n), i ≠ j ∧
      (coordThetaClass (fibonacciCube n) Subtype.val i).ncard +
        (coordThetaClass (fibonacciCube n) Subtype.val j).ncard = m} = 2 * Nat.fib n := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by
    intro h
    have := congrArg Fin.val h
    dsimp [i₀, j₀] at this
    omega
  have hval₀ :
      (coordThetaClass (fibonacciCube n) Subtype.val i₀).ncard +
        (coordThetaClass (fibonacciCube n) Subtype.val j₀).ncard = 2 * Nat.fib n := by
    rw [ncard_coordThetaClass_fibonacciCube, ncard_coordThetaClass_fibonacciCube]
    dsimp [i₀, j₀]
    rw [show n - 1 + 1 = n by omega, show n - (n - 1) = 1 by omega]
    simp only [Nat.fib_one, one_mul, mul_one]
    omega
  refine le_antisymm ?_ ?_
  · apply csSup_le
    · exact ⟨2 * Nat.fib n, i₀, j₀, hij₀, hval₀⟩
    · rintro m ⟨i, j, _, rfl⟩
      have h1 := ncard_coordThetaClass_fibonacciCube_le_fib (by omega) i
      have h2 := ncard_coordThetaClass_fibonacciCube_le_fib (by omega) j
      omega
  · refine le_csSup ?_ ⟨i₀, j₀, hij₀, hval₀⟩
    refine ⟨2 * Nat.fib n, ?_⟩
    rintro m ⟨i, j, _, rfl⟩
    have h1 := ncard_coordThetaClass_fibonacciCube_le_fib (by omega) i
    have h2 := ncard_coordThetaClass_fibonacciCube_le_fib (by omega) j
    omega

end ThetaSizes

/-- Local decidability of adjacency in `fibonacciCube n`. -/
local instance instDecidableRelFibonacciCube (n : ℕ) :
    DecidableRel (fibonacciCube n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ fibonacciCube_adj

section MaximalThetaEndpoints

private abbrev FibVert (n : ℕ) := {x : Fin n → Bool // IsFibonacciString x}

private theorem isFibonacciString_update_true_of_neighbors_false {n : ℕ} {x : Fin n → Bool}
    (hx : IsFibonacciString x) (k : Fin n)
    (hprev : ∀ h : 0 < k.val, x ⟨k.val - 1, by omega⟩ = false)
    (hnext : ∀ h : k.val + 1 < n, x ⟨k.val + 1, h⟩ = false) :
    IsFibonacciString (Function.update x k true) := by
  refine isFibonacciString_iff.mpr fun i hi ⟨h1, h2⟩ ↦ ?_
  by_cases hik : i = k
  · subst hik
    have hne : (⟨i.val + 1, hi⟩ : Fin n) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne] at h2
    have hf := hnext hi
    rw [hf] at h2
    cases h2
  · by_cases hsk : (⟨i.val + 1, hi⟩ : Fin n) = k
    · have hkpos : 0 < k.val := by
        have := congrArg Fin.val hsk; dsimp at this; omega
      have hiprev : i = ⟨k.val - 1, by omega⟩ := by
        apply Fin.ext; have := congrArg Fin.val hsk; dsimp at this ⊢; omega
      rw [Function.update_of_ne hik, hiprev] at h1
      have hf := hprev hkpos
      rw [hf] at h1
      cases h1
    · rw [Function.update_of_ne hik] at h1
      rw [Function.update_of_ne hsk] at h2
      exact isFibonacciString_iff.mp hx i hi ⟨h1, h2⟩

private theorem fib_adj_of_update {n : ℕ} (u : FibVert n) (k : Fin n) (b : Bool)
    (hfib : IsFibonacciString (Function.update u.1 k b)) (hne : u.1 k ≠ b) :
    (fibonacciCube n).Adj u ⟨Function.update u.1 k b, hfib⟩ := by
  rw [fibonacciCube_adj, hypercubeGraph_adj]
  refine ⟨k, ?_, fun j hj ↦ ?_⟩
  · simpa using hne
  · simp [Function.update_of_ne hj]

private theorem exists_left_prefix_fib {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (hi1 : 1 ≤ i.val) (u : FibVert n)
    (hi_not1 : i.val = 1 → u.1 i = false) :
    ∃ (x : FibVert n) (pL : (fibonacciCube n).Walk x u),
      (∃ e₀ ∈ coordThetaClass (fibonacciCube n) Subtype.val ⟨0, by omega⟩, e₀ ∈ pL.edgeSet) ∧
      (∀ k : Fin n, i.val ≤ k.val → x.1 k = u.1 k) ∧
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ u.1 k).card = pL.length := by
  let idx0 : Fin n := ⟨0, by omega⟩
  by_cases hu0 : u.1 idx0 = true
  · have hfib0 : IsFibonacciString (Function.update u.1 idx0 false) := u.2.update_false idx0
    let x : FibVert n := ⟨Function.update u.1 idx0 false, hfib0⟩
    have hadj : (fibonacciCube n).Adj x u :=
      (fib_adj_of_update u idx0 false hfib0 (by simp [hu0])).symm
    refine ⟨x, Walk.cons hadj Walk.nil, ?_, ?_, ?_⟩
    · refine ⟨s(x, u), mem_coordEdgeSet.mpr ⟨hadj, ?_⟩, by simp⟩
      simp [x, idx0, hu0]
    · intro k hk
      have hne : k ≠ idx0 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idx0] at this; omega
      simp [x, Function.update_of_ne hne]
    · have hset : (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ u.1 k) = {idx0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
        by_cases hk0 : k.val = 0
        · have hk0' : k = idx0 := Fin.ext hk0
          rw [hk0']
          simp [idx0, hu0]
          omega
        · have hk0' : k ≠ idx0 := fun h ↦ hk0 (congrArg Fin.val h)
          simp [hk0']
      rw [hset, Finset.card_singleton, Walk.length_cons, Walk.length_nil]
  · have hu0f : u.1 idx0 = false := Bool.eq_false_iff.mpr hu0
    let idx1 : Fin n := ⟨1, by omega⟩
    by_cases hu1 : u.1 idx1 = false
    · have hfib0 : IsFibonacciString (Function.update u.1 idx0 true) := by
        refine isFibonacciString_update_true_of_neighbors_false u.2 idx0
          (fun h ↦ by dsimp [idx0] at h; omega) ?_
        intro _
        exact hu1
      let x : FibVert n := ⟨Function.update u.1 idx0 true, hfib0⟩
      have hadj : (fibonacciCube n).Adj x u :=
        (fib_adj_of_update u idx0 true hfib0 (by simp [hu0f])).symm
      refine ⟨x, Walk.cons hadj Walk.nil, ?_, ?_, ?_⟩
      · refine ⟨s(x, u), mem_coordEdgeSet.mpr ⟨hadj, ?_⟩, by simp⟩
        simp [x, idx0, hu0f]
      · intro k hk
        have hne : k ≠ idx0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [idx0] at this; omega
        simp [x, Function.update_of_ne hne]
      · have hset : (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ u.1 k) =
            {idx0} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
          by_cases hk0 : k.val = 0
          · have hk0' : k = idx0 := Fin.ext hk0
            rw [hk0']
            simp [idx0, hu0f]
            omega
          · have hk0' : k ≠ idx0 := fun h ↦ hk0 (congrArg Fin.val h)
            simp [hk0']
        rw [hset, Finset.card_singleton, Walk.length_cons, Walk.length_nil]
    · have hu1t : u.1 idx1 = true := Bool.eq_true_of_not_eq_false hu1
      have hi_ge2 : 2 ≤ i.val := by
        have hv1 : i.val ≠ 1 := fun h ↦ by
          have heq : i = idx1 := Fin.ext (by dsimp [idx1]; omega)
          have hfalse := hi_not1 h
          rw [heq, hu1t] at hfalse
          cases hfalse
        omega
      have hfib1 : IsFibonacciString (Function.update u.1 idx1 false) := u.2.update_false idx1
      let x₀ : FibVert n := ⟨Function.update u.1 idx1 false, hfib1⟩
      have hfib0 : IsFibonacciString (Function.update x₀.1 idx0 true) := by
        refine isFibonacciString_update_true_of_neighbors_false x₀.2 idx0
          (fun h ↦ by dsimp [idx0] at h; omega) ?_
        intro _
        have heq : (⟨idx0.val + 1, by dsimp [idx0]; omega⟩ : Fin n) = idx1 :=
          Fin.ext (by dsimp [idx0, idx1])
        rw [heq]; simp [x₀]
      let x : FibVert n := ⟨Function.update x₀.1 idx0 true, hfib0⟩
      have h01 : idx0 ≠ idx1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
      have hadj0 : (fibonacciCube n).Adj x x₀ :=
        (fib_adj_of_update x₀ idx0 true hfib0 (by
          simp [x₀, Function.update_of_ne h01, hu0f])).symm
      have hadj1 : (fibonacciCube n).Adj x₀ u :=
        (fib_adj_of_update u idx1 false hfib1 (by simp [hu1t])).symm
      refine ⟨x, Walk.cons hadj0 (Walk.cons hadj1 Walk.nil), ?_, ?_, ?_⟩
      · refine ⟨s(x, x₀), mem_coordEdgeSet.mpr ⟨hadj0, ?_⟩, by simp⟩
        simp [x, x₀, idx0, Function.update_of_ne h01, hu0f]
      · intro k hk
        have hne0 : k ≠ idx0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [idx0] at this; omega
        have hne1 : k ≠ idx1 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [idx1] at this; omega
        simp [x, x₀, Function.update_of_ne hne0, Function.update_of_ne hne1]
      · have hset : (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ u.1 k) =
            {idx0, idx1} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, x, x₀]
          by_cases hk0 : k.val = 0
          · have hk0' : k = idx0 := Fin.ext hk0
            rw [hk0']
            simp [idx0, hu0f]
            omega
          · by_cases hk1 : k.val = 1
            · have hk1' : k = idx1 := Fin.ext hk1
              rw [hk1']
              simp [idx1, Ne.symm h01, hu1t]
              omega
            · have hk0' : k ≠ idx0 := fun h ↦ hk0 (congrArg Fin.val h)
              have hk1' : k ≠ idx1 := fun h ↦ hk1 (congrArg Fin.val h)
              simp [hk0', hk1']
        rw [hset, Finset.card_pair h01, Walk.length_cons, Walk.length_cons, Walk.length_nil]

private theorem exists_right_suffix_fib {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (hi2 : i.val + 1 < n) (hi_notPrev : i.val ≠ n - 2)
    (v : FibVert n) (hvi : v.1 i = true) :
    ∃ (y : FibVert n) (pR : (fibonacciCube n).Walk v y),
      (∃ en ∈ coordThetaClass (fibonacciCube n) Subtype.val ⟨n - 1, by omega⟩, en ∈ pR.edgeSet) ∧
      (∀ k : Fin n, k.val ≤ i.val → y.1 k = v.1 k) ∧
      (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k).card = pR.length := by
  let idxLast : Fin n := ⟨n - 1, by omega⟩
  by_cases hvL : v.1 idxLast = true
  · have hfibL : IsFibonacciString (Function.update v.1 idxLast false) := v.2.update_false idxLast
    let y : FibVert n := ⟨Function.update v.1 idxLast false, hfibL⟩
    have hadj : (fibonacciCube n).Adj v y :=
      fib_adj_of_update v idxLast false hfibL (by simp [hvL])
    refine ⟨y, Walk.cons hadj Walk.nil, ?_, ?_, ?_⟩
    · refine ⟨s(v, y), mem_coordEdgeSet.mpr ⟨hadj, ?_⟩, by simp⟩
      simp [y, idxLast, hvL]
    · intro k hk
      have hne : k ≠ idxLast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idxLast] at this; omega
      simp [y, Function.update_of_ne hne]
    · have hset : (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k) =
          {idxLast} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, y]
        by_cases hkL : k.val = n - 1
        · have hkL' : k = idxLast := Fin.ext hkL
          rw [hkL']
          simp [idxLast, hvL]
          omega
        · have hkL' : k ≠ idxLast := fun h ↦ hkL (congrArg Fin.val h)
          simp [hkL']
      rw [hset, Finset.card_singleton, Walk.length_cons, Walk.length_nil]
  · have hvLf : v.1 idxLast = false := Bool.eq_false_iff.mpr hvL
    let idxPrev : Fin n := ⟨n - 2, by omega⟩
    by_cases hvP : v.1 idxPrev = false
    · have hfibL : IsFibonacciString (Function.update v.1 idxLast true) := by
        refine isFibonacciString_update_true_of_neighbors_false v.2 idxLast ?_
          (fun h ↦ by dsimp [idxLast] at h; omega)
        intro _
        have heq : (⟨idxLast.val - 1, by omega⟩ : Fin n) = idxPrev :=
          Fin.ext (by dsimp [idxLast, idxPrev]; omega)
        rw [heq]; exact hvP
      let y : FibVert n := ⟨Function.update v.1 idxLast true, hfibL⟩
      have hadj : (fibonacciCube n).Adj v y :=
        fib_adj_of_update v idxLast true hfibL (by simp [hvLf])
      refine ⟨y, Walk.cons hadj Walk.nil, ?_, ?_, ?_⟩
      · refine ⟨s(v, y), mem_coordEdgeSet.mpr ⟨hadj, ?_⟩, by simp⟩
        simp [y, idxLast, hvLf]
      · intro k hk
        have hne : k ≠ idxLast := fun h ↦ by
          have := congrArg Fin.val h; dsimp [idxLast] at this; omega
        simp [y, Function.update_of_ne hne]
      · have hset : (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k) =
            {idxLast} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, y]
          by_cases hkL : k.val = n - 1
          · have hkL' : k = idxLast := Fin.ext hkL
            rw [hkL']
            simp [idxLast, hvLf]
            omega
          · have hkL' : k ≠ idxLast := fun h ↦ hkL (congrArg Fin.val h)
            simp [hkL']
        rw [hset, Finset.card_singleton, Walk.length_cons, Walk.length_nil]
    · have hvPt : v.1 idxPrev = true := Bool.eq_true_of_not_eq_false hvP
      have hi_le : i.val + 3 ≤ n - 1 := by
        have hne2 : i ≠ ⟨n - 3, by omega⟩ := by
          intro h
          have hlt : n - 3 + 1 < n := by omega
          have heq : (⟨n - 3 + 1, hlt⟩ : Fin n) = idxPrev :=
            Fin.ext (by dsimp [idxPrev]; omega)
          exact isFibonacciString_iff.mp v.2 ⟨n - 3, by omega⟩ hlt
            ⟨by rw [h] at hvi; exact hvi, by rw [heq]; exact hvPt⟩
        have hv2 : i.val ≠ n - 3 := fun h ↦ hne2 (Fin.ext h)
        omega
      have hfibP : IsFibonacciString (Function.update v.1 idxPrev false) := v.2.update_false idxPrev
      let y₀ : FibVert n := ⟨Function.update v.1 idxPrev false, hfibP⟩
      have hfibL : IsFibonacciString (Function.update y₀.1 idxLast true) := by
        refine isFibonacciString_update_true_of_neighbors_false y₀.2 idxLast ?_
          (fun h ↦ by dsimp [idxLast] at h; omega)
        intro _
        have heq : (⟨idxLast.val - 1, by omega⟩ : Fin n) = idxPrev :=
          Fin.ext (by dsimp [idxLast, idxPrev]; omega)
        rw [heq]; simp [y₀]
      let y : FibVert n := ⟨Function.update y₀.1 idxLast true, hfibL⟩
      have hPL : idxPrev ≠ idxLast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idxPrev, idxLast] at this; omega
      have hadjP : (fibonacciCube n).Adj v y₀ :=
        fib_adj_of_update v idxPrev false hfibP (by simp [hvPt])
      have hadjL : (fibonacciCube n).Adj y₀ y :=
        fib_adj_of_update y₀ idxLast true hfibL (by
          simp [y₀, Function.update_of_ne (Ne.symm hPL), hvLf])
      refine ⟨y, Walk.cons hadjP (Walk.cons hadjL Walk.nil), ?_, ?_, ?_⟩
      · refine ⟨s(y₀, y), mem_coordEdgeSet.mpr ⟨hadjL, ?_⟩, by simp⟩
        simp [y, y₀, idxLast, Function.update_of_ne (Ne.symm hPL), hvLf]
      · intro k hk
        have hneP : k ≠ idxPrev := fun h ↦ by
          have := congrArg Fin.val h; dsimp [idxPrev] at this; omega
        have hneL : k ≠ idxLast := fun h ↦ by
          have := congrArg Fin.val h; dsimp [idxLast] at this; omega
        simp [y, y₀, Function.update_of_ne hneP, Function.update_of_ne hneL]
      · have hset : (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k) =
            {idxPrev, idxLast} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, y, y₀]
          by_cases hkL : k.val = n - 1
          · have hkL' : k = idxLast := Fin.ext hkL
            rw [hkL']
            simp [idxLast, hvLf]
            omega
          · by_cases hkP : k.val = n - 2
            · have hkP' : k = idxPrev := Fin.ext hkP
              rw [hkP']
              simp [idxPrev, hPL, hvPt]
              omega
            · have hkL' : k ≠ idxLast := fun h ↦ hkL (congrArg Fin.val h)
              have hkP' : k ≠ idxPrev := fun h ↦ hkP (congrArg Fin.val h)
              simp [hkL', hkP']
        rw [hset, Finset.card_pair hPL, Walk.length_cons, Walk.length_cons, Walk.length_nil]

/-- For every $n \ge 2$, $\Theta_0(\Gamma_n) \cup \Theta_{n-1}(\Gamma_n)$ (in $0$-based
indexing, i.e., the first and last coordinate $\Theta$-classes) is a maximal edge general
position set of $\Gamma_n$. -/
theorem isMaximalEdgeGeneralPositionSet_fibonacciCube_endpoints {n : ℕ} (hn : 2 ≤ n) :
    IsMaximalEdgeGeneralPositionSet (fibonacciCube n)
      (coordThetaClass (fibonacciCube n) Subtype.val ⟨0, by omega⟩ ∪
        coordThetaClass (fibonacciCube n) Subtype.val ⟨n - 1, by omega⟩) := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idxLast : Fin n := ⟨n - 1, by omega⟩
  refine isMaximalEdgeGeneralPositionSet_iff.mpr
    ⟨isEdgeGeneralPositionSet_coordThetaClass_union
      (isIsometricEmbedding_fibonacciCube n) idx0 idxLast, ?_⟩
  intro e he henot hEGP
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet, fibonacciCube_adj, hypercubeGraph_adj] at he
    obtain ⟨i, hai_bi, ha_other⟩ := he
    have hadj_ab : (fibonacciCube n).Adj a b := by
      rw [fibonacciCube_adj, hypercubeGraph_adj]; exact ⟨i, hai_bi, ha_other⟩
    have hi0 : i ≠ idx0 := fun h ↦
      henot (Or.inl (mem_coordEdgeSet.mpr ⟨hadj_ab, by simpa [h] using hai_bi⟩))
    have hiL : i ≠ idxLast := fun h ↦
      henot (Or.inr (mem_coordEdgeSet.mpr ⟨hadj_ab, by simpa [h] using hai_bi⟩))
    have hi1 : 1 ≤ i.val := by
      by_contra hlt
      exact hi0 (Fin.ext (by dsimp [idx0]; omega))
    have hi2 : i.val + 1 < n := by
      by_contra hge
      exact hiL (Fin.ext (by dsimp [idxLast]; omega))
    have hn3 : 3 ≤ n := by omega
    suffices hdir : ∀ (u v : FibVert n),
        (fibonacciCube n).Adj u v → u.1 i = false → v.1 i = true →
        (∀ k : Fin n, k ≠ i → u.1 k = v.1 k) →
        s(u, v) ∈ insert s(a, b)
          (coordThetaClass (fibonacciCube n) Subtype.val idx0 ∪
            coordThetaClass (fibonacciCube n) Subtype.val idxLast) → False by
      cases ha_i : a.1 i <;> cases hb_i : b.1 i
      · exact hai_bi (ha_i.trans hb_i.symm)
      · exact hdir a b hadj_ab ha_i hb_i ha_other (Set.mem_insert _ _)
      · refine hdir b a hadj_ab.symm hb_i ha_i (fun k hk ↦ (ha_other k hk).symm) ?_
        rw [Sym2.eq_swap]; exact Set.mem_insert _ _
      · exact hai_bi (ha_i.trans hb_i.symm)
    intro u v huv hui hvi huv_other huv_mem
    have hdisj_classes := pairwiseDisjoint_coordEdgeSet (G := fibonacciCube n) (f := Subtype.val)
      (fun hadj ↦ by
        obtain ⟨k, hk1, hk2⟩ := hypercubeGraph_adj.mp (fibonacciCube_adj.mp hadj)
        exact ⟨k, hk1, fun j hj ↦ by_contra fun hne ↦ hj (hk2 j hne)⟩)
    have huv_class : s(u, v) ∈ coordThetaClass (fibonacciCube n) Subtype.val i :=
      mem_coordEdgeSet.mpr ⟨huv, by simp [hui, hvi]⟩
    by_cases hi_prev : i.val = n - 2
    · by_cases hn3_eq : n = 3
      · subst hn3_eq
        have hi_eq1 : i = ⟨1, by omega⟩ := Fin.ext (by change i.val = 1; omega)
        have hv0 : v.1 ⟨0, by decide⟩ = false := by
          by_contra h0
          have h0t : v.1 ⟨0, by decide⟩ = true := Bool.eq_true_of_not_eq_false h0
          exact isFibonacciString_iff.mp v.2 ⟨0, by decide⟩ (by decide)
            ⟨h0t, by rw [← hi_eq1]; exact hvi⟩
        have hv2 : v.1 ⟨2, by decide⟩ = false := by
          by_contra h2
          have h2t : v.1 ⟨2, by decide⟩ = true := Bool.eq_true_of_not_eq_false h2
          have h12 : (⟨(⟨1, by decide⟩ : Fin 3).val + 1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
            rfl
          exact isFibonacciString_iff.mp v.2 ⟨1, by decide⟩ (by decide)
            ⟨by rw [← hi_eq1]; exact hvi, by rw [h12]; exact h2t⟩
        have hu_eq : u = ⟨![false, false, false], by decide⟩ := by
          apply Subtype.ext; ext k; fin_cases k
          · exact (huv_other ⟨0, by decide⟩
              (fun h ↦ by have := congrArg Fin.val h; rw [hi_eq1] at this; cases this)).trans hv0
          · rw [hi_eq1] at hui; exact hui
          · exact (huv_other ⟨2, by decide⟩
              (fun h ↦ by have := congrArg Fin.val h; rw [hi_eq1] at this; cases this)).trans hv2
        have hv_eq : v = ⟨![false, true, false], by decide⟩ := by
          apply Subtype.ext; ext k; fin_cases k
          · exact hv0
          · rw [hi_eq1] at hvi; exact hvi
          · exact hv2
        let w : FibVert 3 := ⟨![false, false, true], by decide⟩
        let y : FibVert 3 := ⟨![true, false, true], by decide⟩
        have hadj_uw : (fibonacciCube 3).Adj u w := by rw [hu_eq]; decide
        have hadj_wy : (fibonacciCube 3).Adj w y := by decide
        let p : (fibonacciCube 3).Walk v y :=
          Walk.cons huv.symm (Walk.cons hadj_uw (Walk.cons hadj_wy Walk.nil))
        have hp_geod : p.IsGeodesic := by
          rw [Walk.isGeodesic_iff, dist_fibonacciCube, dist_hypercubeGraph]
          have hdist : hammingDist v.1 y.1 = 3 := by rw [hv_eq]; decide
          rw [hdist]
          simp [p]
        have he₀ : s(w, y) ∈ coordThetaClass (fibonacciCube 3) Subtype.val idx0 := by
          refine mem_coordEdgeSet.mpr ⟨hadj_wy, ?_⟩; dsimp [idx0]; decide
        have hen : s(u, w) ∈ coordThetaClass (fibonacciCube 3) Subtype.val idxLast := by
          refine mem_coordEdgeSet.mpr ⟨hadj_uw, ?_⟩; rw [hu_eq]; dsimp [idxLast]; decide
        have he₀_ins : s(w, y) ∈ insert s(a, b)
            (coordThetaClass (fibonacciCube 3) Subtype.val idx0 ∪
              coordThetaClass (fibonacciCube 3) Subtype.val idxLast) :=
          Set.mem_insert_of_mem _ (Or.inl he₀)
        have hen_ins : s(u, w) ∈ insert s(a, b)
            (coordThetaClass (fibonacciCube 3) Subtype.val idx0 ∪
              coordThetaClass (fibonacciCube 3) Subtype.val idxLast) :=
          Set.mem_insert_of_mem _ (Or.inr hen)
        have hp_e₀ : s(w, y) ∈ p.edgeSet := by
          simp [p, Walk.edgeSet_cons]
        have hp_uv : s(u, v) ∈ p.edgeSet := by
          rw [Sym2.eq_swap]; simp [p, Walk.edgeSet_cons]
        have hp_en : s(u, w) ∈ p.edgeSet := by
          simp [p, Walk.edgeSet_cons]
        rcases hEGP.eq_or_eq_of_mem_geodesic hp_geod he₀_ins huv_mem hen_ins
            hp_e₀ hp_uv hp_en with h1 | h2 | h3
        · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ idx0) (Set.mem_univ i) hi0.symm)
            he₀ (h1 ▸ huv_class)
        · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ idx0) (Set.mem_univ idxLast)
            (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega))
            he₀ (h2 ▸ hen)
        · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ i) (Set.mem_univ idxLast) hiL)
            huv_class (h3 ▸ hen)
      · have hvL : v.1 idxLast = false := by
          by_contra hL
          have hLt : v.1 idxLast = true := Bool.eq_true_of_not_eq_false hL
          have heq : (⟨i.val + 1, hi2⟩ : Fin n) = idxLast :=
            Fin.ext (by dsimp [idxLast]; omega)
          exact isFibonacciString_iff.mp v.2 i hi2 ⟨hvi, by rw [heq]; exact hLt⟩
        have hne_iL : idxLast ≠ i := fun h ↦ hiL h.symm
        have huL : u.1 idxLast = false := (huv_other idxLast hne_iL).trans hvL
        have hfib_y : IsFibonacciString (Function.update u.1 idxLast true) := by
          refine isFibonacciString_update_true_of_neighbors_false u.2 idxLast ?_
            (fun h ↦ by dsimp [idxLast] at h; omega)
          intro _
          have heq : (⟨idxLast.val - 1, by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp [idxLast]; omega)
          rw [heq]; exact hui
        let y : FibVert n := ⟨Function.update u.1 idxLast true, hfib_y⟩
        have hadj_uy : (fibonacciCube n).Adj u y :=
          fib_adj_of_update u idxLast true hfib_y (by simp [huL])
        have hen : s(u, y) ∈ coordThetaClass (fibonacciCube n) Subtype.val idxLast :=
          mem_coordEdgeSet.mpr ⟨hadj_uy, by simp [y, idxLast, huL]⟩
        obtain ⟨x, pL, ⟨e₀, he₀, hpL₀⟩, hx_right, hlenL⟩ :=
          exists_left_prefix_fib hn3 hi1 v (fun h ↦ by omega)
        let p : (fibonacciCube n).Walk x y :=
          pL.append (Walk.cons huv.symm (Walk.cons hadj_uy Walk.nil))
        have hp_geod : p.IsGeodesic := by
          rw [Walk.isGeodesic_iff, dist_fibonacciCube, dist_hypercubeGraph]
          have hpart : (Finset.univ.filter fun k : Fin n ↦ x.1 k ≠ y.1 k) =
              (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ v.1 k) ∪
                ({i} ∪ {idxLast}) := by
            ext k
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            by_cases hk_lt : k.val < i.val
            · have hne_i : k ≠ i := fun h ↦ by subst h; omega
              have hne_L : k ≠ idxLast := fun h ↦ by
                have := congrArg Fin.val h; dsimp [idxLast] at this; omega
              have hyk : y.1 k = v.1 k :=
                (show y.1 k = u.1 k by simp [y, Function.update_of_ne hne_L]).trans
                  (huv_other k hne_i)
              rw [hyk]
              constructor
              · intro h; exact Or.inl ⟨hk_lt, h⟩
              · rintro (⟨_, h⟩ | hki | hkL)
                · exact h
                · subst hki; omega
                · subst hkL; dsimp [idxLast] at hk_lt; omega
            · by_cases hk_eq : k.val = i.val
              · have hki : k = i := Fin.ext hk_eq
                subst hki
                have hne_L : k ≠ idxLast := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [idxLast] at this; omega
                have hyk : y.1 k = u.1 k := by simp [y, Function.update_of_ne hne_L]
                rw [hx_right k (le_rfl), hyk, hvi, hui]
                simp
              · have hk_L : k = idxLast := Fin.ext (by have := k.isLt; dsimp [idxLast]; omega)
                rw [hk_L, hx_right idxLast (by dsimp [idxLast]; omega), hvL]
                simp [y]
          have hdisj1 : Disjoint
              (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ v.1 k)
              ({i} ∪ {idxLast}) := by
            rw [Finset.disjoint_left]
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton] at hk ⊢
            rintro (rfl | rfl)
            · omega
            · have := hk.1; dsimp [idxLast] at this; omega
          have hdisj2 : Disjoint ({i} : Finset (Fin n)) {idxLast} :=
            Finset.disjoint_singleton.mpr hiL
          rw [hammingDist, hpart, Finset.card_union_of_disjoint hdisj1,
            Finset.card_union_of_disjoint hdisj2, Finset.card_singleton, Finset.card_singleton,
            hlenL]
          simp [p, Walk.length_append]
        have he₀_ins : e₀ ∈ insert s(a, b)
            (coordThetaClass (fibonacciCube n) Subtype.val idx0 ∪
              coordThetaClass (fibonacciCube n) Subtype.val idxLast) :=
          Set.mem_insert_of_mem _ (Or.inl he₀)
        have hen_ins : s(u, y) ∈ insert s(a, b)
            (coordThetaClass (fibonacciCube n) Subtype.val idx0 ∪
              coordThetaClass (fibonacciCube n) Subtype.val idxLast) :=
          Set.mem_insert_of_mem _ (Or.inr hen)
        have hp_e₀ : e₀ ∈ p.edgeSet := by
          dsimp only [p]; rw [Walk.edgeSet_append]; exact Or.inl hpL₀
        have hp_uv : s(u, v) ∈ p.edgeSet := by
          dsimp only [p]; rw [Walk.edgeSet_append, Walk.edgeSet_cons, Sym2.eq_swap]
          exact Or.inr (Set.mem_insert _ _)
        have hp_en : s(u, y) ∈ p.edgeSet := by
          dsimp only [p]; rw [Walk.edgeSet_append, Walk.edgeSet_cons, Walk.edgeSet_cons]
          exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        rcases hEGP.eq_or_eq_of_mem_geodesic hp_geod he₀_ins huv_mem hen_ins
            hp_e₀ hp_uv hp_en with h1 | h2 | h3
        · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ idx0) (Set.mem_univ i) hi0.symm)
            he₀ (h1 ▸ huv_class)
        · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ idx0) (Set.mem_univ idxLast)
            (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega))
            he₀ (h2 ▸ hen)
        · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ i) (Set.mem_univ idxLast) hiL)
            huv_class (h3 ▸ hen)
    · obtain ⟨x, pL, ⟨e₀, he₀, hpL₀⟩, hx_right, hlenL⟩ :=
        exists_left_prefix_fib hn3 hi1 u (fun _ ↦ hui)
      obtain ⟨y, pR, ⟨en, hen, hpRn⟩, hy_left, hlenR⟩ :=
        exists_right_suffix_fib hn3 hi2 hi_prev v hvi
      let p : (fibonacciCube n).Walk x y :=
        (pL.append (Walk.cons huv Walk.nil)).append pR
      have hp_geod : p.IsGeodesic := by
        rw [Walk.isGeodesic_iff, dist_fibonacciCube, dist_hypercubeGraph]
        have hpart : (Finset.univ.filter fun k : Fin n ↦ x.1 k ≠ y.1 k) =
            (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ u.1 k) ∪
              ({i} ∪ (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k)) := by
          ext k
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          by_cases hk_lt : k.val < i.val
          · have hne_i : k ≠ i := fun h ↦ by subst h; omega
            have hyk : y.1 k = u.1 k := (hy_left k (by omega)).trans (huv_other k hne_i).symm
            rw [hyk]
            constructor
            · intro h; exact Or.inl ⟨hk_lt, h⟩
            · rintro (⟨_, h⟩ | rfl | ⟨hlt, _⟩)
              · exact h
              · omega
              · omega
          · by_cases hk_eq : k.val = i.val
            · have hki : k = i := Fin.ext hk_eq
              subst hki
              rw [hx_right k (le_rfl), hy_left k (le_rfl), hui, hvi]
              simp
            · have hk_gt : i.val < k.val := by omega
              have hki : k ≠ i := fun h ↦ hk_eq (congrArg Fin.val h)
              have hxk : x.1 k = v.1 k := (hx_right k (by omega)).trans (huv_other k hki)
              rw [hxk]
              constructor
              · intro h; exact Or.inr (Or.inr ⟨hk_gt, h⟩)
              · rintro (⟨hlt, _⟩ | rfl | ⟨_, h⟩)
                · omega
                · exact False.elim (hki rfl)
                · exact h
        have hdisj1 : Disjoint
            (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ u.1 k)
            ({i} ∪ (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k)) := by
          rw [Finset.disjoint_left]
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton] at hk ⊢
          rintro (rfl | ⟨hlt, _⟩) <;> omega
        have hdisj2 : Disjoint ({i} : Finset (Fin n))
            (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k) := by
          rw [Finset.disjoint_singleton_left]
          simp
        rw [hammingDist, hpart, Finset.card_union_of_disjoint hdisj1,
          Finset.card_union_of_disjoint hdisj2, Finset.card_singleton, hlenL, hlenR]
        simp [p, Walk.length_append]
        omega
      have he₀_ins : e₀ ∈ insert s(a, b)
          (coordThetaClass (fibonacciCube n) Subtype.val idx0 ∪
            coordThetaClass (fibonacciCube n) Subtype.val idxLast) :=
        Set.mem_insert_of_mem _ (Or.inl he₀)
      have hen_ins : en ∈ insert s(a, b)
          (coordThetaClass (fibonacciCube n) Subtype.val idx0 ∪
            coordThetaClass (fibonacciCube n) Subtype.val idxLast) :=
        Set.mem_insert_of_mem _ (Or.inr hen)
      have hp_e₀ : e₀ ∈ p.edgeSet := by
        dsimp only [p]
        rw [Walk.edgeSet_append, Walk.edgeSet_append]
        exact Or.inl (Or.inl hpL₀)
      have hp_uv : s(u, v) ∈ p.edgeSet := by
        dsimp only [p]
        rw [Walk.edgeSet_append, Walk.edgeSet_append, Walk.edgeSet_cons]
        exact Or.inl (Or.inr (Set.mem_insert _ _))
      have hp_en : en ∈ p.edgeSet := by
        dsimp only [p]
        rw [Walk.edgeSet_append]
        exact Or.inr hpRn
      rcases hEGP.eq_or_eq_of_mem_geodesic hp_geod he₀_ins huv_mem hen_ins
          hp_e₀ hp_uv hp_en with h1 | h2 | h3
      · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ idx0) (Set.mem_univ i) hi0.symm)
          he₀ (h1 ▸ huv_class)
      · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ idx0) (Set.mem_univ idxLast)
          (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega))
          he₀ (h2 ▸ hen)
      · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ i) (Set.mem_univ idxLast) hiL)
          huv_class (h3 ▸ hen)

/-- For every $n \ge 2$, $\mathrm{gp}_e(\Gamma_n) \ge 2 F_n$. -/
theorem two_mul_fib_le_edgeGeneralPositionNum_fibonacciCube {n : ℕ} (hn : 2 ≤ n) :
    2 * Nat.fib n ≤ edgeGeneralPositionNum (fibonacciCube n) := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idxLast : Fin n := ⟨n - 1, by omega⟩
  have hdisj : Disjoint
      (coordThetaClass (fibonacciCube n) Subtype.val idx0)
      (coordThetaClass (fibonacciCube n) Subtype.val idxLast) := by
    have hpw := pairwiseDisjoint_coordEdgeSet (G := fibonacciCube n) (f := Subtype.val)
      (fun hadj ↦ by
        obtain ⟨k, hk1, hk2⟩ := hypercubeGraph_adj.mp (fibonacciCube_adj.mp hadj)
        exact ⟨k, hk1, fun j hj ↦ by_contra fun hne ↦ hj (hk2 j hne)⟩)
    exact hpw (Set.mem_univ idx0) (Set.mem_univ idxLast)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega)
  have hfin : (coordThetaClass (fibonacciCube n) Subtype.val idx0 ∪
      coordThetaClass (fibonacciCube n) Subtype.val idxLast).Finite :=
    Set.toFinite _
  have hcard : (coordThetaClass (fibonacciCube n) Subtype.val idx0 ∪
      coordThetaClass (fibonacciCube n) Subtype.val idxLast).ncard = 2 * Nat.fib n := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_coordThetaClass_fibonacciCube, ncard_coordThetaClass_fibonacciCube]
    dsimp [idx0, idxLast]
    rw [show n - 1 + 1 = n by omega, show n - (n - 1) = 1 by omega]
    simp only [Nat.fib_one, one_mul, mul_one]
    omega
  calc 2 * Nat.fib n
      = (coordThetaClass (fibonacciCube n) Subtype.val idx0 ∪
          coordThetaClass (fibonacciCube n) Subtype.val idxLast).ncard := hcard.symm
    _ ≤ edgeGeneralPositionNum (fibonacciCube n) :=
        IsEdgeGeneralPositionSet.ncard_le_edgeGeneralPositionNum
          (isMaximalEdgeGeneralPositionSet_fibonacciCube_endpoints hn).isEdgeGeneralPositionSet

end MaximalThetaEndpoints

section SmallDimensions

private def mkF5 (b0 b1 b2 b3 b4 : Bool)
    (h : IsFibonacciString ![b0, b1, b2, b3, b4] := by decide) :
    {x : Fin 5 → Bool // IsFibonacciString x} :=
  ⟨![b0, b1, b2, b3, b4], h⟩

private abbrev v10101 : FibVert 5 := mkF5 true false true false true
private abbrev v10100 : FibVert 5 := mkF5 true false true false false
private abbrev v10000 : FibVert 5 := mkF5 true false false false false
private abbrev v10010 : FibVert 5 := mkF5 true false false true false
private abbrev v00010 : FibVert 5 := mkF5 false false false true false
private abbrev v10001 : FibVert 5 := mkF5 true false false false true
private abbrev v00001 : FibVert 5 := mkF5 false false false false true
private abbrev v01001 : FibVert 5 := mkF5 false true false false true
private abbrev v01000 : FibVert 5 := mkF5 false true false false false
private abbrev v01010 : FibVert 5 := mkF5 false true false true false
private abbrev v00101 : FibVert 5 := mkF5 false false true false true
private abbrev v00000 : FibVert 5 := mkF5 false false false false false
private abbrev v00100 : FibVert 5 := mkF5 false false true false false

private def p5_0 : (fibonacciCube 5).Walk v10101 v00010 :=
  Walk.cons (u := v10101) (v := v00101) (by decide)
    (Walk.cons (u := v00101) (v := v00001) (by decide)
      (Walk.cons (u := v00001) (v := v00000) (by decide)
        (Walk.cons (u := v00000) (v := v00010) (by decide) Walk.nil)))

private def p5_1 : (fibonacciCube 5).Walk v10101 v01010 :=
  Walk.cons (u := v10101) (v := v10100) (by decide)
    (Walk.cons (u := v10100) (v := v10000) (by decide)
      (Walk.cons (u := v10000) (v := v10010) (by decide)
        (Walk.cons (u := v10010) (v := v00010) (by decide)
          (Walk.cons (u := v00010) (v := v01010) (by decide) Walk.nil))))

private def p5_2 : (fibonacciCube 5).Walk v10101 v01010 :=
  Walk.cons (u := v10101) (v := v10001) (by decide)
    (Walk.cons (u := v10001) (v := v00001) (by decide)
      (Walk.cons (u := v00001) (v := v01001) (by decide)
        (Walk.cons (u := v01001) (v := v01000) (by decide)
          (Walk.cons (u := v01000) (v := v01010) (by decide) Walk.nil))))

private def p5_3 : (fibonacciCube 5).Walk v10001 v01000 :=
  Walk.cons (u := v10001) (v := v10000) (by decide)
    (Walk.cons (u := v10000) (v := v00000) (by decide)
      (Walk.cons (u := v00000) (v := v01000) (by decide) Walk.nil))

private def u5 : Fin 4 → FibVert 5 := ![v10101, v10101, v10101, v10001]
private def v5 : Fin 4 → FibVert 5 := ![v00010, v01010, v01010, v01000]

private def p5 : ∀ i : Fin 4, (fibonacciCube 5).Walk (u5 i) (v5 i)
  | ⟨0, _⟩ => p5_0
  | ⟨1, _⟩ => p5_1
  | ⟨2, _⟩ => p5_2
  | ⟨3, _⟩ => p5_3

private theorem p5_isGeodesic : ∀ i : Fin 4, (p5 i).IsGeodesic := by
  intro i
  fin_cases i <;>
    (rw [Walk.isGeodesic_iff]
     dsimp [p5, u5, v5, p5_0, p5_1, p5_2, p5_3]
     rw [dist_fibonacciCube, dist_hypercubeGraph]
     decide)

private def e5_0 : Sym2 (FibVert 5) := s(v00100, v00000)
private def e5_1 : Sym2 (FibVert 5) := s(v00100, v10100)
private def e5_2 : Sym2 (FibVert 5) := s(v00100, v00101)

private def R5 : Finset (Sym2 (FibVert 5)) := {e5_0, e5_1, e5_2}

private theorem hcov5 : (fibonacciCube 5).edgeSet ⊆
    (⋃ i : Fin 4, (p5 i).edgeSet) ∪ (R5 : Set (Sym2 (FibVert 5))) := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Set.mem_union, Set.mem_iUnion, Walk.mem_edgeSet, mem_edgeSet,
      Finset.mem_coe, R5, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    fin_cases x <;> fin_cases y <;> revert he <;> decide

private theorem fib5_not_mem_of_geod {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    {a b : FibVert 5} (q : (fibonacciCube 5).Walk a b) (hq : q.length = hammingDist a.1 b.1)
    {e1 e2 e3 : Sym2 (FibVert 5)} (he1 : e1 ∈ X) (he2 : e2 ∈ X) (he3 : e3 ∈ X)
    (hq1 : e1 ∈ q.edgeSet) (hq2 : e2 ∈ q.edgeSet) (hq3 : e3 ∈ q.edgeSet)
    (hne12 : e1 ≠ e2) (hne13 : e1 ≠ e3) (hne23 : e2 ≠ e3) : False := by
  have hgeod : q.IsGeodesic := by
    rw [Walk.isGeodesic_iff, dist_fibonacciCube, dist_hypercubeGraph]
    exact hq
  rcases hX.eq_or_eq_of_mem_geodesic hgeod he1 he2 he3 hq1 hq2 hq3 with h | h | h
  · exact hne12 h
  · exact hne13 h
  · exact hne23 h

private theorem fib5_excl_1 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he1X : e5_1 ∈ X) : s(v10101, v10100) ∉ X := by
  intro hmem
  let q : (fibonacciCube 5).Walk v10101 v00000 :=
    Walk.cons (u := v10101) (v := v10100) (by decide)
      (Walk.cons (u := v10100) (v := v00100) (by decide)
        (Walk.cons (u := v00100) (v := v00000) (by decide) Walk.nil))
  exact fib5_not_mem_of_geod hX q (by dsimp [q]; decide) hmem he1X he0X
    (by simp [q]) (by simp [q, e5_1]) (by simp [q, e5_0])
    (by decide) (by decide) (by decide)

private theorem fib5_excl_2 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X) : s(v00101, v10101) ∉ X := by
  intro hmem
  let q : (fibonacciCube 5).Walk v00000 v10101 :=
    Walk.cons (u := v00000) (v := v00100) (by decide)
      (Walk.cons (u := v00100) (v := v00101) (by decide)
        (Walk.cons (u := v00101) (v := v10101) (by decide) Walk.nil))
  exact fib5_not_mem_of_geod hX q (by dsimp [q]; decide) he0X he2X hmem
    (by simp [q, e5_0]) (by simp [q, e5_2]) (by simp [q])
    (by decide) (by decide) (by decide)

private theorem fib5_excl_3 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he1X : e5_1 ∈ X) (he2X : e5_2 ∈ X) : s(v00101, v00001) ∉ X := by
  intro hmem
  let q : (fibonacciCube 5).Walk v10100 v00001 :=
    Walk.cons (u := v10100) (v := v00100) (by decide)
      (Walk.cons (u := v00100) (v := v00101) (by decide)
        (Walk.cons (u := v00101) (v := v00001) (by decide) Walk.nil))
  exact fib5_not_mem_of_geod hX q (by dsimp [q]; decide) he1X he2X hmem
    (by simp [q, e5_1]) (by simp [q, e5_2]) (by simp [q])
    (by decide) (by decide) (by decide)

private theorem fib5_excl_adj_00000 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X)
    {a : FibVert 5} (ha0 : (fibonacciCube 5).Adj a v00000)
    (hlen : hammingDist a.1 v00101.1 = 3)
    (hne0 : s(a, v00000) ≠ e5_0) (hne2 : s(a, v00000) ≠ e5_2) : s(a, v00000) ∉ X := by
  intro hmem
  let q : (fibonacciCube 5).Walk a v00101 :=
    Walk.cons ha0
      (Walk.cons (u := v00000) (v := v00100) (by decide)
        (Walk.cons (u := v00100) (v := v00101) (by decide) Walk.nil))
  exact fib5_not_mem_of_geod hX q (by dsimp [q]; omega) hmem he0X he2X
    (by simp [q]) (by simp [q, e5_0]) (by simp [q, e5_2])
    hne0 hne2 (by decide)

private theorem fib5_excl_4 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X) : s(v10000, v00000) ∉ X :=
  fib5_excl_adj_00000 hX he0X he2X (by decide) (by decide) (by decide) (by decide)

private theorem fib5_excl_5 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X) : s(v01000, v00000) ∉ X :=
  fib5_excl_adj_00000 hX he0X he2X (by decide) (by decide) (by decide) (by decide)

private theorem fib5_excl_6 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X) : s(v00010, v00000) ∉ X :=
  fib5_excl_adj_00000 hX he0X he2X (by decide) (by decide) (by decide) (by decide)

private theorem fib5_excl_via_00000 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X)
    {a b : FibVert 5} (hab : (fibonacciCube 5).Adj a b) (hb0 : (fibonacciCube 5).Adj b v00000)
    (hlen : hammingDist a.1 v00101.1 = 4)
    (hne0 : s(a, b) ≠ e5_0) (hne2 : s(a, b) ≠ e5_2) : s(a, b) ∉ X := by
  intro hmem
  let q : (fibonacciCube 5).Walk a v00101 :=
    Walk.cons hab (Walk.cons hb0
      (Walk.cons (u := v00000) (v := v00100) (by decide)
        (Walk.cons (u := v00100) (v := v00101) (by decide) Walk.nil)))
  exact fib5_not_mem_of_geod hX q (by dsimp [q]; omega) hmem he0X he2X
    (by simp [q]) (by simp [q, e5_0]) (by simp [q, e5_2])
    hne0 hne2 (by decide)

private theorem fib5_excl_7 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X) : s(v10010, v10000) ∉ X :=
  fib5_excl_via_00000 hX he0X he2X (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fib5_excl_8 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X) : s(v01010, v01000) ∉ X :=
  fib5_excl_via_00000 hX he0X he2X (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fib5_excl_9 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X) : s(v10010, v00010) ∉ X :=
  fib5_excl_via_00000 hX he0X he2X (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fib5_excl_10 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he0X : e5_0 ∈ X) (he2X : e5_2 ∈ X) : s(v01010, v00010) ∉ X :=
  fib5_excl_via_00000 hX he0X he2X (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fib5_excl_11 {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he1X : e5_1 ∈ X) (he2X : e5_2 ∈ X) : s(v00001, v01001) ∉ X := by
  intro hmem
  let q : (fibonacciCube 5).Walk v10100 v01001 :=
    Walk.cons (u := v10100) (v := v00100) (by decide)
      (Walk.cons (u := v00100) (v := v00101) (by decide)
        (Walk.cons (u := v00101) (v := v00001) (by decide)
          (Walk.cons (u := v00001) (v := v01001) (by decide) Walk.nil)))
  exact fib5_not_mem_of_geod hX q (by dsimp [q]; decide) he1X he2X hmem
    (by simp [q, e5_1]) (by simp [q, e5_2]) (by simp [q])
    (by decide) (by decide) (by decide)

private theorem fib5_excl_pair {X : Set (Sym2 (FibVert 5))}
    (hX : IsEdgeGeneralPositionSet (fibonacciCube 5) X)
    (he1X : e5_1 ∈ X) : ¬(s(v10100, v10000) ∈ X ∧ s(v10000, v10001) ∈ X) := by
  rintro ⟨hm1, hm2⟩
  let q : (fibonacciCube 5).Walk v00100 v10001 :=
    Walk.cons (u := v00100) (v := v10100) (by decide)
      (Walk.cons (u := v10100) (v := v10000) (by decide)
        (Walk.cons (u := v10000) (v := v10001) (by decide) Walk.nil))
  exact fib5_not_mem_of_geod hX q (by dsimp [q]; decide) he1X hm1 hm2
    (by simp [q, e5_1]) (by simp [q]) (by simp [q])
    (by decide) (by decide) (by decide)

private def A5 : Finset (Sym2 (FibVert 5)) :=
  {e5_0, e5_1, e5_2, s(v10101, v10001), s(v10001, v00001), s(v00001, v00000), s(v01001, v01000),
   s(v10100, v10000)}

private def B5 : Finset (Sym2 (FibVert 5)) :=
  {e5_0, e5_1, e5_2, s(v10101, v10001), s(v10001, v00001), s(v00001, v00000), s(v01001, v01000),
   s(v10000, v10001)}

/-- The edge general position number of the $5$-dimensional Fibonacci cube is
$\mathrm{gp}_e(\Gamma_5) = 10$. -/
theorem edgeGeneralPositionNum_fibonacciCube_five :
    edgeGeneralPositionNum (fibonacciCube 5) = 10 := by
  classical
  refine le_antisymm ?_ ?_
  · refine edgeGeneralPositionNum_le fun X hXfin hX ↦ ?_
    rw [Set.ncard_eq_toFinset_card X hXfin]
    let S : Finset (Sym2 (FibVert 5)) := hXfin.toFinset
    have hSR_le : (S \ R5).card ≤ 8 := by
      have hsub : S \ R5 ⊆
          Finset.univ.biUnion fun i : Fin 4 ↦
            ((p5 i).edges.filter fun e ↦ decide (e ∈ X)).toFinset := by
        intro e he
        rw [Finset.mem_sdiff, Set.Finite.mem_toFinset] at he
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq]
        rcases hcov5 (hX.subset_edgeSet he.1) with hU | hRmem
        · rw [Set.mem_iUnion] at hU
          obtain ⟨i, hi⟩ := hU
          exact ⟨i, Walk.mem_edgeSet.mp hi, he.1⟩
        · exact False.elim (he.2 hRmem)
      calc (S \ R5).card
          ≤ (Finset.univ.biUnion fun i : Fin 4 ↦
              ((p5 i).edges.filter fun e ↦ decide (e ∈ X)).toFinset).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i : Fin 4, ((p5 i).edges.filter fun e ↦ decide (e ∈ X)).toFinset.card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 4, 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle := hX.ncard_inter_walk_le_two (p5_isGeodesic i)
            have hfin_i : (X ∩ (p5 i).edgeSet).Finite :=
              (List.finite_toSet (p5 i).edges).subset Set.inter_subset_right
            rw [Set.ncard_eq_toFinset_card (X ∩ (p5 i).edgeSet) hfin_i] at hle
            have hsub_i : ((p5 i).edges.filter fun e ↦ decide (e ∈ X)).toFinset ⊆
                hfin_i.toFinset := by
              intro e he
              rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
              rw [Set.Finite.mem_toFinset]
              exact ⟨he.2, Walk.mem_edgeSet.mpr he.1⟩
            exact (Finset.card_le_card hsub_i).trans hle
        _ = 8 := by decide
    by_cases hRsub : R5 ⊆ S
    · have he0X : e5_0 ∈ X := hXfin.mem_toFinset.mp (hRsub (by simp [R5]))
      have he1X : e5_1 ∈ X := hXfin.mem_toFinset.mp (hRsub (by simp [R5]))
      have he2X : e5_2 ∈ X := hXfin.mem_toFinset.mp (hRsub (by simp [R5]))
      have hnot1 := fib5_excl_1 hX he0X he1X
      have hnot2 := fib5_excl_2 hX he0X he2X
      have hnot3 := fib5_excl_3 hX he1X he2X
      have hnot4 := fib5_excl_4 hX he0X he2X
      have hnot5 := fib5_excl_5 hX he0X he2X
      have hnot6 := fib5_excl_6 hX he0X he2X
      have hnot7 := fib5_excl_7 hX he0X he2X
      have hnot8 := fib5_excl_8 hX he0X he2X
      have hnot9 := fib5_excl_9 hX he0X he2X
      have hnot10 := fib5_excl_10 hX he0X he2X
      have hnot11 := fib5_excl_11 hX he1X he2X
      have hnot_pair := fib5_excl_pair hX he1X
      have hsub_AB : S ⊆ A5 ∨ S ⊆ B5 := by
        by_cases hm : s(v10100, v10000) ∈ X
        · left
          let ExclA : Finset (Sym2 (FibVert 5)) :=
            {s(v10101, v10100), s(v00101, v10101), s(v00101, v00001),
             s(v10000, v00000), s(v01000, v00000), s(v00010, v00000),
             s(v10010, v10000), s(v01010, v01000), s(v10010, v00010),
             s(v01010, v00010), s(v00001, v01001), s(v10000, v10001)}
          have hallA : ∀ x y : FibVert 5, (fibonacciCube 5).Adj x y →
              s(x, y) ∈ A5 ∨ s(x, y) ∈ ExclA := by decide
          have hexclA : ∀ e ∈ ExclA, e ∉ X := by
            intro e he
            simp only [ExclA, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl
            · exact hnot1
            · exact hnot2
            · exact hnot3
            · exact hnot4
            · exact hnot5
            · exact hnot6
            · exact hnot7
            · exact hnot8
            · exact hnot9
            · exact hnot10
            · exact hnot11
            · exact fun h2 ↦ hnot_pair ⟨hm, h2⟩
          intro e he
          rw [Set.Finite.mem_toFinset] at he
          have hedge := hX.subset_edgeSet he
          induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_edgeSet] at hedge
            rcases hallA x y hedge with hmemA | hmemExcl
            · exact hmemA
            · exact False.elim (hexclA _ hmemExcl he)
        · right
          let ExclB : Finset (Sym2 (FibVert 5)) :=
            {s(v10100, v10000), s(v10101, v10100), s(v00101, v10101), s(v00101, v00001),
             s(v10000, v00000), s(v01000, v00000), s(v00010, v00000),
             s(v10010, v10000), s(v01010, v01000), s(v10010, v00010),
             s(v01010, v00010), s(v00001, v01001)}
          have hallB : ∀ x y : FibVert 5, (fibonacciCube 5).Adj x y →
              s(x, y) ∈ B5 ∨ s(x, y) ∈ ExclB := by decide
          have hexclB : ∀ e ∈ ExclB, e ∉ X := by
            intro e he
            simp only [ExclB, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl
            · exact hm
            · exact hnot1
            · exact hnot2
            · exact hnot3
            · exact hnot4
            · exact hnot5
            · exact hnot6
            · exact hnot7
            · exact hnot8
            · exact hnot9
            · exact hnot10
            · exact hnot11
          intro e he
          rw [Set.Finite.mem_toFinset] at he
          have hedge := hX.subset_edgeSet he
          induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_edgeSet] at hedge
            rcases hallB x y hedge with hmemB | hmemExcl
            · exact hmemB
            · exact False.elim (hexclB _ hmemExcl he)
      rcases hsub_AB with hA | hB
      · have h8 : A5.card ≤ 8 := by decide
        exact (Finset.card_le_card hA).trans (h8.trans (by omega))
      · have h8 : B5.card ≤ 8 := by decide
        exact (Finset.card_le_card hB).trans (h8.trans (by omega))
    · have hSR_inter : (S ∩ R5).card ≤ 2 := by
        have hlt : (S ∩ R5).card < R5.card := Finset.card_lt_card
          ⟨Finset.inter_subset_right, fun hsub ↦ hRsub (hsub.trans Finset.inter_subset_left)⟩
        have hRcard : R5.card = 3 := by decide
        omega
      have hsplit := Finset.card_sdiff_add_card_inter S R5
      rw [← hsplit]
      omega
  · have h := two_mul_fib_le_edgeGeneralPositionNum_fibonacciCube (n := 5) (by omega)
    simpa [Nat.fib] using h

private def mkF2 (b0 b1 : Bool)
    (h : IsFibonacciString ![b0, b1] := by decide) :
    {x : Fin 2 → Bool // IsFibonacciString x} :=
  ⟨![b0, b1], h⟩

private def mkF3 (b0 b1 b2 : Bool)
    (h : IsFibonacciString ![b0, b1, b2] := by decide) :
    {x : Fin 3 → Bool // IsFibonacciString x} :=
  ⟨![b0, b1, b2], h⟩

private def mkF4 (b0 b1 b2 b3 : Bool)
    (h : IsFibonacciString ![b0, b1, b2, b3] := by decide) :
    {x : Fin 4 → Bool // IsFibonacciString x} :=
  ⟨![b0, b1, b2, b3], h⟩

/-- For all $2 \le n \le 5$, $\mathrm{gp}_e(\Gamma_n) = 2 F_n$. -/
theorem edgeGeneralPositionNum_fibonacciCube_eq_of_le_five {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    edgeGeneralPositionNum (fibonacciCube n) = 2 * Nat.fib n := by
  interval_cases n
  · refine le_antisymm ?_ (two_mul_fib_le_edgeGeneralPositionNum_fibonacciCube (by omega))
    refine edgeGeneralPositionNum_le fun X hXfin hX ↦ ?_
    rw [Set.ncard_eq_toFinset_card X hXfin]
    let E2 : Finset (Sym2 (FibVert 2)) :=
      {s(mkF2 false false, mkF2 true false), s(mkF2 false false, mkF2 false true)}
    have hsub : hXfin.toFinset ⊆ E2 := by
      intro e he
      rw [Set.Finite.mem_toFinset] at he
      have hedge := hX.subset_edgeSet he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeSet] at hedge
        simp only [E2, Finset.mem_insert, Finset.mem_singleton]
        fin_cases x <;> fin_cases y <;> revert hedge <;> decide
    have hcard : E2.card ≤ 2 * Nat.fib 2 := by
      have hE2 : E2.card = 2 := by decide
      have hfib2 : Nat.fib 2 = 1 := rfl
      omega
    exact (Finset.card_le_card hsub).trans hcard
  · refine le_antisymm ?_ (two_mul_fib_le_edgeGeneralPositionNum_fibonacciCube (by omega))
    let p0 : (fibonacciCube 3).Walk (mkF3 true false true) (mkF3 false true false) :=
      Walk.cons (u := mkF3 true false true) (v := mkF3 false false true) (by decide)
        (Walk.cons (u := mkF3 false false true) (v := mkF3 false false false) (by decide)
          (Walk.cons (u := mkF3 false false false) (v := mkF3 false true false) (by decide)
            Walk.nil))
    let u : Fin 1 → FibVert 3 := ![mkF3 true false true]
    let v : Fin 1 → FibVert 3 := ![mkF3 false true false]
    let p : ∀ i : Fin 1, (fibonacciCube 3).Walk (u i) (v i)
      | ⟨0, _⟩ => p0
    have hp : ∀ i : Fin 1, (p i).IsGeodesic := by
      intro i; fin_cases i
      rw [Walk.isGeodesic_iff]
      dsimp [p, u, v, p0]
      rw [dist_fibonacciCube, dist_hypercubeGraph]; decide
    let R : Finset (Sym2 (FibVert 3)) :=
      {s(mkF3 false false false, mkF3 true false false),
       s(mkF3 true false false, mkF3 true false true)}
    have hR_sub : (R : Set (Sym2 (FibVert 3))) ⊆ (fibonacciCube 3).edgeSet := by
      intro e he
      simp only [R, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    have hcov : (fibonacciCube 3).edgeSet ⊆
        (⋃ i : Fin 1, (p i).edgeSet) ∪ (R : Set (Sym2 (FibVert 3))) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_union, Set.mem_iUnion, Walk.mem_edgeSet, mem_edgeSet,
          Finset.mem_coe, R, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        fin_cases x <;> fin_cases y <;> revert he <;> decide
    have hle := edgeGeneralPositionNum_le_two_mul_of_geodesicEdgeCover u v p hp
      (R : Set (Sym2 (FibVert 3))) hR_sub hcov
    rw [Set.ncard_coe_finset] at hle
    have hRcard : R.card = 2 := by decide
    have hfib3 : Nat.fib 3 = 2 := rfl
    simp only [hRcard, hfib3, Nat.reduceMul] at hle ⊢
    exact hle
  · refine le_antisymm ?_ (two_mul_fib_le_edgeGeneralPositionNum_fibonacciCube (by omega))
    let p0 : (fibonacciCube 4).Walk (mkF4 true false true false) (mkF4 false true false true) :=
      Walk.cons (u := mkF4 true false true false) (v := mkF4 false false true false) (by decide)
        (Walk.cons (u := mkF4 false false true false)
          (v := mkF4 false false false false) (by decide)
          (Walk.cons (u := mkF4 false false false false)
            (v := mkF4 false false false true) (by decide)
            (Walk.cons (u := mkF4 false false false true)
              (v := mkF4 false true false true) (by decide)
              Walk.nil)))
    let p1 : (fibonacciCube 4).Walk (mkF4 true false true false) (mkF4 false true false true) :=
      Walk.cons (u := mkF4 true false true false) (v := mkF4 true false false false) (by decide)
        (Walk.cons (u := mkF4 true false false false)
          (v := mkF4 false false false false) (by decide)
          (Walk.cons (u := mkF4 false false false false)
            (v := mkF4 false true false false) (by decide)
            (Walk.cons (u := mkF4 false true false false)
              (v := mkF4 false true false true) (by decide)
              Walk.nil)))
    let u : Fin 2 → FibVert 4 := ![mkF4 true false true false, mkF4 true false true false]
    let v : Fin 2 → FibVert 4 := ![mkF4 false true false true, mkF4 false true false true]
    let p : ∀ i : Fin 2, (fibonacciCube 4).Walk (u i) (v i)
      | ⟨0, _⟩ => p0
      | ⟨1, _⟩ => p1
    have hp : ∀ i : Fin 2, (p i).IsGeodesic := by
      intro i; fin_cases i <;>
        (rw [Walk.isGeodesic_iff]
         dsimp [p, u, v, p0, p1]
         rw [dist_fibonacciCube, dist_hypercubeGraph]; decide)
    let R : Finset (Sym2 (FibVert 4)) :=
      {s(mkF4 true false false false, mkF4 true false false true),
       s(mkF4 false false false true, mkF4 true false false true)}
    have hR_sub : (R : Set (Sym2 (FibVert 4))) ⊆ (fibonacciCube 4).edgeSet := by
      intro e he
      simp only [R, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    have hcov : (fibonacciCube 4).edgeSet ⊆
        (⋃ i : Fin 2, (p i).edgeSet) ∪ (R : Set (Sym2 (FibVert 4))) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_union, Set.mem_iUnion, Walk.mem_edgeSet, mem_edgeSet,
          Finset.mem_coe, R, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        fin_cases x <;> fin_cases y <;> revert he <;> decide
    have hle := edgeGeneralPositionNum_le_two_mul_of_geodesicEdgeCover u v p hp
      (R : Set (Sym2 (FibVert 4))) hR_sub hcov
    rw [Set.ncard_coe_finset] at hle
    have hRcard : R.card = 2 := by decide
    have hfib4 : Nat.fib 4 = 3 := rfl
    simp only [hRcard, hfib4, Nat.reduceMul] at hle ⊢
    exact hle
  · exact edgeGeneralPositionNum_fibonacciCube_five

end SmallDimensions

section Conjecture45

/-- Open conjecture (Klavžar–Tan, 2023): for every $n \ge 2$,
$\mathrm{gp}_e(\Gamma_n) = 2 F_n$. -/
def FibonacciCubeEdgeGeneralPositionConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → edgeGeneralPositionNum (fibonacciCube n) = 2 * Nat.fib n

/-- Definitional unfolding of `FibonacciCubeEdgeGeneralPositionConjecture`. -/
theorem fibonacciCubeEdgeGeneralPositionConjecture_def :
    FibonacciCubeEdgeGeneralPositionConjecture =
      ∀ n : ℕ, 2 ≤ n → edgeGeneralPositionNum (fibonacciCube n) = 2 * Nat.fib n := by
  unfold FibonacciCubeEdgeGeneralPositionConjecture
  rfl

/-- Characterization of `FibonacciCubeEdgeGeneralPositionConjecture`. -/
@[simp]
theorem fibonacciCubeEdgeGeneralPositionConjecture_iff :
    FibonacciCubeEdgeGeneralPositionConjecture ↔
      ∀ n : ℕ, 2 ≤ n → edgeGeneralPositionNum (fibonacciCube n) = 2 * Nat.fib n := by
  rw [fibonacciCubeEdgeGeneralPositionConjecture_def]

end Conjecture45

end

end Papers.arxiv_2304_10114
