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
# Edge General Position Sets in Lucas Cubes (Section 4, Part II)

This module formalizes the Lucas-cube results in Section 4 of
Klavžar and Tan, *"Edge general position sets in Fibonacci and Lucas cubes"*
(`arXiv:2304.10114v1`):

- Isometric embedding (`isIsometricEmbedding_lucasCube`) and partial-cube property
  (`isPartialCube_lucasCube`) of $\Lambda_n$ in $Q_n$.
- **Proposition 4.1(ii)** (`ncard_coordThetaClass_lucasCube`,
  `ncard_coordThetaClass_lucasCube_oneBased`): for $n \ge 1$ and $i \in [n]$,
  $|\Theta_i(\Lambda_n)| = F_{n-1}$.
- **Theorem 4.6** (`isMaximalEdgeGeneralPositionSet_lucasCube_endpoints`,
  `two_mul_fib_pred_le_edgeGeneralPositionNum_lucasCube`): for $n \ge 4$,
  $\Theta_1(\Lambda_n) \cup \Theta_n(\Lambda_n)$ is a maximal edge general position set of
  $\Lambda_n$, and $\mathrm{gp}_e(\Lambda_n) \ge 2 F_{n-1}$.
-/

namespace Papers.arxiv_2304_10114

open SimpleGraph

public section

section ThetaSizes

/-- The Lucas cube $\Lambda_n$ is isometrically embedded into the hypercube $Q_n$ via coordinate
inclusion. -/
theorem isIsometricEmbedding_lucasCube (n : ℕ) :
    IsIsometricEmbedding (lucasCube n) (hypercubeGraph n) Subtype.val :=
  IsIsometricEmbedding.of_dist_eq
    (fun u v ↦ (connected_lucasCube n) u v)
    (fun u v ↦ (connected_hypercubeGraph n) u.1 v.1)
    (fun x y ↦ (dist_lucasCube x y).symm)

/-- Every Lucas cube $\Lambda_n$ is a partial cube. -/
theorem isPartialCube_lucasCube (n : ℕ) :
    IsPartialCube (lucasCube n) :=
  isPartialCube_iff.mpr
    ⟨connected_lucasCube n, n, Subtype.val, isIsometricEmbedding_lucasCube n⟩

/-- Cardinality of the $i$-th coordinate $\Theta$-class of the Lucas cube $\Lambda_n$ in
$0$-based indexing: $|\Theta_i(\Lambda_n)| = F_{n-1}$ for $n \ge 1$ and $i \in \mathrm{Fin}\,n$. -/
theorem ncard_coordThetaClass_lucasCube {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (coordThetaClass (lucasCube n) Subtype.val i).ncard = Nat.fib (n - 1) :=
  ncard_coordEdgeSet_lucasCube hn i

/-- Cardinality of the $i$-th coordinate $\Theta$-class of the Lucas cube $\Lambda_n$ in
$1$-based indexing: $|\Theta_i(\Lambda_n)| = F_{n-1}$ for $1 \le i \le n$. -/
theorem ncard_coordThetaClass_lucasCube_oneBased {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (coordThetaClass (lucasCube n) Subtype.val ⟨i - 1, by omega⟩).ncard = Nat.fib (n - 1) :=
  ncard_coordEdgeSet_lucasCube (by omega) ⟨i - 1, by omega⟩

end ThetaSizes

section MaximalThetaEndpoints

private abbrev LucasVert (n : ℕ) := {x : Fin n → Bool // IsLucasString x}

private theorem isLucasString_update_true_of_neighbors_false {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → Bool} (hx : IsLucasString x) (k : Fin n)
    (hprev : ∀ h : 0 < k.val, x ⟨k.val - 1, by omega⟩ = false)
    (hnext : ∀ h : k.val + 1 < n, x ⟨k.val + 1, h⟩ = false)
    (h0_end : k.val = 0 → x ⟨n - 1, by omega⟩ = false)
    (hlast_end : k.val = n - 1 → x ⟨0, by omega⟩ = false) :
    IsLucasString (Function.update x k true) := by
  refine isLucasString_iff.mpr ⟨isFibonacciString_iff.mpr fun i hi ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · by_cases hik : i = k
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
        exact isFibonacciString_iff.mp hx.isFibonacciString i hi ⟨h1, h2⟩
  · rintro ⟨hnpos, h0, hlast⟩
    by_cases hk0 : k = ⟨0, hnpos⟩
    · subst hk0
      have hne : (⟨n - 1, Nat.sub_lt hnpos Nat.zero_lt_one⟩ : Fin n) ≠ ⟨0, hnpos⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_of_ne hne] at hlast
      have hf := h0_end rfl
      rw [hf] at hlast
      cases hlast
    · by_cases hkL : k = ⟨n - 1, Nat.sub_lt hnpos Nat.zero_lt_one⟩
      · subst hkL
        rw [Function.update_of_ne (Ne.symm hk0)] at h0
        have hf := hlast_end rfl
        rw [hf] at h0
        cases h0
      · rw [Function.update_of_ne (Ne.symm hk0)] at h0
        rw [Function.update_of_ne (Ne.symm hkL)] at hlast
        exact (isLucasString_iff.mp hx).2 ⟨hnpos, h0, hlast⟩

private theorem lucas_adj_of_update {n : ℕ} (u : LucasVert n) (k : Fin n) (b : Bool)
    (hluc : IsLucasString (Function.update u.1 k b)) (hne : u.1 k ≠ b) :
    (lucasCube n).Adj u ⟨Function.update u.1 k b, hluc⟩ := by
  rw [lucasCube_adj, hypercubeGraph_adj]
  refine ⟨k, ?_, fun j hj ↦ ?_⟩
  · simpa using hne
  · simp [Function.update_of_ne hj]

private theorem exists_left_prefix_lucas {n : ℕ} (hn : 4 ≤ n) {i : Fin n}
    (hi1 : 1 ≤ i.val) (u : LucasVert n)
    (hu0f : u.1 ⟨0, by omega⟩ = false) (huLf : u.1 ⟨n - 1, by omega⟩ = false)
    (hui : u.1 i = false) :
    ∃ (x : LucasVert n) (pL : (lucasCube n).Walk x u),
      (∃ e₀ ∈ coordThetaClass (lucasCube n) Subtype.val ⟨0, by omega⟩, e₀ ∈ pL.edgeSet) ∧
      (∀ k : Fin n, i.val ≤ k.val → x.1 k = u.1 k) ∧
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ u.1 k).card = pL.length := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  by_cases hu1 : u.1 idx1 = false
  · have hluc0 : IsLucasString (Function.update u.1 idx0 true) := by
      refine isLucasString_update_true_of_neighbors_false (by omega) u.2 idx0
        (fun h ↦ by dsimp [idx0] at h; omega) (fun _ ↦ hu1)
        (fun _ ↦ huLf) (fun h ↦ by dsimp [idx0] at h; omega)
    let x : LucasVert n := ⟨Function.update u.1 idx0 true, hluc0⟩
    have hadj : (lucasCube n).Adj x u :=
      (lucas_adj_of_update u idx0 true hluc0 (by simp [idx0, hu0f])).symm
    refine ⟨x, Walk.cons hadj Walk.nil, ?_, ?_, ?_⟩
    · refine ⟨s(x, u), mem_coordEdgeSet.mpr ⟨hadj, ?_⟩, by simp⟩
      simp [x, idx0, hu0f]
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
          simp [idx0, hu0f]
          omega
        · have hk0' : k ≠ idx0 := fun h ↦ hk0 (congrArg Fin.val h)
          simp [hk0']
      rw [hset, Finset.card_singleton, Walk.length_cons, Walk.length_nil]
  · have hu1t : u.1 idx1 = true := Bool.eq_true_of_not_eq_false hu1
    have hi_ge2 : 2 ≤ i.val := by
      have hne1 : i ≠ idx1 := fun h ↦ by rw [h, hu1t] at hui; cases hui
      have hv1 : i.val ≠ 1 := fun h ↦ hne1 (Fin.ext (by dsimp [idx1]; omega))
      omega
    have hluc1 : IsLucasString (Function.update u.1 idx1 false) := u.2.update_false idx1
    let x₀ : LucasVert n := ⟨Function.update u.1 idx1 false, hluc1⟩
    have h01 : idx0 ≠ idx1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
    have h1L : idx1 ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [idx1] at this; omega
    have hluc0 : IsLucasString (Function.update x₀.1 idx0 true) := by
      refine isLucasString_update_true_of_neighbors_false (by omega) x₀.2 idx0
        (fun h ↦ by dsimp [idx0] at h; omega)
        (fun _ ↦ by
          have heq : (⟨idx0.val + 1, by dsimp [idx0]; omega⟩ : Fin n) = idx1 :=
            Fin.ext (by dsimp [idx0, idx1])
          rw [heq]; simp [x₀])
        (fun _ ↦ by simp [x₀, Function.update_of_ne (Ne.symm h1L), huLf])
        (fun h ↦ by dsimp [idx0] at h; omega)
    let x : LucasVert n := ⟨Function.update x₀.1 idx0 true, hluc0⟩
    have hadj0 : (lucasCube n).Adj x x₀ :=
      (lucas_adj_of_update x₀ idx0 true hluc0 (by
        simp [x₀, idx0, Function.update_of_ne h01, hu0f])).symm
    have hadj1 : (lucasCube n).Adj x₀ u :=
      (lucas_adj_of_update u idx1 false hluc1 (by simp [hu1t])).symm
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

private theorem exists_right_suffix_lucas {n : ℕ} (hn : 4 ≤ n) {i : Fin n}
    (hi1 : 1 ≤ i.val) (hi2 : i.val + 2 < n) (v : LucasVert n)
    (hv0f : v.1 ⟨0, by omega⟩ = false) (hvLf : v.1 ⟨n - 1, by omega⟩ = false)
    (hvi : v.1 i = true) :
    ∃ (y : LucasVert n) (pR : (lucasCube n).Walk v y),
      (∃ en ∈ coordThetaClass (lucasCube n) Subtype.val ⟨n - 1, by omega⟩, en ∈ pR.edgeSet) ∧
      (∀ k : Fin n, k.val ≤ i.val → y.1 k = v.1 k) ∧
      (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k).card = pR.length := by
  let idxLast : Fin n := ⟨n - 1, by omega⟩
  let idxPrev : Fin n := ⟨n - 2, by omega⟩
  by_cases hvP : v.1 idxPrev = false
  · have hlucL : IsLucasString (Function.update v.1 idxLast true) := by
      refine isLucasString_update_true_of_neighbors_false (by omega) v.2 idxLast
        (fun _ ↦ by
          have heq : (⟨idxLast.val - 1, by omega⟩ : Fin n) = idxPrev :=
            Fin.ext (by dsimp [idxLast, idxPrev]; omega)
          rw [heq]; exact hvP)
        (fun h ↦ by dsimp [idxLast] at h; omega)
        (fun h ↦ by dsimp [idxLast] at h; omega)
        (fun _ ↦ hv0f)
    let y : LucasVert n := ⟨Function.update v.1 idxLast true, hlucL⟩
    have hadj : (lucasCube n).Adj v y :=
      lucas_adj_of_update v idxLast true hlucL (by simp [idxLast, hvLf])
    refine ⟨y, Walk.cons hadj Walk.nil, ?_, ?_, ?_⟩
    · refine ⟨s(v, y), mem_coordEdgeSet.mpr ⟨hadj, ?_⟩, by simp⟩
      simp [y, idxLast, hvLf]
    · intro k hk
      have hne : k ≠ idxLast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idxLast] at this; omega
      simp [y, Function.update_of_ne hne]
    · have hset :
          (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ v.1 k ≠ y.1 k) = {idxLast} := by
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
      have hne1 : i ≠ idxPrev := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idxPrev] at this; omega
      have hne2 : i ≠ ⟨n - 3, by omega⟩ := by
        intro h
        have hlt : n - 3 + 1 < n := by omega
        have heq : (⟨n - 3 + 1, hlt⟩ : Fin n) = idxPrev :=
          Fin.ext (by dsimp [idxPrev]; omega)
        exact isFibonacciString_iff.mp v.2.isFibonacciString ⟨n - 3, by omega⟩ hlt
          ⟨by rw [h] at hvi; exact hvi, by rw [heq]; exact hvPt⟩
      have hv1 : i.val ≠ n - 2 := fun h ↦ hne1 (Fin.ext (by dsimp [idxPrev]; omega))
      have hv2 : i.val ≠ n - 3 := fun h ↦ hne2 (Fin.ext h)
      omega
    have hlucP : IsLucasString (Function.update v.1 idxPrev false) := v.2.update_false idxPrev
    let y₀ : LucasVert n := ⟨Function.update v.1 idxPrev false, hlucP⟩
    have h0P : (⟨0, by omega⟩ : Fin n) ≠ idxPrev := fun h ↦ by
      have := congrArg Fin.val h; dsimp [idxPrev] at this; omega
    have hPL : idxPrev ≠ idxLast := fun h ↦ by
      have := congrArg Fin.val h; dsimp [idxPrev, idxLast] at this; omega
    have hlucL : IsLucasString (Function.update y₀.1 idxLast true) := by
      refine isLucasString_update_true_of_neighbors_false (by omega) y₀.2 idxLast
        (fun _ ↦ by
          have heq : (⟨idxLast.val - 1, by omega⟩ : Fin n) = idxPrev :=
            Fin.ext (by dsimp [idxLast, idxPrev]; omega)
          rw [heq]; simp [y₀])
        (fun h ↦ by dsimp [idxLast] at h; omega)
        (fun h ↦ by dsimp [idxLast] at h; omega)
        (fun _ ↦ by simp [y₀, Function.update_of_ne h0P, hv0f])
    let y : LucasVert n := ⟨Function.update y₀.1 idxLast true, hlucL⟩
    have hadjP : (lucasCube n).Adj v y₀ :=
      lucas_adj_of_update v idxPrev false hlucP (by simp [hvPt])
    have hadjL : (lucasCube n).Adj y₀ y :=
      lucas_adj_of_update y₀ idxLast true hlucL (by
        simp [y₀, idxLast, Function.update_of_ne (Ne.symm hPL), hvLf])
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

private theorem exists_geod_idxPrev {n : ℕ} (hn : 4 ≤ n) {i : Fin n}
    (hi_eq : i.val = n - 2) {u v : LucasVert n}
    (huv : (lucasCube n).Adj u v) (hui : u.1 i = false) (hvi : v.1 i = true)
    (huv_other : ∀ k : Fin n, k ≠ i → u.1 k = v.1 k)
    (huLf : u.1 ⟨n - 1, by omega⟩ = false) :
    ∃ (w₁ w₂ : LucasVert n) (p : (lucasCube n).Walk w₁ w₂)
      (e₀ en : Sym2 (LucasVert n)),
      p.IsGeodesic ∧
      e₀ ∈ coordThetaClass (lucasCube n) Subtype.val ⟨0, by omega⟩ ∧
      en ∈ coordThetaClass (lucasCube n) Subtype.val ⟨n - 1, by omega⟩ ∧
      e₀ ∈ p.edgeSet ∧ s(u, v) ∈ p.edgeSet ∧ en ∈ p.edgeSet := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  let idxLast : Fin n := ⟨n - 1, by omega⟩
  have hi0 : i ≠ idx0 := fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega
  have hiL : i ≠ idxLast := fun h ↦ by have := congrArg Fin.val h; dsimp [idxLast] at this; omega
  have h0L : idx0 ≠ idxLast := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
  have h01 : idx0 ≠ idx1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
  have h1L : idx1 ≠ idxLast := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx1, idxLast] at this; omega
  have hvLf : v.1 idxLast = false := (huv_other idxLast hiL.symm).symm.trans huLf
  by_cases hu0 : u.1 idx0 = true
  · have hv0t : v.1 idx0 = true := (huv_other idx0 hi0.symm).symm.trans hu0
    have hluc0 : IsLucasString (Function.update u.1 idx0 false) := u.2.update_false idx0
    let x : LucasVert n := ⟨Function.update u.1 idx0 false, hluc0⟩
    have hadj_ux : (lucasCube n).Adj u x :=
      lucas_adj_of_update u idx0 false hluc0 (by simp [hu0])
    have hlucL : IsLucasString (Function.update x.1 idxLast true) := by
      refine isLucasString_update_true_of_neighbors_false (by omega) x.2 idxLast
        (fun _ ↦ by
          have heq : (⟨idxLast.val - 1, by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp [idxLast]; omega)
          rw [heq]; simp [x, Function.update_of_ne hi0, hui])
        (fun h ↦ by dsimp [idxLast] at h; omega)
        (fun h ↦ by dsimp [idxLast] at h; omega)
        (fun _ ↦ by simp [x, idx0])
    let y : LucasVert n := ⟨Function.update x.1 idxLast true, hlucL⟩
    have hadj_xy : (lucasCube n).Adj x y :=
      lucas_adj_of_update x idxLast true hlucL (by
        simp [x, idxLast, Function.update_of_ne h0L.symm, huLf])
    let p : (lucasCube n).Walk v y :=
      Walk.cons huv.symm (Walk.cons hadj_ux (Walk.cons hadj_xy Walk.nil))
    have hp_geod : p.IsGeodesic := by
      rw [Walk.isGeodesic_iff, dist_lucasCube, dist_hypercubeGraph]
      have hpart : (Finset.univ.filter fun k : Fin n ↦ v.1 k ≠ y.1 k) = {idx0, i, idxLast} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, y, x]
        by_cases hk0 : k = idx0
        · subst hk0; simp [hv0t, h0L]
        · by_cases hki : k = i
          · subst hki; simp [hvi, hui, hi0, hiL]
          · by_cases hkL : k = idxLast
            · subst hkL; simp [hvLf, h0L.symm, hiL.symm]
            · simp [hk0, hki, hkL, huv_other k hki]
      have hdisj : Disjoint ({idx0} : Finset (Fin n)) {i, idxLast} := by
        simp [hi0.symm, h0L]
      rw [hammingDist, hpart, ← Finset.singleton_union, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, Finset.card_pair hiL]
      simp [p]
    refine ⟨v, y, p, s(u, x), s(x, y), hp_geod,
      mem_coordEdgeSet.mpr ⟨hadj_ux, by simp [x, idx0, hu0]⟩,
      mem_coordEdgeSet.mpr ⟨hadj_xy, by
        simp [y, x, idxLast, Function.update_of_ne h0L.symm, huLf]⟩,
      ?_, ?_, ?_⟩
    · simp [p]
    · simp [p, Sym2.eq_swap]
    · simp [p]
  · have hu0f : u.1 idx0 = false := Bool.eq_false_iff.mpr hu0
    have hv0f : v.1 idx0 = false := (huv_other idx0 hi0.symm).symm.trans hu0f
    have hlucL : IsLucasString (Function.update u.1 idxLast true) := by
      refine isLucasString_update_true_of_neighbors_false (by omega) u.2 idxLast
        (fun _ ↦ by
          have heq : (⟨idxLast.val - 1, by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp [idxLast]; omega)
          rw [heq]; exact hui)
        (fun h ↦ by dsimp [idxLast] at h; omega)
        (fun h ↦ by dsimp [idxLast] at h; omega)
        (fun _ ↦ hu0f)
    let y : LucasVert n := ⟨Function.update u.1 idxLast true, hlucL⟩
    have hadj_uy : (lucasCube n).Adj u y :=
      lucas_adj_of_update u idxLast true hlucL (by simp [idxLast, huLf])
    by_cases hv1 : v.1 idx1 = false
    · have hluc0 : IsLucasString (Function.update v.1 idx0 true) := by
        refine isLucasString_update_true_of_neighbors_false (by omega) v.2 idx0
          (fun h ↦ by dsimp [idx0] at h; omega)
          (fun _ ↦ by
            have heq : (⟨idx0.val + 1, by dsimp [idx0]; omega⟩ : Fin n) = idx1 :=
              Fin.ext (by dsimp [idx0, idx1])
            rw [heq]; exact hv1)
          (fun _ ↦ hvLf)
          (fun h ↦ by dsimp [idx0] at h; omega)
      let x : LucasVert n := ⟨Function.update v.1 idx0 true, hluc0⟩
      have hadj_xv : (lucasCube n).Adj x v :=
        (lucas_adj_of_update v idx0 true hluc0 (by simp [idx0, hv0f])).symm
      let p : (lucasCube n).Walk x y :=
        Walk.cons hadj_xv (Walk.cons huv.symm (Walk.cons hadj_uy Walk.nil))
      have hp_geod : p.IsGeodesic := by
        rw [Walk.isGeodesic_iff, dist_lucasCube, dist_hypercubeGraph]
        have hpart : (Finset.univ.filter fun k : Fin n ↦ x.1 k ≠ y.1 k) =
            {idx0, i, idxLast} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, x, y]
          by_cases hk0 : k = idx0
          · subst hk0; simp [hu0f, h0L]
          · by_cases hki : k = i
            · subst hki; simp [hvi, hui, hi0, hiL]
            · by_cases hkL : k = idxLast
              · subst hkL; simp [hvLf, h0L.symm, hiL.symm]
              · simp [hk0, hki, hkL, huv_other k hki]
        have hdisj : Disjoint ({idx0} : Finset (Fin n)) {i, idxLast} := by
          simp [hi0.symm, h0L]
        rw [hammingDist, hpart, ← Finset.singleton_union, Finset.card_union_of_disjoint hdisj,
          Finset.card_singleton, Finset.card_pair hiL]
        simp [p]
      refine ⟨x, y, p, s(x, v), s(u, y), hp_geod,
        mem_coordEdgeSet.mpr ⟨hadj_xv, by simp [x, idx0, hv0f]⟩,
        mem_coordEdgeSet.mpr ⟨hadj_uy, by simp [y, idxLast, huLf]⟩, ?_, ?_, ?_⟩
      · simp [p]
      · simp [p, Sym2.eq_swap]
      · simp [p]
    · have hv1t : v.1 idx1 = true := Bool.eq_true_of_not_eq_false hv1
      have hi1_ne : i ≠ idx1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idx1] at this; omega
      have hluc1 : IsLucasString (Function.update v.1 idx1 false) := v.2.update_false idx1
      let x₀ : LucasVert n := ⟨Function.update v.1 idx1 false, hluc1⟩
      have hluc0 : IsLucasString (Function.update x₀.1 idx0 true) := by
        refine isLucasString_update_true_of_neighbors_false (by omega) x₀.2 idx0
          (fun h ↦ by dsimp [idx0] at h; omega)
          (fun _ ↦ by
            have heq : (⟨idx0.val + 1, by dsimp [idx0]; omega⟩ : Fin n) = idx1 :=
              Fin.ext (by dsimp [idx0, idx1])
            rw [heq]; simp [x₀])
          (fun _ ↦ by
            dsimp [x₀]
            change Function.update v.1 idx1 false idxLast = false
            rw [Function.update_of_ne h1L.symm]
            exact hvLf)
          (fun h ↦ by dsimp [idx0] at h; omega)
      let x : LucasVert n := ⟨Function.update x₀.1 idx0 true, hluc0⟩
      have hadj_xx0 : (lucasCube n).Adj x x₀ :=
        (lucas_adj_of_update x₀ idx0 true hluc0 (by
          simp [x₀, idx0, Function.update_of_ne h01, hv0f])).symm
      have hadj_x0v : (lucasCube n).Adj x₀ v :=
        (lucas_adj_of_update v idx1 false hluc1 (by simp [hv1t])).symm
      let p : (lucasCube n).Walk x y :=
        Walk.cons hadj_xx0 (Walk.cons hadj_x0v (Walk.cons huv.symm (Walk.cons hadj_uy Walk.nil)))
      have hp_geod : p.IsGeodesic := by
        rw [Walk.isGeodesic_iff, dist_lucasCube, dist_hypercubeGraph]
        have hpart : (Finset.univ.filter fun k : Fin n ↦ x.1 k ≠ y.1 k) =
            {idx0, idx1, i, idxLast} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, x, x₀, y]
          by_cases hk0 : k = idx0
          · subst hk0; simp [hu0f, h01, h0L]
          · by_cases hk1 : k = idx1
            · subst hk1
              simp [hv1t, huv_other idx1 hi1_ne.symm, h01.symm, hi1_ne.symm, h1L]
            · by_cases hki : k = i
              · subst hki; simp [hvi, hui, hi0, hi1_ne, hiL]
              · by_cases hkL : k = idxLast
                · subst hkL; simp [hvLf, h0L.symm, h1L.symm, hiL.symm]
                · simp [hk0, hk1, hki, hkL, huv_other k hki]
        have hdisj1 : Disjoint ({idx0} : Finset (Fin n)) {idx1, i, idxLast} := by
          simp [h01, hi0.symm, h0L]
        have hdisj2 : Disjoint ({idx1} : Finset (Fin n)) {i, idxLast} := by
          simp [hi1_ne.symm, h1L]
        rw [hammingDist, hpart, ← Finset.singleton_union, Finset.card_union_of_disjoint hdisj1,
          Finset.card_singleton, ← Finset.singleton_union, Finset.card_union_of_disjoint hdisj2,
          Finset.card_singleton, Finset.card_pair hiL]
        simp [p]
      refine ⟨x, y, p, s(x, x₀), s(u, y), hp_geod,
        mem_coordEdgeSet.mpr ⟨hadj_xx0, by
          simp [x, x₀, idx0, Function.update_of_ne h01, hv0f]⟩,
        mem_coordEdgeSet.mpr ⟨hadj_uy, by simp [y, idxLast, huLf]⟩, ?_, ?_, ?_⟩
      · simp [p]
      · simp [p, Sym2.eq_swap]
      · simp [p]

/-- For every $n \ge 4$, $\Theta_0(\Lambda_n) \cup \Theta_{n-1}(\Lambda_n)$ (in $0$-based
indexing, i.e., the first and last coordinate $\Theta$-classes) is a maximal edge general
position set of $\Lambda_n$. -/
theorem isMaximalEdgeGeneralPositionSet_lucasCube_endpoints {n : ℕ} (hn : 4 ≤ n) :
    IsMaximalEdgeGeneralPositionSet (lucasCube n)
      (coordThetaClass (lucasCube n) Subtype.val ⟨0, by omega⟩ ∪
        coordThetaClass (lucasCube n) Subtype.val ⟨n - 1, by omega⟩) := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idxLast : Fin n := ⟨n - 1, by omega⟩
  refine isMaximalEdgeGeneralPositionSet_iff.mpr
    ⟨isEdgeGeneralPositionSet_coordThetaClass_union
      (isIsometricEmbedding_lucasCube n) idx0 idxLast, ?_⟩
  intro e he henot hEGP
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet, lucasCube_adj, hypercubeGraph_adj] at he
    obtain ⟨i, hai_bi, ha_other⟩ := he
    have hadj_ab : (lucasCube n).Adj a b := by
      rw [lucasCube_adj, hypercubeGraph_adj]; exact ⟨i, hai_bi, ha_other⟩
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
    have hdisj_classes := pairwiseDisjoint_coordEdgeSet (G := lucasCube n) (f := Subtype.val)
      (fun hadj ↦ by
        obtain ⟨k, hk1, hk2⟩ := hypercubeGraph_adj.mp (lucasCube_adj.mp hadj)
        exact ⟨k, hk1, fun j hj ↦ by_contra fun hne ↦ hj (hk2 j hne)⟩)
    suffices hdir : ∀ (u v : LucasVert n),
        (lucasCube n).Adj u v → u.1 i = false → v.1 i = true →
        (∀ k : Fin n, k ≠ i → u.1 k = v.1 k) →
        s(u, v) ∈ insert s(a, b)
          (coordThetaClass (lucasCube n) Subtype.val idx0 ∪
            coordThetaClass (lucasCube n) Subtype.val idxLast) → False by
      cases ha_i : a.1 i <;> cases hb_i : b.1 i
      · exact hai_bi (ha_i.trans hb_i.symm)
      · exact hdir a b hadj_ab ha_i hb_i ha_other (Set.mem_insert _ _)
      · refine hdir b a hadj_ab.symm hb_i ha_i (fun k hk ↦ (ha_other k hk).symm) ?_
        rw [Sym2.eq_swap]; exact Set.mem_insert _ _
      · exact hai_bi (ha_i.trans hb_i.symm)
    intro u v huv hui hvi huv_other huv_mem
    have huv_class : s(u, v) ∈ coordThetaClass (lucasCube n) Subtype.val i :=
      mem_coordEdgeSet.mpr ⟨huv, by simp [hui, hvi]⟩
    have hconclude : ∀ {w₁ w₂ : LucasVert n} (p : (lucasCube n).Walk w₁ w₂)
        (e₀ en : Sym2 (LucasVert n)),
        p.IsGeodesic →
        e₀ ∈ coordThetaClass (lucasCube n) Subtype.val idx0 →
        en ∈ coordThetaClass (lucasCube n) Subtype.val idxLast →
        e₀ ∈ p.edgeSet → s(u, v) ∈ p.edgeSet → en ∈ p.edgeSet → False := by
      intro w₁ w₂ p e₀ en hp he₀ hen hp₀ hpuv hpn
      rcases hEGP.eq_or_eq_of_mem_geodesic hp (Set.mem_insert_of_mem _ (Or.inl he₀))
          huv_mem (Set.mem_insert_of_mem _ (Or.inr hen)) hp₀ hpuv hpn with
        h1 | h2 | h3
      · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ idx0) (Set.mem_univ i) hi0.symm)
          he₀ (h1 ▸ huv_class)
      · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ idx0) (Set.mem_univ idxLast)
          (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega))
          he₀ (h2 ▸ hen)
      · exact Set.disjoint_left.mp (hdisj_classes (Set.mem_univ i) (Set.mem_univ idxLast) hiL)
          huv_class (h3 ▸ hen)
    by_cases hi_prev : i.val + 2 < n
    · by_cases hu0 : u.1 idx0 = true
      · have huLf : u.1 idxLast = false := by
          cases hL : u.1 idxLast
          · rfl
          · exact False.elim ((isLucasString_iff.mp u.2).2 ⟨by omega, hu0, hL⟩)
        have hv0t : v.1 idx0 = true := (huv_other idx0 hi0.symm).symm.trans hu0
        have hvLf : v.1 idxLast = false := (huv_other idxLast hiL.symm).symm.trans huLf
        have hluc0 : IsLucasString (Function.update v.1 idx0 false) := v.2.update_false idx0
        let x : LucasVert n := ⟨Function.update v.1 idx0 false, hluc0⟩
        have hadj_vx : (lucasCube n).Adj v x :=
          lucas_adj_of_update v idx0 false hluc0 (by simp [hv0t])
        have hx0f : x.1 idx0 = false := by simp [x]
        have hxLf : x.1 idxLast = false := by
          have h0L : idxLast ≠ idx0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
          simp [x, Function.update_of_ne h0L, hvLf]
        have hxi : x.1 i = true := by
          simp [x, Function.update_of_ne hi0, hvi]
        obtain ⟨y, pR, ⟨en, hen, hpRn⟩, hy_left, hlenR⟩ :=
          exists_right_suffix_lucas hn hi1 hi_prev x hx0f hxLf hxi
        let p : (lucasCube n).Walk u y :=
          (Walk.cons huv (Walk.cons hadj_vx Walk.nil)).append pR
        have hp_geod : p.IsGeodesic := by
          rw [Walk.isGeodesic_iff, dist_lucasCube, dist_hypercubeGraph]
          have hpart : (Finset.univ.filter fun k : Fin n ↦ u.1 k ≠ y.1 k) =
              {idx0, i} ∪ (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ x.1 k ≠ y.1 k) := by
            ext k
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            by_cases hk0 : k.val = 0
            · have hk0' : k = idx0 := Fin.ext hk0
              rw [hk0']
              have hy0 : y.1 idx0 = x.1 idx0 := hy_left idx0 (by dsimp [idx0]; omega)
              simp [hy0, hx0f, hu0]
            · by_cases hki : k.val = i.val
              · have hki' : k = i := Fin.ext hki
                rw [hki']
                have hyi : y.1 i = x.1 i := hy_left i le_rfl
                simp [hyi, hxi, hui]
              · have hk0' : k ≠ idx0 := fun h ↦ hk0 (congrArg Fin.val h)
                have hki' : k ≠ i := fun h ↦ hki (congrArg Fin.val h)
                by_cases hk_lt : k.val < i.val
                · have hyk : y.1 k = x.1 k := hy_left k (by omega)
                  have hxk : x.1 k = u.1 k := by
                    simp [x, Function.update_of_ne hk0', (huv_other k hki').symm]
                  simp [hyk, hxk, hk0', hki']
                · have hk_gt : i.val < k.val := by omega
                  have hxk : x.1 k = u.1 k := by
                    simp [x, Function.update_of_ne hk0', (huv_other k hki').symm]
                  rw [hxk]
                  constructor
                  · intro h; exact Or.inr ⟨hk_gt, h⟩
                  · rintro ((rfl | rfl) | ⟨_, h⟩)
                    · exact False.elim (hk0' rfl)
                    · exact False.elim (hki' rfl)
                    · exact h
          have hdisj : Disjoint ({idx0, i} : Finset (Fin n))
              (Finset.univ.filter fun k : Fin n ↦ i.val < k.val ∧ x.1 k ≠ y.1 k) := by
            rw [Finset.disjoint_left]
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
              true_and] at hk ⊢
            rcases hk with rfl | rfl
            · dsimp [idx0]; omega
            · omega
          rw [hammingDist, hpart, Finset.card_union_of_disjoint hdisj,
            Finset.card_pair hi0.symm, hlenR]
          simp [p]
          omega
        refine hconclude p s(v, x) en hp_geod
          (mem_coordEdgeSet.mpr ⟨hadj_vx, by simp [x, hv0t]⟩) hen ?_ ?_ ?_
        · dsimp only [p]
          rw [Walk.edgeSet_append, Walk.edgeSet_cons, Walk.edgeSet_cons]
          exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · dsimp only [p]
          rw [Walk.edgeSet_append, Walk.edgeSet_cons]
          exact Or.inl (Set.mem_insert _ _)
        · dsimp only [p]
          rw [Walk.edgeSet_append]
          exact Or.inr hpRn
      · have hu0f : u.1 idx0 = false := Bool.eq_false_iff.mpr hu0
        have hv0f : v.1 idx0 = false := (huv_other idx0 hi0.symm).symm.trans hu0f
        by_cases huL : u.1 idxLast = true
        · have hlucL : IsLucasString (Function.update u.1 idxLast false) := u.2.update_false idxLast
          let w : LucasVert n := ⟨Function.update u.1 idxLast false, hlucL⟩
          have hadj_wu : (lucasCube n).Adj w u :=
            (lucas_adj_of_update u idxLast false hlucL (by simp [huL])).symm
          have hw0f : w.1 idx0 = false := by
            have h0L : idx0 ≠ idxLast := fun h ↦ by
              have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
            simp [w, Function.update_of_ne h0L, hu0f]
          have hwLf : w.1 idxLast = false := by simp [w]
          have hwi : w.1 i = false := by
            simp [w, Function.update_of_ne hiL, hui]
          obtain ⟨x, pL, ⟨e₀, he₀, hpL₀⟩, hx_right, hlenL⟩ :=
            exists_left_prefix_lucas hn hi1 w hw0f hwLf hwi
          let p : (lucasCube n).Walk x v :=
            pL.append (Walk.cons hadj_wu (Walk.cons huv Walk.nil))
          have hp_geod : p.IsGeodesic := by
            rw [Walk.isGeodesic_iff, dist_lucasCube, dist_hypercubeGraph]
            have hpart : (Finset.univ.filter fun k : Fin n ↦ x.1 k ≠ v.1 k) =
                {i, idxLast} ∪
                  (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ w.1 k) := by
              ext k
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton]
              by_cases hkL : k.val = n - 1
              · have hkL' : k = idxLast := Fin.ext hkL
                rw [hkL']
                have hxL : x.1 idxLast = w.1 idxLast := hx_right idxLast (by dsimp [idxLast]; omega)
                have hvLt : v.1 idxLast = true := (huv_other idxLast hiL.symm).symm.trans huL
                simp [hxL, hwLf, hvLt]
              · by_cases hki : k.val = i.val
                · have hki' : k = i := Fin.ext hki
                  rw [hki']
                  have hxi : x.1 i = w.1 i := hx_right i le_rfl
                  simp [hxi, hwi, hvi]
                · have hkL' : k ≠ idxLast := fun h ↦ hkL (congrArg Fin.val h)
                  have hki' : k ≠ i := fun h ↦ hki (congrArg Fin.val h)
                  by_cases hk_gt : i.val < k.val
                  · have hxk : x.1 k = w.1 k := hx_right k (by omega)
                    have hwk : w.1 k = v.1 k := by
                      simp [w, Function.update_of_ne hkL', huv_other k hki']
                    simp [hxk, hwk, hkL', hki']
                  · have hk_lt : k.val < i.val := by omega
                    have hwk : w.1 k = v.1 k := by
                      simp [w, Function.update_of_ne hkL', huv_other k hki']
                    rw [hwk]
                    constructor
                    · intro h; exact Or.inr ⟨hk_lt, h⟩
                    · rintro ((rfl | rfl) | ⟨_, h⟩)
                      · exact False.elim (hki' rfl)
                      · exact False.elim (hkL' rfl)
                      · exact h
            have hdisj : Disjoint ({i, idxLast} : Finset (Fin n))
                (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x.1 k ≠ w.1 k) := by
              rw [Finset.disjoint_left]
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
                Finset.mem_univ, true_and] at hk ⊢
              rcases hk with rfl | rfl
              · omega
              · dsimp [idxLast]; omega
            rw [hammingDist, hpart, Finset.card_union_of_disjoint hdisj,
              Finset.card_pair hiL, hlenL]
            simp [p, Walk.length_append]
            omega
          refine hconclude p e₀ s(w, u) hp_geod he₀
            (mem_coordEdgeSet.mpr ⟨hadj_wu, by simp [w, huL]⟩) ?_ ?_ ?_
          · dsimp only [p]
            rw [Walk.edgeSet_append]
            exact Or.inl hpL₀
          · dsimp only [p]
            rw [Walk.edgeSet_append, Walk.edgeSet_cons, Walk.edgeSet_cons]
            exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · dsimp only [p]
            rw [Walk.edgeSet_append, Walk.edgeSet_cons]
            exact Or.inr (Set.mem_insert _ _)
        · have huLf : u.1 idxLast = false := Bool.eq_false_iff.mpr huL
          have hvLf : v.1 idxLast = false := (huv_other idxLast hiL.symm).symm.trans huLf
          obtain ⟨x, pL, ⟨e₀, he₀, hpL₀⟩, hx_right, hlenL⟩ :=
            exists_left_prefix_lucas hn hi1 u hu0f huLf hui
          obtain ⟨y, pR, ⟨en, hen, hpRn⟩, hy_left, hlenR⟩ :=
            exists_right_suffix_lucas hn hi1 hi_prev v hv0f hvLf hvi
          let p : (lucasCube n).Walk x y :=
            (pL.append (Walk.cons huv Walk.nil)).append pR
          have hp_geod : p.IsGeodesic := by
            rw [Walk.isGeodesic_iff, dist_lucasCube, dist_hypercubeGraph]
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
          refine hconclude p e₀ en hp_geod he₀ hen ?_ ?_ ?_
          · dsimp only [p]
            rw [Walk.edgeSet_append, Walk.edgeSet_append]
            exact Or.inl (Or.inl hpL₀)
          · dsimp only [p]
            rw [Walk.edgeSet_append, Walk.edgeSet_append, Walk.edgeSet_cons]
            exact Or.inl (Or.inr (Set.mem_insert _ _))
          · dsimp only [p]
            rw [Walk.edgeSet_append]
            exact Or.inr hpRn
    · have hi_eq : i.val = n - 2 := by omega
      have hvLf : v.1 idxLast = false := by
        cases hL : v.1 idxLast
        · rfl
        · have heq : (⟨i.val + 1, hi2⟩ : Fin n) = idxLast := Fin.ext (by dsimp [idxLast]; omega)
          exact False.elim
            (isFibonacciString_iff.mp v.2.isFibonacciString i hi2 ⟨hvi, by rw [heq]; exact hL⟩)
      have huLf : u.1 idxLast = false := (huv_other idxLast hiL.symm).trans hvLf
      obtain ⟨w₁, w₂, p, e₀, en, hp_geod, he₀, hen, hp₀, hpuv, hpn⟩ :=
        exists_geod_idxPrev hn hi_eq huv hui hvi huv_other huLf
      exact hconclude p e₀ en hp_geod he₀ hen hp₀ hpuv hpn

/-- For every $n \ge 4$, $\mathrm{gp}_e(\Lambda_n) \ge 2 F_{n-1}$. -/
theorem two_mul_fib_pred_le_edgeGeneralPositionNum_lucasCube {n : ℕ} (hn : 4 ≤ n) :
    2 * Nat.fib (n - 1) ≤ edgeGeneralPositionNum (lucasCube n) := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idxLast : Fin n := ⟨n - 1, by omega⟩
  have hdisj : Disjoint
      (coordThetaClass (lucasCube n) Subtype.val idx0)
      (coordThetaClass (lucasCube n) Subtype.val idxLast) := by
    have hpw := pairwiseDisjoint_coordEdgeSet (G := lucasCube n) (f := Subtype.val)
      (fun hadj ↦ by
        obtain ⟨k, hk1, hk2⟩ := hypercubeGraph_adj.mp (lucasCube_adj.mp hadj)
        exact ⟨k, hk1, fun j hj ↦ by_contra fun hne ↦ hj (hk2 j hne)⟩)
    exact hpw (Set.mem_univ idx0) (Set.mem_univ idxLast)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega)
  have hcard : (coordThetaClass (lucasCube n) Subtype.val idx0 ∪
      coordThetaClass (lucasCube n) Subtype.val idxLast).ncard = 2 * Nat.fib (n - 1) := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_coordThetaClass_lucasCube (by omega), ncard_coordThetaClass_lucasCube (by omega)]
    omega
  calc 2 * Nat.fib (n - 1)
      = (coordThetaClass (lucasCube n) Subtype.val idx0 ∪
          coordThetaClass (lucasCube n) Subtype.val idxLast).ncard := hcard.symm
    _ ≤ edgeGeneralPositionNum (lucasCube n) :=
        IsEdgeGeneralPositionSet.ncard_le_edgeGeneralPositionNum
          (isMaximalEdgeGeneralPositionSet_lucasCube_endpoints hn).isEdgeGeneralPositionSet

end MaximalThetaEndpoints

end

end Papers.arxiv_2304_10114
