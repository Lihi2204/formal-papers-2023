module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Weighted Perfect Matching: Definitions, Algorithm, and Duality

Core definitions, flat executable primal-dual blossom algorithm, and LP weak-duality /
complementary-slackness optimality certificate for minimum-weight perfect matching on the
complete graph `K_{2m}` with symmetric integer edge costs (`Edmonds 1965`).

This serves as the polynomial-time optimization engine for **Lemma (`lem:SEdgeCover`)**
(`main.tex:198-201`) and **Lemma (`lem:degree12edgecover`)** (`main.tex:243-246`).

## Main definitions

* `Papers.arxiv_2311_17010.IsMatching`, `IsPerfectMatching`, `doubleMatchingCost`:
  matchings, perfect matchings, and doubled total cost on `0, …, n - 1`.
* `Papers.arxiv_2311_17010.Blossom`, `EdmondsState`: flat append-only laminar blossom
  representation and primal-dual alternating-forest state.
* `Papers.arxiv_2311_17010.edmondsSolveEven`, `edmondsMinWeightPerfectMatching`: executable
  primal-dual minimum-weight perfect matching solver on `K_{2m}` with arbitrary integer costs.

## Main results

* `Papers.arxiv_2311_17010.doubleMatchingCost_ge_dual`: weak duality for the odd-set matching
  LP (`∑ u, c u (mate u) ≥ 2 * ∑ u, y u - ∑ B active, (|B| - 1) * z_B`).
* `Papers.arxiv_2311_17010.isMinWeightPerfectMatching_of_complementary_slackness`:
  complementary slackness implies global minimum weight over all perfect matchings.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Matchings and Doubled Cost -/

/-- A matching on vertices `0, …, n - 1` represented by its symmetric mate table `mate`. -/
@[expose] def IsMatching (n : ℕ) (mate : List (Option ℕ)) : Prop :=
  mate.length = n ∧
    ∀ u < n, ∀ v : ℕ, mate.getD u none = some v →
      v < n ∧ v ≠ u ∧ mate.getD v none = some u

/-- A perfect matching on `0, …, n - 1`: a matching in which every vertex `< n` is matched. -/
@[expose] def IsPerfectMatching (n : ℕ) (mate : List (Option ℕ)) : Prop :=
  IsMatching n mate ∧ ∀ u < n, (mate.getD u none).isSome

/-- Doubled total cost `∑_{u < n} c u (mate[u])` of a matching `mate` under cost matrix `c`.
For symmetric `c`, this equals twice the sum of edge costs of `mate`. -/
@[expose] def doubleMatchingCost (n : ℕ) (c : ℕ → ℕ → ℤ) (mate : List (Option ℕ)) : ℤ :=
  ((List.range n).map fun u =>
    match mate.getD u none with
    | some v => c u v
    | none => 0).sum

/-- Total edge cost of a matching `mate` under symmetric cost `c` (counting each undirected edge
`u < v` once). -/
@[expose] def matchingCost (n : ℕ) (c : ℕ → ℕ → ℤ) (mate : List (Option ℕ)) : ℤ :=
  ((List.range n).map fun u =>
    match mate.getD u none with
    | some v => if u < v then c u v else 0
    | none => 0).sum

private lemma list_sum_range_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ u ∈ Finset.range n, f u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- For symmetric costs `c`, `doubleMatchingCost` equals `2 * matchingCost`. -/
theorem doubleMatchingCost_eq_two_mul_matchingCost {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hsym : ∀ u < n, ∀ v < n, c u v = c v u) {mate : List (Option ℕ)}
    (hm : IsMatching n mate) :
    doubleMatchingCost n c mate = 2 * matchingCost n c mate := by
  simp only [doubleMatchingCost, matchingCost, list_sum_range_eq_finset_sum]
  have hsplit : ∀ u ∈ Finset.range n,
      (match mate.getD u none with | some v => c u v | none => 0) =
      (match mate.getD u none with | some v => if u < v then c u v else 0 | none => 0) +
      (match mate.getD u none with | some v => if v < u then c u v else 0 | none => 0) := by
    intro u hu
    have hun : u < n := Finset.mem_range.mp hu
    cases hmu : mate.getD u none with
    | none => simp
    | some v =>
      have hne : v ≠ u := (hm.2 u hun v hmu).2.1
      dsimp only
      split_ifs <;> omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hgt_eq :
      (∑ u ∈ Finset.range n,
        match mate.getD u none with | some v => if v < u then c u v else 0 | none => 0) =
      (∑ u ∈ Finset.range n,
        match mate.getD u none with | some v => if u < v then c u v else 0 | none => 0) := by
    refine Finset.sum_bij
      (fun u hu => match mate.getD u none with | some v => v | none => u) ?_ ?_ ?_ ?_
    · intro u hu
      have hun : u < n := Finset.mem_range.mp hu
      cases hmu : mate.getD u none with
      | none => exact hu
      | some v => exact Finset.mem_range.mpr (hm.2 u hun v hmu).1
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1n : u₁ < n := Finset.mem_range.mp hu₁
      have h2n : u₂ < n := Finset.mem_range.mp hu₂
      cases hm1 : mate.getD u₁ none with
      | none =>
        cases hm2 : mate.getD u₂ none with
        | none => simpa only [hm1, hm2] using heq
        | some v₂ =>
          simp only [hm1, hm2] at heq
          have hv2 := hm.2 u₂ h2n v₂ hm2
          rw [← heq] at hv2
          rw [hm1] at hv2
          cases hv2.2.2
      | some v₁ =>
        cases hm2 : mate.getD u₂ none with
        | none =>
          simp only [hm1, hm2] at heq
          have hv1 := hm.2 u₁ h1n v₁ hm1
          rw [heq] at hv1
          rw [hm2] at hv1
          cases hv1.2.2
        | some v₂ =>
          simp only [hm1, hm2] at heq
          have hv1 := (hm.2 u₁ h1n v₁ hm1).2.2
          have hv2 := (hm.2 u₂ h2n v₂ hm2).2.2
          rw [heq] at hv1
          exact Option.some.inj (hv1.symm.trans hv2)
    · intro w hw
      have hwn : w < n := Finset.mem_range.mp hw
      cases hmw : mate.getD w none with
      | none => exact ⟨w, hw, by rw [hmw]⟩
      | some u =>
        have hu := hm.2 w hwn u hmw
        exact ⟨u, Finset.mem_range.mpr hu.1, by rw [hu.2.2]⟩
    · intro u hu
      have hun : u < n := Finset.mem_range.mp hu
      cases hmu : mate.getD u none with
      | none => rw [hmu]
      | some v =>
        have hv := hm.2 u hun v hmu
        dsimp only
        rw [hv.2.2]
        dsimp only
        rw [hsym u hun v hv.1]
  rw [hgt_eq, two_mul]

/-- Shifting a cost matrix by an additive constant shifts every perfect matching's doubled cost by
`n * d`. -/
theorem doubleMatchingCost_shift {n : ℕ} (c : ℕ → ℕ → ℤ) (a b : ℤ) {mate : List (Option ℕ)}
    (hpm : IsPerfectMatching n mate) :
    doubleMatchingCost n (fun u v => a * c u v + b) mate =
      a * doubleMatchingCost n c mate + (n : ℤ) * b := by
  simp only [doubleMatchingCost, list_sum_range_eq_finset_sum]
  have hterm : ∀ u ∈ Finset.range n,
      (match mate.getD u none with | some v => a * c u v + b | none => 0) =
      a * (match mate.getD u none with | some v => c u v | none => 0) + b := by
    intro u hu
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u (Finset.mem_range.mp hu))
    rw [hv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Blossoms, Dual Feasibility, Weak Duality, and Complementary Slackness -/

/-- A non-trivial odd blossom in Edmonds' weighted matching algorithm. Blossom `blossoms[i]` has
ID `n + i` (while `0, …, n - 1` represent singleton vertex blossoms). -/
@[ext]
structure Blossom where
  /-- Odd-length cycle `[b₀, b₁, …, b_{2k}]` (`2k + 1 ≥ 3`) of sub-blossom IDs (`< id`), with
  `b₀` the base sub-blossom. -/
  subs : List ℕ
  /-- Cycle edges `edges[j] = (u_j, v_j)` with `u_j ∈ verts(subs[j])` and
  `v_j ∈ verts(subs[(j + 1) % subs.length])`. -/
  edges : List (ℕ × ℕ)
  /-- Cached duplicate-free list of original vertices `< n` in this blossom. -/
  verts : List ℕ
  /-- Nonnegative even dual variable `z_B ≥ 0`. -/
  dual : ℤ
  /-- Whether this blossom is currently active in the laminar family. -/
  active : Bool
  deriving Repr, DecidableEq

/-- Default inactive dummy blossom used as `List.getD` fallback. -/
@[expose] def defaultBlossom : Blossom :=
  { subs := [], edges := [], verts := [], dual := 0, active := false }

/-- Sum of dual variables `z_B` over active blossoms containing both `u` and `v`. -/
@[expose] def blossomDualSum (blossoms : List Blossom) (u v : ℕ) : ℤ :=
  (blossoms.map fun B =>
    if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum

/-- Reduced cost (slack) `c u v - y u - y v + ∑_{B active : u, v ∈ B} z_B`. -/
@[expose] def reducedCost (c : ℕ → ℕ → ℤ) (y : List ℤ) (blossoms : List Blossom)
    (u v : ℕ) : ℤ :=
  c u v - y.getD u 0 - y.getD v 0 + blossomDualSum blossoms u v

/-- Dual feasibility for `(y, blossoms)` on `K_n`: every non-loop edge has nonnegative reduced
cost, and every active blossom has odd cardinality `≥ 3`, duplicate-free vertex list, and
nonnegative dual variable `z_B ≥ 0`. -/
@[expose] def IsDualFeasible (n : ℕ) (c : ℕ → ℕ → ℤ)
    (y : List ℤ) (blossoms : List Blossom) : Prop :=
  y.length = n ∧
  (∀ u < n, ∀ v < n, u ≠ v → 0 ≤ reducedCost c y blossoms u v) ∧
  (∀ B ∈ blossoms, B.active = true →
    B.verts.Nodup ∧ (∀ x ∈ B.verts, x < n) ∧ Odd B.verts.length ∧ 0 ≤ B.dual)

/-- Doubled dual objective `2 * ∑_{u < n} y[u] - ∑_{B active} (|B| - 1) * z_B`. -/
@[expose] def doubleDualObj (n : ℕ) (y : List ℤ) (blossoms : List Blossom) : ℤ :=
  2 * ((List.range n).map fun u => y.getD u 0).sum -
    (blossoms.map fun B => if B.active then ((B.verts.length - 1 : ℕ) : ℤ) * B.dual else 0).sum

private lemma count_matched_in_blossom_le {n : ℕ} {mate : List (Option ℕ)}
    (hm : IsMatching n mate) {verts : List ℕ} (hnd : verts.Nodup)
    (hodd : Odd verts.length) :
    ((List.range n).filter fun u =>
      match mate.getD u none with
      | some v => verts.contains u && verts.contains v
      | none => false).length ≤ verts.length - 1 := by
  classical
  set S : Finset ℕ := (Finset.range n).filter fun u =>
    match mate.getD u none with
    | some v => u ∈ verts ∧ v ∈ verts
    | none => false
  have hlen_eq :
      ((List.range n).filter fun u =>
        match mate.getD u none with
        | some v => verts.contains u && verts.contains v
        | none => false).length = S.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext u
    simp only [S, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_range]
    cases mate.getD u none <;> simp
  rw [hlen_eq]
  have hsub : S ⊆ verts.toFinset := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_range] at hu
    cases hmu : mate.getD u none with
    | none =>
      rw [hmu] at hu
      simp at hu
    | some v =>
      rw [hmu] at hu
      exact List.mem_toFinset.mpr hu.2.1
  have hle : S.card ≤ verts.length := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd] at this
  -- `mate` is a fixed-point-free involution on `S`, hence `S.card` is even.
  have heven : Even S.card := by
    let f : ℕ → ℕ := fun u => match mate.getD u none with | some v => v | none => u
    have hinv : ∀ u ∈ S, f (f u) = u ∧ f u ∈ S ∧ f u ≠ u := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_range] at hu
      cases hmu : mate.getD u none with
      | none =>
        rw [hmu] at hu
        simp at hu
      | some v =>
        rw [hmu] at hu
        have hv := hm.2 u hu.1 v hmu
        have hfu : f u = v := by dsimp [f]; rw [hmu]
        have hffu : f (f u) = u := by rw [hfu]; dsimp [f]; rw [hv.2.2]
        refine ⟨hffu, ?_, by rw [hfu]; exact hv.2.1⟩
        rw [hfu]
        simp only [S, Finset.mem_filter, Finset.mem_range, hv.1, true_and]
        rw [hv.2.2]
        exact ⟨hu.2.2, hu.2.1⟩
    let S_lt := S.filter fun u => u < f u
    let S_gt := S.filter fun u => f u < u
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
      omega
    have hunion : S_lt ∪ S_gt = S := by
      ext u
      simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        have hne := (hinv u hu).2.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hu, hlt⟩
        · exact Or.inl ⟨hu, hgt⟩
    have hcard_eq : S_lt.card = S_gt.card := by
      refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
      · intro u hu
        simp only [S_lt, S_gt, Finset.mem_filter] at hu ⊢
        have hi := hinv u hu.1
        exact ⟨hi.2.1, hi.1.symm ▸ hu.2⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (hinv u₁ (Finset.mem_filter.mp hu₁).1).1
        have h2 := (hinv u₂ (Finset.mem_filter.mp hu₂).1).1
        rw [← h1, ← h2, heq]
      · intro v hv
        simp only [S_gt, Finset.mem_filter] at hv
        have hi := hinv v hv.1
        refine ⟨f v, Finset.mem_filter.mpr ⟨hi.2.1, hi.1.symm ▸ hv.2⟩, hi.1⟩
    refine ⟨S_lt.card, ?_⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]
  rcases hodd with ⟨k, hk⟩
  rcases heven with ⟨j, hj⟩
  omega

private lemma sum_blossomDualSum_over_matching {n : ℕ} (blossoms : List Blossom)
    (mate : List (Option ℕ)) :
    ((List.range n).map fun u =>
      match mate.getD u none with
      | some v => blossomDualSum blossoms u v
      | none => 0).sum =
    (blossoms.map fun B =>
      if B.active then
        (((List.range n).filter fun u =>
          match mate.getD u none with
          | some v => B.verts.contains u && B.verts.contains v
          | none => false).length : ℤ) * B.dual
      else 0).sum := by
  induction blossoms with
  | nil =>
    have hzero : (fun u => match mate.getD u none with
        | some v => blossomDualSum [] u v | none => (0 : ℤ)) = fun _ => 0 := by
      funext u
      cases mate.getD u none <;> rfl
    rw [hzero]
    simp
  | cons B rest ih =>
    have hsplit : ∀ u : ℕ,
        (match mate.getD u none with
        | some v => blossomDualSum (B :: rest) u v
        | none => 0) =
        (match mate.getD u none with
        | some v => if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0
        | none => 0) +
        (match mate.getD u none with
        | some v => blossomDualSum rest u v
        | none => 0) := by
      intro u
      cases mate.getD u none <;> simp [blossomDualSum]
    simp only [List.map_cons, List.sum_cons, ← ih]
    rw [list_sum_range_eq_finset_sum, list_sum_range_eq_finset_sum,
      Finset.sum_congr rfl fun u _ => hsplit u, Finset.sum_add_distrib]
    congr 1
    rw [← list_sum_range_eq_finset_sum]
    cases hact : B.active with
    | false =>
      have hz : (fun u => match mate.getD u none with
          | some v => if (false && B.verts.contains u && B.verts.contains v) = true
              then B.dual else 0
          | none => (0 : ℤ)) = fun _ => 0 := by
        funext u
        cases mate.getD u none <;> simp
      rw [hz]
      simp
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      have haux : ∀ L : List ℕ,
          (L.map fun u =>
            match mate.getD u none with
            | some v => if B.verts.contains u && B.verts.contains v then B.dual else 0
            | none => 0).sum =
          ((L.filter fun u =>
            match mate.getD u none with
            | some v => B.verts.contains u && B.verts.contains v
            | none => false).length : ℤ) * B.dual := by
        intro L
        induction L with
        | nil => simp
        | cons a L ihL =>
          rw [List.map_cons, List.sum_cons, List.filter_cons]
          cases hma : mate.getD a none with
          | none =>
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ihL]
          | some v =>
            dsimp only
            by_cases hc : (B.verts.contains a && B.verts.contains v) = true
            · simp only [hc, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
                one_mul, ihL]
              ring
            · split_ifs
              rw [zero_add, ihL]
      exact haux (List.range n)

/-- **Weak Duality** for Edmonds' odd-set matching LP: for any dual-feasible `(y, blossoms)` and
any perfect matching `mate` on `K_n`, `doubleMatchingCost n c mate ≥ doubleDualObj n y blossoms`. -/
theorem doubleMatchingCost_ge_dual {n : ℕ} {c : ℕ → ℕ → ℤ} {y : List ℤ}
    {blossoms : List Blossom} (hfeas : IsDualFeasible n c y blossoms)
    {mate : List (Option ℕ)} (hpm : IsPerfectMatching n mate) :
    doubleDualObj n y blossoms ≤ doubleMatchingCost n c mate := by
  have hsum_nonneg :
      0 ≤ ((List.range n).map fun u =>
        match mate.getD u none with
        | some v => reducedCost c y blossoms u v
        | none => 0).sum := by
    rw [list_sum_range_eq_finset_sum]
    apply Finset.sum_nonneg
    intro u hu
    have hun : u < n := Finset.mem_range.mp hu
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u hun)
    have hvm := hpm.1.2 u hun v hv
    simp only [hv]
    exact hfeas.2.1 u hun v hvm.1 hvm.2.1.symm
  have hy_mate :
      ((List.range n).map fun u =>
        match mate.getD u none with | some v => y.getD v 0 | none => 0).sum =
      ((List.range n).map fun u => y.getD u 0).sum := by
    simp only [list_sum_range_eq_finset_sum]
    refine Finset.sum_bij (fun u _ => match mate.getD u none with | some v => v | none => u)
      ?_ ?_ ?_ ?_
    · intro u hu
      have hun := Finset.mem_range.mp hu
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u hun)
      simp only [hv]
      exact Finset.mem_range.mpr (hpm.1.2 u hun v hv).1
    · intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp (hpm.2 u₁ (Finset.mem_range.mp hu₁))
      obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (hpm.2 u₂ (Finset.mem_range.mp hu₂))
      simp only [hv₁, hv₂] at heq
      have h1 := (hpm.1.2 u₁ (Finset.mem_range.mp hu₁) v₁ hv₁).2.2
      have h2 := (hpm.1.2 u₂ (Finset.mem_range.mp hu₂) v₂ hv₂).2.2
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · intro w hw
      have hwn := Finset.mem_range.mp hw
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hpm.2 w hwn)
      have hum := hpm.1.2 w hwn u hu
      exact ⟨u, Finset.mem_range.mpr hum.1, by rw [hum.2.2]⟩
    · intro u hu
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u (Finset.mem_range.mp hu))
      rw [hv]
  have hy_self :
      ((List.range n).map fun u =>
        match mate.getD u none with | some _ => y.getD u 0 | none => 0).sum =
      ((List.range n).map fun u => y.getD u 0).sum := by
    simp only [list_sum_range_eq_finset_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u (Finset.mem_range.mp hu))
    rw [hv]
  have hdecomp :
      ((List.range n).map fun u =>
        match mate.getD u none with
        | some v => reducedCost c y blossoms u v
        | none => 0).sum =
      doubleMatchingCost n c mate -
        2 * ((List.range n).map fun u => y.getD u 0).sum +
        ((List.range n).map fun u =>
          match mate.getD u none with
          | some v => blossomDualSum blossoms u v
          | none => 0).sum := by
    have h1 : ∀ u ∈ Finset.range n,
        (match mate.getD u none with | some v => reducedCost c y blossoms u v | none => 0) =
        (match mate.getD u none with | some v => c u v | none => 0) -
        (match mate.getD u none with | some _ => y.getD u 0 | none => 0) -
        (match mate.getD u none with | some v => y.getD v 0 | none => 0) +
        (match mate.getD u none with | some v => blossomDualSum blossoms u v | none => 0) := by
      intro u _
      cases mate.getD u none <;> simp [reducedCost]
    simp only [doubleMatchingCost, list_sum_range_eq_finset_sum] at hy_mate hy_self ⊢
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hy_self, hy_mate]
    ring
  have hbloss_le :
      ((List.range n).map fun u =>
        match mate.getD u none with
        | some v => blossomDualSum blossoms u v
        | none => 0).sum ≤
      (blossoms.map fun B =>
        if B.active then ((B.verts.length - 1 : ℕ) : ℤ) * B.dual else 0).sum := by
    rw [sum_blossomDualSum_over_matching]
    have haux : ∀ L : List Blossom,
        (∀ B ∈ L, B.active = true → B.verts.Nodup ∧ Odd B.verts.length ∧ 0 ≤ B.dual) →
        (L.map fun B =>
          if B.active then
            (((List.range n).filter fun u =>
              match mate.getD u none with
              | some v => B.verts.contains u && B.verts.contains v
              | none => false).length : ℤ) * B.dual
          else 0).sum ≤
        (L.map fun B => if B.active then ((B.verts.length - 1 : ℕ) : ℤ) * B.dual else 0).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons B L ih =>
        simp only [List.map_cons, List.sum_cons]
        have ih' := ih fun B' hB' => hL B' (List.mem_cons_of_mem B hB')
        cases hact : B.active with
        | false => simpa [hact] using ih'
        | true =>
          have ⟨hnd, hodd, hdual⟩ := hL B List.mem_cons_self hact
          have hcnt := count_matched_in_blossom_le hpm.1 hnd hodd
          have hmul : (((List.range n).filter fun u =>
              match mate.getD u none with
              | some v => B.verts.contains u && B.verts.contains v
              | none => false).length : ℤ) * B.dual ≤
              ((B.verts.length - 1 : ℕ) : ℤ) * B.dual :=
            mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcnt) hdual
          simp only [↓reduceIte]
          linarith
    exact haux blossoms fun B hB ha =>
      let ⟨h1, _, h3, h4⟩ := hfeas.2.2 B hB ha
      ⟨h1, h3, h4⟩
  rw [doubleDualObj]
  linarith

/-- **Complementary Slackness**: if `(y, blossoms)` is dual-feasible, `mate` is a perfect matching
whose matched edges all have zero reduced cost, and every active blossom `B` with `B.dual > 0`
has `|B| - 1` internal matched endpoints, then `mate` attains the global minimum weight among all
perfect matchings on `K_n`. -/
theorem isMinWeightPerfectMatching_of_complementary_slackness {n : ℕ} {c : ℕ → ℕ → ℤ}
    {y : List ℤ} {blossoms : List Blossom} (hfeas : IsDualFeasible n c y blossoms)
    {mate : List (Option ℕ)} (hpm : IsPerfectMatching n mate)
    (htight : ∀ u < n, ∀ v, mate.getD u none = some v → reducedCost c y blossoms u v = 0)
    (hfull : ∀ B ∈ blossoms, B.active = true → 0 < B.dual →
      ((List.range n).filter fun u =>
        match mate.getD u none with
        | some v => B.verts.contains u && B.verts.contains v
        | none => false).length = B.verts.length - 1) :
    ∀ mate', IsPerfectMatching n mate' →
      doubleMatchingCost n c mate ≤ doubleMatchingCost n c mate' := by
  have hcs_eq : doubleMatchingCost n c mate = doubleDualObj n y blossoms := by
    have hzero :
        ((List.range n).map fun u =>
          match mate.getD u none with
          | some v => reducedCost c y blossoms u v
          | none => 0).sum = 0 := by
      rw [list_sum_range_eq_finset_sum]
      apply Finset.sum_eq_zero
      intro u hu
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u (Finset.mem_range.mp hu))
      rw [hv]
      exact htight u (Finset.mem_range.mp hu) v hv
    have hy_mate :
        ((List.range n).map fun u =>
          match mate.getD u none with | some v => y.getD v 0 | none => 0).sum =
        ((List.range n).map fun u => y.getD u 0).sum := by
      simp only [list_sum_range_eq_finset_sum]
      refine Finset.sum_bij (fun u _ => match mate.getD u none with | some v => v | none => u)
        ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u (Finset.mem_range.mp hu))
        simp only [hv]
        exact Finset.mem_range.mpr (hpm.1.2 u (Finset.mem_range.mp hu) v hv).1
      · intro u₁ hu₁ u₂ hu₂ heq
        obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp (hpm.2 u₁ (Finset.mem_range.mp hu₁))
        obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (hpm.2 u₂ (Finset.mem_range.mp hu₂))
        simp only [hv₁, hv₂] at heq
        have h1 := (hpm.1.2 u₁ (Finset.mem_range.mp hu₁) v₁ hv₁).2.2
        have h2 := (hpm.1.2 u₂ (Finset.mem_range.mp hu₂) v₂ hv₂).2.2
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
      · intro w hw
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hpm.2 w (Finset.mem_range.mp hw))
        have hum := hpm.1.2 w (Finset.mem_range.mp hw) u hu
        exact ⟨u, Finset.mem_range.mpr hum.1, by rw [hum.2.2]⟩
      · intro u hu
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u (Finset.mem_range.mp hu))
        rw [hv]
    have hy_self :
        ((List.range n).map fun u =>
          match mate.getD u none with | some _ => y.getD u 0 | none => 0).sum =
        ((List.range n).map fun u => y.getD u 0).sum := by
      simp only [list_sum_range_eq_finset_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u (Finset.mem_range.mp hu))
      rw [hv]
    have hbloss_eq :
        ((List.range n).map fun u =>
          match mate.getD u none with
          | some v => blossomDualSum blossoms u v
          | none => 0).sum =
        (blossoms.map fun B =>
          if B.active then ((B.verts.length - 1 : ℕ) : ℤ) * B.dual else 0).sum := by
      rw [sum_blossomDualSum_over_matching]
      congr 1
      apply List.map_congr_left
      intro B hB
      cases hact : B.active with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        have hnonneg := (hfeas.2.2 B hB hact).2.2.2
        rcases eq_or_lt_of_le hnonneg with hd0 | hdpos
        · simp [← hd0]
        · rw [hfull B hB hact hdpos]
    have hdecomp :
        ((List.range n).map fun u =>
          match mate.getD u none with
          | some v => reducedCost c y blossoms u v
          | none => 0).sum =
        doubleMatchingCost n c mate -
          2 * ((List.range n).map fun u => y.getD u 0).sum +
          ((List.range n).map fun u =>
            match mate.getD u none with
            | some v => blossomDualSum blossoms u v
            | none => 0).sum := by
      have h1 : ∀ u ∈ Finset.range n,
          (match mate.getD u none with | some v => reducedCost c y blossoms u v | none => 0) =
          (match mate.getD u none with | some v => c u v | none => 0) -
          (match mate.getD u none with | some _ => y.getD u 0 | none => 0) -
          (match mate.getD u none with | some v => y.getD v 0 | none => 0) +
          (match mate.getD u none with | some v => blossomDualSum blossoms u v | none => 0) := by
        intro u _
        cases mate.getD u none <;> simp [reducedCost]
      simp only [doubleMatchingCost, list_sum_range_eq_finset_sum] at hy_mate hy_self ⊢
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, hy_self, hy_mate]
      ring
    rw [doubleDualObj]
    linarith
  intro mate' hpm'
  rw [hcs_eq]
  exact doubleMatchingCost_ge_dual hfeas hpm'

/-! ### Executable Primal-Dual Edmonds Algorithm State & Operations -/

/-- State of Edmonds' primal-dual weighted perfect matching algorithm on `n` vertices. -/
@[ext]
structure EdmondsState where
  /-- Current matching mate table of length `n`. -/
  mate : List (Option ℕ)
  /-- Vertex dual variables `y` of length `n`. -/
  y : List ℤ
  /-- Append-only list of non-trivial blossoms (`blossoms[i]` has ID `n + i`). -/
  blossoms : List Blossom
  /-- Top-level active blossom ID `top[v]` for each vertex `v < n`. -/
  top : List ℕ
  /-- Forest label of each blossom ID (`0` = Free, `1` = `S`, `2` = `T`). -/
  label : List ℕ
  /-- Incoming forest edge `some (p, q)` (`p ∈ parent`, `q ∈ b`) for non-root `b ∈ S ∪ T`. -/
  treeEdge : List (Option (ℕ × ℕ))
  /-- Flag set to `true` when the current phase has augmented. -/
  augmented : Bool
  deriving Repr, DecidableEq

/-- Lookup the vertex list of blossom ID `b` (`[b]` if singleton `b < n`). -/
@[expose] def vertsOf (n : ℕ) (blossoms : List Blossom) (b : ℕ) : List ℕ :=
  if b < n then [b] else (blossoms.getD (b - n) defaultBlossom).verts

/-- Left cyclic rotation of a list by `j` positions. -/
@[expose] def rotateLeft {α : Type*} (l : List α) (j : ℕ) : List α :=
  l.drop j ++ l.take j

/-- Find the index `j` of the sub-blossom in `subs` containing vertex `x`. -/
@[expose] def findSubIdx (n : ℕ) (blossoms : List Blossom) (subs : List ℕ) (x : ℕ) : ℕ :=
  (subs.zipIdx.find? fun p => (vertsOf n blossoms p.1).contains x).elim 0 Prod.snd

/-- Reverse top-down pass rerooting every blossom flagged in `need` (`blossoms.length - 1` down
to `0`), rotating its `subs`/`edges` so the requested base vertex lies in `subs[0]` and updating
internal matched edges in `mate`. -/
@[expose] def rerootStep (n : ℕ)
    (acc : List (Option ℕ) × List Blossom × List (Option ℕ)) (i : ℕ) :
    List (Option ℕ) × List Blossom × List (Option ℕ) :=
  let (mate, blossoms, need) := acc
  match need.getD (n + i) none with
  | none => (mate, blossoms, need)
  | some x =>
    let B := blossoms.getD i defaultBlossom
    let j := findSubIdx n blossoms B.subs x
    let subs' := rotateLeft B.subs j
    let edges' := rotateLeft B.edges j
    let B' := { B with subs := subs', edges := edges' }
    let blossoms' := blossoms.set i B'
    let need0 := match subs'.head? with
      | some s0 => need.set s0 (some x)
      | none => need
    let k := subs'.length / 2
    let (mate', need') := (List.range k).foldl
      (fun (st : List (Option ℕ) × List (Option ℕ)) t =>
        let (m, nd) := st
        let s1 := subs'.getD (2 * t + 1) 0
        let s2 := subs'.getD (2 * t + 2) 0
        let (u, v) := edges'.getD (2 * t + 1) (0, 0)
        ((m.set u (some v)).set v (some u),
          (nd.set s1 (some u)).set s2 (some v)))
      (mate, need0)
    (mate', blossoms', need')

/-- Execute the flat top-down reroot pass over all blossoms in descending ID order. -/
@[expose] def rerootPass (n : ℕ) (mate : List (Option ℕ)) (blossoms : List Blossom)
    (need : List (Option ℕ)) : List (Option ℕ) × List Blossom :=
  let res := ((List.range blossoms.length).reverse).foldl (rerootStep n) (mate, blossoms, need)
  (res.1, res.2.1)

/-- Follow `treeEdge` pointers from top-level blossom `b` up to its root (at most `fuel` steps).
Returns the list `[b, parent(b), …, root]`. -/
@[expose] def pathToRootAux (top : List ℕ) (treeEdge : List (Option (ℕ × ℕ))) :
    ℕ → ℕ → List ℕ
  | 0, b => [b]
  | fuel + 1, b =>
    match treeEdge.getD b none with
    | none => [b]
    | some (p, _) => b :: pathToRootAux top treeEdge fuel (top.getD p p)

/-- Trace the tree path from top-level blossom `b` to its root (bounded by `n` steps). -/
@[expose] def pathToRoot (n : ℕ) (s : EdmondsState) (b : ℕ) : List ℕ :=
  pathToRootAux s.top s.treeEdge n b

/-- Root of the alternating tree containing top-level blossom `b`. -/
@[expose] def treeRoot (n : ℕ) (s : EdmondsState) (b : ℕ) : ℕ :=
  (pathToRoot n s b).getLastD b

/-- Find the unique base vertex of top-level blossom `b` that is matched outside `b` (if any). -/
@[expose] def findOutMatchedBase (n : ℕ) (s : EdmondsState) (b : ℕ) : Option (ℕ × ℕ) :=
  let vs := vertsOf n s.blossoms b
  (vs.find? fun x =>
    match s.mate.getD x none with
    | some w => decide (s.top.getD w w ≠ b)
    | none => false).bind fun x =>
    (s.mate.getD x none).map fun w => (x, w)

/-- Initialize a new alternating-forest phase: reset all labels to Free (`0`) and `treeEdge` to
`none`, then label every top-level blossom containing an unmatched vertex as `S` (`1`). -/
@[expose] def initPhase (n : ℕ) (s : EdmondsState) : EdmondsState :=
  let numB := n + s.blossoms.length
  let lbl0 := List.replicate numB 0
  let te0 := List.replicate numB none
  let lbl := (List.range n).foldl
    (fun l v =>
      match s.mate.getD v none with
      | none => l.set (s.top.getD v v) 1
      | some _ => l)
    lbl0
  { s with label := lbl, treeEdge := te0, augmented := false }

/-- Grow step on tight `S`-Free edge `(u, v)`: label `top[v]` as `T` with incoming edge `(u, v)`,
and label its matched mate blossom `top[w]` as `S` with incoming edge `(base_v, w)`. -/
@[expose] def growStep (n : ℕ) (s : EdmondsState) (u v : ℕ) : EdmondsState :=
  let bv := s.top.getD v v
  match findOutMatchedBase n s bv with
  | none => s
  | some (baseV, w) =>
    let bw := s.top.getD w w
    let lbl1 := (s.label.set bv 2).set bw 1
    let te1 := (s.treeEdge.set bv (some (u, v))).set bw (some (baseV, w))
    { s with label := lbl1, treeEdge := te1 }

/-- Collect reroot requests and new cross-blossom matched edges along a tree path
`[A₀, A₁, …, A_{2r}]` from `A₀` to its unmatched root `A_{2r}`. -/
@[expose] def collectPathAug (s : EdmondsState) (path : List ℕ)
    (need : List (Option ℕ)) (mate : List (Option ℕ)) :
    List (Option ℕ) × List (Option ℕ) :=
  let r := path.length / 2
  (List.range r).foldl
    (fun (acc : List (Option ℕ) × List (Option ℕ)) t =>
      let (nd, m) := acc
      let aOdd := path.getD (2 * t + 1) 0
      let aNext := path.getD (2 * t + 2) 0
      match s.treeEdge.getD aOdd none with
      | none => (nd, m)
      | some (p, q) =>
        ((nd.set aOdd (some q)).set aNext (some p),
          (m.set p (some q)).set q (some p)))
    (need, mate)

/-- Augment step on tight `S`-`S` edge `(u, v)` between distinct alternating trees. -/
@[expose] def augmentStep (n : ℕ) (s : EdmondsState) (u v : ℕ) : EdmondsState :=
  let bu := s.top.getD u u
  let bv := s.top.getD v v
  let pu := pathToRoot n s bu
  let pv := pathToRoot n s bv
  let need0 : List (Option ℕ) := List.replicate (n + s.blossoms.length) none
  let need1 := (need0.set bu (some u)).set bv (some v)
  let mate1 := (s.mate.set u (some v)).set v (some u)
  let (need2, mate2) := collectPathAug s pu need1 mate1
  let (need3, mate3) := collectPathAug s pv need2 mate2
  let (mate4, blossoms4) := rerootPass n mate3 s.blossoms need3
  { s with mate := mate4, blossoms := blossoms4, augmented := true }

/-- Shrink step on tight `S`-`S` edge `(u, v)` inside the same alternating tree: contracts the
odd cycle through their lowest common ancestor `L` into a new `S`-blossom with `dual = 0`. -/
@[expose] def shrinkStep (n : ℕ) (s : EdmondsState) (u v : ℕ) : EdmondsState :=
  let bu := s.top.getD u u
  let bv := s.top.getD v v
  let pu := pathToRoot n s bu
  let pv := pathToRoot n s bv
  let lca := (pu.find? fun b => pv.contains b).getD bu
  let armU := (pu.takeWhile fun b => decide (b ≠ lca)).reverse
  let armV := pv.takeWhile fun b => decide (b ≠ lca)
  let subs := lca :: (armU ++ armV)
  -- Edges down `lca -> armU`: `treeEdge[child]` is `(parentV, childV)`.
  let edgesU := armU.map fun b => (s.treeEdge.getD b none).getD (0, 0)
  -- Edges up `armV -> lca`: swap `treeEdge[child]` `(parentV, childV)` to `(childV, parentV)`.
  let edgesV := armV.map fun b =>
    let e := (s.treeEdge.getD b none).getD (0, 0)
    (e.2, e.1)
  let edges := edgesU ++ [(u, v)] ++ edgesV
  let verts := subs.flatMap (vertsOf n s.blossoms)
  let newB : Blossom := { subs := subs, edges := edges, verts := verts, dual := 0, active := true }
  let newId := n + s.blossoms.length
  let blossoms' := s.blossoms ++ [newB]
  let top' := verts.foldl (fun t x => t.set x newId) s.top
  let lbl' := s.label ++ [1]
  let te' := s.treeEdge ++ [s.treeEdge.getD lca none]
  { s with blossoms := blossoms', top := top', label := lbl', treeEdge := te' }

/-- Expand a top-level `T`-blossom `B = n + idx` with `B.dual = 0`. -/
@[expose] def expandStep (n : ℕ) (s : EdmondsState) (idx : ℕ) : EdmondsState :=
  let bId := n + idx
  let B := s.blossoms.getD idx defaultBlossom
  let blossoms' := s.blossoms.set idx { B with active := false }
  -- Restore `top` for all vertices of sub-blossoms and clear labels/treeEdges of `B.subs`.
  let top' := B.subs.foldl
    (fun t sub => (vertsOf n blossoms' sub).foldl (fun t' x => t'.set x sub) t)
    s.top
  let lbl0 := B.subs.foldl (fun l sub => l.set sub 0) (s.label.set bId 0)
  let te0 := B.subs.foldl (fun t sub => t.set sub none) (s.treeEdge.set bId none)
  match s.treeEdge.getD bId none with
  | none => { s with blossoms := blossoms', top := top', label := lbl0, treeEdge := te0 }
  | some (p, entry) =>
    let j := findSubIdx n blossoms' B.subs entry
    let L := B.subs.length
    let sj := B.subs.getD j 0
    let lbl1 := lbl0.set sj 2
    let te1 := te0.set sj (some (p, entry))
    if j % 2 == 0 then
      -- Even `j = 2t`: walk backwards `2t, 2t-1, …, 0`.
      let t := j / 2
      let (lbl2, te2) := (List.range t).foldl
        (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
          let r := t - step
          let sS := B.subs.getD (2 * r - 1) 0
          let sT := B.subs.getD (2 * r - 2) 0
          let (a, b) := B.edges.getD (2 * r - 1) (0, 0)
          let (c', d') := B.edges.getD (2 * r - 2) (0, 0)
          (((acc.1.set sS 1).set sT 2),
            ((acc.2.set sS (some (b, a))).set sT (some (d', c')))))
        (lbl1, te1)
      { s with blossoms := blossoms', top := top', label := lbl2, treeEdge := te2 }
    else
      -- Odd `j = 2t + 1`: walk forwards `2t+1, 2t+2, …, 2k, 0`.
      let t := j / 2
      let k := L / 2
      let steps := k - t
      let (lbl2, te2) := (List.range steps).foldl
        (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
          let r := t + step
          let sS := B.subs.getD (2 * r + 2) 0
          let sT := B.subs.getD ((2 * r + 3) % L) 0
          let (a, b) := B.edges.getD (2 * r + 1) (0, 0)
          let (c', d') := B.edges.getD (2 * r + 2) (0, 0)
          (((acc.1.set sS 1).set sT 2),
            ((acc.2.set sS (some (a, b))).set sT (some (c', d')))))
        (lbl1, te1)
      { s with blossoms := blossoms', top := top', label := lbl2, treeEdge := te2 }

/-- Check if blossom ID `b` is currently a top-level active blossom. -/
@[expose] def isTopBlossom (n : ℕ) (s : EdmondsState) (b : ℕ) : Bool :=
  (List.range n).any fun v => decide (s.top.getD v v = b)

/-- Compute the dual step size `δ` (returns `none` only if no candidate exists, which cannot
occur while at least two unmatched vertices remain on `K_n`). -/
@[expose] def computeDelta (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) : Option ℤ :=
  let optMin (a b : Option ℤ) : Option ℤ :=
    match a, b with
    | none, x => x
    | x, none => x
    | some x, some y => some (min x y)
  let dEdges := (List.range n).foldl (fun acc u =>
    if s.label.getD (s.top.getD u u) 0 == 1 then
      (List.range n).foldl (fun acc2 v =>
        let bu := s.top.getD u u
        let bv := s.top.getD v v
        if bu != bv then
          let lv := s.label.getD bv 0
          let rc := c u v - s.y.getD u 0 - s.y.getD v 0
          if lv == 0 then optMin acc2 (some rc)
          else if lv == 1 then optMin acc2 (some (rc / 2))
          else acc2
        else acc2) acc
    else acc) none
  (List.range s.blossoms.length).foldl (fun acc idx =>
    let bId := n + idx
    if isTopBlossom n s bId && s.label.getD bId 0 == 2 then
      optMin acc (some ((s.blossoms.getD idx defaultBlossom).dual / 2))
    else acc) dEdges

/-- Apply a dual update of step size `δ`: shift `y[v]` by `+δ` on `S` and `-δ` on `T`, and shift
top-level non-singleton blossom duals by `+2δ` on `S` and `-2δ` on `T`. -/
@[expose] def applyDualUpdate (n : ℕ) (s : EdmondsState) (δ : ℤ) : EdmondsState :=
  let y' := (List.range n).map fun v =>
    let lv := s.label.getD (s.top.getD v v) 0
    if lv == 1 then s.y.getD v 0 + δ
    else if lv == 2 then s.y.getD v 0 - δ
    else s.y.getD v 0
  let blossoms' := (List.range s.blossoms.length).map fun idx =>
    let B := s.blossoms.getD idx defaultBlossom
    let bId := n + idx
    if isTopBlossom n s bId then
      let lb := s.label.getD bId 0
      if lb == 1 then { B with dual := B.dual + 2 * δ }
      else if lb == 2 then { B with dual := B.dual - 2 * δ }
      else B
    else B
  { s with y := y', blossoms := blossoms' }

/-- Find a tight edge `(u, v)` with `top[u] ≠ top[v]`, `u` in `S`, and `v` in `Free` or `S`. -/
@[expose] def findTightEdge (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) : Option (ℕ × ℕ) :=
  (List.range n).findSome? fun u =>
    let bu := s.top.getD u u
    if s.label.getD bu 0 == 1 then
      (List.range n).findSome? fun v =>
        let bv := s.top.getD v v
        let lv := s.label.getD bv 0
        if bu != bv && (lv == 0 || lv == 1) &&
            c u v - s.y.getD u 0 - s.y.getD v 0 == 0 then
          some (u, v)
        else none
    else none

/-- Find an expandable top-level `T`-blossom index `idx` with `dual = 0`. -/
@[expose] def findZeroTBlossom (n : ℕ) (s : EdmondsState) : Option ℕ :=
  (List.range s.blossoms.length).find? fun idx =>
    let bId := n + idx
    isTopBlossom n s bId && s.label.getD bId 0 == 2 &&
      (s.blossoms.getD idx defaultBlossom).dual == 0

/-- One step inside an Edmonds phase: prioritize tight `S`-Free / `S`-`S` edges (`grow`,
`augment`, `shrink`), then zero-dual top-level `T`-blossom expansion (`expand`), then a dual
update (`applyDualUpdate`). -/
@[expose] def edmondsPhaseStep (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) : EdmondsState :=
  if s.augmented then s
  else
    match findTightEdge n c s with
    | some (u, v) =>
      let bv := s.top.getD v v
      if s.label.getD bv 0 == 0 then
        growStep n s u v
      else
        let bu := s.top.getD u u
        if treeRoot n s bu != treeRoot n s bv then
          augmentStep n s u v
        else
          shrinkStep n s u v
    | none =>
      match findZeroTBlossom n s with
      | some idx => expandStep n s idx
      | none =>
        match computeDelta n c s with
        | some δ => applyDualUpdate n s δ
        | none => s

/-- Run one full phase of Edmonds' algorithm (at most `5 * n + 1` steps). -/
@[expose] def edmondsPhase (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) : EdmondsState :=
  (edmondsPhaseStep n c)^[5 * n + 1] (initPhase n s)

/-- Initial state of Edmonds' algorithm on `n` vertices with empty matching and zero duals. -/
@[expose] def initEdmondsState (n : ℕ) : EdmondsState where
  mate := List.replicate n none
  y := List.replicate n 0
  blossoms := []
  top := List.range n
  label := List.replicate n 0
  treeEdge := List.replicate n none
  augmented := false

/-- Run Edmonds' primal-dual algorithm for `n / 2` phases on a nonnegative symmetric even cost
matrix `c` on `K_n` (`n` even). -/
@[expose] def edmondsSolveEven (n : ℕ) (c : ℕ → ℕ → ℤ) : EdmondsState :=
  (edmondsPhase n c)^[n / 2] (initEdmondsState n)

/-- Minimum entry of `c` over `0 ≤ u, v < n` (or `0` when `n = 0`). -/
@[expose] def minCostEntry (n : ℕ) (c : ℕ → ℕ → ℤ) : ℤ :=
  (List.range n).foldl (fun acc u =>
    (List.range n).foldl (fun acc2 v => min acc2 (c u v)) acc) 0

/-- **Edmonds' Minimum-Weight Perfect Matching Algorithm** on `K_n` (`n` even) for arbitrary
symmetric integer costs `c`: shifts and doubles `c` so all costs are nonnegative even integers,
runs `n / 2` primal-dual blossom phases, and returns the resulting minimum-weight mate table. -/
@[expose] def edmondsMinWeightPerfectMatching (n : ℕ) (c : ℕ → ℕ → ℤ) : List (Option ℕ) :=
  let m := minCostEntry n c
  let cEven := fun u v => 2 * (c u v - m)
  (edmondsSolveEven n cEven).mate

/-! ### Semantic Characterization and Field Projection Lemmas -/

theorem doubleMatchingCost_eq_sum (n : ℕ) (c : ℕ → ℕ → ℤ) (mate : List (Option ℕ)) :
    doubleMatchingCost n c mate =
      ((List.range n).map fun u =>
        match mate.getD u none with
        | some v => c u v
        | none => 0).sum :=
  rfl

theorem defaultBlossom_eq :
    defaultBlossom = { subs := [], edges := [], verts := [], dual := 0, active := false } :=
  rfl

@[simp] theorem defaultBlossom_subs : defaultBlossom.subs = [] := rfl
@[simp] theorem defaultBlossom_edges : defaultBlossom.edges = [] := rfl
@[simp] theorem defaultBlossom_verts : defaultBlossom.verts = [] := rfl
@[simp] theorem defaultBlossom_dual : defaultBlossom.dual = 0 := rfl
@[simp] theorem defaultBlossom_active : defaultBlossom.active = false := rfl

theorem blossomDualSum_eq_sum (blossoms : List Blossom) (u v : ℕ) :
    blossomDualSum blossoms u v =
      (blossoms.map fun B =>
        if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum :=
  rfl

theorem reducedCost_eq (c : ℕ → ℕ → ℤ) (y : List ℤ) (blossoms : List Blossom) (u v : ℕ) :
    reducedCost c y blossoms u v =
      c u v - y.getD u 0 - y.getD v 0 + blossomDualSum blossoms u v :=
  rfl

theorem vertsOf_eq (n : ℕ) (blossoms : List Blossom) (b : ℕ) :
    vertsOf n blossoms b =
      if b < n then [b] else (blossoms.getD (b - n) defaultBlossom).verts :=
  rfl

theorem vertsOf_lt {n : ℕ} {blossoms : List Blossom} {b : ℕ} (hb : b < n) :
    vertsOf n blossoms b = [b] := by
  simp [vertsOf, hb]

theorem vertsOf_ge {n : ℕ} {blossoms : List Blossom} {b : ℕ} (hb : n ≤ b) :
    vertsOf n blossoms b = (blossoms.getD (b - n) defaultBlossom).verts := by
  have hnot : ¬ b < n := by omega
  simp [vertsOf, hnot]

theorem rotateLeft_eq {α : Type*} (l : List α) (j : ℕ) :
    rotateLeft l j = l.drop j ++ l.take j :=
  rfl

theorem findSubIdx_eq (n : ℕ) (blossoms : List Blossom) (subs : List ℕ) (x : ℕ) :
    findSubIdx n blossoms subs x =
      (subs.zipIdx.find? fun p => (vertsOf n blossoms p.1).contains x).elim 0 Prod.snd :=
  rfl

theorem rerootStep_eq (n : ℕ) (mate : List (Option ℕ)) (blossoms : List Blossom)
    (need : List (Option ℕ)) (i : ℕ) :
    rerootStep n (mate, blossoms, need) i =
      match need.getD (n + i) none with
      | none => (mate, blossoms, need)
      | some x =>
        let B := blossoms.getD i defaultBlossom
        let j := findSubIdx n blossoms B.subs x
        let subs' := rotateLeft B.subs j
        let edges' := rotateLeft B.edges j
        let B' := { B with subs := subs', edges := edges' }
        let blossoms' := blossoms.set i B'
        let need0 := match subs'.head? with
          | some s0 => need.set s0 (some x)
          | none => need
        let k := subs'.length / 2
        let (mate', need') := (List.range k).foldl
          (fun (st : List (Option ℕ) × List (Option ℕ)) t =>
            let (m, nd) := st
            let s1 := subs'.getD (2 * t + 1) 0
            let s2 := subs'.getD (2 * t + 2) 0
            let (u, v) := edges'.getD (2 * t + 1) (0, 0)
            ((m.set u (some v)).set v (some u),
              (nd.set s1 (some u)).set s2 (some v)))
          (mate, need0)
        (mate', blossoms', need') :=
  rfl

theorem pathToRootAux_zero (top : List ℕ) (treeEdge : List (Option (ℕ × ℕ))) (b : ℕ) :
    pathToRootAux top treeEdge 0 b = [b] :=
  rfl

theorem pathToRootAux_succ (top : List ℕ) (treeEdge : List (Option (ℕ × ℕ)))
    (fuel b : ℕ) :
    pathToRootAux top treeEdge (fuel + 1) b =
      match treeEdge.getD b none with
      | none => [b]
      | some (p, _) => b :: pathToRootAux top treeEdge fuel (top.getD p p) :=
  rfl

theorem pathToRoot_eq (n : ℕ) (s : EdmondsState) (b : ℕ) :
    pathToRoot n s b = pathToRootAux s.top s.treeEdge n b :=
  rfl

theorem treeRoot_eq (n : ℕ) (s : EdmondsState) (b : ℕ) :
    treeRoot n s b = (pathToRoot n s b).getLastD b :=
  rfl

theorem findOutMatchedBase_eq (n : ℕ) (s : EdmondsState) (b : ℕ) :
    findOutMatchedBase n s b =
      let vs := vertsOf n s.blossoms b
      (vs.find? fun x =>
        match s.mate.getD x none with
        | some w => decide (s.top.getD w w ≠ b)
        | none => false).bind fun x =>
        (s.mate.getD x none).map fun w => (x, w) :=
  rfl

theorem initPhase_eq (n : ℕ) (s : EdmondsState) :
    initPhase n s =
      let numB := n + s.blossoms.length
      let lbl0 := List.replicate numB 0
      let te0 := List.replicate numB none
      let lbl := (List.range n).foldl
        (fun l v =>
          match s.mate.getD v none with
          | none => l.set (s.top.getD v v) 1
          | some _ => l)
        lbl0
      { s with label := lbl, treeEdge := te0, augmented := false } :=
  rfl

theorem growStep_eq (n : ℕ) (s : EdmondsState) (u v : ℕ) :
    growStep n s u v =
      let bv := s.top.getD v v
      match findOutMatchedBase n s bv with
      | none => s
      | some (baseV, w) =>
        let bw := s.top.getD w w
        let lbl1 := (s.label.set bv 2).set bw 1
        let te1 := (s.treeEdge.set bv (some (u, v))).set bw (some (baseV, w))
        { s with label := lbl1, treeEdge := te1 } :=
  rfl

theorem augmentStep_eq (n : ℕ) (s : EdmondsState) (u v : ℕ) :
    augmentStep n s u v =
      let bu := s.top.getD u u
      let bv := s.top.getD v v
      let pu := pathToRoot n s bu
      let pv := pathToRoot n s bv
      let need0 : List (Option ℕ) := List.replicate (n + s.blossoms.length) none
      let need1 := (need0.set bu (some u)).set bv (some v)
      let mate1 := (s.mate.set u (some v)).set v (some u)
      let (need2, mate2) := collectPathAug s pu need1 mate1
      let (need3, mate3) := collectPathAug s pv need2 mate2
      let (mate4, blossoms4) := rerootPass n mate3 s.blossoms need3
      { s with mate := mate4, blossoms := blossoms4, augmented := true } :=
  rfl

theorem shrinkStep_eq (n : ℕ) (s : EdmondsState) (u v : ℕ) :
    shrinkStep n s u v =
      let bu := s.top.getD u u
      let bv := s.top.getD v v
      let pu := pathToRoot n s bu
      let pv := pathToRoot n s bv
      let lca := (pu.find? fun b => pv.contains b).getD bu
      let armU := (pu.takeWhile fun b => decide (b ≠ lca)).reverse
      let armV := pv.takeWhile fun b => decide (b ≠ lca)
      let subs := lca :: (armU ++ armV)
      let edgesU := armU.map fun b => (s.treeEdge.getD b none).getD (0, 0)
      let edgesV := armV.map fun b =>
        let e := (s.treeEdge.getD b none).getD (0, 0)
        (e.2, e.1)
      let edges := edgesU ++ [(u, v)] ++ edgesV
      let verts := subs.flatMap (vertsOf n s.blossoms)
      let newB : Blossom :=
        { subs := subs, edges := edges, verts := verts, dual := 0, active := true }
      let newId := n + s.blossoms.length
      let blossoms' := s.blossoms ++ [newB]
      let top' := verts.foldl (fun t x => t.set x newId) s.top
      let lbl' := s.label ++ [1]
      let te' := s.treeEdge ++ [s.treeEdge.getD lca none]
      { s with blossoms := blossoms', top := top', label := lbl', treeEdge := te' } :=
  rfl

theorem expandStep_eq (n : ℕ) (s : EdmondsState) (idx : ℕ) :
    expandStep n s idx =
      let bId := n + idx
      let B := s.blossoms.getD idx defaultBlossom
      let blossoms' := s.blossoms.set idx { B with active := false }
      let top' := B.subs.foldl
        (fun t sub => (vertsOf n blossoms' sub).foldl (fun t' x => t'.set x sub) t)
        s.top
      let lbl0 := B.subs.foldl (fun l sub => l.set sub 0) (s.label.set bId 0)
      let te0 := B.subs.foldl (fun t sub => t.set sub none) (s.treeEdge.set bId none)
      match s.treeEdge.getD bId none with
      | none => { s with blossoms := blossoms', top := top', label := lbl0, treeEdge := te0 }
      | some (p, entry) =>
        let j := findSubIdx n blossoms' B.subs entry
        let L := B.subs.length
        let sj := B.subs.getD j 0
        let lbl1 := lbl0.set sj 2
        let te1 := te0.set sj (some (p, entry))
        if j % 2 == 0 then
          let t := j / 2
          let (lbl2, te2) := (List.range t).foldl
            (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
              let r := t - step
              let sS := B.subs.getD (2 * r - 1) 0
              let sT := B.subs.getD (2 * r - 2) 0
              let (a, b) := B.edges.getD (2 * r - 1) (0, 0)
              let (c', d') := B.edges.getD (2 * r - 2) (0, 0)
              (((acc.1.set sS 1).set sT 2),
                ((acc.2.set sS (some (b, a))).set sT (some (d', c')))))
            (lbl1, te1)
          { s with blossoms := blossoms', top := top', label := lbl2, treeEdge := te2 }
        else
          let t := j / 2
          let k := L / 2
          let steps := k - t
          let (lbl2, te2) := (List.range steps).foldl
            (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
              let r := t + step
              let sS := B.subs.getD (2 * r + 2) 0
              let sT := B.subs.getD ((2 * r + 3) % L) 0
              let (a, b) := B.edges.getD (2 * r + 1) (0, 0)
              let (c', d') := B.edges.getD (2 * r + 2) (0, 0)
              (((acc.1.set sS 1).set sT 2),
                ((acc.2.set sS (some (a, b))).set sT (some (c', d')))))
            (lbl1, te1)
          { s with blossoms := blossoms', top := top', label := lbl2, treeEdge := te2 } :=
  rfl

theorem isTopBlossom_eq (n : ℕ) (s : EdmondsState) (b : ℕ) :
    isTopBlossom n s b = (List.range n).any fun v => decide (s.top.getD v v = b) :=
  rfl

theorem isTopBlossom_eq_true_iff {n : ℕ} {s : EdmondsState} {b : ℕ} :
    isTopBlossom n s b = true ↔ ∃ v < n, s.top.getD v v = b := by
  simp [isTopBlossom]

theorem computeDelta_eq (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) :
    computeDelta n c s =
      let optMin (a b : Option ℤ) : Option ℤ :=
        match a, b with
        | none, x => x
        | x, none => x
        | some x, some y => some (min x y)
      let dEdges := (List.range n).foldl (fun acc u =>
        if s.label.getD (s.top.getD u u) 0 == 1 then
          (List.range n).foldl (fun acc2 v =>
            let bu := s.top.getD u u
            let bv := s.top.getD v v
            if bu != bv then
              let lv := s.label.getD bv 0
              let rc := c u v - s.y.getD u 0 - s.y.getD v 0
              if lv == 0 then optMin acc2 (some rc)
              else if lv == 1 then optMin acc2 (some (rc / 2))
              else acc2
            else acc2) acc
        else acc) none
      (List.range s.blossoms.length).foldl (fun acc idx =>
        let bId := n + idx
        if isTopBlossom n s bId && s.label.getD bId 0 == 2 then
          optMin acc (some ((s.blossoms.getD idx defaultBlossom).dual / 2))
        else acc) dEdges :=
  rfl

theorem applyDualUpdate_eq (n : ℕ) (s : EdmondsState) (δ : ℤ) :
    applyDualUpdate n s δ =
      let y' := (List.range n).map fun v =>
        let lv := s.label.getD (s.top.getD v v) 0
        if lv == 1 then s.y.getD v 0 + δ
        else if lv == 2 then s.y.getD v 0 - δ
        else s.y.getD v 0
      let blossoms' := (List.range s.blossoms.length).map fun idx =>
        let B := s.blossoms.getD idx defaultBlossom
        let bId := n + idx
        if isTopBlossom n s bId then
          let lb := s.label.getD bId 0
          if lb == 1 then { B with dual := B.dual + 2 * δ }
          else if lb == 2 then { B with dual := B.dual - 2 * δ }
          else B
        else B
      { s with y := y', blossoms := blossoms' } :=
  rfl

theorem findTightEdge_eq (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) :
    findTightEdge n c s =
      (List.range n).findSome? fun u =>
        let bu := s.top.getD u u
        if s.label.getD bu 0 == 1 then
          (List.range n).findSome? fun v =>
            let bv := s.top.getD v v
            let lv := s.label.getD bv 0
            if bu != bv && (lv == 0 || lv == 1) &&
                c u v - s.y.getD u 0 - s.y.getD v 0 == 0 then
              some (u, v)
            else none
        else none :=
  rfl

theorem findZeroTBlossom_eq (n : ℕ) (s : EdmondsState) :
    findZeroTBlossom n s =
      (List.range s.blossoms.length).find? fun idx =>
        let bId := n + idx
        isTopBlossom n s bId && s.label.getD bId 0 == 2 &&
          (s.blossoms.getD idx defaultBlossom).dual == 0 :=
  rfl

theorem edmondsPhaseStep_eq (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) :
    edmondsPhaseStep n c s =
      if s.augmented then s
      else
        match findTightEdge n c s with
        | some (u, v) =>
          let bv := s.top.getD v v
          if s.label.getD bv 0 == 0 then growStep n s u v
          else
            let bu := s.top.getD u u
            if treeRoot n s bu != treeRoot n s bv then augmentStep n s u v
            else shrinkStep n s u v
        | none =>
          match findZeroTBlossom n s with
          | some idx => expandStep n s idx
          | none =>
            match computeDelta n c s with
            | some δ => applyDualUpdate n s δ
            | none => s :=
  rfl

theorem edmondsPhase_eq (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) :
    edmondsPhase n c s = (edmondsPhaseStep n c)^[5 * n + 1] (initPhase n s) :=
  rfl

theorem initEdmondsState_eq (n : ℕ) :
    initEdmondsState n =
      { mate := List.replicate n none, y := List.replicate n 0, blossoms := [],
        top := List.range n, label := List.replicate n 0, treeEdge := List.replicate n none,
        augmented := false } :=
  rfl

@[simp] theorem initEdmondsState_mate (n : ℕ) :
    (initEdmondsState n).mate = List.replicate n none := rfl
@[simp] theorem initEdmondsState_y (n : ℕ) :
    (initEdmondsState n).y = List.replicate n 0 := rfl
@[simp] theorem initEdmondsState_blossoms (n : ℕ) :
    (initEdmondsState n).blossoms = [] := rfl
@[simp] theorem initEdmondsState_top (n : ℕ) :
    (initEdmondsState n).top = List.range n := rfl
@[simp] theorem initEdmondsState_label (n : ℕ) :
    (initEdmondsState n).label = List.replicate n 0 := rfl
@[simp] theorem initEdmondsState_treeEdge (n : ℕ) :
    (initEdmondsState n).treeEdge = List.replicate n none := rfl
@[simp] theorem initEdmondsState_augmented (n : ℕ) :
    (initEdmondsState n).augmented = false := rfl

theorem edmondsSolveEven_eq (n : ℕ) (c : ℕ → ℕ → ℤ) :
    edmondsSolveEven n c = (edmondsPhase n c)^[n / 2] (initEdmondsState n) :=
  rfl

theorem minCostEntry_eq (n : ℕ) (c : ℕ → ℕ → ℤ) :
    minCostEntry n c =
      (List.range n).foldl (fun acc u =>
        (List.range n).foldl (fun acc2 v => min acc2 (c u v)) acc) 0 :=
  rfl

theorem edmondsMinWeightPerfectMatching_eq (n : ℕ) (c : ℕ → ℕ → ℤ) :
    edmondsMinWeightPerfectMatching n c =
      let m := minCostEntry n c
      (edmondsSolveEven n fun u v => 2 * (c u v - m)).mate :=
  rfl

end Papers.arxiv_2311_17010
