module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10394.Characterization
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Fintype.Card

/-!
# Canonical Explorable and Non-Explorable Families (`arXiv:2303.10394`, Section 1)

Formalization of the two canonical infinite examples from the Introduction of Andrzej Pelc,
*"Explorable families of graphs"* (`arXiv:2303.10394`, `main.tex:116-125`):

* **Clockwise-oriented rings (`ringFamily`)**: every node in every ring of size `n ≥ 3` has the
  exact same truncated view at every depth, so Condition `C` fails and `ringFamily` is not
  explorable (`ringFamily_not_explorable`).
* **All finite trees (`treeFamily`)**: for every finite tree `T` of size `s` and vertex `v`,
  any tree `T'` sharing the depth-`(s + 1)` truncated view from `v` has size at most `s`, so
  `treeFamily` satisfies Condition `C` (`treeFamily_satisfiesConditionC`) and is therefore
  explorable by Theorem 2.1 (`treeFamily_isExplorable`).
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-! ### Example 1: Clockwise-oriented rings (`main.tex:116-120`) -/

/-- Adjacency list of the clockwise-oriented ring on `n` vertices: port `0` leads to
`(u + n - 1) % n` and port `1` leads to `(u + 1) % n`. -/
def ringAdjList (n : ℕ) : List (List ℕ) :=
  (List.range n).map fun u => [(u + n - 1) % n, (u + 1) % n]

private theorem ringAdjList_length (n : ℕ) : (ringAdjList n).length = n := by
  simp [ringAdjList]

private theorem ringAdjList_getElem (n u : ℕ) (hu : u < (ringAdjList n).length) :
    (ringAdjList n)[u] = [(u + n - 1) % n, (u + 1) % n] := by
  simp [ringAdjList]

private theorem mod_sub_one_ne_self {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    (u + n - 1) % n ≠ u := by
  intro h
  cases u with
  | zero =>
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at h
    omega
  | succ k =>
    have h1 : (k + 1 + n - 1) % n = k := by
      have : k + 1 + n - 1 = k + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at h
    omega

private theorem mod_add_one_ne_self {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    (u + 1) % n ≠ u := by
  intro h
  by_cases hlt : u + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have huEq : u + 1 = n := by omega
    rw [huEq, Nat.mod_self] at h
    omega

private theorem mod_sub_one_ne_add_one {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    (u + n - 1) % n ≠ (u + 1) % n := by
  intro h
  cases u with
  | zero =>
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at h
    omega
  | succ k =>
    have h1 : (k + 1 + n - 1) % n = k := by
      have : k + 1 + n - 1 = k + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at h
    by_cases hlt : k + 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · have hkEq : k + 2 = n := by omega
      rw [hkEq, Nat.mod_self] at h
      omega

private theorem mod_pred_succ {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    ((u + 1) % n + n - 1) % n = u := by
  by_cases hlt : u + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have : u + 1 + n - 1 = u + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · have huEq : u + 1 = n := by omega
    rw [huEq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem mod_succ_pred {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    ((u + n - 1) % n + 1) % n = u := by
  cases u with
  | zero =>
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  | succ k =>
    have h1 : (k + 1 + n - 1) % n = k := by
      have : k + 1 + n - 1 = k + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- The clockwise-oriented ring graph `R_n` on `n ≥ 3` vertices as a `FinPortGraph`. -/
def ringGraph (n : ℕ) (hn : 3 ≤ n) : FinPortGraph where
  adjList := ringAdjList n
  valid := by
    have hlen : (ringAdjList n).length = n := ringAdjList_length n
    have hpos : 0 < (ringAdjList n).length := by omega
    have hmem_lt : ∀ u (hu : u < (ringAdjList n).length),
        ∀ v ∈ (ringAdjList n)[u], v < (ringAdjList n).length := by
      intro u hu v hv
      rw [ringAdjList_getElem n u hu] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact hlen.symm ▸ Nat.mod_lt _ (by omega)
    have hnodup : ∀ u (hu : u < (ringAdjList n).length), (ringAdjList n)[u].Nodup := by
      intro u hu
      rw [ringAdjList_getElem n u hu, List.nodup_cons]
      exact ⟨by simp [mod_sub_one_ne_add_one hn (hlen ▸ hu)], List.nodup_singleton _⟩
    have hloopless : ∀ u (hu : u < (ringAdjList n).length), u ∉ (ringAdjList n)[u] := by
      intro u hu hmem
      rw [ringAdjList_getElem n u hu] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact mod_sub_one_ne_self hn (hlen ▸ hu) h.symm
      · exact mod_add_one_ne_self hn (hlen ▸ hu) h.symm
    have hsymm : ∀ u (hu : u < (ringAdjList n).length) v (hv : v < (ringAdjList n).length),
        v ∈ (ringAdjList n)[u] → u ∈ (ringAdjList n)[v] := by
      intro u hu v hv hmem
      rw [ringAdjList_getElem n u hu] at hmem
      rw [ringAdjList_getElem n v hv]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with rfl | rfl
      · right; exact (mod_succ_pred hn (hlen ▸ hu)).symm
      · left; exact (mod_pred_succ hn (hlen ▸ hu)).symm
    have hconn : (adjListGraph (ringAdjList n)).Connected := by
      have : Nonempty (Fin (ringAdjList n).length) := ⟨⟨0, hpos⟩⟩
      have hreach : ∀ k (hk : k < (ringAdjList n).length),
          (adjListGraph (ringAdjList n)).Reachable ⟨0, hpos⟩ ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          intro hk
          have hk' : k < (ringAdjList n).length := by omega
          refine (ih hk').trans (SimpleGraph.Adj.reachable ⟨?_, ?_, ?_⟩)
          · rw [ringAdjList_getElem n k hk']
            simp [Nat.mod_eq_of_lt (show k + 1 < n by omega)]
          · rw [ringAdjList_getElem n (k + 1) hk, List.mem_cons]
            left
            have : k + 1 + n - 1 = k + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · intro heq
            have := congrArg Fin.val heq
            dsimp at this
            omega
      exact SimpleGraph.Connected.mk fun u v =>
        (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)
    exact ⟨hpos, hmem_lt, hnodup, hloopless, hsymm, hconn⟩

/-- `ringGraph n hn` has size `n`. -/
theorem ringGraph_size (n : ℕ) (hn : 3 ≤ n) : (ringGraph n hn).size = n := by
  rw [FinPortGraph.size_eq_adjList_length]
  simp [ringGraph, ringAdjList_length]

/-- Every vertex of `ringGraph n hn` has degree `2`. -/
theorem ringGraph_degree (n : ℕ) (hn : 3 ≤ n) (v : Fin (ringGraph n hn).size) :
    (ringGraph n hn).toSimpleGraph.degree v = 2 := by
  rw [FinPortGraph.degree_eq_row_length]
  simp [ringGraph, ringAdjList]

private theorem ringGraph_stepVertex_zero (n : ℕ) (hn : 3 ≤ n) (v : Fin (ringGraph n hn).size)
    (hp : 0 < (ringGraph n hn).toSimpleGraph.degree v) :
    (stepVertex (ringGraph n hn).toPortNumbering v ⟨0, hp⟩).val = (v.val + n - 1) % n := by
  rw [FinPortGraph.stepVertex_val]
  simp [ringGraph, ringAdjList]

private theorem ringGraph_stepVertex_one (n : ℕ) (hn : 3 ≤ n) (v : Fin (ringGraph n hn).size)
    (hp : 1 < (ringGraph n hn).toSimpleGraph.degree v) :
    (stepVertex (ringGraph n hn).toPortNumbering v ⟨1, hp⟩).val = (v.val + 1) % n := by
  rw [FinPortGraph.stepVertex_val]
  simp [ringGraph, ringAdjList]

private theorem ringGraph_entryPort_zero (n : ℕ) (hn : 3 ≤ n) (v : Fin (ringGraph n hn).size)
    (hp : 0 < (ringGraph n hn).toSimpleGraph.degree v) :
    (entryPort (ringGraph n hn).toPortNumbering v ⟨0, hp⟩).val = 1 := by
  have hlen : (ringGraph n hn).size = n := ringGraph_size n hn
  let w := stepVertex (ringGraph n hn).toPortNumbering v ⟨0, hp⟩
  have hw1 : 1 < (ringGraph n hn).toSimpleGraph.degree w := by
    rw [ringGraph_degree]; omega
  have hback : stepVertex (ringGraph n hn).toPortNumbering w ⟨1, hw1⟩ = v := by
    apply Fin.ext
    rw [ringGraph_stepVertex_one n hn w hw1, ringGraph_stepVertex_zero n hn v hp]
    exact mod_succ_pred hn (by omega)
  have hfin := stepVertex_injective (ringGraph n hn).toPortNumbering w
    ((stepVertex_entryPort (ringGraph n hn).toPortNumbering v ⟨0, hp⟩).trans hback.symm)
  exact congrArg Fin.val hfin

private theorem ringGraph_entryPort_one (n : ℕ) (hn : 3 ≤ n) (v : Fin (ringGraph n hn).size)
    (hp : 1 < (ringGraph n hn).toSimpleGraph.degree v) :
    (entryPort (ringGraph n hn).toPortNumbering v ⟨1, hp⟩).val = 0 := by
  have hlen : (ringGraph n hn).size = n := ringGraph_size n hn
  let w := stepVertex (ringGraph n hn).toPortNumbering v ⟨1, hp⟩
  have hw0 : 0 < (ringGraph n hn).toSimpleGraph.degree w := by
    rw [ringGraph_degree]; omega
  have hback : stepVertex (ringGraph n hn).toPortNumbering w ⟨0, hw0⟩ = v := by
    apply Fin.ext
    rw [ringGraph_stepVertex_zero n hn w hw0, ringGraph_stepVertex_one n hn v hp]
    exact mod_pred_succ hn (by omega)
  have hfin := stepVertex_injective (ringGraph n hn).toPortNumbering w
    ((stepVertex_entryPort (ringGraph n hn).toPortNumbering v ⟨1, hp⟩).trans hback.symm)
  exact congrArg Fin.val hfin

private theorem ringGraph_followWalk_isSome_iff (n₁ n₂ : ℕ) (h₁ : 3 ≤ n₁) (h₂ : 3 ≤ n₂) :
    ∀ (w : List (ℕ × ℕ)) (v₁ : Fin (ringGraph n₁ h₁).size) (v₂ : Fin (ringGraph n₂ h₂).size),
      (followWalk (ringGraph n₁ h₁).toPortNumbering v₁ w).isSome ↔
        (followWalk (ringGraph n₂ h₂).toPortNumbering v₂ w).isSome := by
  intro w
  induction w with
  | nil => intro v₁ v₂; simp
  | cons s rest ih =>
    intro v₁ v₂
    rcases s with ⟨p, q⟩
    rw [followWalk_cons, followWalk_cons]
    have hd₁ : (ringGraph n₁ h₁).toSimpleGraph.degree v₁ = 2 := ringGraph_degree n₁ h₁ v₁
    have hd₂ : (ringGraph n₂ h₂).toSimpleGraph.degree v₂ = 2 := ringGraph_degree n₂ h₂ v₂
    by_cases hp : p < 2
    · have hp₁ : p < (ringGraph n₁ h₁).toSimpleGraph.degree v₁ := hd₁.symm ▸ hp
      have hp₂ : p < (ringGraph n₂ h₂).toSimpleGraph.degree v₂ := hd₂.symm ▸ hp
      rw [dite_eq_left_of_eq_true (eq_true hp₁), dite_eq_left_of_eq_true (eq_true hp₂)]
      have hqEq : (entryPort (ringGraph n₁ h₁).toPortNumbering v₁ ⟨p, hp₁⟩).val =
          (entryPort (ringGraph n₂ h₂).toPortNumbering v₂ ⟨p, hp₂⟩).val := by
        cases p with
        | zero =>
          rw [ringGraph_entryPort_zero n₁ h₁ v₁ hp₁, ringGraph_entryPort_zero n₂ h₂ v₂ hp₂]
        | succ p' =>
          have hp0 : p' = 0 := by omega
          subst hp0
          rw [ringGraph_entryPort_one n₁ h₁ v₁ hp₁, ringGraph_entryPort_one n₂ h₂ v₂ hp₂]
      rw [hqEq]
      split_ifs with hq
      · exact ih _ _
      · rfl
    · have hnot₁ : ¬ p < (ringGraph n₁ h₁).toSimpleGraph.degree v₁ := by omega
      have hnot₂ : ¬ p < (ringGraph n₂ h₂).toSimpleGraph.degree v₂ := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnot₁),
          dite_eq_right_of_eq_false (eq_false hnot₂)]
      rfl

/-- All vertices of all clockwise-oriented rings of size `≥ 3` have identical truncated views
at every depth `k`. -/
theorem ringGraph_truncatedView_eq (n₁ n₂ : ℕ) (h₁ : 3 ≤ n₁) (h₂ : 3 ≤ n₂)
    (v₁ : Fin (ringGraph n₁ h₁).size) (v₂ : Fin (ringGraph n₂ h₂).size) (k : ℕ) :
    truncatedView (ringGraph n₁ h₁).toPortNumbering v₁ k =
      truncatedView (ringGraph n₂ h₂).toPortNumbering v₂ k := by
  rw [truncatedView_eq_iff_allWalksView_eq]
  ext w
  simp only [mem_allWalksView_iff]
  exact and_congr_right fun _ => ringGraph_followWalk_isSome_iff n₁ n₂ h₁ h₂ w v₁ v₂

/-- The infinite family of all finite clockwise-oriented rings of size `≥ 3`
(`main.tex:116-120`). -/
def ringFamily : Set CanonGraph :=
  Set.range fun k : ℕ => canonRep (ringGraph (k + 3) (by omega))

/-- `ringFamily` is infinite. -/
theorem ringFamily_infinite : ringFamily.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k => canonRep (ringGraph (k + 3) (by omega))) ?_ (fun k => ⟨k, rfl⟩)
  intro a b h
  have hs := congrArg (fun G : CanonGraph => G.1.size) h
  rw [canonRep_size, canonRep_size, ringGraph_size, ringGraph_size] at hs
  omega

/-- **Introduction Example 1 (`main.tex:116-120`)**: the infinite family of all finite
clockwise-oriented rings is not explorable. -/
theorem ringFamily_not_explorable : ¬ IsExplorable ringFamily := by
  refine not_isExplorable_of_not_conditionC ringFamily_infinite ?_
  intro hC
  have hv0 : 0 < (canonEnum ringFamily 0).1.size := (canonEnum ringFamily 0).1.valid.nonempty
  obtain ⟨k, _, m, hm⟩ := hC 0 ⟨0, hv0⟩
  have hmem0 : canonEnum ringFamily 0 ∈ ringFamily := canonEnum_mem ringFamily_infinite 0
  have hmem1 : canonEnum ringFamily (m + 1) ∈ ringFamily :=
    canonEnum_mem ringFamily_infinite (m + 1)
  rcases hmem0 with ⟨a, ha⟩
  rcases hmem1 with ⟨b, hb⟩
  have hw0 : 0 < (canonEnum ringFamily (m + 1)).1.size :=
    (canonEnum ringFamily (m + 1)).1.valid.nonempty
  apply hm (m + 1) (Nat.lt_succ_self m) ⟨0, hw0⟩
  obtain ⟨e₁⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso (ringGraph (a + 3) (by omega)))
  obtain ⟨e₂⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso (ringGraph (b + 3) (by omega)))
  have hcast : ∀ (G₁ G₂ : CanonGraph) (hG : G₁ = G₂) (u : Fin G₂.1.size),
      truncatedView G₂.1.toPortNumbering u k =
        truncatedView G₁.1.toPortNumbering
          (Fin.cast (congrArg (fun G : CanonGraph => G.1.size) hG.symm) u) k := by
    rintro _ _ rfl _; rfl
  have htv1 : truncatedView (canonEnum ringFamily 0).1.toPortNumbering ⟨0, hv0⟩ k =
      truncatedView (ringGraph (a + 3) (by omega)).toPortNumbering
        (e₁.toEquiv.symm (Fin.cast (congrArg (fun G : CanonGraph => G.1.size) ha.symm) ⟨0, hv0⟩))
        k := by
    have h1 := truncatedView_of_portIso e₁
      (e₁.toEquiv.symm (Fin.cast (congrArg (fun G : CanonGraph => G.1.size) ha.symm) ⟨0, hv0⟩)) k
    rw [Equiv.apply_symm_apply] at h1
    exact (hcast _ _ ha ⟨0, hv0⟩).trans h1.symm
  have htv2 : truncatedView (canonEnum ringFamily (m + 1)).1.toPortNumbering ⟨0, hw0⟩ k =
      truncatedView (ringGraph (b + 3) (by omega)).toPortNumbering
        (e₂.toEquiv.symm (Fin.cast (congrArg (fun G : CanonGraph => G.1.size) hb.symm) ⟨0, hw0⟩))
        k := by
    have h2 := truncatedView_of_portIso e₂
      (e₂.toEquiv.symm (Fin.cast (congrArg (fun G : CanonGraph => G.1.size) hb.symm) ⟨0, hw0⟩)) k
    rw [Equiv.apply_symm_apply] at h2
    exact (hcast _ _ hb ⟨0, hw0⟩).trans h2.symm
  rw [htv1, htv2]
  exact ringGraph_truncatedView_eq (a + 3) (b + 3) (by omega) (by omega) _ _ k

/-! ### Example 2: The family of all finite trees (`main.tex:123-125`) -/

private theorem starGraph_isTree (n : ℕ) : (starGraph n).toSimpleGraph.IsTree := by
  refine ⟨(starGraph n).valid.connected, fun v c hc => ?_⟩
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have htailLen : c.support.tail.length = c.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]
    omega
  have htailGet : ∀ i (hi : i < c.length),
      c.support.tail[i]'(htailLen.symm ▸ hi) = c.getVert (i + 1) := by
    intro i hi
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
  have hstep_zero : ∀ i < c.length,
      ((c.getVert i).val = 0 → (c.getVert (i + 1)).val ≠ 0) ∧
      ((c.getVert i).val ≠ 0 → (c.getVert (i + 1)).val = 0) := by
    intro i hi
    have hadj := c.adj_getVert_succ hi
    rw [starGraph_adj_iff] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun hne => absurd h1 hne⟩
    · exact ⟨fun hz => absurd hz h1, fun _ => h2⟩
  by_cases hv : v.val = 0
  · have h0 : (c.getVert 0).val = 0 := by simpa using hv
    have h1 : (c.getVert 1).val ≠ 0 := (hstep_zero 0 (by omega)).1 h0
    have h2 : (c.getVert 2).val = 0 := (hstep_zero 1 (by omega)).2 h1
    have hlast : (c.getVert c.length).val = 0 := by simpa using hv
    have heq : c.support.tail[1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
      rw [htailGet 1 (by omega), htailGet (c.length - 1) (by omega)]
      have hc1 : c.length - 1 + 1 = c.length := by omega
      rw [hc1]
      exact Fin.ext (h2.trans hlast.symm)
    have hidx := (List.Nodup.getElem_inj_iff hnd).1 heq
    omega
  · have h0 : (c.getVert 0).val ≠ 0 := by simpa using hv
    have h1 : (c.getVert 1).val = 0 := (hstep_zero 0 (by omega)).2 h0
    have h2 : (c.getVert 2).val ≠ 0 := (hstep_zero 1 (by omega)).1 h1
    have h3 : (c.getVert 3).val = 0 := (hstep_zero 2 (by omega)).2 h2
    have heq : c.support.tail[0]'(by omega) = c.support.tail[2]'(by omega) := by
      rw [htailGet 0 (by omega), htailGet 2 (by omega)]
      exact Fin.ext (h1.trans h3.symm)
    have hidx := (List.Nodup.getElem_inj_iff hnd).1 heq
    omega

/-- Convert a valid port-coded walk `followWalk N u w = some v` into a `SimpleGraph.Walk`. -/
private def walkOfFollowWalk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) :
    ∀ (u v : V) (w : List (ℕ × ℕ)), followWalk N u w = some v → G.Walk u v
  | u, v, [], h => by
    rw [followWalk_nil, Option.some.injEq] at h
    exact h ▸ .nil
  | u, v, (p, q) :: rest, h => by
    rw [followWalk_cons] at h
    split_ifs at h with hp hq
    · exact .cons (stepAdj N u ⟨p, hp⟩) (walkOfFollowWalk N _ v rest h)

private theorem walkOfFollowWalk_cons {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (u v : V) (p q : ℕ) (rest : List (ℕ × ℕ))
    (hp : p < G.degree u) (hq : (entryPort N u ⟨p, hp⟩).val = q)
    (h : followWalk N u ((p, q) :: rest) = some v)
    (h' : followWalk N (stepVertex N u ⟨p, hp⟩) rest = some v) :
    walkOfFollowWalk N u v ((p, q) :: rest) h =
      .cons (stepAdj N u ⟨p, hp⟩) (walkOfFollowWalk N _ v rest h') := by
  dsimp only [walkOfFollowWalk]
  rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]

private theorem walkOfFollowWalk_length {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) :
    ∀ (u v : V) (w : List (ℕ × ℕ)) (h : followWalk N u w = some v),
      (walkOfFollowWalk N u v w h).length = w.length
  | u, v, [], h => by
    have huv : u = v := Option.some.inj (by simpa using h)
    subst huv
    rfl
  | u, v, (p, q) :: rest, h => by
    have h' := h
    rw [followWalk_cons] at h'
    split_ifs at h' with hp hq
    · rw [walkOfFollowWalk_cons N u v p q rest hp hq h h', SimpleGraph.Walk.length_cons,
        walkOfFollowWalk_length N _ v rest]
      rfl

private theorem walkOfFollowWalk_injective {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) :
    ∀ (w₁ w₂ : List (ℕ × ℕ)) (u v : V)
      (h₁ : followWalk N u w₁ = some v) (h₂ : followWalk N u w₂ = some v),
      walkOfFollowWalk N u v w₁ h₁ = walkOfFollowWalk N u v w₂ h₂ → w₁ = w₂ := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ u v h₁ h₂ heq
    have hlen := congrArg SimpleGraph.Walk.length heq
    rw [walkOfFollowWalk_length, walkOfFollowWalk_length] at hlen
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons s₁ r₁ ih =>
    intro w₂ u v h₁ h₂ heq
    cases w₂ with
    | nil =>
      have hlen := congrArg SimpleGraph.Walk.length heq
      rw [walkOfFollowWalk_length, walkOfFollowWalk_length] at hlen
      simp at hlen
    | cons s₂ r₂ =>
      rcases s₁ with ⟨p₁, q₁⟩
      rcases s₂ with ⟨p₂, q₂⟩
      have h₁' := h₁
      have h₂' := h₂
      rw [followWalk_cons] at h₁' h₂'
      split_ifs at h₁' with hp₁ hq₁
      split_ifs at h₂' with hp₂ hq₂
      rw [walkOfFollowWalk_cons N u v p₁ q₁ r₁ hp₁ hq₁ h₁ h₁',
          walkOfFollowWalk_cons N u v p₂ q₂ r₂ hp₂ hq₂ h₂ h₂'] at heq
      rcases SimpleGraph.Walk.cons.inj heq with ⟨hstepEq, htailHeq⟩
      have hpFin : (⟨p₁, hp₁⟩ : Fin (G.degree u)) = ⟨p₂, hp₂⟩ :=
        stepVertex_injective N u hstepEq
      have hpEq : p₁ = p₂ := congrArg Fin.val hpFin
      subst hpEq
      have hqEq : q₁ = q₂ := hq₁.symm.trans hq₂
      subst hqEq
      have hrEq : r₁ = r₂ := ih r₂ (stepVertex N u ⟨p₁, hp₁⟩) v h₁' h₂' (eq_of_heq htailHeq)
      rw [hrEq]

private theorem walkOfFollowWalk_isPath_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (hAcyc : G.IsAcyclic) :
    ∀ (w : List (ℕ × ℕ)) (u v : V) (h : followWalk N u w = some v),
      IsNonBacktracking w → (walkOfFollowWalk N u v w h).IsPath := by
  classical
  intro w
  induction w with
  | nil =>
    intro u v h _
    have huv : u = v := Option.some.inj (by simpa using h)
    subst huv
    exact SimpleGraph.Walk.IsPath.nil
  | cons s rest ih =>
    intro u v h hnb
    rcases s with ⟨p₀, q₀⟩
    have h' := h
    rw [followWalk_cons] at h'
    split_ifs at h' with hp₀ hq₀
    rw [walkOfFollowWalk_cons N u v p₀ q₀ rest hp₀ hq₀ h h']
    cases rest with
    | nil =>
      have huv : stepVertex N u ⟨p₀, hp₀⟩ = v := Option.some.inj (by simpa using h')
      subst huv
      refine SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil ?_
      simp [G.ne_of_adj (stepAdj N u ⟨p₀, hp₀⟩)]
    | cons s₁ rest₁ =>
      rcases s₁ with ⟨p₁, q₁⟩
      have hnb_rest : IsNonBacktracking ((p₁, q₁) :: rest₁) := hnb.2
      have hne_pq : p₁ ≠ q₀ := hnb.1
      have hpath_tail : (walkOfFollowWalk N (stepVertex N u ⟨p₀, hp₀⟩) v
          ((p₁, q₁) :: rest₁) h').IsPath := ih _ v h' hnb_rest
      refine SimpleGraph.Walk.IsPath.cons hpath_tail ?_
      intro hu_mem
      let u₁ := stepVertex N u ⟨p₀, hp₀⟩
      let tail := walkOfFollowWalk N u₁ v ((p₁, q₁) :: rest₁) h'
      have hpath_take : (tail.takeUntil u hu_mem).IsPath := hpath_tail.takeUntil hu_mem
      have hadj_back : G.Adj u₁ u := (stepAdj N u ⟨p₀, hp₀⟩).symm
      have hpath_edge : (SimpleGraph.Walk.cons hadj_back .nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simp [G.ne_of_adj hadj_back])
      have hEq : tail.takeUntil u hu_mem = SimpleGraph.Walk.cons hadj_back .nil :=
        congrArg Subtype.val
          ((hAcyc.subsingleton_path u₁ u).elim ⟨tail.takeUntil u hu_mem, hpath_take⟩
            ⟨_, hpath_edge⟩)
      have h'' := h'
      rw [followWalk_cons] at h''
      split_ifs at h'' with hp₁ hq₁
      have htail_eq : tail =
          SimpleGraph.Walk.cons (stepAdj N u₁ ⟨p₁, hp₁⟩)
            (walkOfFollowWalk N (stepVertex N u₁ ⟨p₁, hp₁⟩) v rest₁ h'') :=
        walkOfFollowWalk_cons N u₁ v p₁ q₁ rest₁ hp₁ hq₁ h' h''
      have hne_u1_u : u₁ ≠ u := G.ne_of_adj hadj_back
      have htake_cons :
          (SimpleGraph.Walk.cons (stepAdj N u₁ ⟨p₁, hp₁⟩)
            (walkOfFollowWalk N (stepVertex N u₁ ⟨p₁, hp₁⟩) v rest₁ h'')).takeUntil u
            (htail_eq ▸ hu_mem) =
          SimpleGraph.Walk.cons hadj_back .nil := by
        have : ∀ (p q : G.Walk u₁ v) (hpq : p = q) (hm : u ∈ p.support),
            q.takeUntil u (hpq ▸ hm) = p.takeUntil u hm := by
          rintro _ _ rfl _; rfl
        exact (this tail _ htail_eq hu_mem).trans hEq
      have hmem_rest :
          u ∈ (walkOfFollowWalk N (stepVertex N u₁ ⟨p₁, hp₁⟩) v rest₁ h'').support := by
        have hm' : u ∈ (SimpleGraph.Walk.cons (stepAdj N u₁ ⟨p₁, hp₁⟩)
            (walkOfFollowWalk N (stepVertex N u₁ ⟨p₁, hp₁⟩) v rest₁ h'')).support :=
          htail_eq ▸ hu_mem
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm'
        exact hm'.resolve_left hne_u1_u.symm
      rw [SimpleGraph.Walk.takeUntil_cons (h := hne_u1_u) (hwp := hmem_rest)] at htake_cons
      rcases SimpleGraph.Walk.cons.inj htake_cons with ⟨hu2_eq_u, _⟩
      have hu_eq : stepVertex N u₁ (entryPort N u ⟨p₀, hp₀⟩) = u :=
        stepVertex_entryPort N u ⟨p₀, hp₀⟩
      have hfin : (⟨p₁, hp₁⟩ : Fin (G.degree u₁)) = entryPort N u ⟨p₀, hp₀⟩ :=
        stepVertex_injective N u₁ (hu2_eq_u.trans hu_eq.symm)
      exact hne_pq ((congrArg Fin.val hfin).trans hq₀)

/-- Convert any graph walk `p : G.Walk u v` into a port-coded walk. -/
private noncomputable def portWalkOfWalk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) : ∀ {u v : V}, G.Walk u v → List (ℕ × ℕ)
  | _, _, .nil => []
  | u, _, .cons hadj rest =>
    let p := (exists_port_of_adj N hadj).choose
    (p.val, (entryPort N u p).val) :: portWalkOfWalk N rest

private theorem portWalkOfWalk_length {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) : ∀ {u v : V} (p : G.Walk u v), (portWalkOfWalk N p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [portWalkOfWalk, portWalkOfWalk_length N rest]

private theorem followWalk_portWalkOfWalk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) :
    ∀ {u v : V} (p : G.Walk u v), followWalk N u (portWalkOfWalk N p) = some v
  | u, _, .nil => followWalk_nil N u
  | u, v, .cons hadj rest => by
    dsimp only [portWalkOfWalk]
    rw [followWalk_cons]
    set pr := (exists_port_of_adj N hadj).choose
    have hpr : stepVertex N u pr = _ := (exists_port_of_adj N hadj).choose_spec
    rw [dite_eq_left_of_eq_true (eq_true pr.isLt), ite_eq_left_iff.2 (fun h => absurd rfl h)]
    have hstep : stepVertex N u ⟨pr.val, pr.isLt⟩ = _ := hpr
    rw [hstep]
    exact followWalk_portWalkOfWalk N rest

private theorem isNonBacktracking_portWalkOfWalk_of_isPath {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → IsNonBacktracking (portWalkOfWalk N p)
  | _, _, .nil, _ => trivial
  | _, _, .cons _ .nil, _ => trivial
  | u, _, @SimpleGraph.Walk.cons _ _ _ u₁ _ h₁ (@SimpleGraph.Walk.cons _ _ _ u₂ _ h₂ rest), hp => by
    have htail : (SimpleGraph.Walk.cons h₂ rest).IsPath := hp.of_cons
    refine ⟨?_, isNonBacktracking_portWalkOfWalk_of_isPath N _ htail⟩
    set p₀ := (exists_port_of_adj N h₁).choose
    have hp₀ : stepVertex N u p₀ = u₁ := (exists_port_of_adj N h₁).choose_spec
    set p₁ := (exists_port_of_adj N h₂).choose
    have hp₁ : stepVertex N u₁ p₁ = u₂ := (exists_port_of_adj N h₂).choose_spec
    intro heq
    have hu_not_mem : u ∉ (SimpleGraph.Walk.cons h₂ rest).support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hu2_mem : u₂ ∈ (SimpleGraph.Walk.cons h₂ rest).support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
    have hne : u ≠ u₂ := fun h => hu_not_mem (h ▸ hu2_mem)
    have hcast : ∀ (x : V) (hx : stepVertex N u p₀ = x) (q : Fin (G.degree x)),
        q.val = (entryPort N u p₀).val → stepVertex N x q = u := by
      rintro _ rfl q hqv
      have hq : q = entryPort N u p₀ := Fin.ext hqv
      rw [hq]
      exact stepVertex_entryPort N u p₀
    exact hne ((hcast u₁ hp₀ p₁ heq).symm.trans hp₁)

private theorem path_prefix_of_le {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v), p.IsPath → k ≤ p.length →
      ∃ z, ∃ q : G.Walk u z, q.IsPath ∧ q.length = k ∧ ∀ x ∈ q.support, x ∈ p.support := by
  intro k
  induction k with
  | zero =>
    intro u _ p _ _
    exact ⟨u, .nil, SimpleGraph.Walk.IsPath.nil, rfl, fun x hx => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ SimpleGraph.Walk.start_mem_support p⟩
  | succ k ih =>
    intro u v p hp hk
    cases p with
    | nil => simp at hk
    | cons h rest =>
      obtain ⟨z, q, hq, hqlen, hqsub⟩ := ih rest hp.of_cons (by simp at hk; omega)
      have hu_not : u ∉ q.support := by
        intro hmem
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hqsub u hmem)
      refine ⟨z, .cons h q, SimpleGraph.Walk.IsPath.cons hq hu_not, by simp [hqlen], fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_cons] at hx ⊢
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hqsub x hxt)

/-- If two finite trees share the same truncated view at depth `T₁.size + 1` from vertices `v₁, v₂`,
then `T₂.size ≤ T₁.size`. -/
private theorem size_le_of_tree_truncatedView_eq {T₁ T₂ : FinPortGraph}
    (hT₁ : T₁.toSimpleGraph.IsTree) (hT₂ : T₂.toSimpleGraph.IsTree)
    (v₁ : Fin T₁.size) (v₂ : Fin T₂.size)
    (htv : truncatedView T₁.toPortNumbering v₁ (T₁.size + 1) =
      truncatedView T₂.toPortNumbering v₂ (T₁.size + 1)) :
    T₂.size ≤ T₁.size := by
  classical
  have hlen_lt_T1 :
      ∀ w ∈ truncatedView T₁.toPortNumbering v₁ (T₁.size + 1), w.length < T₁.size := by
    intro w hw
    rw [mem_truncatedView_iff] at hw
    obtain ⟨_, hnb, hsome⟩ := hw
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
    have hpath := walkOfFollowWalk_isPath_of_isAcyclic T₁.toPortNumbering hT₁.isAcyclic
      w v₁ u hu hnb
    have hcard := hpath.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, walkOfFollowWalk_length, Fintype.card_fin] at hcard
    omega
  have hpath_for : ∀ z : Fin T₂.size, ∃ w ∈ truncatedView T₁.toPortNumbering v₁ (T₁.size + 1),
      followWalk T₂.toPortNumbering v₂ w = some z := by
    intro z
    obtain ⟨walk⟩ := hT₂.connected.preconnected v₂ z
    let p := walk.toPath
    have hp_lt : p.1.length < T₁.size := by
      by_contra hge
      push Not at hge
      obtain ⟨z', pref, hpref_path, hpref_len, _⟩ := path_prefix_of_le T₁.size p.1 p.2 hge
      let w := portWalkOfWalk T₂.toPortNumbering pref
      have hw_mem : w ∈ truncatedView T₂.toPortNumbering v₂ (T₁.size + 1) := by
        rw [mem_truncatedView_iff]
        exact ⟨by rw [portWalkOfWalk_length, hpref_len]; omega,
          isNonBacktracking_portWalkOfWalk_of_isPath T₂.toPortNumbering pref hpref_path,
          by rw [followWalk_portWalkOfWalk]; rfl⟩
      have hw_len := hlen_lt_T1 w (htv.symm ▸ hw_mem)
      rw [portWalkOfWalk_length, hpref_len] at hw_len
      omega
    let w := portWalkOfWalk T₂.toPortNumbering p.1
    refine ⟨w, htv.symm ▸ ?_, followWalk_portWalkOfWalk T₂.toPortNumbering p.1⟩
    rw [mem_truncatedView_iff]
    exact ⟨by rw [portWalkOfWalk_length]; omega,
      isNonBacktracking_portWalkOfWalk_of_isPath T₂.toPortNumbering p.1 p.2,
      by rw [followWalk_portWalkOfWalk]; rfl⟩
  let f : Fin T₂.size → Fin T₁.size := fun z =>
    let w := (hpath_for z).choose
    have hw := (mem_truncatedView_iff _ _ _ _).1 (hpath_for z).choose_spec.1
    (Option.isSome_iff_exists.1 hw.2.2).choose
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ heq
    let w₁ := (hpath_for z₁).choose
    let hw₁ := (hpath_for z₁).choose_spec
    let w₂ := (hpath_for z₂).choose
    let hw₂ := (hpath_for z₂).choose_spec
    have hmem₁ := (mem_truncatedView_iff _ _ _ _).1 hw₁.1
    have hmem₂ := (mem_truncatedView_iff _ _ _ _).1 hw₂.1
    have hu₁ : followWalk T₁.toPortNumbering v₁ w₁ = some (f z₁) :=
      (Option.isSome_iff_exists.1 hmem₁.2.2).choose_spec
    have hu₂ : followWalk T₁.toPortNumbering v₁ w₂ = some (f z₂) :=
      (Option.isSome_iff_exists.1 hmem₂.2.2).choose_spec
    have hu₂' : followWalk T₁.toPortNumbering v₁ w₂ = some (f z₁) := heq ▸ hu₂
    have hp₁ := walkOfFollowWalk_isPath_of_isAcyclic T₁.toPortNumbering hT₁.isAcyclic
      w₁ v₁ (f z₁) hu₁ hmem₁.2.1
    have hp₂ := walkOfFollowWalk_isPath_of_isAcyclic T₁.toPortNumbering hT₁.isAcyclic
      w₂ v₁ (f z₁) hu₂' hmem₂.2.1
    have hwalkEq : walkOfFollowWalk T₁.toPortNumbering v₁ (f z₁) w₁ hu₁ =
        walkOfFollowWalk T₁.toPortNumbering v₁ (f z₁) w₂ hu₂' :=
      congrArg Subtype.val ((hT₁.isAcyclic.subsingleton_path v₁ (f z₁)).elim ⟨_, hp₁⟩ ⟨_, hp₂⟩)
    have hwEq : w₁ = w₂ := walkOfFollowWalk_injective T₁.toPortNumbering w₁ w₂ v₁ (f z₁) hu₁ hu₂'
      hwalkEq
    have hzEq : some z₁ = some z₂ :=
      hw₁.2.symm.trans ((congrArg (followWalk T₂.toPortNumbering v₂) hwEq).trans hw₂.2)
    exact Option.some.inj hzEq
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj

/-- The infinite family of all finite trees (`main.tex:123-125`). -/
def treeFamily : Set CanonGraph :=
  { G : CanonGraph | G.1.toSimpleGraph.IsTree }

/-- `treeFamily` is infinite (witnessed by all star graphs). -/
theorem treeFamily_infinite : treeFamily.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => canonRep (starGraph n)) ?_ ?_
  · intro a b h
    have hs := congrArg (fun G : CanonGraph => G.1.size) h
    rw [canonRep_size, canonRep_size, starGraph_size, starGraph_size] at hs
    omega
  · intro n
    obtain ⟨e⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso (starGraph n))
    let gIso : (starGraph n).toSimpleGraph ≃g (canonRep (starGraph n)).1.toSimpleGraph :=
      ⟨e.toEquiv, fun {u v} => (e.adj_iff u v).symm⟩
    exact (SimpleGraph.Iso.isTree_iff gIso).1 (starGraph_isTree n)

/-- `treeFamily` satisfies Pelc's Condition `C`. -/
theorem treeFamily_satisfiesConditionC : SatisfiesConditionC treeFamily := by
  intro i v
  have hTi : (canonEnum treeFamily i).1.toSimpleGraph.IsTree :=
    canonEnum_mem treeFamily_infinite i
  obtain ⟨m, hm⟩ :=
    exists_forall_canonEnum_size_gt treeFamily_infinite (canonEnum treeFamily i).1.size
  refine ⟨(canonEnum treeFamily i).1.size + 1, Nat.succ_pos _, m, fun j hj w htv => ?_⟩
  have hTj : (canonEnum treeFamily j).1.toSimpleGraph.IsTree :=
    canonEnum_mem treeFamily_infinite j
  have hle := size_le_of_tree_truncatedView_eq hTi hTj v w htv
  have hgt := hm j hj
  omega

/-- **Introduction Example 2 (`main.tex:123-125`)**: the infinite family of all finite trees is
explorable. -/
theorem treeFamily_isExplorable : IsExplorable treeFamily :=
  (isExplorable_iff_conditionC treeFamily_infinite).2 treeFamily_satisfiesConditionC

end Papers.arxiv_2303_10394

end
