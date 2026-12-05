module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16651.CycleBounds
public import Papers.arxiv_2312_16651.HColored

/-!
# Theta-Type Digraphs and Their Monochromatic Subdivision Bounds

This module formalizes theta-type digraphs and the bound $\kappa^H(D) \le 1$ ($H = \Delta_C$) from
Section 3 (lines 1236–1299) and Figure 9 (lines 1309–1375) of `arXiv:2312.16651v1` (*The
kernel-subdivision number of a digraph*, by Teresa I. Hoekstra-Mendoza, Miguel E.
Licona-Velázquez, and Rocío Rojas-Monroy), proved under standard Lean axioms:

1. **Theta-type digraphs** (`pathArcSet`, `IsThetaDigraph`): digraphs formed by gluing a directed
   path `γ` between two distinct vertices `x ≠ y` of a directed cycle `C` whose interior vertices
   are disjoint from `C`.
2. **Feedback-arc bound** (`exists_isAcyclic_sdiff_singleton_of_isThetaDigraph`,
   `hKernelSubdivisionNumber_le_one_of_isThetaDigraph`): deleting a single arc from any theta-type
   digraph leaves an acyclic digraph, yielding $\kappa_{\mathrm{mono}}(D) \le 1$ and
   $\kappa^{\Delta_C}(D) \le 1$ for every edge coloring.
3. **Figure 9 instantiation** (`thetaExample7`, `isThetaDigraph_thetaExample7`,
   `hKernelSubdivisionNumber_thetaExample7_le_one`): explicit verification for the 7-vertex
   theta-type component from Figure 9 (`1..7` shifted to `0..6`).

## Source correspondence

- Section 3, Theta-type digraphs and Theorem $\kappa^H(G) \le 1$ (lines 1236–1299) and Figure 9
  component 1 (lines 1309–1375): `pathArcSet`, `IsThetaDigraph`,
  `exists_isAcyclic_sdiff_singleton_of_isThetaDigraph`,
  `hKernelSubdivisionNumber_le_one_of_isThetaDigraph`, `thetaExample7`,
  `isThetaDigraph_thetaExample7`, `hKernelSubdivisionNumber_thetaExample7_le_one`.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Theta-Type Digraphs and $\kappa^H(D) \le 1$ -/

section ThetaDigraphs
variable {V : Type*}

/-- The set of directed arcs `(u, v)` traversed consecutively along a vertex list `γ : List V`. -/
def pathArcSet (γ : List V) : Set (V × V) :=
  {e : V × V | e ∈ γ.zip γ.tail}

/-- Definitional unfolding of `pathArcSet`. -/
theorem pathArcSet_def (γ : List V) : pathArcSet γ = {e : V × V | e ∈ γ.zip γ.tail} := by rfl

/-- Membership characterization for `pathArcSet`. -/
@[simp, grind =]
theorem mem_pathArcSet_iff {γ : List V} {u v : V} :
    (u, v) ∈ pathArcSet γ ↔ (u, v) ∈ γ.zip γ.tail := by rfl

/-- Index characterization of `pathArcSet γ`. -/
theorem mem_pathArcSet_iff_getElem {γ : List V} {u v : V} :
    (u, v) ∈ pathArcSet γ ↔
      ∃ (i : ℕ) (hi : i + 1 < γ.length), γ[i]'(by omega) = u ∧ γ[i + 1]'hi = v := by
  rw [mem_pathArcSet_iff, List.mem_iff_getElem]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨i, hi, hu, hv⟩ ↦ ?_⟩
  · simp only [List.length_zip, List.length_tail] at hi
    have hi' : i + 1 < γ.length := by omega
    rw [List.getElem_zip, List.getElem_tail] at heq
    obtain ⟨hu, hv⟩ := Prod.mk.injEq _ _ _ _ |>.mp heq
    exact ⟨i, hi', hu, hv⟩
  · refine ⟨i, ?_, ?_⟩
    · simp only [List.length_zip, List.length_tail]; omega
    · rw [List.getElem_zip, List.getElem_tail, hu, hv]

/-- A digraph `D` is a **theta-type digraph** if it is obtained by gluing a directed path `γ` of
length at least `1` (`2 ≤ γ.length`) between two distinct vertices `x ≠ y` of a directed cycle `C`
whose interior vertices are disjoint from `C`. -/
def IsThetaDigraph (D : Digraph V) : Prop :=
  ∃ (C : List V) (x y : V) (γ : List V),
    D.IsDirectedCycle C ∧ x ∈ C ∧ y ∈ C ∧ x ≠ y ∧
    2 ≤ γ.length ∧ γ.Nodup ∧ γ.IsChain D.Adj ∧ γ.head? = some x ∧ γ.getLast? = some y ∧
    (∀ z ∈ γ, z ∈ C → z = x ∨ z = y) ∧
    ∀ u v : V, D.Adj u v ↔ (u, v) ∈ cycleArcSet C ∨ (u, v) ∈ pathArcSet γ

/-- Definitional unfolding of `IsThetaDigraph`. -/
theorem isThetaDigraph_def (D : Digraph V) :
    IsThetaDigraph D =
      (∃ (C : List V) (x y : V) (γ : List V),
        D.IsDirectedCycle C ∧ x ∈ C ∧ y ∈ C ∧ x ≠ y ∧
        2 ≤ γ.length ∧ γ.Nodup ∧ γ.IsChain D.Adj ∧ γ.head? = some x ∧ γ.getLast? = some y ∧
        (∀ z ∈ γ, z ∈ C → z = x ∨ z = y) ∧
        ∀ u v : V, D.Adj u v ↔ (u, v) ∈ cycleArcSet C ∨ (u, v) ∈ pathArcSet γ) := by rfl

/-- Deleting a single arc from any theta-type digraph yields an acyclic digraph. -/
theorem exists_isAcyclic_sdiff_singleton_of_isThetaDigraph {D : Digraph V}
    (hD : IsThetaDigraph D) :
    ∃ b a : V, D.Adj b a ∧ (D \ Digraph.ofArcSet {(b, a)}).IsAcyclic := by
  classical
  obtain ⟨C, x, y, γ, hC, hxC, hyC, hxy, hγ_len, hγ_nd, _, hγ_hd, hγ_gl, hdisj, hadj_iff⟩ := hD
  obtain ⟨k, hk, hCk⟩ := List.mem_iff_getElem.mp hxC
  let C' : List V := C.rotate k
  have hC' : D.IsDirectedCycle C' := hC.rotate k
  have hC'_len : C'.length = C.length := List.length_rotate C k
  have hC'_pos : 0 < C'.length := hC'.isDirectedPath.length_pos
  have hC'0 : C'[0]'hC'_pos = x := by
    dsimp [C']; simp [Nat.mod_eq_of_lt hk, hCk]
  have hxC' : x ∈ C' := List.mem_rotate.mpr hxC
  have hyC' : y ∈ C' := List.mem_rotate.mpr hyC
  have harc_C' : cycleArcSet C' = cycleArcSet C := cycleArcSet_rotate C k
  let b : V := C'.getLast hC'.ne_nil
  have hbx : D.Adj b x := by
    have hhd : C'.head hC'.ne_nil = x := by rw [List.head_eq_getElem, hC'0]
    exact hhd ▸ hC'.adj_getLast_head
  have hb_elem : C'[C'.length - 1]'(by omega) = b := (List.getLast_eq_getElem hC'.ne_nil).symm
  let rk : V → ℕ := fun v ↦ if v ∈ C' then C'.idxOf v * (γ.length + 1) else γ.idxOf v
  have hx_idx : C'.idxOf x = 0 := by
    simpa [hC'0] using hC'.nodup.idxOf_getElem 0 hC'_pos
  have hy_idx_pos : 1 ≤ C'.idxOf y := by
    have hylt : C'.idxOf y < C'.length := List.idxOf_lt_length_iff.mpr hyC'
    have hy0 : C'.idxOf y ≠ 0 := by
      intro hz
      have hy_get := List.getElem_idxOf hylt
      simp only [hz, hC'0] at hy_get
      exact hxy hy_get
    omega
  have hγ0 : γ[0]'(by omega) = x := by
    have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)) (l := γ)
    rw [hγ_hd, Option.some.injEq] at this
    rw [← List.head_eq_getElem, this]
  have hγlast : γ[γ.length - 1]'(by omega) = y := by
    have := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)) (l := γ)
    rw [hγ_gl, Option.some.injEq] at this
    rw [← List.getLast_eq_getElem, this]
  have hlt : ∀ u v : V, (D \ Digraph.ofArcSet {(b, x)}).Adj u v → rk u < rk v := by
    intro u v ⟨huv, hnot⟩
    rw [Digraph.ofArcSet_adj, Set.mem_singleton_iff] at hnot
    rcases (hadj_iff u v).mp huv with hCmem | hγmem
    · rw [← harc_C'] at hCmem
      obtain ⟨i, hi, rfl, hv_eq⟩ := mem_cycleArcSet_iff_getElem.mp hCmem
      have huC' : C'[i] ∈ C' := List.getElem_mem hi
      have hvC' : v ∈ C' := hv_eq ▸ List.getElem_mem _
      have hidx_u : C'.idxOf C'[i] = i := hC'.nodup.idxOf_getElem i hi
      by_cases hi1 : i + 1 < C'.length
      · have hv_eq' : C'[i + 1]'hi1 = v := by simpa [Nat.mod_eq_of_lt hi1] using hv_eq
        have hidx_v : C'.idxOf v = i + 1 := hv_eq' ▸ hC'.nodup.idxOf_getElem (i + 1) hi1
        simp only [rk, huC', hvC', ↓reduceIte, hidx_u, hidx_v]
        nlinarith
      · have hilast : i = C'.length - 1 := by omega
        have hu_b : C'[i] = b := by subst hilast; exact hb_elem
        have hv_x : v = x := by
          have hmod : (i + 1) % C'.length = 0 := by
            rw [show i + 1 = C'.length by omega, Nat.mod_self]
          simpa [hmod, hC'0] using hv_eq.symm
        exact (hnot (Prod.ext hu_b hv_x)).elim
    · obtain ⟨j, hj, rfl, rfl⟩ := mem_pathArcSet_iff_getElem.mp hγmem
      have huγ : γ[j] ∈ γ := List.getElem_mem (by omega)
      have hvγ : γ[j + 1] ∈ γ := List.getElem_mem hj
      have hidx_u : γ.idxOf γ[j] = j := hγ_nd.idxOf_getElem j (by omega)
      have hidx_v : γ.idxOf γ[j + 1] = j + 1 := hγ_nd.idxOf_getElem (j + 1) hj
      have hu_ne_y : γ[j] ≠ y := fun h ↦ by
        have := congrArg (γ.idxOf ·) (h.trans hγlast.symm)
        rw [hidx_u, hγ_nd.idxOf_getElem (γ.length - 1) (by omega)] at this
        omega
      have hv_ne_x : γ[j + 1] ≠ x := fun h ↦ by
        have := congrArg (γ.idxOf ·) (h.trans hγ0.symm)
        rw [hidx_v, hγ_nd.idxOf_getElem 0 (by omega)] at this
        omega
      by_cases huC' : γ[j] ∈ C' <;> by_cases hvC' : γ[j + 1] ∈ C'
      · have hux : γ[j] = x :=
          (hdisj _ huγ (List.mem_rotate.mp huC')).resolve_right hu_ne_y
        have hvy : γ[j + 1] = y :=
          (hdisj _ hvγ (List.mem_rotate.mp hvC')).resolve_left hv_ne_x
        simp only [rk, hux, hvy, hxC', hyC', ↓reduceIte, hx_idx, zero_mul]
        nlinarith
      · have hux : γ[j] = x :=
          (hdisj _ huγ (List.mem_rotate.mp huC')).resolve_right hu_ne_y
        simp only [rk, hux, hxC', hvC', ↓reduceIte, hx_idx, zero_mul, hidx_v]
        omega
      · have hvy : γ[j + 1] = y :=
          (hdisj _ hvγ (List.mem_rotate.mp hvC')).resolve_left hv_ne_x
        simp only [rk, hvy, huC', hyC', ↓reduceIte, hidx_u]
        have hmul : γ.length + 1 ≤ C'.idxOf y * (γ.length + 1) :=
          Nat.le_mul_of_pos_left _ hy_idx_pos
        omega
      · simp only [rk, huC', hvC', ↓reduceIte, hidx_u, hidx_v]
        omega
  refine ⟨b, x, hbx, fun v hvv ↦ ?_⟩
  have htr : ∀ {p q : V}, TransGen (D \ Digraph.ofArcSet {(b, x)}).Adj p q → rk p < rk q := by
    intro p q h
    induction h with
    | single hadj => exact hlt _ _ hadj
    | tail _ hadj ih => exact ih.trans (hlt _ _ hadj)
  exact lt_irrefl _ (htr hvv)

/-- **Theta-type digraph bound**: for every finite colored theta-type digraph `Dc`, both the
color-preserving monochromatic subdivision number $\kappa_{\mathrm{mono}}(D)$ and the $H$-kernel
subdivision number $\kappa^{\Delta_C}(D)$ are at most $1$. -/
theorem hKernelSubdivisionNumber_le_one_of_isThetaDigraph {C : Type*} [Finite V]
    {Dc : HColoredDigraph V C} (hθ : IsThetaDigraph Dc.digraph) :
    monochromaticSubdivisionNumber Dc ≤ 1 ∧
      hKernelSubdivisionNumber (monochromaticColorDigraph C) Dc ≤ 1 := by
  obtain ⟨b, a, hba, hacyc⟩ := exists_isAcyclic_sdiff_singleton_of_isThetaDigraph hθ
  exact hKernelSubdivisionNumber_le_one_of_isAcyclic_sdiff hba hacyc

/-- The 7-vertex theta-type component from Figure 9 (`0→5→4→3→2→1→0` together with `2→6→5`). -/
def thetaExample7 : Digraph (Fin 7) :=
  ⟨fun u v ↦ (u, v) ∈ cycleArcSet [0, 5, 4, 3, 2, 1] ∨ (u, v) ∈ pathArcSet [2, 6, 5]⟩

/-- Adjacency characterization for `thetaExample7`. -/
@[simp, grind =]
theorem thetaExample7_adj (u v : Fin 7) :
    thetaExample7.Adj u v ↔
      (u, v) ∈ cycleArcSet [0, 5, 4, 3, 2, 1] ∨ (u, v) ∈ pathArcSet [2, 6, 5] := by rfl

/-- Witness that `thetaExample7` is a theta-type digraph. -/
theorem isThetaDigraph_thetaExample7 : IsThetaDigraph thetaExample7 := by
  refine ⟨[0, 5, 4, 3, 2, 1], 2, 5, [2, 6, 5], ?_, by decide, by decide, by decide, by decide,
    by decide, ?_, rfl, rfl, ?_, fun _ _ ↦ .rfl⟩
  · refine ⟨List.cons_ne_nil _ _, by decide, ?_,
      Or.inl (by rw [mem_cycleArcSet_iff]; decide)⟩
    simp [List.isChain_cons_cons, mem_cycleArcSet_iff]
  · simp [List.isChain_cons_cons, mem_pathArcSet_iff]
  · intro z hz hC
    fin_cases z <;> simp_all

/-- Every edge coloring of `thetaExample7` has monochromatic subdivision numbers at most `1`. -/
theorem hKernelSubdivisionNumber_thetaExample7_le_one {C : Type*}
    (col : Fin 7 → Fin 7 → C) :
    monochromaticSubdivisionNumber ⟨thetaExample7, col⟩ ≤ 1 ∧
      hKernelSubdivisionNumber (monochromaticColorDigraph C) ⟨thetaExample7, col⟩ ≤ 1 :=
  hKernelSubdivisionNumber_le_one_of_isThetaDigraph isThetaDigraph_thetaExample7

end ThetaDigraphs

end Papers.arxiv_2312_16651
