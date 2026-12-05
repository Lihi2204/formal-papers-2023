module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MaximalBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Maximal `0 (mod 4)` Doubly Eulerian Graphs (Proof 1 & $K_{4,4}$) for arXiv:2304.11021

This module formalizes the structural and circulant isomorphism API for
`completeEquipartiteGraph k 4` ($K_{4,\dots,4}$), Proof 1 of Theorem `thm:max0mod4`, and the
explicit three mutually avoiding Eulerian circuits on $K_{4,4}$ (`k = 2`) from Section 2
(`sec:maximal`) of G. Erskine, T. Griggs, R. Lewis, and J. Tuite,
*Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`, lines 319–343).

## Main declarations

- `Papers.arxiv_2304_11021.completeEquipartiteCirculantSet`
- `Papers.arxiv_2304_11021.completeEquipartite_iso_circulant`
- `Papers.arxiv_2304_11021.completeEquipartite_isDoublyEulerian_of_zero`
- `Papers.arxiv_2304_11021.thm_max0mod4_proof1`
- `Papers.arxiv_2304_11021.k44_mutuallyAvoidingThree`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 319–343):
- `\label{thm:max0mod4}` (Proof 1 and $K_{4,4}$ base case for Proof 2 / Observation).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Structural properties and circulant isomorphism of $K_{4,\dots,4}$ -/

section EquipartiteCirculant

private lemma isAvoidingPair_copy_0mod4 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u u' : V} {C₁ C₂ : G.Walk u u} (h : G.IsAvoidingPair C₁ C₂) (hu : u = u') :
    G.IsAvoidingPair (C₁.copy hu hu) (C₂.copy hu hu) := by
  subst hu; exact h

/-- `completeEquipartiteGraph k 4` is `(4 * (k - 1))`-regular. -/
theorem completeEquipartiteGraph_isRegularOfDegree_four (k : ℕ) :
    (completeEquipartiteGraph k 4).IsRegularOfDegree (4 * (k - 1)) := fun v ↦ by
  rw [degree_completeEquipartiteGraph, mul_comm]

/-- `completeEquipartiteGraph k 4` has `8 * k * (k - 1)` edges for all `k : ℕ`. -/
theorem completeEquipartiteGraph_edgeFinset_card (k : ℕ) :
    (completeEquipartiteGraph k 4).edgeFinset.card = 8 * k * (k - 1) := by
  rw [card_edgeFinset_completeEquipartiteGraph, Nat.choose_two_right]
  have hdvd : 2 ∣ k * (k - 1) := k.even_mul_pred_self.two_dvd
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, Nat.mul_div_cancel_left _ (by decide),
    show 8 * k * (k - 1) = 8 * (k * (k - 1)) by ring, hm]
  ring

/-- `completeEquipartiteGraph k 4` is connected for `2 ≤ k`. -/
theorem completeEquipartiteGraph_connected_four {k : ℕ} (hk : 2 ≤ k) :
    (completeEquipartiteGraph k 4).Connected := by
  let p₀ : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k := ⟨1, by omega⟩
  have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨(p₀, 0)⟩ }
  suffices h0 : ∀ w : Fin k × Fin 4,
      (completeEquipartiteGraph k 4).Reachable (p₀, 0) w from
    (h0 u).symm.trans (h0 v)
  intro w
  by_cases hw : w.1 = p₀
  · have h1 : (completeEquipartiteGraph k 4).Adj (p₀, (0 : Fin 4)) (p₁, 0) := by
      rw [completeEquipartiteGraph_adj]
      exact h01
    have h2 : (completeEquipartiteGraph k 4).Adj (p₁, (0 : Fin 4)) w := by
      rw [completeEquipartiteGraph_adj, hw]
      exact h01.symm
    exact h1.reachable.trans h2.reachable
  · exact (show (completeEquipartiteGraph k 4).Adj (p₀, (0 : Fin 4)) w by
      rw [completeEquipartiteGraph_adj]
      exact Ne.symm hw).reachable

/-- `completeEquipartiteGraph k 4` is an Eulerian graph for `2 ≤ k`. -/
theorem completeEquipartiteGraph_isEulerianGraph_four {k : ℕ} (hk : 2 ≤ k) :
    (completeEquipartiteGraph k 4).IsEulerianGraph := by
  rw [isEulerianGraph_iff]
  refine ⟨completeEquipartiteGraph_connected_four hk, fun v ↦ ?_⟩
  rw [completeEquipartiteGraph_isRegularOfDegree_four k v]
  exact ⟨2 * (k - 1), by ring⟩

/-- Connection set on `ZMod (4 * k)` realizing $K_{4,\dots,4}$ as a circulant graph. -/
def completeEquipartiteCirculantSet (k : ℕ) : Set (ZMod (4 * k)) :=
  {x : ZMod (4 * k) | ZMod.castHom (dvd_mul_left k 4) (ZMod k) x ≠ 0}

private lemma zmod_castHom_mul_add {k : ℕ} (j : Fin 4) (i : Fin k) :
    ZMod.castHom (dvd_mul_left k 4) (ZMod k) ((j.1 * k + i.1 : ℕ) : ZMod (4 * k)) =
      (i.1 : ZMod k) := by
  have hcast : ∀ m : ℕ,
      ZMod.castHom (dvd_mul_left k 4) (ZMod k) (m : ZMod (4 * k)) = (m : ZMod k) := fun m ↦ by
    simp
  rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

/-- Explicit graph isomorphism from `completeEquipartiteGraph k 4` to
`circulantGraph (completeEquipartiteCirculantSet k)` for `1 ≤ k`, sending `(0, 0) ↦ 0`. -/
def completeEquipartite_iso_circulant {k : ℕ} (hk : 1 ≤ k) :
    completeEquipartiteGraph k 4 ≃g circulantGraph (completeEquipartiteCirculantSet k) where
  toFun v := ((v.2.1 * k + v.1.1 : ℕ) : ZMod (4 * k))
  invFun x :=
    (⟨x.val % k, Nat.mod_lt _ hk⟩,
     ⟨x.val / k, Nat.div_lt_of_lt_mul (by
       have : NeZero (4 * k) := ⟨by omega⟩
       have hx := ZMod.val_lt x
       linarith)⟩)
  left_inv v := by
    have hv : v.2.1 * k + v.1.1 < 4 * k := by
      have h1 := v.1.2
      have h2 := v.2.2
      nlinarith
    have : NeZero (4 * k) := ⟨by omega⟩
    have hval : (((v.2.1 * k + v.1.1 : ℕ) : ZMod (4 * k))).val = v.2.1 * k + v.1.1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
    ext
    · simp only [hval]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.1.2]
    · simp only [hval]
      apply le_antisymm
      · rw [Nat.div_le_iff_le_mul_add_pred hk, mul_comm v.2.1 k]
        have h1 : v.1.1 ≤ k - 1 := Nat.le_pred_of_lt v.1.2
        omega
      · rw [Nat.le_div_iff_mul_le hk]
        omega
  right_inv x := by
    have : NeZero (4 * k) := ⟨by omega⟩
    simp only [Nat.div_add_mod', ZMod.natCast_zmod_val]
  map_rel_iff' {u v} := by
    have : NeZero k := ⟨by omega⟩
    have hcast_eq : ∀ a b : Fin k, (a.1 : ZMod k) = (b.1 : ZMod k) ↔ a = b := fun a b ↦ by
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, ZMod.val_natCast, Nat.mod_eq_of_lt b.2] at hv
        exact Fin.ext hv
      · intro h; rw [h]
    dsimp only [Equiv.coe_fn_mk]
    rw [circulantGraph_adj, completeEquipartiteGraph_adj]
    simp only [completeEquipartiteCirculantSet, Set.mem_ofPred_eq, map_sub,
      zmod_castHom_mul_add]
    constructor
    · rintro ⟨_, h | h⟩ huv
      · exact h (by rw [huv, sub_self])
      · exact h (by rw [huv, sub_self])
    · intro huv
      have hne : (u.1.1 : ZMod k) - (v.1.1 : ZMod k) ≠ 0 := by
        intro h
        exact huv ((hcast_eq u.1 v.1).mp (sub_eq_zero.mp h))
      refine ⟨fun heq ↦ ?_, Or.inl hne⟩
      have hc := congrArg (ZMod.castHom (dvd_mul_left k 4) (ZMod k)) heq
      rw [zmod_castHom_mul_add, zmod_castHom_mul_add] at hc
      exact huv ((hcast_eq u.1 v.1).mp hc)

/-- `completeEquipartiteGraph k 4` (`k ≥ 2`) is doubly Eulerian whenever `(0, 0)` admits an
avoiding pair of Eulerian circuits. -/
theorem completeEquipartite_isDoublyEulerian_of_zero {k : ℕ} (hk : 2 ≤ k)
    (h0 : ∃ C₁ C₂ : (completeEquipartiteGraph k 4).Walk (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 0),
      (completeEquipartiteGraph k 4).IsAvoidingPair C₁ C₂) :
    (completeEquipartiteGraph k 4).IsDoublyEulerian := by
  have : NeZero (4 * k) := ⟨by omega⟩
  let φ := completeEquipartite_iso_circulant (k := k) (by omega)
  let Gc := circulantGraph (completeEquipartiteCirculantSet k)
  let _instGc : DecidableRel Gc.Adj := Classical.decRel Gc.Adj
  have heulG : (completeEquipartiteGraph k 4).IsEulerianGraph :=
    completeEquipartiteGraph_isEulerianGraph_four hk
  have heulGc : Gc.IsEulerianGraph := φ.isEulerianGraph_iff.mp heulG
  have hφ0 : φ (⟨0, by omega⟩, 0) = 0 := by simp [φ, completeEquipartite_iso_circulant]
  have h0c : ∃ C₁ C₂ : Gc.Walk 0 0, Gc.IsAvoidingPair C₁ C₂ := by
    obtain ⟨C₁, C₂, h1, h2, hav⟩ := h0
    refine ⟨(C₁.map φ.toHom).copy hφ0 hφ0, (C₂.map φ.toHom).copy hφ0 hφ0, ?_⟩
    exact isAvoidingPair_copy_0mod4 ⟨h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩ hφ0
  have hdGc : Gc.IsDoublyEulerian := by
    refine ⟨heulGc, fun v ↦ ?_⟩
    obtain ⟨C₁, C₂, h1, h2, hav⟩ := h0c
    let ψ : Gc ≃g Gc :=
      { toFun := fun x ↦ x + v
        invFun := fun x ↦ x - v
        left_inv := fun x ↦ add_sub_cancel_right x v
        right_inv := fun x ↦ sub_add_cancel x v
        map_rel_iff' := fun {a b} ↦ by simp [Gc, circulantGraph_adj] }
    have hψ0 : ψ 0 = v := zero_add v
    refine ⟨(C₁.map ψ.toHom).copy hψ0 hψ0, (C₂.map ψ.toHom).copy hψ0 hψ0, ?_⟩
    exact isAvoidingPair_copy_0mod4 ⟨h1.map_iso ψ, h2.map_iso ψ, hav.map_iso ψ⟩ hψ0
  exact φ.isDoublyEulerian_iff.mpr hdGc

end EquipartiteCirculant

/-! ### Theorem `thm:max0mod4`, Proof 1: Direct 4-cycle removal and `+1` shift -/

section ThmMax0Mod4Proof1

private lemma not_mem_fourCycle_set {α : Type*} (x a₀ a₃ b₀ b₁ : α)
    (hx0 : x ≠ a₀) (hx3 : x ≠ a₃) (hy0 : x ≠ b₀) (hy1 : x ≠ b₁) (w : α) :
    s(x, w) ∉ ({s(a₀, b₀), s(a₀, b₁), s(a₃, b₀), s(a₃, b₁)} : Set (Sym2 α)) := by
  intro h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
  rcases h with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
    (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
  all_goals first | exact hx0 h | exact hx3 h | exact hy0 h | exact hy1 h

private lemma even_card_filter_fourCycle {α : Type*} [DecidableEq α] (a₀ a₃ b₀ b₁ : α)
    (ha03 : a₀ ≠ a₃) (hb01 : b₀ ≠ b₁)
    (ha0b0 : a₀ ≠ b₀) (ha0b1 : a₀ ≠ b₁) (ha3b0 : a₃ ≠ b₀) (ha3b1 : a₃ ≠ b₁) (v : α) :
    Even (({s(a₀, b₀), s(a₀, b₁), s(a₃, b₀), s(a₃, b₁)} : Finset (Sym2 α)).filter
      (v ∈ ·)).card := by
  have mem_iff_or : ∀ x y : α, v ∈ s(x, y) ↔ v = x ∨ v = y := fun _ _ ↦ Sym2.mem_iff
  rcases eq_or_ne v a₀ with hv | h1
  · subst hv
    have hm1 : v ∈ s(v, b₀) := Sym2.mem_mk_left _ _
    have hm2 : v ∈ s(v, b₁) := Sym2.mem_mk_left _ _
    have hm3 : v ∉ s(a₃, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha03, ha0b0⟩)
    have hm4 : v ∉ s(a₃, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha03, ha0b1⟩)
    simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (Finset.notMem_empty _),
      Finset.card_empty]
    · exact even_two
    · simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact hb01 h; exact ha0b1 h]
  · rcases eq_or_ne v a₃ with hv | h2
    · subst hv
      have hm1 : v ∉ s(a₀, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha03.symm, ha3b0⟩)
      have hm2 : v ∉ s(a₀, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha03.symm, ha3b1⟩)
      have hm3 : v ∈ s(v, b₀) := Sym2.mem_mk_left _ _
      have hm4 : v ∈ s(v, b₁) := Sym2.mem_mk_left _ _
      simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte]
      rw [Finset.card_pair]
      · exact even_two
      · intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hb01 h; exact ha3b1 h]
    · rcases eq_or_ne v b₀ with hv | h3
      · subst hv
        have hm1 : v ∈ s(a₀, v) := Sym2.mem_mk_right _ _
        have hm2 : v ∉ s(a₀, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha0b0.symm, hb01⟩)
        have hm3 : v ∈ s(a₃, v) := Sym2.mem_mk_right _ _
        have hm4 : v ∉ s(a₃, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha3b0.symm, hb01⟩)
        simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (Finset.notMem_empty _),
          Finset.card_empty]
        · exact even_two
        · simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Sym2.eq_iff]
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact ha03 h; exact ha0b0 h]
      · rcases eq_or_ne v b₁ with hv | h4
        · subst hv
          have hm1 : v ∉ s(a₀, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha0b1.symm, hb01.symm⟩)
          have hm2 : v ∈ s(a₀, v) := Sym2.mem_mk_right _ _
          have hm3 : v ∉ s(a₃, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha3b1.symm, hb01.symm⟩)
          have hm4 : v ∈ s(a₃, v) := Sym2.mem_mk_right _ _
          simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte]
          rw [Finset.card_pair]
          · exact even_two
          · intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ha03 h; exact ha0b1 h]
        · have hm1 : v ∉ s(a₀, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨h1, h3⟩)
          have hm2 : v ∉ s(a₀, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨h1, h4⟩)
          have hm3 : v ∉ s(a₃, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨h2, h3⟩)
          have hm4 : v ∉ s(a₃, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨h2, h4⟩)
          simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte,
            Finset.card_empty]
          exact Even.zero

/-- **Theorem `thm:max0mod4`, Proof 1** (`arXiv:2304.11021`, lines 322–335):
$K_{4,\dots,4}$ (`completeEquipartiteGraph k 4`, `k ≥ 2`) is doubly Eulerian by removing the
4-cycle `{s(a₀, b₀), s(a₀, b₁), s(a₃, b₀), s(a₃, b₁)}`, taking an Eulerian circuit `E` of the
reduced graph at `b₁`, and pairing `a₀, b₀, a₃, b₁, E, b₁, a₀` with the `+1`-shifted swapped
circuit `a₀, b₁, a₁, b₂, σ(E), b₂, a₀`. -/
theorem thm_max0mod4_proof1 {k : ℕ} (hk : 2 ≤ k) :
    (completeEquipartiteGraph k 4).IsDoublyEulerian := by
  classical
  let G := completeEquipartiteGraph k 4
  let p₀ : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k := ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  let a₀ : Fin k × Fin 4 := (p₀, 0)
  let a₁ : Fin k × Fin 4 := (p₀, 1)
  let a₃ : Fin k × Fin 4 := (p₀, 3)
  let b₀ : Fin k × Fin 4 := (p₁, 0)
  let b₁ : Fin k × Fin 4 := (p₁, 1)
  let b₂ : Fin k × Fin 4 := (p₁, 2)
  let D : Set (Sym2 (Fin k × Fin 4)) := {s(a₀, b₀), s(a₀, b₁), s(a₃, b₀), s(a₃, b₁)}
  let H := G.deleteEdges D
  have hD_card : ∀ e ∈ D, e ∈ G.edgeFinset := by
    intro e he
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (by
        dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01))
  have hH_adj_eq : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ D := fun u v ↦ by
    simp [H, SimpleGraph.deleteEdges_adj]
  have ha1_notin : ∀ w : Fin k × Fin 4, s(a₁, w) ∉ D :=
    not_mem_fourCycle_set a₁ a₀ a₃ b₀ b₁
      (by simp [a₁, a₀]) (by simp [a₁, a₃])
      (fun h ↦ hp01 (congrArg Prod.fst h)) (fun h ↦ hp01 (congrArg Prod.fst h))
  have hb2_notin : ∀ w : Fin k × Fin 4, s(b₂, w) ∉ D :=
    not_mem_fourCycle_set b₂ a₀ a₃ b₀ b₁
      (fun h ↦ hp01.symm (congrArg Prod.fst h)) (fun h ↦ hp01.symm (congrArg Prod.fst h))
      (by simp [b₂, b₀]) (by simp [b₂, b₁])
  have hH_conn : H.Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨a₁⟩ }
    suffices hreach : ∀ w : Fin k × Fin 4, H.Reachable a₁ w from
      (hreach u).symm.trans (hreach v)
    have ha1_b2 : H.Adj a₁ b₂ :=
      (hH_adj_eq a₁ b₂).mpr
        ⟨by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01, ha1_notin b₂⟩
    intro w
    by_cases hw1 : w.1 = p₁
    · exact ((hH_adj_eq a₁ w).mpr
        ⟨by dsimp [G]; rw [completeEquipartiteGraph_adj, hw1]; exact hp01, ha1_notin w⟩).reachable
    · exact ha1_b2.reachable.trans
        (((hH_adj_eq b₂ w).mpr
          ⟨by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact Ne.symm hw1,
            hb2_notin w⟩).reachable)
  have hH_even : ∀ v : Fin k × Fin 4, Even (H.degree v) := by
    intro v
    let Dfin : Finset (Sym2 (Fin k × Fin 4)) := {s(a₀, b₀), s(a₀, b₁), s(a₃, b₀), s(a₃, b₁)}
    have hD_sub : Dfin ⊆ G.edgeFinset := fun e he ↦ hD_card e (by simpa [Dfin, D] using he)
    have hmemD : ∀ e, e ∈ Dfin ↔ e ∈ D := fun e ↦ by simp [Dfin, D]
    have hH_inc : H.incidenceFinset v = G.incidenceFinset v \ Dfin.filter (v ∈ ·) := by
      ext e
      simp only [incidenceFinset_eq_filter, Finset.mem_filter, Finset.mem_sdiff, mem_edgeFinset,
        H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, hmemD]
      tauto
    have hsub_inc : Dfin.filter (v ∈ ·) ⊆ G.incidenceFinset v := fun e he ↦ by
      rw [Finset.mem_filter] at he
      rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]
      exact ⟨mem_edgeFinset.mp (hD_sub he.1), he.2⟩
    have hdeg_split : H.degree v + (Dfin.filter (v ∈ ·)).card = G.degree v := by
      rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hH_inc,
        Finset.card_sdiff_of_subset hsub_inc]
      have hle := Finset.card_le_card hsub_inc
      omega
    have hG_even : Even (G.degree v) :=
      (completeEquipartiteGraph_isEulerianGraph_four hk).even_degree v
    have hD_even : Even (Dfin.filter (v ∈ ·)).card :=
      even_card_filter_fourCycle a₀ a₃ b₀ b₁
        (by simp [a₀, a₃]) (by simp [b₀, b₁])
        (fun h ↦ hp01 (congrArg Prod.fst h)) (fun h ↦ hp01 (congrArg Prod.fst h))
        (fun h ↦ hp01 (congrArg Prod.fst h)) (fun h ↦ hp01 (congrArg Prod.fst h)) v
    obtain ⟨g, hg⟩ := hG_even
    obtain ⟨d, hd⟩ := hD_even
    exact ⟨g - d, by omega⟩
  have hb1_not_iso : ¬ H.IsIsolated b₁ := by
    intro hiso
    have hadj : H.Adj b₁ a₁ :=
      ((hH_adj_eq a₁ b₁).mpr
        ⟨by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01, ha1_notin b₁⟩).symm
    exact hiso a₁ hadj
  obtain ⟨E, hE⟩ := (exists_closed_isEulerian_iff (u := b₁)).mpr
    ⟨hH_conn.isActiveConnected, fun v ↦ by convert hH_even v, .inr hb1_not_iso⟩
  let E_G : G.Walk b₁ b₁ := E.map (Hom.ofLE (G.deleteEdges_le D))
  have hE_G_len : E_G.length = E.length := Walk.length_map _ _
  have h01_G : G.Adj a₀ b₀ := by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01
  have h12_G : G.Adj b₀ a₃ := by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01.symm
  have h23_G : G.Adj a₃ b₁ := by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01
  have h_end_G : G.Adj b₁ a₀ := by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01.symm
  let C₁ : G.Walk a₀ a₀ :=
    Walk.cons h01_G (Walk.cons h12_G (Walk.cons h23_G (E_G.append (Walk.cons h_end_G Walk.nil))))
  let σ : G ≃g G :=
    { toFun := fun v ↦ (v.1, v.2 + 1)
      invFun := fun v ↦ (v.1, v.2 - 1)
      left_inv := fun v ↦ by ext <;> simp
      right_inv := fun v ↦ by ext <;> simp
      map_rel_iff' := by intro u v; dsimp [G]; rw [completeEquipartiteGraph_adj,
        completeEquipartiteGraph_adj] }
  have hσ_a0 : σ a₀ = a₁ := by ext <;> simp [σ, a₀, a₁]
  have hσ_b0 : σ b₀ = b₁ := by ext <;> simp [σ, b₀, b₁]
  have hσ_a3 : σ a₃ = a₀ := by ext <;> simp [σ, a₃, a₀]
  have hσ_b1 : σ b₁ = b₂ := by ext <;> simp [σ, b₁, b₂]
  let σE : G.Walk b₂ b₂ := (E_G.map σ.toHom).copy hσ_b1 hσ_b1
  have hσE_len : σE.length = E.length := by simp [σE, hE_G_len]
  have g01 : G.Adj a₀ b₁ := by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01
  have g12 : G.Adj b₁ a₁ := by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01.symm
  have g23 : G.Adj a₁ b₂ := by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01
  have g_end : G.Adj b₂ a₀ := by dsimp [G]; rw [completeEquipartiteGraph_adj]; exact hp01.symm
  let C₂ : G.Walk a₀ a₀ :=
    Walk.cons g01 (Walk.cons g12 (Walk.cons g23 (σE.append (Walk.cons g_end Walk.nil))))
  have hC1_edges : C₁.edges =
      [s(a₀, b₀), s(b₀, a₃), s(a₃, b₁)] ++ E_G.edges ++ [s(b₁, a₀)] := by
    simp [C₁]
  have hE_G_edges_sub : ∀ e ∈ E_G.edges, e ∈ G.edgeFinset ∧ e ∉ D := by
    intro e he
    rw [Walk.edges_map, List.mem_map] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    have he₀_H : e₀ ∈ H.edgeSet := E.edges_subset_edgeSet he₀
    have he₀_map : Sym2.map (Hom.ofLE (G.deleteEdges_le D)) e₀ = e₀ := by
      induction e₀ using Sym2.ind with | _ x y => simp
    rw [he₀_map]
    simp only [H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at he₀_H
    exact ⟨mem_edgeFinset.mpr he₀_H.1, he₀_H.2⟩
  have hC1_eul : C₁.IsEulerian := by
    have hE_G_nd : E_G.edges.Nodup := by
      rw [Walk.edges_map]
      exact hE.isTrail.edges_nodup.map (Sym2.map.injective fun _ _ h ↦ h)
    have hnd1 : ([s(a₀, b₀), s(b₀, a₃), s(a₃, b₁)] : List (Sym2 (Fin k × Fin 4))).Nodup := by
      have ha03 : a₀ ≠ a₃ := by simp [a₀, a₃]
      have hb01 : b₀ ≠ b₁ := by simp [b₀, b₁]
      have ha0b0 : a₀ ≠ b₀ := fun h ↦ hp01 (congrArg Prod.fst h)
      have ha0b1 : a₀ ≠ b₁ := fun h ↦ hp01 (congrArg Prod.fst h)
      have ha3b0 : a₃ ≠ b₀ := fun h ↦ hp01 (congrArg Prod.fst h)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ha0b0 h; exact ha03 h]
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ha03 h; exact ha0b1 h]
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ha3b0.symm h; exact hb01 h]
    have hnd_all : C₁.edges.Nodup := by
      rw [hC1_edges]
      have hdisj1 : List.Disjoint [s(a₀, b₀), s(b₀, a₃), s(a₃, b₁)] E_G.edges := by
        intro e he1 he2
        apply (hE_G_edges_sub e he2).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl <;> simp [D]
      have h_last_not1 : s(b₁, a₀) ∉ [s(a₀, b₀), s(b₀, a₃), s(a₃, b₁)] ++ E_G.edges := by
        intro hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (h | h | h) | h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hp01.symm (congrArg Prod.fst h1)
          · have : b₁ = b₀ := h1; simp [b₀, b₁] at this
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · have : b₁ = b₀ := h1; simp [b₀, b₁] at this
          · exact hp01.symm (congrArg Prod.fst h1)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hp01.symm (congrArg Prod.fst h1)
          · have : a₀ = a₃ := h2; simp [a₀, a₃] at this
        · exact (hE_G_edges_sub _ h).2 (by rw [Sym2.eq_swap]; simp [D])
      rw [List.nodup_append, List.nodup_append]
      exact ⟨⟨hnd1, hE_G_nd, fun e he1 x he2 h ↦ hdisj1 he1 (h ▸ he2)⟩, List.nodup_singleton _,
        fun e he1 x he2 h ↦ by
          rw [List.mem_singleton] at he2
          rw [h, he2] at he1
          exact h_last_not1 he1⟩
    have hcov : ∀ e ∈ G.edgeSet, e ∈ C₁.edges := by
      intro e he
      rw [hC1_edges]
      by_cases heD : e ∈ D
      · simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at heD
        rcases heD with rfl | rfl | rfl | rfl <;> simp
      · have heH : e ∈ H.edgeSet := by
          simp only [H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
          exact ⟨he, heD⟩
        have heE : e ∈ E.edges := hE.mem_edges_iff.mpr heH
        have heEG : e ∈ E_G.edges := by
          rw [Walk.edges_map, List.mem_map]
          refine ⟨e, heE, ?_⟩
          induction e using Sym2.ind with | _ x y => simp
        simp [heEG]
    exact (⟨hnd_all⟩ : C₁.IsTrail).isEulerian_of_forall_mem hcov
  have hC2_eul : C₂.IsEulerian := by
    let P : G.Walk a₁ a₁ := (C₁.map σ.toHom).copy hσ_a0 hσ_a0
    have hP_eul : P.IsEulerian := by
      suffices hcopy : ∀ {u} (w : G.Walk u u) (hu : u = a₁),
          w.IsEulerian → (w.copy hu hu).IsEulerian
        from hcopy _ hσ_a0 (hC1_eul.map_iso σ)
      intro _ w hu hw; subst hu; exact hw
    have hP_edges : P.edges =
        [s(a₁, b₁), s(b₁, a₀), s(a₀, b₂)] ++ σE.edges ++ [s(b₂, a₁)] := by
      have hPe : P.edges = C₁.edges.map (Sym2.map σ.toHom) := by simp [P, Walk.edges_map]
      have hσE_e : E_G.edges.map (Sym2.map σ.toHom) = σE.edges := by
        simp [σE, Walk.edges_map]
      have ha0' : σ.toHom a₀ = a₁ := hσ_a0
      have hb0' : σ.toHom b₀ = b₁ := hσ_b0
      have ha3' : σ.toHom a₃ = a₀ := hσ_a3
      have hb1' : σ.toHom b₁ = b₂ := hσ_b1
      rw [hPe, hC1_edges]
      simp only [List.map_append, List.map_cons, List.map_nil, Sym2.map_mk,
        hσE_e, ha0', hb0', ha3', hb1']
    have hC2_edges : C₂.edges =
        [s(a₀, b₁), s(b₁, a₁), s(a₁, b₂)] ++ σE.edges ++ [s(b₂, a₀)] := by
      simp [C₂]
    have hsub_P : P.edges ⊆ C₂.edges := by
      intro e he
      rw [hP_edges] at he
      rw [hC2_edges]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      rcases he with ((rfl | rfl | rfl) | he) | rfl
      · left; left; right; left; exact Sym2.eq_swap
      · left; left; left; exact Sym2.eq_swap
      · right; exact Sym2.eq_swap
      · left; right; exact he
      · left; left; right; right; exact Sym2.eq_swap
    have hlen_eq : C₂.edges.length = G.edgeFinset.card := by
      have hlenP : P.edges.length = G.edgeFinset.card := by
        rw [Walk.length_edges, hP_eul.length_eq_card_edgeFinset]
      rw [hC2_edges]
      rw [hP_edges] at hlenP
      simpa using hlenP
    have hsub_G : G.edgeFinset ⊆ C₂.edges.toFinset := fun e he ↦
      List.mem_toFinset.mpr (hsub_P (hP_eul.mem_edges_iff.mpr (mem_edgeFinset.mp he)))
    have hnd : C₂.edges.Nodup := by
      have hcard_le : C₂.edges.length ≤ C₂.edges.dedup.length := by
        rw [hlen_eq]
        refine (Finset.card_le_card hsub_G).trans ?_
        rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
      have hdedup := (List.dedup_sublist C₂.edges).eq_of_length (le_antisymm
        ((List.dedup_sublist C₂.edges).length_le) hcard_le)
      rw [← hdedup]
      exact List.nodup_dedup _
    exact (⟨hnd⟩ : C₂.IsTrail).isEulerian_of_forall_mem fun e he ↦
      List.mem_toFinset.mp (hsub_G (mem_edgeFinset.mpr he))
  have hlen1 : C₁.length = E.length + 4 := by simp [C₁, hE_G_len]
  have hlen2 : C₂.length = E.length + 4 := by simp [C₂, hσE_len]
  have hav : G.AreAvoidingWalks C₁ C₂ := by
    refine ⟨hlen1.trans hlen2.symm, fun i hi1 hilt ↦ ?_⟩
    rw [hlen1] at hilt
    suffices hsame : (C₁.getVert i).1 = (C₂.getVert i).1 ∧ C₁.getVert i ≠ C₂.getVert i by
      refine ⟨hsame.2, fun hadj ↦ ?_⟩
      rw [completeEquipartiteGraph_adj] at hadj
      exact hadj hsame.1
    rcases eq_or_ne i 1 with rfl | hi_1
    · simp [C₁, C₂, b₀, b₁]
    rcases eq_or_ne i 2 with rfl | hi_2
    · simp [C₁, C₂, a₃, a₁]
    rcases eq_or_ne i 3 with rfl | hi_3
    · simp [C₁, C₂, b₁, b₂]
    let j := i - 3
    have hj_le : j ≤ E_G.length := by rw [hE_G_len]; omega
    have hj_le' : j ≤ σE.length := by rw [hσE_len]; omega
    have h1v : C₁.getVert i = E_G.getVert j := by
      rw [show i = j + 3 by dsimp [j]; omega]
      simp only [C₁, Walk.getVert_cons_succ, Walk.getVert_append', hj_le, ↓reduceIte]
    have h2v : C₂.getVert i = σE.getVert j := by
      rw [show i = j + 3 by dsimp [j]; omega]
      simp only [C₂, Walk.getVert_cons_succ, Walk.getVert_append', hj_le', ↓reduceIte]
    have hσ_v : σE.getVert j = σ (E_G.getVert j) := by
      simp [σE, Walk.getVert_map]
    rw [h1v, h2v, hσ_v]
    refine ⟨rfl, fun h ↦ ?_⟩
    have h2 : (E_G.getVert j).2 = (E_G.getVert j).2 + 1 := congrArg Prod.snd h
    have : (1 : Fin 4) = 0 := by simpa using sub_eq_zero.mpr h2.symm
    exact absurd this (by decide)
  exact completeEquipartite_isDoublyEulerian_of_zero hk ⟨C₁, C₂, hC1_eul, hC2_eul, hav⟩

end ThmMax0Mod4Proof1

/-! ### Base $K_{4,4}$ witness with 3 mutually avoiding Eulerian circuits -/

section K44Witness

/-- Vertex tail of circuit `0` on $K_{4,4}$ (`completeEquipartiteGraph 2 4`) starting at `(0, 0)`.
-/
def k44C0Tail : List (Fin 2 × Fin 4) :=
  [(1,0),(0,1),(1,1),(0,0),(1,2),(0,2),(1,0),(0,3),
   (1,2),(0,1),(1,3),(0,3),(1,1),(0,2),(1,3),(0,0)]

private def k44C1Tail : List (Fin 2 × Fin 4) :=
  [(1,1),(0,2),(1,0),(0,1),(1,1),(0,3),(1,2),(0,0),
   (1,3),(0,2),(1,2),(0,1),(1,3),(0,3),(1,0),(0,0)]

private def k44C2Tail : List (Fin 2 × Fin 4) :=
  [(1,2),(0,3),(1,3),(0,2),(1,0),(0,0),(1,3),(0,1),
   (1,0),(0,3),(1,1),(0,2),(1,2),(0,1),(1,1),(0,0)]

private def adjK44Bool (a b : Fin 2 × Fin 4) : Bool :=
  a.1 != b.1

private def eqK44Bool (a b : Fin 2 × Fin 4) : Bool :=
  (a.1 == b.1) && (a.2 == b.2)

private def avoidK44Bool (a b : Fin 2 × Fin 4) : Bool :=
  (a.1 == b.1) && (a.2 != b.2)

private lemma k44_adj_of (a b : Fin 2 × Fin 4) (h : adjK44Bool a b = true) :
    (completeEquipartiteGraph 2 4).Adj a b := by
  simpa [adjK44Bool, completeEquipartiteGraph_adj] using h

private lemma k44_eq_of (x : Fin 2 × Fin 4) : eqK44Bool x x = true := by
  simp [eqK44Bool]

private lemma k44_avoid_of (a b : Fin 2 × Fin 4) (h : avoidK44Bool a b = true) :
    a ≠ b ∧ ¬ (completeEquipartiteGraph 2 4).Adj a b := by
  simp only [avoidK44Bool, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨fun heq ↦ h.2 (congrArg Prod.snd heq), fun hadj ↦ ?_⟩
  rw [completeEquipartiteGraph_adj] at hadj
  exact hadj h.1

private lemma k44_hadj0 :
    ∀ i (hi : i < k44C0Tail.length),
      (completeEquipartiteGraph 2 4).Adj (((0, 0) :: k44C0Tail)[i]'(by simp; omega))
        (k44C0Tail[i]'hi) :=
  adjChain_to_hadj _ k44_adj_of (0, 0) k44C0Tail (by decide)

private lemma k44_hadj1 :
    ∀ i (hi : i < k44C1Tail.length),
      (completeEquipartiteGraph 2 4).Adj (((0, 0) :: k44C1Tail)[i]'(by simp; omega))
        (k44C1Tail[i]'hi) :=
  adjChain_to_hadj _ k44_adj_of (0, 0) k44C1Tail (by decide)

private lemma k44_hadj2 :
    ∀ i (hi : i < k44C2Tail.length),
      (completeEquipartiteGraph 2 4).Adj (((0, 0) :: k44C2Tail)[i]'(by simp; omega))
        (k44C2Tail[i]'hi) :=
  adjChain_to_hadj _ k44_adj_of (0, 0) k44C2Tail (by decide)

private lemma k44_eul0 :
    ((walkFromList k44C0Tail (0, 0) k44_hadj0).copy rfl rfl).IsEulerian :=
  isEulerian_walkFromList_of_checks eqK44Bool k44_eq_of (0, 0) k44C0Tail k44_hadj0 rfl
    (by rw [completeEquipartiteGraph_edgeFinset_card 2]; rfl) (by decide)

private lemma k44_eul1 :
    ((walkFromList k44C1Tail (0, 0) k44_hadj1).copy rfl rfl).IsEulerian :=
  isEulerian_walkFromList_of_checks eqK44Bool k44_eq_of (0, 0) k44C1Tail k44_hadj1 rfl
    (by rw [completeEquipartiteGraph_edgeFinset_card 2]; rfl) (by decide)

private lemma k44_eul2 :
    ((walkFromList k44C2Tail (0, 0) k44_hadj2).copy rfl rfl).IsEulerian :=
  isEulerian_walkFromList_of_checks eqK44Bool k44_eq_of (0, 0) k44C2Tail k44_hadj2 rfl
    (by rw [completeEquipartiteGraph_edgeFinset_card 2]; rfl) (by decide)

private lemma k44_hav01 :
    (completeEquipartiteGraph 2 4).AreAvoidingWalks
      ((walkFromList k44C0Tail (0, 0) k44_hadj0).copy rfl rfl)
      ((walkFromList k44C1Tail (0, 0) k44_hadj1).copy rfl rfl) :=
  areAvoidingWalks_walkFromList_of_checks avoidK44Bool k44_avoid_of (0, 0)
    k44C0Tail k44C1Tail k44_hadj0 k44_hadj1 rfl rfl (by decide)

private lemma k44_hav02 :
    (completeEquipartiteGraph 2 4).AreAvoidingWalks
      ((walkFromList k44C0Tail (0, 0) k44_hadj0).copy rfl rfl)
      ((walkFromList k44C2Tail (0, 0) k44_hadj2).copy rfl rfl) :=
  areAvoidingWalks_walkFromList_of_checks avoidK44Bool k44_avoid_of (0, 0)
    k44C0Tail k44C2Tail k44_hadj0 k44_hadj2 rfl rfl (by decide)

private lemma k44_hav12 :
    (completeEquipartiteGraph 2 4).AreAvoidingWalks
      ((walkFromList k44C1Tail (0, 0) k44_hadj1).copy rfl rfl)
      ((walkFromList k44C2Tail (0, 0) k44_hadj2).copy rfl rfl) :=
  areAvoidingWalks_walkFromList_of_checks avoidK44Bool k44_avoid_of (0, 0)
    k44C1Tail k44C2Tail k44_hadj1 k44_hadj2 rfl rfl (by decide)

/-- Every cross edge `s((0, x), (1, z))` of $K_{4,4}$ appears in `k44C0Tail`'s edges. -/
theorem k44C0Tail_mem_edges (x z : Fin 4) :
    s(((0 : Fin 2), x), ((1 : Fin 2), z)) ∈
      (((0, 0) :: k44C0Tail).zip k44C0Tail).map (fun p ↦ s(p.1, p.2)) := by
  have hmem : ∀ a b : Fin 4,
      s(((0 : Fin 2), a), ((1 : Fin 2), b)) ∈
        (((0, 0) :: k44C0Tail).zip k44C0Tail).map (fun p ↦ s(p.1, p.2)) := by
    decide
  exact hmem x z

/-- Every consecutive pair in `(0, 0) :: k44C0Tail` connects opposite parts of $K_{4,4}$. -/
theorem k44C0Tail_adj_chain :
    ∀ i (hi : i < k44C0Tail.length),
      (((0, 0) :: k44C0Tail)[i]'(by simp; omega)).1 ≠ (k44C0Tail[i]'hi).1 := by
  decide

/-- `k44C0Tail` has length `16`. -/
theorem k44C0Tail_length : k44C0Tail.length = 16 := by decide

/-- `k44C0Tail` is nonempty. -/
theorem k44C0Tail_ne_nil : k44C0Tail ≠ [] := by decide

/-- The final vertex of `k44C0Tail` is `(0, 0)`. -/
theorem k44C0Tail_getLast : k44C0Tail.getLast k44C0Tail_ne_nil = (0, 0) := by decide

/-- $K_{4,4}$ (`completeEquipartiteGraph 2 4`) admits three mutually avoiding Eulerian circuits
starting and ending at `(0, 0)`. -/
theorem k44_mutuallyAvoidingThree :
    ∃ C : Fin 3 → (completeEquipartiteGraph 2 4).Walk (0, 0) (0, 0),
      (completeEquipartiteGraph 2 4).MutuallyAvoidingEulerian C := by
  let w0 : (completeEquipartiteGraph 2 4).Walk (0, 0) (0, 0) :=
    (walkFromList k44C0Tail (0, 0) k44_hadj0).copy rfl rfl
  let w1 : (completeEquipartiteGraph 2 4).Walk (0, 0) (0, 0) :=
    (walkFromList k44C1Tail (0, 0) k44_hadj1).copy rfl rfl
  let w2 : (completeEquipartiteGraph 2 4).Walk (0, 0) (0, 0) :=
    (walkFromList k44C2Tail (0, 0) k44_hadj2).copy rfl rfl
  let C : Fin 3 → (completeEquipartiteGraph 2 4).Walk (0, 0) (0, 0) := fun i ↦
    match i.1 with
    | 0 => w0
    | 1 => w1
    | _ => w2
  refine ⟨C, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases i with ⟨i, hi⟩
    interval_cases i
    · exact k44_eul0
    · exact k44_eul1
    · exact k44_eul2
  · rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · exact k44_hav01
    · exact k44_hav02
    · exact k44_hav01.symm
    · exact absurd rfl hij
    · exact k44_hav12
    · exact k44_hav02.symm
    · exact k44_hav12.symm
    · exact absurd rfl hij

end K44Witness

end Papers.arxiv_2304_11021
