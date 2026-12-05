module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fabian, Patrick Morris, Tibor Szabó,
   "Slow graph bootstrap percolation II: Accelerating properties", arXiv:2311.18786,
   https://arxiv.org/abs/2311.18786. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2311_18786.DiamondChain

import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.CliqueLowerBound
import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Structural
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity
import Papers.arxiv_2311_18786.MinTwoMaxThree

/-!
# Simulation Constructions in Graph Bootstrap Percolation

This module formalizes simulation constructions yielding slow graph bootstrap percolation
processes for connected target graphs of prescribed small degrees:

1. **Quadratic lower bound for every prescribed minimum degree `t ≥ 1`**:
   `SimpleGraph.simulateTargetGraph t` is a connected `(t + 15)`-vertex graph with minimum degree
   `t` hosting a `K_6` clique. Simulating the `K_7`-free quadratic `K_6`-bootstrap process from
   `SimpleGraph.exists_k6_bootstrap_quadratic_k7_free` yields
   `SimpleGraph.exists_connected_minDegree_eq_quadratic_bootstrap` (`M_{H_t}(n) = Ω(n^2)`).
2. **Bipartite-preserving chorded 6-cycle process**:
   `SimpleGraph.chordedSixCycle` is the `6`-cycle with an opposite chord (`δ = 2`, `Δ = 3`,
   bipartite). Every edge lies in a `4`-cycle, so every bootstrap iterate of a bipartite starting
   graph remains bipartite; combining with `SimpleGraph.exists_isBipartite_linear_bootstrapTime`
   gives `SimpleGraph.exists_chordedSixCycle_bipartite_linear_process`.
3. **Sparse counterexample with `δ(H) = 1`, `Δ(H) = 3`, and `M_H(n) = Ω(n)`**:
   Attaching a pendant vertex at `0` and `SimpleGraph.chordedSixCycle` at `9` of
   `SimpleGraph.diamondChainGraph` (`DiamondChain.lean`) produces `SimpleGraph.sparseSlowGraph`;
   simulating `SimpleGraph.chordedSixCycle` inside `SimpleGraph.diamondHostGraph` yields
   `SimpleGraph.exists_connected_minDegree_one_maxDegree_three_linear_bootstrap`.

## Main declarations

- `SimpleGraph.simulateTargetGraph`, `SimpleGraph.simulateTargetGraph_def`,
  `SimpleGraph.simulateTargetGraph_adj`, `SimpleGraph.simulateTargetGraph_connected`,
  `SimpleGraph.simulateTargetGraph_minDegree`
- `SimpleGraph.exists_connected_minDegree_eq_quadratic_bootstrap`
- `SimpleGraph.chordedSixCycle`, `SimpleGraph.chordedSixCycle_def`,
  `SimpleGraph.chordedSixCycle_adj`, `SimpleGraph.chordedSixCycle_connected`,
  `SimpleGraph.chordedSixCycle_minDegree`, `SimpleGraph.chordedSixCycle_maxDegree`,
  `SimpleGraph.chordedSixCycle_isBipartite`
- `SimpleGraph.exists_chordedSixCycle_bipartite_linear_process`
- `SimpleGraph.sparseSlowGraph`, `SimpleGraph.sparseSlowGraph_def`,
  `SimpleGraph.sparseSlowGraph_adj`, `SimpleGraph.instDecidableRelSparseSlowGraphAdj`,
  `SimpleGraph.sparseSlowGraph_connected`, `SimpleGraph.sparseSlowGraph_minDegree`,
  `SimpleGraph.sparseSlowGraph_maxDegree`
- `SimpleGraph.exists_connected_minDegree_one_maxDegree_three_linear_bootstrap`

## Source correspondence

Corresponds to `Paper_II.tex` Section `sec:counterexample`:
Theorem `thm:simulate`, Lemma `lem:cyclechord`, and Theorem `thm:counterexample`
(with Observation `obs:H'-self-stable ` and Claim `clm:counter_embedding` in `DiamondChain.lean`).

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Quadratic Lower Bound for Every Minimum Degree `t ≥ 1` -/

section SimulateQuadratic

/-- The `(t + 15)`-vertex graph `H_t` on `Fin (t + 8) ⊕ Fin 6 ⊕ Unit` consisting of a clique on
`S = Sum.inl`, a clique on `R = Sum.inr ∘ Sum.inl`, a vertex `v* = Sum.inr (Sum.inr ())`, and all
edges between `T = {s : Fin (t + 8) | s.1 < t}` and `R ∪ {v*}`. -/
def simulateTargetGraph (t : ℕ) : SimpleGraph (Fin (t + 8) ⊕ Fin 6 ⊕ Unit) where
  Adj u v := match u, v with
    | .inl s₁, .inl s₂ => s₁ ≠ s₂
    | .inl s, .inr _ => s.1 < t
    | .inr _, .inl s => s.1 < t
    | .inr (.inl r₁), .inr (.inl r₂) => r₁ ≠ r₂
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with s₁ | (r₁ | ⟨⟩) <;> rcases v with s₂ | (r₂ | ⟨⟩)
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by rcases u with s | (r | ⟨⟩); exacts [h rfl, h rfl, h]⟩

/-- Definitional expansion of `SimpleGraph.simulateTargetGraph`. -/
lemma simulateTargetGraph_def (t : ℕ) :
    simulateTargetGraph t =
      { Adj := fun u v ↦ match u, v with
          | .inl s₁, .inl s₂ => s₁ ≠ s₂
          | .inl s, .inr _ => s.1 < t
          | .inr _, .inl s => s.1 < t
          | .inr (.inl r₁), .inr (.inl r₂) => r₁ ≠ r₂
          | _, _ => False
        symm := (simulateTargetGraph t).symm
        loopless := (simulateTargetGraph t).loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.simulateTargetGraph`. -/
@[simp, grind =] theorem simulateTargetGraph_adj {t : ℕ} {u v : Fin (t + 8) ⊕ Fin 6 ⊕ Unit} :
    (simulateTargetGraph t).Adj u v ↔
      match u, v with
      | .inl s₁, .inl s₂ => s₁ ≠ s₂
      | .inl s, .inr _ => s.1 < t
      | .inr _, .inl s => s.1 < t
      | .inr (.inl r₁), .inr (.inl r₂) => r₁ ≠ r₂
      | _, _ => False := Iff.rfl

/-- Decidability of adjacency for `SimpleGraph.simulateTargetGraph`. -/
instance (t : ℕ) : DecidableRel (simulateTargetGraph t).Adj
  | .inl s₁, .inl s₂ => inferInstanceAs (Decidable (s₁ ≠ s₂))
  | .inl s₁, .inr _ => inferInstanceAs (Decidable (s₁.1 < t))
  | .inr _, .inl s₂ => inferInstanceAs (Decidable (s₂.1 < t))
  | .inr (.inl r₁), .inr (.inl r₂) => inferInstanceAs (Decidable (r₁ ≠ r₂))
  | .inr (.inl _), .inr (.inr _) => isFalse id
  | .inr (.inr _), .inr (.inl _) => isFalse id
  | .inr (.inr _), .inr (.inr _) => isFalse id

/-- For `t ≥ 1`, `SimpleGraph.simulateTargetGraph t` is connected. -/
theorem simulateTargetGraph_connected {t : ℕ} (ht : 1 ≤ t) :
    (simulateTargetGraph t).Connected := by
  let s₀ : Fin (t + 8) ⊕ Fin 6 ⊕ Unit := .inl ⟨0, by omega⟩
  have hreach : ∀ u, (simulateTargetGraph t).Reachable u s₀ := fun u ↦ by
    rcases u with s | (r | ⟨⟩)
    · by_cases h : s = ⟨0, by omega⟩
      · subst h; exact Reachable.refl _
      · exact Adj.reachable h
    · exact Adj.reachable (by change 0 < t; omega)
    · exact Adj.reachable (by change 0 < t; omega)
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

private lemma card_fin_lt_t (t : ℕ) :
    (Finset.univ.filter fun s : Fin (t + 8) ↦ s.1 < t).card = t := by
  refine (Finset.card_bij (fun s _ ↦ s.1)
    (fun _ hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩).trans
    (Finset.card_range t)

/-- For `t ≥ 1`, `SimpleGraph.simulateTargetGraph t` has minimum degree `t`. -/
theorem simulateTargetGraph_minDegree {t : ℕ} (ht : 1 ≤ t) :
    (simulateTargetGraph t).minDegree = t := by
  let v₀ : Fin (t + 8) ⊕ Fin 6 ⊕ Unit := .inr (.inr ())
  have hv_deg : (simulateTargetGraph t).degree v₀ = t := by
    rw [← card_neighborFinset_eq_degree]
    have hEq : (simulateTargetGraph t).neighborFinset v₀ =
        (Finset.univ.filter fun s : Fin (t + 8) ↦ s.1 < t).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext u; rcases u with s | (r | ⟨⟩) <;> simp [v₀, simulateTargetGraph_adj]
    rw [hEq, Finset.card_map, card_fin_lt_t]
  have hnonempty : Nonempty (Fin (t + 8) ⊕ Fin 6 ⊕ Unit) := ⟨v₀⟩
  refine le_antisymm ?_ ?_
  · calc (simulateTargetGraph t).minDegree
      _ ≤ (simulateTargetGraph t).degree v₀ := minDegree_le_degree _ v₀
      _ = t := hv_deg
  · refine le_minDegree_of_forall_le_degree _ t fun w ↦ ?_
    rcases w with s | (r | ⟨⟩)
    · rw [← card_neighborFinset_eq_degree]
      have hsub : (Finset.univ.erase s).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆
          (simulateTargetGraph t).neighborFinset (.inl s) := fun u hu ↦ by
        rcases Finset.mem_map.mp hu with ⟨s', hs', rfl⟩
        rw [mem_neighborFinset]; exact (Finset.mem_erase.mp hs').1.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at hcard; omega
    · rw [← card_neighborFinset_eq_degree]
      have hsub : (Finset.univ.filter fun s : Fin (t + 8) ↦ s.1 < t).map
          ⟨Sum.inl, Sum.inl_injective⟩ ⊆
          (simulateTargetGraph t).neighborFinset (.inr (.inl r)) := fun u hu ↦ by
        rcases Finset.mem_map.mp hu with ⟨s, hs, rfl⟩
        rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hs).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, card_fin_lt_t] at hcard; exact hcard
    · exact hv_deg.ge

private def simStartGraph (t : ℕ) {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (V ⊕ Fin (t + 8)) where
  Adj u v := match u, v with
    | .inl x, .inl y => G.Adj x y
    | .inl _, .inr s => s.1 < t
    | .inr s, .inl _ => s.1 < t
    | .inr s₁, .inr s₂ => s₁ ≠ s₂
  symm := ⟨fun u v h ↦ by
    rcases u with x | s₁ <;> rcases v with y | s₂
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by rcases u with x | s; exacts [G.loopless.irrefl x h, h rfl]⟩

@[simp] private lemma simStartGraph_adj {t : ℕ} {V : Type*} {G : SimpleGraph V}
    {u v : V ⊕ Fin (t + 8)} :
    (simStartGraph t G).Adj u v ↔
      match u, v with
      | .inl x, .inl y => G.Adj x y
      | .inl _, .inr s => s.1 < t
      | .inr s, .inl _ => s.1 < t
      | .inr s₁, .inr s₂ => s₁ ≠ s₂ := Iff.rfl

private lemma simStartGraph_step_eq {t : ℕ} {V : Type*} [Fintype V] (hV : 7 ≤ Fintype.card V)
    {G : SimpleGraph V} (hfree : (completeGraph (Fin 7)).Free G) :
    (simStartGraph t G).bootstrapStep (simulateTargetGraph t) =
      simStartGraph t (G.bootstrapStep (completeGraph (Fin 6))) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro u v (hSG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
    · rcases u with x | s₁ <;> rcases v with y | s₂
      exacts [le_bootstrapStep _ _ hSG, hSG, hSG, hSG]
    · by_cases hcur : (simStartGraph t G).Adj (φ a) (φ b)
      · rcases hu : φ a with x | s₁ <;> rcases hv : φ b with y | s₂ <;> rw [hu, hv] at hcur
        exacts [le_bootstrapStep _ _ hcur, hcur, hcur, hcur]
      let sBad : Fin (t + 8) := match a with | .inl s => s | .inr _ => ⟨0, by omega⟩
      let S₀ : Finset (Fin (t + 8)) := Finset.univ.erase sBad
      have hS₀_card : S₀.card = t + 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hS₀_adj : ∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ →
          (simStartGraph t G).Adj (φ (.inl s₁)) (φ (.inl s₂)) :=
        fun s₁ hs₁ s₂ hs₂ hne ↦ hφ hne fun heq ↦ by
          have h1 : s₁ ≠ sBad := (Finset.mem_erase.mp hs₁).1
          have h2 : s₂ ≠ sBad := (Finset.mem_erase.mp hs₂).1
          rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, ha⟩
          · cases a with
            | inl sa => exact h1 (Sum.inl.inj ha)
            | inr _ => cases ha
          · cases a with
            | inl sa => exact h2 (Sum.inl.inj ha)
            | inr _ => cases ha
      have hS₀_inr : ∀ s ∈ S₀, ∃ s' : Fin (t + 8), φ (.inl s) = .inr s' := fun s hs ↦ by
        cases hφs : φ (.inl s) with
        | inr s' => exact ⟨s', rfl⟩
        | inl v₀ =>
          exfalso
          let S_L : Finset (Fin (t + 8)) := S₀.filter fun x ↦ (φ (.inl x)).isLeft
          let S_R : Finset (Fin (t + 8)) := S₀.filter fun x ↦ (φ (.inl x)).isRight
          have hR_le : S_R.card ≤ t := by
            let fR : Fin (t + 8) → Fin (t + 8) := fun x ↦
              match φ (.inl x) with | .inr s' => s' | .inl _ => ⟨0, by omega⟩
            have hmaps : S_R.image fR ⊆ Finset.univ.filter fun s' : Fin (t + 8) ↦ s'.1 < t := by
              intro s' hs'; rcases Finset.mem_image.mp hs' with ⟨x, hx, rfl⟩
              have hx₀ := (Finset.mem_filter.mp hx).1
              have hxR := (Finset.mem_filter.mp hx).2
              cases hφx : φ (.inl x) with
              | inl _ => simp [hφx] at hxR
              | inr sx =>
                have hxs : x ≠ s := fun h ↦ by subst h; simp [hφs] at hφx
                have hadj := hS₀_adj s hs x hx₀ hxs.symm
                rw [hφs, hφx, simStartGraph_adj] at hadj
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fR, hφx] using hadj⟩
            have hinj : Set.InjOn fR (S_R : Set (Fin (t + 8))) := fun x hx y hy hxy ↦ by
              have hxR := (Finset.mem_filter.mp hx).2
              have hyR := (Finset.mem_filter.mp hy).2
              cases hφx : φ (.inl x) with
              | inl _ => simp [hφx] at hxR
              | inr sx => cases hφy : φ (.inl y) with
                | inl _ => simp [hφy] at hyR
                | inr sy =>
                  simp only [fR, hφx, hφy] at hxy
                  exact Sum.inl.inj (φ.injective
                    (hφx.trans ((congrArg Sum.inr hxy).trans hφy.symm)))
            calc S_R.card = (S_R.image fR).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.univ.filter fun s' : Fin (t + 8) ↦ s'.1 < t).card :=
                  Finset.card_le_card hmaps
              _ = t := card_fin_lt_t t
          have hsum : S_L.card + S_R.card = S₀.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, S_L, S_R]
              cases φ (.inl x) <;> simp
            · rw [Finset.disjoint_filter]; intro x _ hL hR
              cases h : φ (.inl x) <;> simp [h] at hL hR
          have h7 : 7 ≤ S_L.card := by omega
          obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h7
          let eA : Fin 7 ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
          have hex : ∀ i : Fin 7, ∃ w : V, φ (.inl (eA i).1) = .inl w := fun i ↦ by
            have hL := (Finset.mem_filter.mp (hAsub (eA i).2)).2
            cases h : φ (.inl (eA i).1) with
            | inl w => exact ⟨w, rfl⟩
            | inr _ => simp [h] at hL
          choose g hg using hex
          refine hfree ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
          · have hadj := hS₀_adj (eA i).1 (Finset.mem_filter.mp (hAsub (eA i).2)).1
              (eA j).1 (Finset.mem_filter.mp (hAsub (eA j).2)).1
              (fun h ↦ hij (eA.injective (Subtype.ext h)))
            rwa [hg i, hg j, simStartGraph_adj] at hadj
          · exact eA.injective (Subtype.ext (Sum.inl.inj (φ.injective
              ((hg i).trans ((congrArg Sum.inl hij).trans (hg j).symm)))))
      have hS_inr : ∀ s : Fin (t + 8), ∃ s' : Fin (t + 8), φ (.inl s) = .inr s' := fun s ↦ by
        by_cases hs : s ∈ S₀
        · exact hS₀_inr s hs
        · cases hφs : φ (.inl s) with
          | inr s' => exact ⟨s', rfl⟩
          | inl v₀ =>
            exfalso
            let S₁ : Finset (Fin (t + 8)) := S₀.filter fun x ↦ s(.inl s, .inl x) ≠ s(a, b)
            have hS₁_card : t + 6 ≤ S₁.card := by
              have hle : (S₀ \ S₁).card ≤ 1 := by
                refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
                have hx' : s(.inl s, .inl x) = s(a, b) := by
                  have hx_not := (Finset.mem_sdiff.mp hx).2
                  rw [Finset.mem_filter, not_and] at hx_not
                  exact Classical.not_not.mp (hx_not (Finset.mem_sdiff.mp hx).1)
                have hy' : s(.inl s, .inl y) = s(a, b) := by
                  have hy_not := (Finset.mem_sdiff.mp hy).2
                  rw [Finset.mem_filter, not_and] at hy_not
                  exact Classical.not_not.mp (hy_not (Finset.mem_sdiff.mp hy).1)
                have hxy := hx'.trans hy'.symm
                rcases Sym2.eq_iff.mp hxy with ⟨_, h⟩ | ⟨h, _⟩
                · exact Sum.inl.inj h
                · exact absurd (Sum.inl.inj h) (fun heq ↦ hs (heq ▸ (Finset.mem_sdiff.mp hy).1))
              have hsub : S₁ ⊆ S₀ := Finset.filter_subset _ _
              rw [Finset.card_sdiff_of_subset hsub] at hle; omega
            let fR : Fin (t + 8) → Fin (t + 8) := fun x ↦
              match φ (.inl x) with | .inr s' => s' | .inl _ => ⟨0, by omega⟩
            have hmaps : S₁.image fR ⊆ Finset.univ.filter fun s' : Fin (t + 8) ↦ s'.1 < t := by
              intro s' hs'; rcases Finset.mem_image.mp hs' with ⟨x, hx, rfl⟩
              have hx₀ := (Finset.mem_filter.mp hx).1
              have hxne := (Finset.mem_filter.mp hx).2
              obtain ⟨sx, hφx⟩ := hS₀_inr x hx₀
              have hxs : s ≠ x := fun h ↦ hs (h ▸ hx₀)
              have hadj := hφ (show (simulateTargetGraph t).Adj (.inl s) (.inl x) from hxs) hxne
              rw [hφs, hφx, simStartGraph_adj] at hadj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fR, hφx] using hadj⟩
            have hinj : Set.InjOn fR (S₁ : Set (Fin (t + 8))) := fun x hx y hy hxy ↦ by
              obtain ⟨sx, hφx⟩ := hS₀_inr x (Finset.mem_filter.mp hx).1
              obtain ⟨sy, hφy⟩ := hS₀_inr y (Finset.mem_filter.mp hy).1
              simp only [fR, hφx, hφy] at hxy
              exact Sum.inl.inj (φ.injective (hφx.trans ((congrArg Sum.inr hxy).trans hφy.symm)))
            have hle_t : S₁.card ≤ t := by
              calc S₁.card = (S₁.image fR).card := (Finset.card_image_of_injOn hinj).symm
                _ ≤ (Finset.univ.filter fun s' : Fin (t + 8) ↦ s'.1 < t).card :=
                    Finset.card_le_card hmaps
                _ = t := card_fin_lt_t t
            omega
      choose fS hfS using hS_inr
      have hfS_bij : Function.Bijective fS :=
        Finite.injective_iff_bijective.mp fun s₁ s₂ h ↦
          Sum.inl.inj (φ.injective ((hfS s₁).trans ((congrArg Sum.inr h).trans (hfS s₂).symm)))
      have hR_inl : ∀ z : Fin 6 ⊕ Unit, ∃ w : V, φ (.inr z) = .inl w := fun z ↦ by
        cases hφz : φ (.inr z) with
        | inl w => exact ⟨w, rfl⟩
        | inr s' =>
          obtain ⟨s, rfl⟩ := hfS_bij.2 s'
          have := φ.injective (hφz.trans (hfS s).symm); cases this
      have hT_lt : ∀ s : Fin (t + 8), s.1 < t → (fS s).1 < t := fun s hs ↦ by
        obtain ⟨z, hz⟩ : ∃ z : Fin 6 ⊕ Unit, s(.inl s, .inr z) ≠ s(a, b) := by
          by_cases h0 : s(.inl s, .inr (.inl 0)) ≠ s(a, b)
          · exact ⟨.inl 0, h0⟩
          · push Not at h0
            refine ⟨.inl 1, fun h1 ↦ ?_⟩
            have heq := h0.trans h1.symm
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
        obtain ⟨w, hw⟩ := hR_inl z
        have hadj := hφ (show (simulateTargetGraph t).Adj (.inl s) (.inr z) from hs) hz
        rwa [hfS s, hw, simStartGraph_adj] at hadj
      rcases a with sa | (ra | ⟨⟩) <;> rcases b with sb | (rb | ⟨⟩)
      · exfalso; apply hcur; rw [hfS sa, hfS sb]
        exact fun h ↦ hab (hfS_bij.1 h)
      · exfalso; obtain ⟨w, hw⟩ := hR_inl (.inl rb); apply hcur; rw [hfS sa, hw]; exact hT_lt sa hab
      · exfalso; obtain ⟨w, hw⟩ := hR_inl (.inr ()); apply hcur; rw [hfS sa, hw]; exact hT_lt sa hab
      · exfalso; obtain ⟨w, hw⟩ := hR_inl (.inl ra); apply hcur; rw [hw, hfS sb]; exact hT_lt sb hab
      · choose fR hfR using fun r : Fin 6 ↦ hR_inl (.inl r)
        rw [hfR ra, hfR rb, simStartGraph_adj]
        refine bootstrapStep_adj.mpr (.inr ⟨ra, rb, hab,
          ⟨fR, fun r₁ r₂ h ↦ Sum.inl.inj (Sum.inr.inj (φ.injective
            ((hfR r₁).trans ((congrArg Sum.inl h).trans (hfR r₂).symm))))⟩, rfl, rfl,
          fun x y hxy hne ↦ ?_⟩)
        have hadj := hφ (show (simulateTargetGraph t).Adj (.inr (.inl x)) (.inr (.inl y)) from hxy)
          fun heq ↦ hne <| by
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Sum.inl.inj (Sum.inr.inj h1), Sum.inl.inj (Sum.inr.inj h2)]
            · rw [Sum.inl.inj (Sum.inr.inj h1), Sum.inl.inj (Sum.inr.inj h2), Sym2.eq_swap]
        rwa [hfR x, hfR y, simStartGraph_adj] at hadj
      · exact False.elim hab
      · exfalso; obtain ⟨w, hw⟩ := hR_inl (.inr ()); apply hcur; rw [hw, hfS sb]; exact hT_lt sb hab
      · exact False.elim hab
      · exact False.elim hab
  · rintro (x | s₁) (y | s₂) hadj
    · rcases hadj with hG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩
      · exact le_bootstrapStep _ _ hG
      · have hnot_univ : (Finset.univ.image φ) ≠ Finset.univ := fun heq ↦ by
          have := congrArg Finset.card heq
          rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ,
            Finset.card_univ, Fintype.card_fin] at this
          omega
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ Finset.univ.image φ := by
          by_contra! hall; exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
        let ψFun : (Fin (t + 8) ⊕ Fin 6 ⊕ Unit) → (V ⊕ Fin (t + 8))
          | .inl s => .inr s
          | .inr (.inl r) => .inl (φ r)
          | .inr (.inr ()) => .inl w₀
        have hψ_inj : Function.Injective ψFun := fun u₁ u₂ h ↦ by
          rcases u₁ with s₁ | (r₁ | ⟨⟩) <;> rcases u₂ with s₂ | (r₂ | ⟨⟩) <;>
            simp only [ψFun, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
          · exact congrArg Sum.inl h
          · exact congrArg (fun r ↦ Sum.inr (Sum.inl r)) (φ.injective h)
          · exact absurd (h ▸ Finset.mem_image_of_mem φ (Finset.mem_univ r₁)) hw₀
          · exact absurd (h.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ r₂)) hw₀
          · rfl
        refine bootstrapStep_adj.mpr (.inr ⟨.inr (.inl a), .inr (.inl b), hab, ⟨ψFun, hψ_inj⟩,
          rfl, rfl, fun p q hpq hne ↦ ?_⟩)
        rcases p with s₁ | (r₁ | ⟨⟩) <;> rcases q with s₂ | (r₂ | ⟨⟩)
        · exact hpq
        · exact hpq
        · exact hpq
        · exact hpq
        · exact hφ hpq fun heq ↦ hne <| by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [rfl, Sym2.eq_swap]
        · exact False.elim hpq
        · exact hpq
        · exact False.elim hpq
        · exact False.elim hpq
    · exact le_bootstrapStep _ _ hadj
    · exact le_bootstrapStep _ _ hadj
    · exact le_bootstrapStep _ _ hadj

private lemma simStartGraph_iter_eq {t : ℕ} {V : Type*} [Fintype V] (hV : 7 ≤ Fintype.card V)
    {G : SimpleGraph V}
    (hfree : ∀ i : ℕ, (completeGraph (Fin 7)).Free (G.bootstrapIter (completeGraph (Fin 6)) i))
    (i : ℕ) :
    (simStartGraph t G).bootstrapIter (simulateTargetGraph t) i =
      simStartGraph t (G.bootstrapIter (completeGraph (Fin 6)) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [bootstrapIter_succ, ih, bootstrapIter_succ]
    exact simStartGraph_step_eq hV (hfree i)

private lemma simStartGraph_isBootstrapSimulation {t : ℕ} {V : Type*} [Fintype V]
    (hV : 7 ≤ Fintype.card V) {G : SimpleGraph V}
    (hfree : ∀ i : ℕ, (completeGraph (Fin 7)).Free (G.bootstrapIter (completeGraph (Fin 6)) i)) :
    IsBootstrapSimulation (simStartGraph t G) (simulateTargetGraph t) G (completeGraph (Fin 6))
      Function.Embedding.inl := by
  rw [isBootstrapSimulation_iff]
  refine ⟨by ext x y; rfl, fun i ↦ ?_⟩
  rw [simStartGraph_iter_eq hV hfree i]
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [Set.mem_sdiff, mem_edgeSet, Set.mem_image]; constructor
  · rintro ⟨h1, h2⟩
    rcases u with x | s₁ <;> rcases v with y | s₂
    · exact ⟨s(x, y), ⟨h1, h2⟩, rfl⟩
    · exact absurd h1 h2
    · exact absurd h1 h2
    · exact absurd h1 h2
  · rintro ⟨e', ⟨h1, h2⟩, he⟩
    induction e' using Sym2.ind with | _ x y =>
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, fun h ↦ h2 h.symm⟩

/-- For every `t ≥ 1`, there exists a connected finite graph `H` of minimum degree `t` whose
extremal bootstrap running time grows quadratically: `(n : ℝ) ^ 2 = O(maxBootstrapTime H n)`. -/
theorem exists_connected_minDegree_eq_quadratic_bootstrap {t : ℕ} (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.minDegree = t ∧
        (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[Filter.atTop] fun n : ℕ ↦ (maxBootstrapTime H n : ℝ) := by
  refine ⟨Fin (t + 8) ⊕ Fin 6 ⊕ Unit, inferInstance, simulateTargetGraph t, inferInstance,
    simulateTargetGraph_connected ht, simulateTargetGraph_minDegree ht, ?_⟩
  refine Asymptotics.IsBigO.of_bound 8000
    (Filter.eventually_atTop.mpr ⟨2 * (t + 8) + 7, fun n hn ↦ ?_⟩)
  let m : ℕ := n - (t + 8)
  have hm7 : 7 ≤ m := by omega
  obtain ⟨G0, hquad, hfree⟩ := exists_k6_bootstrap_quadratic_k7_free (by omega : 6 ≤ m)
  have hsim := simStartGraph_isBootstrapSimulation (t := t) (by simpa [m] using hm7) hfree
  have htime : (simStartGraph t G0).bootstrapTime (simulateTargetGraph t) =
      G0.bootstrapTime (completeGraph (Fin 6)) := hsim.bootstrapTime_eq
  have hle : (simStartGraph t G0).bootstrapTime (simulateTargetGraph t) ≤
      maxBootstrapTime (simulateTargetGraph t) n :=
    bootstrapTime_le_maxBootstrapTime_of_card (by simp [m]; omega) _ _
  have hle_real : (m : ℝ) ^ 2 / 2000 ≤ (maxBootstrapTime (simulateTargetGraph t) n : ℝ) :=
    hquad.trans (by exact_mod_cast htime ▸ hle)
  have hnm : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
  have hsq : (n : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end SimulateQuadratic

/-! ### 2. The Chorded Six-Cycle and Bipartite-Preserving Linear Process -/

section ChordedSixCycle

/-- The `6`-vertex cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` together with the opposite chord `0 - 3`. -/
def chordedSixCycle : SimpleGraph (Fin 6) where
  Adj u v := (u.1 + 1) % 6 = v.1 ∨ (v.1 + 1) % 6 = u.1 ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional expansion of `SimpleGraph.chordedSixCycle`. -/
lemma chordedSixCycle_def :
    chordedSixCycle =
      { Adj := fun u v ↦
          (u.1 + 1) % 6 = v.1 ∨ (v.1 + 1) % 6 = u.1 ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
        symm := chordedSixCycle.symm
        loopless := chordedSixCycle.loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.chordedSixCycle`. -/
@[simp, grind =] theorem chordedSixCycle_adj {u v : Fin 6} :
    chordedSixCycle.Adj u v ↔
      (u.1 + 1) % 6 = v.1 ∨ (v.1 + 1) % 6 = u.1 ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) := Iff.rfl

/-- Decidability of adjacency for `SimpleGraph.chordedSixCycle`. -/
instance : DecidableRel chordedSixCycle.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.1 + 1) % 6 = v.1 ∨ (v.1 + 1) % 6 = u.1 ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))

/-- `SimpleGraph.chordedSixCycle` is connected. -/
theorem chordedSixCycle_connected : chordedSixCycle.Connected := by
  have hreach : ∀ v : Fin 6, chordedSixCycle.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .rfl
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : chordedSixCycle.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : chordedSixCycle.Adj 0 3)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma chordedSixCycle_degree (v : Fin 6) :
    chordedSixCycle.degree v = if v = 0 ∨ v = 3 then 3 else 2 := by
  fin_cases v <;> decide

/-- `SimpleGraph.chordedSixCycle` has minimum degree `2`. -/
theorem chordedSixCycle_minDegree : chordedSixCycle.minDegree = 2 := by
  refine le_antisymm ?_ ?_
  · calc chordedSixCycle.minDegree
      _ ≤ chordedSixCycle.degree 1 := chordedSixCycle.minDegree_le_degree 1
      _ = 2 := by simp [chordedSixCycle_degree]
  · refine le_minDegree_of_forall_le_degree _ 2 fun v ↦ ?_
    rw [chordedSixCycle_degree]; split_ifs <;> omega

/-- `SimpleGraph.chordedSixCycle` has maximum degree `3`. -/
theorem chordedSixCycle_maxDegree : chordedSixCycle.maxDegree = 3 := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ 3 fun v ↦ ?_
    rw [chordedSixCycle_degree]; split_ifs <;> omega
  · calc 3 = chordedSixCycle.degree 0 := by simp [chordedSixCycle_degree]
      _ ≤ chordedSixCycle.maxDegree := chordedSixCycle.degree_le_maxDegree 0

/-- `SimpleGraph.chordedSixCycle` is bipartite (2-colored by vertex parity). -/
theorem chordedSixCycle_isBipartite : chordedSixCycle.IsBipartite :=
  ⟨Coloring.mk (fun i : Fin 6 ↦ (⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2))
    fun {u v} huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [chordedSixCycle_adj]⟩

private lemma chordedSixCycle_four_cycle_of_adj {a b : Fin 6} (hab : chordedSixCycle.Adj a b) :
    ∃ x y : Fin 6, chordedSixCycle.Adj a x ∧ s(a, x) ≠ s(a, b) ∧
      chordedSixCycle.Adj x y ∧ s(x, y) ≠ s(a, b) ∧
      chordedSixCycle.Adj y b ∧ s(y, b) ≠ s(a, b) := by
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

private lemma fin2_ne_trans_ne {x y z w : Fin 2} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : z ≠ w) :
    x ≠ w := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp_all

private def chordedSixCycleColoringBootstrapStep {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) : (G.bootstrapStep chordedSixCycle).Coloring (Fin 2) :=
  Coloring.mk c fun {u v} huv ↦ by
    rw [bootstrapStep_adj] at huv
    rcases huv with hG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩
    · exact c.valid hG
    · obtain ⟨x, y, hax, hn1, hxy, hn2, hyb, hn3⟩ := chordedSixCycle_four_cycle_of_adj hab
      exact fin2_ne_trans_ne (c.valid (hφ hax hn1)) (c.valid (hφ hxy hn2)) (c.valid (hφ hyb hn3))

private lemma chordedSixCycle_isBipartite_bootstrapIter {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (i : ℕ) : (G.bootstrapIter chordedSixCycle i).IsBipartite := by
  obtain ⟨c₀⟩ := hbip
  have hcol : ∀ k : ℕ, Nonempty ((G.bootstrapIter chordedSixCycle k).Coloring (Fin 2)) := fun k ↦ by
    induction k with
    | zero => exact ⟨c₀⟩
    | succ k ih => obtain ⟨ck⟩ := ih; exact ⟨chordedSixCycleColoringBootstrapStep ck⟩
  exact hcol i

/-- There exists a constant `c > 0` such that for all sufficiently large `n`, some `n`-vertex
starting graph `G` has `chordedSixCycle`-bootstrap running time at least `c * n` while every
iterate of the `chordedSixCycle`-bootstrap process on `G` remains bipartite. -/
theorem exists_chordedSixCycle_bipartite_linear_process :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      ∃ G : SimpleGraph (Fin n),
        c * (n : ℝ) ≤ (G.bootstrapTime chordedSixCycle : ℝ) ∧
          ∀ i : ℕ, (G.bootstrapIter chordedSixCycle i).IsBipartite := by
  obtain ⟨c, hc, hev⟩ := exists_isBipartite_linear_bootstrapTime
    chordedSixCycle_connected
    (by rw [chordedSixCycle_minDegree])
    (by rw [chordedSixCycle_maxDegree])
    chordedSixCycle_isBipartite
  exact ⟨c, hc, hev.mono fun n ⟨G, hGbip, hGtime⟩ ↦
    ⟨G, hGtime, chordedSixCycle_isBipartite_bootstrapIter hGbip⟩⟩

end ChordedSixCycle

/-! ### 3. Sparse Counterexample (`δ = 1`, `Δ = 3`, `M_H(n) = Ω(n)`) -/

section SparseSlowGraph

/-- The `25`-vertex sparse connected graph `H` on `Fin 18 ⊕ Fin 6 ⊕ Unit` combining
`SimpleGraph.diamondChainGraph` on `Sum.inl`, `SimpleGraph.chordedSixCycle` on
`Sum.inr ∘ Sum.inl`, a pendant vertex `Sum.inr (Sum.inr ())` joined to `.inl 0`, and an edge
joining `.inl 9` to `.inr (.inl 1)`. -/
def sparseSlowGraph : SimpleGraph (Fin 18 ⊕ Fin 6 ⊕ Unit) where
  Adj u v := match u, v with
    | .inl s₁, .inl s₂ => diamondChainGraph.Adj s₁ s₂
    | .inr (.inl r₁), .inr (.inl r₂) => chordedSixCycle.Adj r₁ r₂
    | .inl s, .inr (.inr ()) => s = 0
    | .inr (.inr ()), .inl s => s = 0
    | .inl s, .inr (.inl r) => s = 9 ∧ r = 1
    | .inr (.inl r), .inl s => s = 9 ∧ r = 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with s₁ | (r₁ | ⟨⟩) <;> rcases v with s₂ | (r₂ | ⟨⟩)
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with s | (r | ⟨⟩)
    exacts [diamondChainGraph.loopless.irrefl s h, chordedSixCycle.loopless.irrefl r h, h]⟩

/-- Definitional expansion of `SimpleGraph.sparseSlowGraph`. -/
lemma sparseSlowGraph_def :
    sparseSlowGraph =
      { Adj := fun u v ↦ match u, v with
          | .inl s₁, .inl s₂ => diamondChainGraph.Adj s₁ s₂
          | .inr (.inl r₁), .inr (.inl r₂) => chordedSixCycle.Adj r₁ r₂
          | .inl s, .inr (.inr ()) => s = 0
          | .inr (.inr ()), .inl s => s = 0
          | .inl s, .inr (.inl r) => s = 9 ∧ r = 1
          | .inr (.inl r), .inl s => s = 9 ∧ r = 1
          | _, _ => False
        symm := sparseSlowGraph.symm
        loopless := sparseSlowGraph.loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.sparseSlowGraph`. -/
@[simp, grind =] theorem sparseSlowGraph_adj {u v : Fin 18 ⊕ Fin 6 ⊕ Unit} :
    sparseSlowGraph.Adj u v ↔
      match u, v with
      | .inl s₁, .inl s₂ => diamondChainGraph.Adj s₁ s₂
      | .inr (.inl r₁), .inr (.inl r₂) => chordedSixCycle.Adj r₁ r₂
      | .inl s, .inr (.inr ()) => s = 0
      | .inr (.inr ()), .inl s => s = 0
      | .inl s, .inr (.inl r) => s = 9 ∧ r = 1
      | .inr (.inl r), .inl s => s = 9 ∧ r = 1
      | _, _ => False := Iff.rfl

/-- Decidability of adjacency for `SimpleGraph.sparseSlowGraph`. -/
instance instDecidableRelSparseSlowGraphAdj : DecidableRel sparseSlowGraph.Adj
  | .inl s₁, .inl s₂ => inferInstanceAs (Decidable (diamondChainGraph.Adj s₁ s₂))
  | .inr (.inl r₁), .inr (.inl r₂) => inferInstanceAs (Decidable (chordedSixCycle.Adj r₁ r₂))
  | .inl s, .inr (.inr ()) => inferInstanceAs (Decidable (s = 0))
  | .inr (.inr ()), .inl s => inferInstanceAs (Decidable (s = 0))
  | .inl s, .inr (.inl r) => inferInstanceAs (Decidable (s = 9 ∧ r = 1))
  | .inr (.inl r), .inl s => inferInstanceAs (Decidable (s = 9 ∧ r = 1))
  | .inr (.inl _), .inr (.inr ()) => isFalse id
  | .inr (.inr ()), .inr (.inl _) => isFalse id
  | .inr (.inr ()), .inr (.inr ()) => isFalse id

private lemma diamondChainGraph_reachable_zero (s : Fin 18) :
    diamondChainGraph.Reachable 0 s := by
  have hcyc : ∀ (k : ℕ) (hk : k < 18), diamondChainGraph.Reachable 0 ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact .rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (Adj.reachable ?_)
      rw [diamondChainGraph_adj]; left; dsimp only; omega
  exact hcyc s.1 s.2

/-- `SimpleGraph.sparseSlowGraph` is connected. -/
theorem sparseSlowGraph_connected : sparseSlowGraph.Connected := by
  let embL : diamondChainGraph →g sparseSlowGraph := ⟨Sum.inl, fun h ↦ h⟩
  let embR : chordedSixCycle →g sparseSlowGraph := ⟨Sum.inr ∘ Sum.inl, fun h ↦ h⟩
  have h09 : sparseSlowGraph.Reachable (.inl 0) (.inl 9) :=
    (diamondChainGraph_reachable_zero 9).map embL
  have h0_r1 : sparseSlowGraph.Reachable (.inl 0) (.inr (.inl 1)) :=
    h09.trans (Adj.reachable (sparseSlowGraph_adj.mpr ⟨rfl, rfl⟩))
  have hreach : ∀ v : Fin 18 ⊕ Fin 6 ⊕ Unit, sparseSlowGraph.Reachable (.inl 0) v := fun v ↦ by
    rcases v with s | (r | ⟨⟩)
    · exact (diamondChainGraph_reachable_zero s).map embL
    · exact h0_r1.trans ((chordedSixCycle_connected 1 r).map embR)
    · exact Adj.reachable (sparseSlowGraph_adj.mpr rfl)
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma sparseSlowGraph_neighborFinset_inl (s : Fin 18) :
    sparseSlowGraph.neighborFinset (.inl s) =
      (diamondChainGraph.neighborFinset s).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (if s = 0 then {.inr (.inr ())} else if s = 9 then {.inr (.inl 1)} else ∅) := by
  ext x
  rcases x with s' | (r | ⟨⟩)
  · simp only [mem_neighborFinset, sparseSlowGraph_adj, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
    split_ifs <;> simp
  · simp only [mem_neighborFinset, sparseSlowGraph_adj, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨rfl, rfl⟩; right; simp
    · rintro (⟨s', -, h⟩ | h)
      · cases h
      · split_ifs at h with hs0 hs9
        · simp at h
        · rw [hs9]; exact ⟨rfl, Sum.inl.inj (Sum.inr.inj (Finset.mem_singleton.mp h))⟩
        · simp at h
  · simp only [mem_neighborFinset, sparseSlowGraph_adj, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; right; simp
    · rintro (⟨s', -, h⟩ | h)
      · cases h
      · split_ifs at h with hs0 hs9
        · exact hs0
        · simp at h
        · simp at h

private lemma sparseSlowGraph_neighborFinset_inr_inl (r : Fin 6) :
    sparseSlowGraph.neighborFinset (.inr (.inl r)) =
      (chordedSixCycle.neighborFinset r).map
        ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩ ∪
        (if r = 1 then {.inl 9} else ∅) := by
  ext x
  rcases x with s | (r' | ⟨⟩)
  · simp only [mem_neighborFinset, sparseSlowGraph_adj, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Function.comp_apply]
    constructor
    · rintro ⟨rfl, rfl⟩; right; simp
    · rintro (⟨r', -, h⟩ | h)
      · cases h
      · split_ifs at h with hr1
        · rw [hr1]; exact ⟨Sum.inl.inj (Finset.mem_singleton.mp h), rfl⟩
        · simp at h
  · simp only [mem_neighborFinset, sparseSlowGraph_adj, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Function.comp_apply, Sum.inr.injEq, Sum.inl.injEq,
      exists_eq_right]
    split_ifs <;> simp
  · simp only [mem_neighborFinset, sparseSlowGraph_adj, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Function.comp_apply]
    constructor
    · exact False.elim
    · rintro (⟨r', -, h⟩ | h)
      · cases h
      · split_ifs at h <;> simp at h

private lemma sparseSlowGraph_neighborFinset_inr_inr :
    sparseSlowGraph.neighborFinset (.inr (.inr ())) = {.inl 0} := by
  ext x
  rcases x with s | (r | ⟨⟩) <;> simp [mem_neighborFinset]

private lemma sparseSlowGraph_degree_le_three (v : Fin 18 ⊕ Fin 6 ⊕ Unit) :
    sparseSlowGraph.degree v ≤ 3 := by
  rw [← card_neighborFinset_eq_degree]
  rcases v with s | (r | ⟨⟩)
  · rw [sparseSlowGraph_neighborFinset_inl]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map, card_neighborFinset_eq_degree, diamondChainGraph_degree_eq s]
    by_cases h0 : s = 0
    · simp [h0]
    · by_cases h9 : s = 9 <;> simp [h0, h9]
  · rw [sparseSlowGraph_neighborFinset_inr_inl]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map, card_neighborFinset_eq_degree, chordedSixCycle_degree r]
    split_ifs with h03 h1
    · rcases h03 with rfl | rfl <;> exact absurd h1 (by decide)
    · simp
    · simp
    · simp
  · rw [sparseSlowGraph_neighborFinset_inr_inr, Finset.card_singleton]; omega

private lemma sparseSlowGraph_one_le_degree (v : Fin 18 ⊕ Fin 6 ⊕ Unit) :
    1 ≤ sparseSlowGraph.degree v := by
  rw [← card_neighborFinset_eq_degree, Finset.one_le_card]
  rcases v with s | (r | ⟨⟩)
  · refine ⟨.inl ⟨(s.1 + 1) % 18, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [mem_neighborFinset, sparseSlowGraph_adj]; dsimp only
    rw [diamondChainGraph_adj]; left; rfl
  · refine ⟨.inr (.inl ⟨(r.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩), ?_⟩
    rw [mem_neighborFinset, sparseSlowGraph_adj]; dsimp only
    rw [chordedSixCycle_adj]; left; rfl
  · exact ⟨.inl 0, by rw [mem_neighborFinset, sparseSlowGraph_adj]⟩

/-- `SimpleGraph.sparseSlowGraph` has minimum degree `1`. -/
theorem sparseSlowGraph_minDegree : sparseSlowGraph.minDegree = 1 := by
  let z : Fin 18 ⊕ Fin 6 ⊕ Unit := .inr (.inr ())
  have hz_deg : sparseSlowGraph.degree z = 1 := by
    rw [← card_neighborFinset_eq_degree, sparseSlowGraph_neighborFinset_inr_inr,
      Finset.card_singleton]
  exact le_antisymm (hz_deg ▸ sparseSlowGraph.minDegree_le_degree z)
    (le_minDegree_of_forall_le_degree _ 1 sparseSlowGraph_one_le_degree)

/-- `SimpleGraph.sparseSlowGraph` has maximum degree `3`. -/
theorem sparseSlowGraph_maxDegree : sparseSlowGraph.maxDegree = 3 := by
  have h0_deg : sparseSlowGraph.degree (.inl 0) = 3 := by
    rw [← card_neighborFinset_eq_degree, sparseSlowGraph_neighborFinset_inl]
    have hdisj : Disjoint
        ((diamondChainGraph.neighborFinset 0).map ⟨Sum.inl, Sum.inl_injective⟩)
        ({.inr (.inr ())} : Finset (Fin 18 ⊕ Fin 6 ⊕ Unit)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
        simp at h2
    simp only [↓reduceIte]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton,
      card_neighborFinset_eq_degree, diamondChainGraph_degree_eq 0]
    simp
  exact le_antisymm (maxDegree_le_of_forall_degree_le _ 3 sparseSlowGraph_degree_le_three)
    (h0_deg ▸ sparseSlowGraph.degree_le_maxDegree (.inl 0))

private lemma diamondHostGraph_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    diamondHostGraph G₁ ≤ diamondHostGraph G₂ := by
  rintro (x | s₁) (y | s₂) hadj
  · exact h hadj
  · exact hadj
  · exact hadj
  · exact hadj

private lemma diamondHostGraph_step_eq {V : Type*} [Fintype V] (hV : 7 ≤ Fintype.card V)
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    (diamondHostGraph G).bootstrapStep sparseSlowGraph =
      diamondHostGraph (G.bootstrapStep chordedSixCycle) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro u v (hDG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
    · exact diamondHostGraph_mono (le_bootstrapStep G chordedSixCycle) hDG
    · by_cases hcur : (diamondHostGraph G).Adj (φ a) (φ b)
      · exact diamondHostGraph_mono (le_bootstrapStep G chordedSixCycle) hcur
      obtain ⟨a', b', hab', hne_dc⟩ : ∃ (a' b' : Fin 18),
          diamondChainGraph.Adj a' b' ∧
          ∀ x y : Fin 18, diamondChainGraph.Adj x y → s(x, y) ≠ s(a', b') →
            s((.inl x : Fin 18 ⊕ Fin 6 ⊕ Unit), .inl y) ≠ s(a, b) := by
        rcases a with a₀ | (ra | ⟨⟩) <;> rcases b with b₀ | (rb | ⟨⟩)
        · refine ⟨a₀, b₀, hab, fun x y _ hxy heq ↦ hxy ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Sum.inl.inj h1, Sum.inl.inj h2]
          · rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap]
        all_goals
          refine ⟨0, 1, by decide, fun x y _ _ heq ↦ ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
      let Hdel := diamondChainGraph.deleteEdges {s(a', b')}
      let φL : Hdel.Copy (diamondHostGraph G) :=
        ⟨⟨fun x ↦ φ (.inl x), fun {x y} hxy ↦ by
          have hxy' := deleteEdges_adj.mp hxy
          exact hφ hxy'.1 (hne_dc x y hxy'.1 (by simpa using hxy'.2))⟩,
          φ.injective.comp Sum.inl_injective⟩
      obtain ⟨hrange, hpair⟩ := diamondChainGraph_deleteEdge_embedding_eq hbip hab' φL
      have hL_inr : ∀ s : Fin 18, ∃ s' : Fin 18, φ (.inl s) = .inr s' := fun s ↦ by
        have hm : φ (.inl s) ∈ Set.range (Sum.inr : Fin 18 → V ⊕ Fin 18) := by
          rw [← hrange]; exact ⟨s, rfl⟩
        rcases hm with ⟨s', hs'⟩; exact ⟨s', hs'.symm⟩
      choose fL hfL using hL_inr
      have hfL_bij : Function.Bijective fL :=
        Finite.injective_iff_bijective.mp fun s₁ s₂ h ↦
          Sum.inl.inj (φ.injective ((hfL s₁).trans ((congrArg Sum.inr h).trans (hfL s₂).symm)))
      have hR_inl : ∀ z : Fin 6 ⊕ Unit, ∃ w : V, φ (.inr z) = .inl w := fun z ↦ by
        cases hφz : φ (.inr z) with
        | inl w => exact ⟨w, rfl⟩
        | inr s' =>
          obtain ⟨s, rfl⟩ := hfL_bij.2 s'
          cases φ.injective (hφz.trans (hfL s).symm)
      have h09_set : ∀ z : Fin 18, z = 0 ∨ z = 9 →
          φ (.inl z) = .inr 0 ∨ φ (.inl z) = .inr 9 := fun z hz ↦ by
        have hm : φ (.inl z) ∈ ({.inr 0, .inr 9} : Set (V ⊕ Fin 18)) := by
          rw [← hpair]; rcases hz with rfl | rfl <;> simp [φL]
        simpa using hm
      rcases a with a₀ | (ra | ⟨⟩) <;> rcases b with b₀ | (rb | ⟨⟩)
      · exfalso
        have hstep : (diamondChainGraph.bootstrapStep diamondChainGraph).Adj (fL a₀) (fL b₀) := by
          refine bootstrapStep_adj.mpr (.inr ⟨a₀, b₀, hab,
            ⟨fL, fun s₁ s₂ h ↦ hfL_bij.1 h⟩, rfl, rfl, fun x y hxy hne ↦ ?_⟩)
          have hadj := hφ (show sparseSlowGraph.Adj (.inl x) (.inl y) from hxy) fun heq ↦ hne <| by
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Sum.inl.inj h1, Sum.inl.inj h2]
            · rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap]
          rwa [hfL x, hfL y, diamondHostGraph_adj] at hadj
        rw [diamondChainGraph_isBootstrapStable] at hstep
        exact hcur (by rwa [hfL a₀, hfL b₀, diamondHostGraph_adj])
      · exfalso
        obtain ⟨ha9, hb1⟩ : a₀ = 9 ∧ rb = 1 := hab
        obtain ⟨w, hw⟩ := hR_inl (.inl rb)
        apply hcur; rw [hw]
        rcases h09_set a₀ (.inr ha9) with h | h <;> rw [h, diamondHostGraph_adj] <;> simp
      · exfalso
        obtain rfl : a₀ = 0 := hab
        obtain ⟨w, hw⟩ := hR_inl (.inr ())
        apply hcur; rw [hw]
        rcases h09_set 0 (.inl rfl) with h | h <;> rw [h, diamondHostGraph_adj] <;> simp
      · exfalso
        obtain ⟨hb9, ha1⟩ : b₀ = 9 ∧ ra = 1 := hab
        obtain ⟨w, hw⟩ := hR_inl (.inl ra)
        apply hcur; rw [hw]
        rcases h09_set b₀ (.inr hb9) with h | h <;> rw [h, diamondHostGraph_adj] <;> simp
      · choose fR hfR using fun r : Fin 6 ↦ hR_inl (.inl r)
        rw [hfR ra, hfR rb, diamondHostGraph_adj]
        refine bootstrapStep_adj.mpr (.inr ⟨ra, rb, hab,
          ⟨fR, fun r₁ r₂ h ↦ Sum.inl.inj (Sum.inr.inj (φ.injective
            ((hfR r₁).trans ((congrArg Sum.inl h).trans (hfR r₂).symm))))⟩, rfl, rfl,
          fun x y hxy hne ↦ ?_⟩)
        have hadj := hφ (show sparseSlowGraph.Adj (.inr (.inl x)) (.inr (.inl y)) from hxy)
          fun heq ↦ hne <| by
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Sum.inl.inj (Sum.inr.inj h1), Sum.inl.inj (Sum.inr.inj h2)]
            · rw [Sum.inl.inj (Sum.inr.inj h1), Sum.inl.inj (Sum.inr.inj h2), Sym2.eq_swap]
        rwa [hfR x, hfR y, diamondHostGraph_adj] at hadj
      · exact False.elim hab
      · exfalso
        obtain rfl : b₀ = 0 := hab
        obtain ⟨w, hw⟩ := hR_inl (.inr ())
        apply hcur; rw [hw]
        rcases h09_set 0 (.inl rfl) with h | h <;> rw [h, diamondHostGraph_adj] <;> simp
      · exact False.elim hab
      · exact False.elim hab
  · rintro (x | s₁) (y | s₂) hadj
    · rcases hadj with hG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩
      · exact le_bootstrapStep _ _ hG
      · have hnot_univ : (Finset.univ.image φ) ≠ Finset.univ := fun heq ↦ by
          have := congrArg Finset.card heq
          rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ,
            Finset.card_univ, Fintype.card_fin] at this
          omega
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ Finset.univ.image φ := by
          by_contra! hall; exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
        let ψFun : (Fin 18 ⊕ Fin 6 ⊕ Unit) → (V ⊕ Fin 18)
          | .inl s => .inr s
          | .inr (.inl r) => .inl (φ r)
          | .inr (.inr ()) => .inl w₀
        have hψ_inj : Function.Injective ψFun := fun u₁ u₂ h ↦ by
          rcases u₁ with s₁ | (r₁ | ⟨⟩) <;> rcases u₂ with s₂ | (r₂ | ⟨⟩) <;>
            simp only [ψFun, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
          · exact congrArg Sum.inl h
          · exact congrArg (fun r ↦ Sum.inr (Sum.inl r)) (φ.injective h)
          · exact absurd (h ▸ Finset.mem_image_of_mem φ (Finset.mem_univ r₁)) hw₀
          · exact absurd (h.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ r₂)) hw₀
          · rfl
        refine bootstrapStep_adj.mpr (.inr ⟨.inr (.inl a), .inr (.inl b), hab, ⟨ψFun, hψ_inj⟩,
          rfl, rfl, fun p q hpq hne ↦ ?_⟩)
        rcases p with s₁ | (r₁ | ⟨⟩) <;> rcases q with s₂ | (r₂ | ⟨⟩)
        · exact hpq
        · obtain ⟨rfl, rfl⟩ := hpq; exact .inr rfl
        · obtain rfl := hpq; exact .inl rfl
        · obtain ⟨rfl, rfl⟩ := hpq; exact .inr rfl
        · exact hφ hpq fun heq ↦ hne <| by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [rfl, Sym2.eq_swap]
        · exact False.elim hpq
        · obtain rfl := hpq; exact .inl rfl
        · exact False.elim hpq
        · exact False.elim hpq
    · exact le_bootstrapStep _ _ hadj
    · exact le_bootstrapStep _ _ hadj
    · exact le_bootstrapStep _ _ hadj

private lemma diamondHostGraph_iter_eq {V : Type*} [Fintype V] (hV : 7 ≤ Fintype.card V)
    {G : SimpleGraph V} (hbip : ∀ i : ℕ, (G.bootstrapIter chordedSixCycle i).IsBipartite)
    (i : ℕ) :
    (diamondHostGraph G).bootstrapIter sparseSlowGraph i =
      diamondHostGraph (G.bootstrapIter chordedSixCycle i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [bootstrapIter_succ, ih, bootstrapIter_succ]
    exact diamondHostGraph_step_eq hV (hbip i)

private lemma diamondHostGraph_isBootstrapSimulation {V : Type*} [Fintype V]
    (hV : 7 ≤ Fintype.card V) {G : SimpleGraph V}
    (hbip : ∀ i : ℕ, (G.bootstrapIter chordedSixCycle i).IsBipartite) :
    IsBootstrapSimulation (diamondHostGraph G) sparseSlowGraph G chordedSixCycle
      Function.Embedding.inl := by
  rw [isBootstrapSimulation_iff]
  refine ⟨by ext x y; rfl, fun i ↦ ?_⟩
  rw [diamondHostGraph_iter_eq hV hbip i]
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [Set.mem_sdiff, mem_edgeSet, Set.mem_image]; constructor
  · rintro ⟨h1, h2⟩
    rcases u with x | s₁ <;> rcases v with y | s₂
    · exact ⟨s(x, y), ⟨h1, h2⟩, rfl⟩
    · exact absurd h1 h2
    · exact absurd h1 h2
    · exact absurd h1 h2
  · rintro ⟨e', ⟨h1, h2⟩, he⟩
    induction e' using Sym2.ind with | _ x y =>
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, fun h ↦ h2 h.symm⟩

/-- Theorem `thm:counterexample` (`Paper_II.tex`): there exists a connected finite graph `H`
with minimum degree `1` and maximum degree `3` such that `M_H(n) = Ω(n)`. -/
theorem exists_connected_minDegree_one_maxDegree_three_linear_bootstrap :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.minDegree = 1 ∧ H.maxDegree = 3 ∧
        (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (maxBootstrapTime H n : ℝ) := by
  refine ⟨Fin 18 ⊕ Fin 6 ⊕ Unit, inferInstance, sparseSlowGraph, inferInstance,
    sparseSlowGraph_connected, sparseSlowGraph_minDegree, sparseSlowGraph_maxDegree, ?_⟩
  obtain ⟨c, hc, hev⟩ := exists_chordedSixCycle_bipartite_linear_process
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine Asymptotics.IsBigO.of_bound (2 / c)
    (Filter.eventually_atTop.mpr ⟨max (N₀ + 18) 36, fun n hn ↦ ?_⟩)
  let m : ℕ := n - 18
  have hmN : N₀ ≤ m := by omega
  have hm7 : 7 ≤ m := by omega
  obtain ⟨G0, hG0_lin, hG0_bip⟩ := hN₀ m hmN
  have hsim := diamondHostGraph_isBootstrapSimulation (by simpa [m] using hm7) hG0_bip
  have htime : (diamondHostGraph G0).bootstrapTime sparseSlowGraph =
      G0.bootstrapTime chordedSixCycle := hsim.bootstrapTime_eq
  have hcard : Nat.card (Fin m ⊕ Fin 18) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hle : (diamondHostGraph G0).bootstrapTime sparseSlowGraph ≤
      maxBootstrapTime sparseSlowGraph n :=
    bootstrapTime_le_maxBootstrapTime_of_card hcard _ _
  have hle_real : c * (m : ℝ) ≤ (maxBootstrapTime sparseSlowGraph n : ℝ) :=
    hG0_lin.trans (by exact_mod_cast htime ▸ hle)
  have hnm : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
  have hmul : c * (n : ℝ) ≤ 2 * (maxBootstrapTime sparseSlowGraph n : ℝ) := by nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end SparseSlowGraph

end SimpleGraph
