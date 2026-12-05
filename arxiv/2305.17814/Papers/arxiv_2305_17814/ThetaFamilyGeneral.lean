module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17814.Defs

/-!
# General Wheel-Path Theta Graph Constructions ($\ell \ge 6$)

This module provides reusable cycle, triangle-classification, and triangle-eliminator helpers
together with the unified wheel-path complement seed graph family $\overline{G_{j,k,\ell}}$
($\ell \ge 6$) from Sections 5.2--5.4 of Brewster--Mynhardt--Teshima (`arXiv:2305.17814`):
- $\Theta\langle 2, 2, \ell\rangle$ for $\ell \ge 6$ (as an $i$-graph via an eliminator vertex),
- $\Theta\langle 2, 3, \ell\rangle$ for $\ell \ge 6$ (both $i$- and $\alpha$-graphs),
- $\Theta\langle 2, k, \ell\rangle$ for $4 \le k$ and $\ell \ge 6$ (both $i$- and $\alpha$-graphs),
- $\Theta\langle 3, 3, \ell\rangle$ for $\ell \ge 6$ (both $i$- and $\alpha$-graphs, including
  the edge $w_2 v_1$ shown in the figures),
- $\Theta\langle j, k, \ell\rangle$ for $3 \le j$, $3 \le k$, and $\ell \ge 6$ (both $i$- and
  $\alpha$-graphs).

All results are proved under standard Lean axioms using the complement-triangle bridge from
`Papers.arxiv_2305_17814.Defs`.
-/

namespace Papers.arxiv_2305_17814

open PaperLib PaperLib.SimpleGraph SimpleGraph

public section

variable {W U : Type*}

/-! ## Generic Cycle, Triangle-Classification, and Eliminator-Vertex Helpers -/

/-- Cyclic adjacency on `Fin n`: `a` and `b` are consecutive modulo `n`. -/
def cycleAdj (n : ℕ) (a b : Fin n) : Prop :=
  (a.1 + 1) % n = b.1 ∨ (b.1 + 1) % n = a.1

lemma cycleAdj_def (n : ℕ) (a b : Fin n) :
    cycleAdj n a b = ((a.1 + 1) % n = b.1 ∨ (b.1 + 1) % n = a.1) := by
  rfl

lemma cycleAdj_iff {n : ℕ} (a b : Fin n) :
    cycleAdj n a b ↔
      (a.1 + 1 = b.1 ∨ (a.1 + 1 = n ∧ b.1 = 0)) ∨
      (b.1 + 1 = a.1 ∨ (b.1 + 1 = n ∧ a.1 = 0)) := by
  have hmod : ∀ x : ℕ, x < n →
      ∀ y : ℕ, y < n → ((x + 1) % n = y ↔ x + 1 = y ∨ (x + 1 = n ∧ y = 0)) := by
    intro x hx y hy
    by_cases hlt : x + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : x + 1 = n := by omega
      rw [heq, Nat.mod_self]; omega
  simp only [cycleAdj, hmod a.1 a.2 b.1 b.2, hmod b.1 b.2 a.1 a.2]

lemma cycleAdj_symm {n : ℕ} {a b : Fin n} (h : cycleAdj n a b) : cycleAdj n b a :=
  h.symm

lemma cycleAdj_irrefl {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : ¬ cycleAdj n a a := by
  rw [cycleAdj_iff]; omega

lemma cycleAdj_triangle_free {n : ℕ} (hn : 4 ≤ n) {a b c : Fin n}
    (hab : cycleAdj n a b) (hbc : cycleAdj n b c) (hac : cycleAdj n a c) : False := by
  rw [cycleAdj_iff] at hab hbc hac; omega

lemma cycleAdj_next {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    a ≠ ⟨(a.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ ∧
      cycleAdj n a ⟨(a.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
  ⟨fun h ↦ cycleAdj_irrefl hn a (Or.inl (congrArg Fin.val h).symm), Or.inl rfl⟩

lemma card_triple [DecidableEq W] {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset W).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

lemma isClique_triple [DecidableEq W] {C : SimpleGraph W} {a b c : W}
    (hab : C.Adj a b) (hac : C.Adj a c) (hbc : C.Adj b c) :
    C.IsClique (({a, b, c} : Finset W) : Set W) := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hac | exact hac.symm |
      exact hbc | exact hbc.symm

lemma card_inter_triple_eq_two_iff [DecidableEq W] {a b c : W} {B : Finset W}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b, c} : Finset W) ∩ B).card = 2 ↔
      (a ∈ B ∧ b ∈ B ∧ c ∉ B) ∨ (a ∈ B ∧ c ∈ B ∧ b ∉ B) ∨ (b ∈ B ∧ c ∈ B ∧ a ∉ B) := by
  have hstep : ∀ (x : W) (S : Finset W), x ∉ S →
      (insert x S ∩ B).card = (if x ∈ B then 1 else 0) + (S ∩ B).card := fun x S hx ↦ by
    by_cases hxB : x ∈ B
    · rw [Finset.insert_inter_of_mem hxB, Finset.card_insert_of_notMem
        (fun h ↦ hx (Finset.mem_inter.mp h).1)]; simp [hxB, Nat.add_comm]
    · rw [Finset.insert_inter_of_notMem hxB]; simp [hxB]
  have hc1 : ({c} ∩ B).card = if c ∈ B then 1 else 0 := by by_cases hcB : c ∈ B <;> simp [hcB]
  rw [hstep a {b, c} (by simp [hab, hac]), hstep b {c} (by simp [hbc]), hc1]
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> by_cases hc : c ∈ B <;> simp [ha, hb, hc]

lemma maximal_isClique_of_card_three {C : SimpleGraph W} (hk4 : C.CliqueFree 4)
    {T : Finset W} (hcl : C.IsClique (T : Set W)) (hcard : T.card = 3) :
    Maximal C.IsClique (T : Set W) := by
  classical
  rw [maximal_isClique_iff]; refine ⟨hcl, fun v hv ↦ ?_⟩
  by_contra hall; push Not at hall
  have h4cl : C.IsClique ((insert v T : Finset W) : Set W) := by
    rw [Finset.coe_insert]; exact SimpleGraph.isClique_insert.mpr ⟨hcl, fun u hu _ ↦ hall u hu⟩
  exact hk4 (insert v T) ⟨h4cl, by rw [Finset.card_insert_of_notMem hv, hcard]⟩

lemma card_eq_three_of_maximal_le_three [Nonempty W] {C : SimpleGraph W}
    (hcov_v : ∀ x : W, ∃ y, C.Adj x y)
    (hcov_e : ∀ x y : W, C.Adj x y → ∃ z, C.Adj x z ∧ C.Adj y z)
    {T : Finset W} (hT : Maximal C.IsClique (T : Set W)) (hle : T.card ≤ 3) : T.card = 3 := by
  classical
  have hmax := maximal_isClique_iff.mp hT
  by_contra hne3; have hlt : T.card ≤ 2 := by omega
  interval_cases hcard : T.card
  · obtain ⟨w₀⟩ := ‹Nonempty W›; have hT0 : T = ∅ := Finset.card_eq_zero.mp hcard
    obtain ⟨u, hu, _⟩ := hmax.2 w₀ (by simp [hT0]); simp [hT0] at hu
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard; obtain ⟨y, hxy⟩ := hcov_v x
    obtain ⟨u, hu, hnu⟩ := hmax.2 y (by simp [hxy.ne.symm])
    simp only [Finset.mem_coe, Finset.mem_singleton] at hu; exact hnu (hu ▸ hxy.symm)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨z, hxz, hyz⟩ := hcov_e x y (hmax.1 (by simp) (by simp) hxy)
    obtain ⟨u, hu, hnu⟩ := hmax.2 z (by simp [hxz.ne.symm, hyz.ne.symm])
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hnu hxz.symm
    · exact hnu hyz.symm

/-- Add a triangle-eliminator vertex `none` to `C` joined precisely to the vertices of `S`. -/
def addElimVertex (C : SimpleGraph W) (S : Finset W) : SimpleGraph (Option W) where
  Adj u v := match u, v with
    | none, none => False | none, some y => y ∈ S
    | some x, none => x ∈ S | some x, some y => C.Adj x y
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | x) h <;> [exact h; exact C.loopless.irrefl x h]⟩

@[simp]
lemma addElimVertex_adj_some_some {C : SimpleGraph W} {S : Finset W} (x y : W) :
    (addElimVertex C S).Adj (some x) (some y) ↔ C.Adj x y := by rfl

@[simp]
lemma addElimVertex_adj_none_some {C : SimpleGraph W} {S : Finset W} (y : W) :
    (addElimVertex C S).Adj none (some y) ↔ y ∈ S := by rfl

@[simp]
lemma addElimVertex_adj_some_none {C : SimpleGraph W} {S : Finset W} (x : W) :
    (addElimVertex C S).Adj (some x) none ↔ x ∈ S := by rfl

lemma addElimVertex_adj_none_none {C : SimpleGraph W} {S : Finset W} :
    ¬ (addElimVertex C S).Adj none none := by intro h; exact h

/-- Embedding `some : W ↪ Option W` used when lifting cliques through `addElimVertex`. -/
def someEmb (W : Type*) : W ↪ Option W := ⟨some, Option.some_injective W⟩

@[simp]
lemma someEmb_apply (x : W) : someEmb W x = some x := by rfl

lemma maximal_addElimVertex_iff {C : SimpleGraph W} {S : Finset W}
    (hScl : C.IsClique (S : Set W)) (hS3 : S.card = 3)
    {T : Finset (Option W)} (hTle : T.card ≤ 3) :
    Maximal (addElimVertex C S).IsClique (T : Set (Option W)) ↔
      ∃ T₀ : Finset W, T = T₀.map (someEmb W) ∧
        Maximal C.IsClique (T₀ : Set W) ∧ ¬ (T₀ ⊆ S) := by
  classical
  constructor
  · intro hT; have hTmax := maximal_isClique_iff.mp hT
    have hnone : (none : Option W) ∉ T := fun hmem ↦ by
      have hlt : (T.erase none).card < (S.map (someEmb W)).card := by
        rw [Finset.card_erase_of_mem hmem, Finset.card_map, hS3]
        have : 1 ≤ T.card := Finset.card_pos.mpr ⟨none, hmem⟩; omega
      obtain ⟨u, huS, huNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rcases Finset.mem_map.mp huS with ⟨x, hxS, rfl⟩
      have hxNotT : (some x : Option W) ∉ T :=
        fun h ↦ huNot (Finset.mem_erase.mpr ⟨Option.some_ne_none x, h⟩)
      obtain ⟨v, hvT, hnv⟩ := hTmax.2 (some x) hxNotT
      cases v with
      | none => exact hnv hxS
      | some y => exact hnv (hScl hxS (hTmax.1 hmem hvT (Option.some_ne_none y).symm)
          (fun h ↦ hxNotT (h ▸ hvT)))
    let T₀ : Finset W := T.preimage some (fun _ _ _ _ h ↦ Option.some_injective W h)
    have hTeq : T = T₀.map (someEmb W) := by
      ext u; cases u with
      | none =>
        simp only [hnone, false_iff, Finset.mem_map]
        rintro ⟨_, _, h⟩; exact Option.some_ne_none _ h
      | some x =>
        simp only [Finset.mem_map, someEmb, Function.Embedding.coeFn_mk, Option.some.injEq,
          exists_eq_right]
        exact Finset.mem_preimage.symm
    refine ⟨T₀, hTeq, maximal_isClique_iff.mpr ⟨fun x hx y hy hxy ↦
        hTmax.1 (hTeq ▸ Finset.mem_map_of_mem _ hx) (hTeq ▸ Finset.mem_map_of_mem _ hy)
          (fun h ↦ hxy (Option.some_injective W h)), fun v hv ↦ ?_⟩, fun hsub ↦ ?_⟩
    · obtain ⟨u, huT, hnu⟩ := hTmax.2 (some v) (by rw [hTeq]; simpa [someEmb] using hv)
      rw [hTeq] at huT; rcases Finset.mem_map.mp huT with ⟨y, hyT₀, rfl⟩; exact ⟨y, hyT₀, hnu⟩
    · obtain ⟨u, huT, hnu⟩ := hTmax.2 none hnone
      rw [hTeq] at huT; rcases Finset.mem_map.mp huT with ⟨y, hyT₀, rfl⟩; exact hnu (hsub hyT₀)
  · rintro ⟨T₀, rfl, hT₀, hnsub⟩
    have hT₀max := maximal_isClique_iff.mp hT₀; rw [maximal_isClique_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, fun u hu ↦ ?_⟩
    · rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩; rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact hT₀max.1 hx hy (fun h ↦ huv (congrArg some h))
    · cases u with
      | none =>
        rcases Finset.not_subset.mp hnsub with ⟨x, hxT₀, hxS⟩
        exact ⟨some x, Finset.mem_map_of_mem _ hxT₀, hxS⟩
      | some x =>
        obtain ⟨y, hyT₀, hny⟩ := hT₀max.2 x (fun h ↦ hu (Finset.mem_map_of_mem _ h))
        exact ⟨some y, Finset.mem_map_of_mem _ hyT₀, hny⟩

lemma card_inter_map_some [DecidableEq W] (A B : Finset W) :
    (A.map (someEmb W) ∩ B.map (someEmb W)).card = (A ∩ B).card := by
  rw [← Finset.map_inter, Finset.card_map]

/-- Simultaneous $i$-graph and $\alpha$-graph complement isomorphisms when `C` is $K_4$-free and
every vertex and edge of `C` lies in a triangle, with triangles parameterized by `φ`. -/
noncomputable def iGraphAndAlphaGraphComplIsoOfK4Free [Fintype W] [DecidableEq W]
    [Nonempty W] [Nonempty U] (C : SimpleGraph W) (H : SimpleGraph U) (φ : U ↪ Finset W)
    (hk4 : C.CliqueFree 4) (hcov_v : ∀ x : W, ∃ y, C.Adj x y)
    (hcov_e : ∀ x y : W, C.Adj x y → ∃ z, C.Adj x z ∧ C.Adj y z)
    (hcl : ∀ u, C.IsClique (φ u : Set W)) (hcard : ∀ u, (φ u).card = 3)
    (hclass : ∀ T : Finset W, C.IsClique (T : Set W) → T.card = 3 → ∃ u, φ u = T)
    (hadj : ∀ u v, H.Adj u v ↔ (φ u ∩ φ v).card = 2) :
    (H ≃g iGraph Cᶜ) × (H ≃g alphaGraph Cᶜ) :=
  have hmax : ∀ u, Maximal C.IsClique (φ u : Set W) :=
    fun u ↦ maximal_isClique_of_card_three hk4 (hcl u) (hcard u)
  have hcomp : ∀ T : Finset W, Maximal C.IsClique (T : Set W) → T.card ≤ 3 → ∃ u, φ u = T :=
    fun T hT hle ↦ hclass T hT.prop (card_eq_three_of_maximal_le_three hcov_v hcov_e hT hle)
  ⟨iGraphComplIsoOfMaxTriangles C H φ hmax hcard hcomp hadj,
    alphaGraphComplIsoOfMaxTriangles C H φ hmax hcard hcomp hadj hk4⟩

/-- Complement $i$-graph isomorphism after adding one triangle-eliminator vertex on `S`. -/
noncomputable def iGraphComplIsoAddElim [Fintype W] [DecidableEq W] [Nonempty W]
    [Nonempty U] (C : SimpleGraph W) (H : SimpleGraph U) (S : Finset W) (φ : U ↪ Finset W)
    (hk4 : C.CliqueFree 4) (hcov_v : ∀ x : W, ∃ y, C.Adj x y)
    (hcov_e : ∀ x y : W, C.Adj x y → ∃ z, C.Adj x z ∧ C.Adj y z)
    (hScl : C.IsClique (S : Set W)) (hS3 : S.card = 3)
    (hcl : ∀ u, C.IsClique (φ u : Set W)) (hcard : ∀ u, (φ u).card = 3)
    (hneS : ∀ u, φ u ≠ S)
    (hclass : ∀ T : Finset W, C.IsClique (T : Set W) → T.card = 3 → T = S ∨ ∃ u, φ u = T)
    (hadj : ∀ u v, H.Adj u v ↔ (φ u ∩ φ v).card = 2) :
    H ≃g iGraph (addElimVertex C S)ᶜ := by
  let ψ : U ↪ Finset (Option W) :=
    ⟨fun u ↦ (φ u).map (someEmb W), fun _ _ h ↦ φ.injective (Finset.map_injective _ h)⟩
  have hψ : ∀ u, ψ u = (φ u).map (someEmb W) := fun _ ↦ rfl
  refine iGraphComplIsoOfMaxTriangles (addElimVertex C S) H ψ (fun u ↦ ?_)
    (fun u ↦ by rw [hψ, Finset.card_map, hcard u]) (fun T hT hTle ↦ ?_)
    (fun u v ↦ by rw [hψ, hψ, card_inter_map_some]; exact hadj u v)
  · rw [hψ u, maximal_addElimVertex_iff hScl hS3 (by rw [Finset.card_map, hcard u])]
    exact ⟨φ u, rfl, maximal_isClique_of_card_three hk4 (hcl u) (hcard u),
      fun hsub ↦ hneS u (Finset.eq_of_subset_of_card_le hsub (by rw [hS3, hcard u]))⟩
  · rw [maximal_addElimVertex_iff hScl hS3 hTle] at hT
    rcases hT with ⟨T₀, rfl, hT₀, hnsub⟩
    rcases hclass T₀ hT₀.prop
      (card_eq_three_of_maximal_le_three hcov_v hcov_e hT₀ (by simpa using hTle)) with rfl | ⟨u, hu⟩
    · exact (hnsub (Finset.Subset.refl _)).elim
    · exact ⟨u, by rw [hψ u, hu]⟩

/-- Complement $i$-graph isomorphism after adding two triangle-eliminator vertices on `S₁` and
`S₂`. -/
noncomputable def iGraphComplIsoAddElimTwo [Fintype W] [DecidableEq W] [Nonempty W]
    [Nonempty U] (C : SimpleGraph W) (H : SimpleGraph U) (S₁ S₂ : Finset W) (φ : U ↪ Finset W)
    (hk4 : C.CliqueFree 4) (hcov_v : ∀ x : W, ∃ y, C.Adj x y)
    (hcov_e : ∀ x y : W, C.Adj x y → ∃ z, C.Adj x z ∧ C.Adj y z)
    (hS₁cl : C.IsClique (S₁ : Set W)) (hS₁3 : S₁.card = 3)
    (hS₂cl : C.IsClique (S₂ : Set W)) (hS₂3 : S₂.card = 3)
    (hcl : ∀ u, C.IsClique (φ u : Set W)) (hcard : ∀ u, (φ u).card = 3)
    (hneS₁ : ∀ u, φ u ≠ S₁) (hneS₂ : ∀ u, φ u ≠ S₂)
    (hclass : ∀ T : Finset W, C.IsClique (T : Set W) → T.card = 3 →
      T = S₁ ∨ T = S₂ ∨ ∃ u, φ u = T)
    (hadj : ∀ u v, H.Adj u v ↔ (φ u ∩ φ v).card = 2) :
    H ≃g iGraph (addElimVertex (addElimVertex C S₁) (S₂.map (someEmb W)))ᶜ := by
  let C₁ := addElimVertex C S₁; let S₂' := S₂.map (someEmb W)
  have hS₂'cl : C₁.IsClique (S₂' : Set (Option W)) := fun u hu v hv huv ↦ by
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩; rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    exact hS₂cl hx hy (fun h ↦ huv (congrArg some h))
  have hS₂'3 : S₂'.card = 3 := by rw [Finset.card_map, hS₂3]
  let ψ : U ↪ Finset (Option (Option W)) :=
    ⟨fun u ↦ ((φ u).map (someEmb W)).map (someEmb (Option W)), fun _ _ h ↦
      φ.injective (Finset.map_injective _ (Finset.map_injective _ h))⟩
  have hψ : ∀ u, ψ u = ((φ u).map (someEmb W)).map (someEmb (Option W)) := fun _ ↦ rfl
  refine iGraphComplIsoOfMaxTriangles (addElimVertex C₁ S₂') H ψ (fun u ↦ ?_)
    (fun u ↦ by rw [hψ, Finset.card_map, Finset.card_map, hcard u]) (fun T hT hTle ↦ ?_)
    (fun u v ↦ by rw [hψ, hψ, card_inter_map_some, card_inter_map_some]; exact hadj u v)
  · rw [hψ u, maximal_addElimVertex_iff hS₂'cl hS₂'3 (by simp [hcard u])]
    refine ⟨(φ u).map (someEmb W), rfl, ?_, fun hsub ↦ hneS₂ u (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by simpa [S₂', someEmb] using hsub (Finset.mem_map_of_mem (someEmb W) hx))
      (by rw [hS₂3, hcard u]))⟩
    rw [maximal_addElimVertex_iff hS₁cl hS₁3 (by simp [hcard u])]
    exact ⟨φ u, rfl, maximal_isClique_of_card_three hk4 (hcl u) (hcard u),
      fun hsub ↦ hneS₁ u (Finset.eq_of_subset_of_card_le hsub (by rw [hS₁3, hcard u]))⟩
  · rw [maximal_addElimVertex_iff hS₂'cl hS₂'3 hTle] at hT
    rcases hT with ⟨T₁, rfl, hT₁, hnsub₂⟩; have hT₁le : T₁.card ≤ 3 := by simpa using hTle
    rw [maximal_addElimVertex_iff hS₁cl hS₁3 hT₁le] at hT₁
    rcases hT₁ with ⟨T₀, rfl, hT₀, hnsub₁⟩
    rcases hclass T₀ hT₀.prop
      (card_eq_three_of_maximal_le_three hcov_v hcov_e hT₀ (by simpa using hT₁le)) with
      rfl | rfl | ⟨u, hu⟩
    · exact (hnsub₁ (Finset.Subset.refl _)).elim
    · exact (hnsub₂ (Finset.Subset.refl _)).elim
    · exact ⟨u, by rw [hψ u, hu]⟩

lemma triple_card_three_sorted [DecidableEq W] (r : W → ℕ) {T : Finset W}
    (hT : T.card = 3) :
    ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r a ≤ r b ∧ r b ≤ r c ∧ T = {a, b, c} := by
  have h2 : ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c → r a ≤ r b →
      ∃ u v w : W, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ r u ≤ r v ∧ r v ≤ r w ∧
        ({a, b, c} : Finset W) = {u, v, w} := fun a b c hab hac hbc hle ↦ by
    by_cases h1 : r b ≤ r c
    · exact ⟨a, b, c, hab, hac, hbc, hle, h1, rfl⟩
    · by_cases h2 : r a ≤ r c
      · exact ⟨a, c, b, hac, hab, hbc.symm, h2, by omega, by rw [Finset.pair_comm]⟩
      · exact ⟨c, a, b, hac.symm, hbc.symm, hab, by omega, hle,
          by rw [Finset.pair_comm, Finset.insert_comm]⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT
  rcases le_total (r x) (r y) with h | h
  · exact h2 x y z hxy hxz hyz h
  · obtain ⟨a, b, c, h1, h2', h3, h4, h5, h6⟩ := h2 y x z hxy.symm hyz hxz h
    exact ⟨a, b, c, h1, h2', h3, h4, h5, (Finset.insert_comm ..).trans h6⟩

lemma no_three_rim {I : Type*} {P : I → I → Prop}
    (hfree : ∀ a b c, P a b → P b c → P a c → False) {C : SimpleGraph W}
    (rim : I → W) (hrim : ∀ a b, C.Adj (rim a) (rim b) → P a b)
    {S T : Finset W} (hScl : C.IsClique (S : Set W)) (hTS : T ⊆ S) (hT3 : T.card = 3)
    (hTr : ∀ u ∈ T, ∃ a, u = rim a) : False := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT3
  obtain ⟨a, rfl⟩ := hTr x (by simp); obtain ⟨b, rfl⟩ := hTr y (by simp)
  obtain ⟨c, rfl⟩ := hTr z (by simp)
  exact hfree a b c (hrim a b (hScl (hTS (by simp)) (hTS (by simp)) hxy))
    (hrim b c (hScl (hTS (by simp)) (hTS (by simp)) hyz))
    (hrim a c (hScl (hTS (by simp)) (hTS (by simp)) hxz))

lemma no_three_cycle_rim {n : ℕ} (hn : 4 ≤ n) {C : SimpleGraph W}
    (rim : Fin n → W) (hrim : ∀ a b, C.Adj (rim a) (rim b) → cycleAdj n a b)
    {S T : Finset W} (hScl : C.IsClique (S : Set W)) (hTS : T ⊆ S) (hT3 : T.card = 3)
    (hTr : ∀ u ∈ T, ∃ a, u = rim a) : False :=
  no_three_rim (P := cycleAdj n) (fun _ _ _ h1 h2 h3 ↦ cycleAdj_triangle_free hn h1 h2 h3)
    rim hrim hScl hTS hT3 hTr

lemma wheel_hub_complete [DecidableEq W] {n j : ℕ} (hj : 2 ≤ j) (hn : j + 2 ≤ n)
    (hub : W) (rim : Fin n → W) {U : Type*} (φ : U → Finset W)
    (hX : ∃ u, φ u = {hub, rim ⟨0, by omega⟩, rim ⟨1, by omega⟩})
    (hY : ∃ u, φ u = {hub, rim ⟨j, by omega⟩, rim ⟨j + 1, by omega⟩})
    (hA : ∀ m (_hm : m < j - 1),
      ∃ u, φ u = {hub, rim ⟨m + 1, by omega⟩, rim ⟨m + 2, by omega⟩})
    (hB0 : ∃ u, φ u = {hub, rim ⟨n - 1, by omega⟩, rim ⟨0, by omega⟩})
    (hB : ∀ m (_hm0 : m ≠ 0), m < n - j - 1 →
      ∃ u, φ u = {hub, rim ⟨n - 1 - m, by omega⟩, rim ⟨n - m, by omega⟩})
    {a b : Fin n} (hab : cycleAdj n a b) : ∃ u, φ u = {hub, rim a, rim b} := by
  have hdir : ∀ c d : Fin n, c.1 + 1 = d.1 ∨ (c.1 + 1 = n ∧ d.1 = 0) →
      ∃ u, φ u = {hub, rim c, rim d} := by
    rintro c d (hcd | ⟨hc, hd⟩)
    · have hc2 := c.2; have hd2 := d.2
      by_cases h0 : c.1 = 0
      · obtain ⟨u, hu⟩ := hX; refine ⟨u, hu.trans ?_⟩
        rw [show (⟨0, by omega⟩ : Fin n) = c from Fin.ext h0.symm,
          show (⟨1, by omega⟩ : Fin n) = d from Fin.ext (by dsimp; omega)]
      · by_cases hA' : c.1 < j
        · obtain ⟨u, hu⟩ := hA (c.1 - 1) (by omega); refine ⟨u, hu.trans ?_⟩
          rw [show (⟨c.1 - 1 + 1, by omega⟩ : Fin n) = c from Fin.ext (by dsimp; omega),
            show (⟨c.1 - 1 + 2, by omega⟩ : Fin n) = d from Fin.ext (by dsimp; omega)]
        · by_cases hj' : c.1 = j
          · obtain ⟨u, hu⟩ := hY; refine ⟨u, hu.trans ?_⟩
            rw [show (⟨j, by omega⟩ : Fin n) = c from Fin.ext hj'.symm,
              show (⟨j + 1, by omega⟩ : Fin n) = d from Fin.ext (by dsimp; omega)]
          · obtain ⟨u, hu⟩ := hB (n - 1 - c.1) (by omega) (by omega); refine ⟨u, hu.trans ?_⟩
            rw [show (⟨n - 1 - (n - 1 - c.1), by omega⟩ : Fin n) = c from Fin.ext (by dsimp; omega),
              show (⟨n - (n - 1 - c.1), by omega⟩ : Fin n) = d from Fin.ext (by dsimp; omega)]
    · obtain ⟨u, hu⟩ := hB0; refine ⟨u, hu.trans ?_⟩
      rw [show (⟨n - 1, by omega⟩ : Fin n) = c from Fin.ext (by dsimp; omega),
        show (⟨0, by omega⟩ : Fin n) = d from Fin.ext hd.symm]
  rcases (cycleAdj_iff a b).mp hab with h | h
  · exact hdir a b h
  · obtain ⟨u, hu⟩ := hdir b a h; exact ⟨u, hu.trans (by rw [Finset.pair_comm])⟩

lemma theta3_adj_iff_of_cases {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l)
    {R : (Fin 2 ⊕ Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) →
      (Fin 2 ⊕ Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) → Prop}
    (hsym : ∀ u v, R u v ↔ R v u) (h00 : ∀ a b : Fin 2, ¬ R (.inl a) (.inl b))
    (h01 : ∀ (a : Fin 2) (e : Fin 3) (i : Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)),
      ((a = 0 ∧ i.1 = 0) ∨ (a = 1 ∧ i.1 + 1 = (![j, k, l] : Fin 3 → ℕ) e - 1)) ↔
        R (.inl a) (.inr ⟨e, i⟩))
    (h11 : ∀ (e e' : Fin 3) (i : Fin ((![j, k, l] : Fin 3 → ℕ) e - 1))
      (i' : Fin ((![j, k, l] : Fin 3 → ℕ) e' - 1)), e ≤ e' →
      ((e = e' ∧ (i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1)) ↔ R (.inr ⟨e, i⟩) (.inr ⟨e', i'⟩))) :
    ∀ u v, (theta3 j k l).Adj u v ↔ R u v := by
  rintro (a | ⟨e, i⟩) (b | ⟨e', i'⟩)
  · rw [SimpleGraph.thetaGraph_adj_inl_inl]
    have hno : ¬ (a ≠ b ∧ ∃ e : Fin 3, (![j, k, l] : Fin 3 → ℕ) e = 1) := by
      rintro ⟨_, ⟨e, _⟩, he⟩; interval_cases e <;> dsimp at he <;> omega
    exact ⟨fun h ↦ (hno h).elim, fun h ↦ (h00 a b h).elim⟩
  · rw [SimpleGraph.thetaGraph_adj_inl_inr]; exact h01 a e' i'
  · rw [SimpleGraph.adj_comm, hsym, SimpleGraph.thetaGraph_adj_inl_inr]; exact h01 b e i
  · rcases le_total e e' with h | h
    · rw [SimpleGraph.thetaGraph_adj_inr_inr]; exact h11 e e' i i' h
    · rw [SimpleGraph.adj_comm, hsym, SimpleGraph.thetaGraph_adj_inr_inr]; exact h11 e' e i' i h

lemma theta3_injective_of_adj_iff [DecidableEq W] {j k l : ℕ}
    (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 3 ≤ l)
    {φ : (Fin 2 ⊕ Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) → Finset W}
    (hadj : ∀ u v, (theta3 j k l).Adj u v ↔ (φ u ∩ φ v).card = 2)
    (htwin : j = 2 → k = 2 →
      φ (.inr ⟨0, ⟨0, by dsimp; omega⟩⟩) ≠ φ (.inr ⟨1, ⟨0, by dsimp; omega⟩⟩)) :
    Function.Injective φ := by
  intro u v huv
  have hnb : ∀ w, (theta3 j k l).Adj u w ↔ (theta3 j k l).Adj v w :=
    fun w ↦ by rw [hadj, hadj, huv]
  have hp : ∀ e : Fin 3, 2 ≤ (![j, k, l] : Fin 3 → ℕ) e :=
    fun ⟨e, _⟩ ↦ by interval_cases e <;> dsimp <;> omega
  have hinl_inr : ∀ (a : Fin 2) (b : Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)),
      (∀ w, (theta3 j k l).Adj (.inl a) w ↔ (theta3 j k l).Adj (.inr b) w) → False := by
    rintro ⟨a, ha⟩ ⟨⟨e, he⟩, i⟩ h
    let e' : Fin 3 := ⟨(e + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hee' : e' ≠ ⟨e, he⟩ := fun hE ↦ by have := congrArg Fin.val hE; dsimp [e'] at this; omega
    have hpe' := hp e'
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have h2 := (h (.inr ⟨e', ⟨0, by omega⟩⟩)).mp
        (by rw [SimpleGraph.thetaGraph_adj_inl_inr]; exact Or.inl ⟨rfl, rfl⟩)
      rw [SimpleGraph.thetaGraph_adj_inr_inr] at h2; exact hee' h2.1.symm
    · have h2 := (h (.inr ⟨e', ⟨![j, k, l] e' - 2, by omega⟩⟩)).mp
        (by rw [SimpleGraph.thetaGraph_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp; omega⟩)
      rw [SimpleGraph.thetaGraph_adj_inr_inr] at h2; exact hee' h2.1.symm
  rcases u with ⟨u, hu⟩ | ⟨e, i⟩ <;> rcases v with ⟨v, hv⟩ | ⟨e', i'⟩
  · by_contra hne; have h1 := hnb (.inr ⟨2, ⟨0, by dsimp; omega⟩⟩)
    rw [SimpleGraph.thetaGraph_adj_inl_inr, SimpleGraph.thetaGraph_adj_inl_inr] at h1
    interval_cases u <;> interval_cases v <;> first | exact hne rfl | (simp at h1; omega)
  · exact (hinl_inr ⟨u, hu⟩ ⟨e', i'⟩ hnb).elim
  · exact (hinl_inr ⟨v, hv⟩ ⟨e, i⟩ fun w ↦ (hnb w).symm).elim
  · by_cases hee' : e = e'
    · subst hee'; by_cases hlt : i.1 = i'.1
      · have hi : i = i' := Fin.ext hlt; subst hi; rfl
      · have hsym : ∀ a b : Fin ((![j, k, l] : Fin 3 → ℕ) e - 1), a.1 < b.1 →
            (∀ w, (theta3 j k l).Adj (.inr ⟨e, a⟩) w ↔ (theta3 j k l).Adj (.inr ⟨e, b⟩) w) →
            False := fun a b hab h ↦ by
          by_cases ha0 : a.1 = 0
          · have h1 := (h (.inl 0)).mp
              (by rw [SimpleGraph.thetaGraph_adj_inr_inl]; exact Or.inl ⟨rfl, ha0⟩)
            rw [SimpleGraph.thetaGraph_adj_inr_inl] at h1
            dsimp at h1
            rcases h1 with ⟨_, hb0⟩ | ⟨h01, _⟩
            · omega
            · exact absurd h01 (by decide)
          · have ha2 := a.2; have hb2 := b.2
            have h1 := (h (.inr ⟨e, ⟨a.1 - 1, by omega⟩⟩)).mp (by
              rw [SimpleGraph.thetaGraph_adj_inr_inr]; exact ⟨rfl, Or.inr (by dsimp; omega)⟩)
            rw [SimpleGraph.thetaGraph_adj_inr_inr] at h1; dsimp at h1; omega
        rcases lt_or_gt_of_ne hlt with h | h
        · exact (hsym i i' h hnb).elim
        · exact (hsym i' i h fun w ↦ (hnb w).symm).elim
    · have hlen2 : ∀ (c c' : Fin 3) (x : Fin ((![j, k, l] : Fin 3 → ℕ) c - 1))
          (y : Fin ((![j, k, l] : Fin 3 → ℕ) c' - 1)), c ≠ c' →
          (∀ w, (theta3 j k l).Adj (.inr ⟨c, x⟩) w ↔ (theta3 j k l).Adj (.inr ⟨c', y⟩) w) →
          x.1 = 0 ∧ (![j, k, l] : Fin 3 → ℕ) c = 2 := fun c c' x y hcc' h ↦ by
        have hx0 : x.1 = 0 := by
          by_contra h0; have := x.2
          have h1 := (h (.inr ⟨c, ⟨x.1 - 1, by omega⟩⟩)).mp (by
            rw [SimpleGraph.thetaGraph_adj_inr_inr]; exact ⟨rfl, Or.inr (by dsimp; omega)⟩)
          rw [SimpleGraph.thetaGraph_adj_inr_inr] at h1; exact hcc' h1.1.symm
        refine ⟨hx0, ?_⟩; by_contra h2; have := hp c
        have h1 := (h (.inr ⟨c, ⟨1, by omega⟩⟩)).mp (by
          rw [SimpleGraph.thetaGraph_adj_inr_inr]; exact ⟨rfl, Or.inl (by dsimp; omega)⟩)
        rw [SimpleGraph.thetaGraph_adj_inr_inr] at h1; exact hcc' h1.1.symm
      obtain ⟨hi0, hpe⟩ := hlen2 e e' i i' hee' hnb
      obtain ⟨hi'0, hpe'⟩ := hlen2 e' e i' i (Ne.symm hee') fun w ↦ (hnb w).symm
      rcases e with ⟨e, he⟩; rcases e' with ⟨e', he'⟩
      interval_cases e <;> interval_cases e' <;> dsimp at hpe hpe' <;>
        first | exact (hee' rfl).elim | omega |
          (have h1 : i = ⟨0, by dsimp; omega⟩ := Fin.ext hi0
           have h2 : i' = ⟨0, by dsimp; omega⟩ := Fin.ext hi'0
           rw [h1, h2] at huv; first | exact (htwin hpe hpe' huv).elim |
             exact (htwin hpe' hpe huv.symm).elim)

/-! ## Unified Wheel-Path Family ($\ell \ge 6$) -/

/-- Vertex type for `wheelPathCompl j k l`: hub `w₀`, rim `r₀, …, r_{j+k-1}`, and path
`v₀, …, v_{l-4}`. -/
inductive WheelPathVert (j k l : ℕ) where
  | hub | rim (i : Fin (j + k)) | path (i : Fin (l - 3))
  deriving DecidableEq

instance instNonemptyWheelPathVert (j k l : ℕ) : Nonempty (WheelPathVert j k l) := ⟨.hub⟩

instance instFintypeWheelPathVert (j k l : ℕ) : Fintype (WheelPathVert j k l) :=
  Fintype.ofEquiv (Unit ⊕ Fin (j + k) ⊕ Fin (l - 3))
    { toFun := fun | .inl () => .hub | .inr (.inl i) => .rim i | .inr (.inr i) => .path i
      invFun := fun | .hub => .inl () | .rim i => .inr (.inl i) | .path i => .inr (.inr i)
      left_inv := fun | .inl () | .inr (.inl _) | .inr (.inr _) => rfl
      right_inv := fun | .hub | .rim _ | .path _ => rfl }

private def wpCrossAdj (j k l : ℕ) (a : Fin (j + k)) (p : Fin (l - 3)) : Prop :=
  (a.1 = 0 ∧ p.1 + 1 < l - 3) ∨ (a.1 = 1 ∧ p.1 = 0) ∨
  (a.1 = j ∧ p.1 + 1 = l - 3) ∨ (a.1 = j + 1 ∧ (p.1 + 2 = l - 3 ∨ p.1 + 1 = l - 3))

private def wpPathAdj (l : ℕ) (p q : Fin (l - 3)) : Prop :=
  p.1 + 1 = q.1 ∨ q.1 + 1 = p.1 ∨
  (p.1 + 3 = l - 3 ∧ q.1 + 1 = l - 3) ∨ (q.1 + 3 = l - 3 ∧ p.1 + 1 = l - 3)

private lemma wpPathAdj_symm {l : ℕ} {p q : Fin (l - 3)} (h : wpPathAdj l p q) :
    wpPathAdj l q p := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The unified complement seed graph $\overline{G_{j,k,\ell}}$ for $\ell \ge 6$, covering
Constructions `con:c:thet23k` ($\ell \ge 6$), `cons:c:thet2kl`, `con:c:thet33k` (with edge
$w_2 v_1$ from Figures `fig:c:thet336` and `fig:c:thet33k`), `con:c:thetijk`, and the base graph
(before adding $z$) of Construction `con:c:thet22k` ($\ell \ge 6$). -/
def wheelPathCompl (j k l : ℕ) : SimpleGraph (WheelPathVert j k l) where
  Adj u v := match u, v with
    | .hub, .rim _ | .rim _, .hub => True
    | .rim a, .rim b => a ≠ b ∧ cycleAdj (j + k) a b
    | .rim a, .path p | .path p, .rim a => wpCrossAdj j k l a p
    | .path p, .path q => wpPathAdj l p q
    | _, _ => False
  symm := ⟨by rintro (_ | a | p) (_ | b | q) h <;>
    first | exact h | exact ⟨h.1.symm, cycleAdj_symm h.2⟩ | exact wpPathAdj_symm h⟩
  loopless := ⟨by rintro (_ | a | p) h <;>
    first | exact h | exact h.1 rfl | (simp only [wpPathAdj] at h; omega)⟩

private lemma wheelPathCompl_cliqueFree_four {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) :
    (wheelPathCompl j k l).CliqueFree 4 := by
  classical
  intro S ⟨hScl, hS4⟩
  by_cases hhub : WheelPathVert.hub ∈ S
  · refine no_three_cycle_rim (by omega) (C := wheelPathCompl j k l) .rim (fun _ _ h ↦ h.2) hScl
      (Finset.erase_subset .hub S) (by rw [Finset.card_erase_of_mem hhub, hS4]) fun u hu ↦ ?_
    rcases Finset.mem_erase.mp hu with ⟨hne, huS⟩
    have hadj := hScl hhub huS hne.symm
    cases u with
    | rim a => exact ⟨a, rfl⟩ | hub => exact (hne rfl).elim | path _ => exact hadj.elim
  · let R := S.filter (fun u ↦ match u with | .rim _ => True | _ => False)
    let P := S.filter (fun u ↦ match u with | .path _ => True | _ => False)
    have hmemR : ∀ {u}, u ∈ R → u ∈ S ∧ ∃ a, u = .rim a := fun {u} hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨h1, h2⟩
      cases u with | rim a => exact ⟨h1, a, rfl⟩ | hub | path _ => exact False.elim h2
    have hmemP : ∀ {u}, u ∈ P → u ∈ S ∧ ∃ p, u = .path p := fun {u} hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨h1, h2⟩
      cases u with | path p => exact ⟨h1, p, rfl⟩ | hub | rim _ => exact False.elim h2
    have hsum : R.card + P.card = 4 := by
      have hd : Disjoint R P :=
        Finset.disjoint_left.mpr fun u h1 h2 ↦ by cases u <;> simp [R, P] at h1 h2
      have hu : R ∪ P = S := by ext u; cases u <;> simp [R, P, hhub]
      rw [← Finset.card_union_of_disjoint hd, hu, hS4]
    by_cases hR3 : 3 ≤ R.card
    · obtain ⟨T, hTR, hT3⟩ := Finset.exists_subset_card_eq hR3
      exact no_three_cycle_rim (by omega) (C := wheelPathCompl j k l) .rim (fun _ _ h ↦ h.2) hScl
        (hTR.trans (Finset.filter_subset _ _)) hT3 fun u hu ↦ (hmemR (hTR hu)).2
    · by_cases hR2 : R.card = 2
      · obtain ⟨u₁, u₂, h12, hR⟩ := Finset.card_eq_two.mp hR2
        obtain ⟨v₁, v₂, hv12, hP⟩ := Finset.card_eq_two.mp (by omega : P.card = 2)
        obtain ⟨hu1S, a, rfl⟩ := hmemR (by rw [hR]; simp : u₁ ∈ R)
        obtain ⟨hu2S, b, rfl⟩ := hmemR (by rw [hR]; simp : u₂ ∈ R)
        obtain ⟨hv1S, p, rfl⟩ := hmemP (by rw [hP]; simp : v₁ ∈ P)
        obtain ⟨hv2S, q, rfl⟩ := hmemP (by rw [hP]; simp : v₂ ∈ P)
        have hcyc := (cycleAdj_iff a b).mp (hScl hu1S hu2S h12).2
        have h2 : wpCrossAdj j k l a p := hScl hu1S hv1S (by simp)
        have h3 : wpCrossAdj j k l a q := hScl hu1S hv2S (by simp)
        have h4 : wpCrossAdj j k l b p := hScl hu2S hv1S (by simp)
        have h5 : wpCrossAdj j k l b q := hScl hu2S hv2S (by simp)
        simp only [wpCrossAdj] at h2 h3 h4 h5
        have : a.1 ≠ b.1 := fun h ↦ h12 (congrArg WheelPathVert.rim (Fin.ext h))
        have : p.1 ≠ q.1 := fun h ↦ hv12 (congrArg WheelPathVert.path (Fin.ext h))
        omega
      · let Q : Finset (WheelPathVert j k l) :=
          {.path ⟨l - 6, by omega⟩, .path ⟨l - 5, by omega⟩, .path ⟨l - 4, by omega⟩}
        have hPsub : P ⊆ Q := fun v₀ hv₀ ↦ by
          obtain ⟨T, hTsub, hT2⟩ := Finset.exists_subset_card_eq (s := P.erase v₀)
            (by rw [Finset.card_erase_of_mem hv₀]; omega : 2 ≤ (P.erase v₀).card)
          obtain ⟨v₁, v₂, hv12, rfl⟩ := Finset.card_eq_two.mp hT2
          have hv1e := hTsub (by simp : v₁ ∈ ({v₁, v₂} : Finset _))
          have hv2e := hTsub (by simp : v₂ ∈ ({v₁, v₂} : Finset _))
          obtain ⟨hv0S, p, rfl⟩ := hmemP hv₀
          obtain ⟨hv1S, q, rfl⟩ := hmemP (Finset.mem_of_mem_erase hv1e)
          obtain ⟨hv2S, r, rfl⟩ := hmemP (Finset.mem_of_mem_erase hv2e)
          have h1 : wpPathAdj l p q := hScl hv0S hv1S (Finset.mem_erase.mp hv1e).1.symm
          have h2 : wpPathAdj l p r := hScl hv0S hv2S (Finset.mem_erase.mp hv2e).1.symm
          have h3 : wpPathAdj l q r := hScl hv1S hv2S hv12
          simp only [wpPathAdj] at h1 h2 h3
          simp only [Q, Finset.mem_insert, Finset.mem_singleton, WheelPathVert.path.injEq,
            Fin.ext_iff]
          omega
        have hQ3 : Q.card = 3 := by apply card_triple <;> simp [Fin.ext_iff] <;> omega
        have hP3 : P.card ≤ 3 := (Finset.card_le_card hPsub).trans hQ3.le
        have hPeq : P = Q := Finset.eq_of_subset_of_card_le hPsub (by omega)
        obtain ⟨u, hR⟩ := Finset.card_eq_one.mp (by omega : R.card = 1)
        obtain ⟨huS, a, rfl⟩ := hmemR (by rw [hR]; simp : u ∈ R)
        have h1 : wpCrossAdj j k l a ⟨l - 6, by omega⟩ :=
          hScl huS (hmemP (u := .path ⟨l - 6, by omega⟩) (by rw [hPeq]; simp [Q])).1 (by simp)
        have h2 : wpCrossAdj j k l a ⟨l - 4, by omega⟩ :=
          hScl huS (hmemP (u := .path ⟨l - 4, by omega⟩) (by rw [hPeq]; simp [Q])).1 (by simp)
        simp only [wpCrossAdj] at h1 h2; omega

private lemma wheelPathCompl_cov_v {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k)
    (u : WheelPathVert j k l) : ∃ v, (wheelPathCompl j k l).Adj u v := by
  cases u with
  | hub => exact ⟨.rim ⟨0, by omega⟩, trivial⟩
  | rim _ => exact ⟨.hub, trivial⟩
  | path p =>
    by_cases hp : p.1 + 1 < l - 3
    · exact ⟨.rim ⟨0, by omega⟩, Or.inl ⟨rfl, hp⟩⟩
    · exact ⟨.rim ⟨j, by omega⟩, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩

private lemma wheelPathCompl_cov_e {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l)
    (u v : WheelPathVert j k l) (huv : (wheelPathCompl j k l).Adj u v) :
    ∃ w, (wheelPathCompl j k l).Adj u w ∧ (wheelPathCompl j k l).Adj v w := by
  have hcross : ∀ (a : Fin (j + k)) (p : Fin (l - 3)), wpCrossAdj j k l a p →
      ∃ w, (wheelPathCompl j k l).Adj (.rim a) w ∧ (wheelPathCompl j k l).Adj (.path p) w := by
    rintro a p (⟨ha0, hp⟩ | ⟨ha1, hp0⟩ | ⟨haj, hp⟩ | ⟨haj1, hp | hp⟩)
    · by_cases hp0 : p.1 = 0
      · refine ⟨.rim ⟨1, by omega⟩,
          ⟨fun hE ↦ by have := congrArg Fin.val hE; dsimp at this; omega, ?_⟩,
          Or.inr (Or.inl ⟨rfl, hp0⟩)⟩
        rw [cycleAdj_iff]; left; left; dsimp; omega
      · exact ⟨.path ⟨p.1 - 1, by omega⟩, Or.inl ⟨ha0, by dsimp; omega⟩,
          Or.inr (Or.inl (by dsimp; omega))⟩
    · refine ⟨.rim ⟨0, by omega⟩,
        ⟨fun hE ↦ by have := congrArg Fin.val hE; dsimp at this; omega, ?_⟩,
        Or.inl ⟨rfl, by omega⟩⟩
      rw [cycleAdj_iff]; right; left; dsimp; omega
    · refine ⟨.rim ⟨j + 1, by omega⟩,
        ⟨fun hE ↦ by have := congrArg Fin.val hE; dsimp at this; omega, ?_⟩,
        Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr hp⟩))⟩
      rw [cycleAdj_iff]; left; left; dsimp; omega
    · exact ⟨.path ⟨l - 4, by omega⟩,
        Or.inr (Or.inr (Or.inr ⟨haj1, Or.inr (by dsimp; omega)⟩)), Or.inl (by dsimp; omega)⟩
    · exact ⟨.path ⟨l - 5, by omega⟩,
        Or.inr (Or.inr (Or.inr ⟨haj1, Or.inl (by dsimp; omega)⟩)),
        Or.inr (Or.inl (by dsimp; omega))⟩
  cases u with
  | hub => cases v with
    | hub | path _ => exact huv.elim
    | rim a => exact ⟨.rim _, trivial, cycleAdj_next (by omega) a⟩
  | rim a => cases v with
    | hub => exact ⟨.rim _, cycleAdj_next (by omega) a, trivial⟩
    | rim _ => exact ⟨.hub, trivial, trivial⟩
    | path p => exact hcross a p huv
  | path p => cases v with
    | hub => exact huv.elim
    | rim a => obtain ⟨w, h1, h2⟩ := hcross a p huv; exact ⟨w, h2, h1⟩
    | path q =>
      rcases huv with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hq : q.1 + 1 < l - 3
        · exact ⟨.rim ⟨0, by omega⟩, Or.inl ⟨rfl, by omega⟩, Or.inl ⟨rfl, hq⟩⟩
        · exact ⟨.rim ⟨j + 1, by omega⟩, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩)),
            Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by omega)⟩))⟩
      · by_cases hp : p.1 + 1 < l - 3
        · exact ⟨.rim ⟨0, by omega⟩, Or.inl ⟨rfl, hp⟩, Or.inl ⟨rfl, by omega⟩⟩
        · exact ⟨.rim ⟨j + 1, by omega⟩, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by omega)⟩)),
            Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩))⟩
      · exact ⟨.path ⟨l - 5, by omega⟩, Or.inl (by dsimp; omega), Or.inr (Or.inl (by dsimp; omega))⟩
      · exact ⟨.path ⟨l - 5, by omega⟩, Or.inr (Or.inl (by dsimp; omega)), Or.inl (by dsimp; omega)⟩

private def wpBranch2Tri (j k l : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) (i : ℕ) :
    Finset (WheelPathVert j k l) :=
  if i = 0 then {.rim ⟨0, by omega⟩, .rim ⟨1, by omega⟩, .path ⟨0, by omega⟩}
  else if _ : i ≤ l - 5 then {.rim ⟨0, by omega⟩, .path ⟨i - 1, by omega⟩, .path ⟨i, by omega⟩}
  else if i = l - 4 then {.path ⟨l - 6, by omega⟩, .path ⟨l - 5, by omega⟩, .path ⟨l - 4, by omega⟩}
  else if i = l - 3 then {.rim ⟨j + 1, by omega⟩, .path ⟨l - 5, by omega⟩, .path ⟨l - 4, by omega⟩}
  else {.rim ⟨j, by omega⟩, .rim ⟨j + 1, by omega⟩, .path ⟨l - 4, by omega⟩}

private lemma wpBranch2Tri_zero {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) :
    wpBranch2Tri j k l hj hk hl 0 = {.rim ⟨0, by omega⟩, .rim ⟨1, by omega⟩, .path ⟨0, by omega⟩} :=
  by simp [wpBranch2Tri]

private lemma wpBranch2Tri_mid {j k l i : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l)
    (h0 : i ≠ 0) (h1 : i ≤ l - 5) : wpBranch2Tri j k l hj hk hl i =
      {.rim ⟨0, by omega⟩, .path ⟨i - 1, by omega⟩, .path ⟨i, by omega⟩} := by
  simp [wpBranch2Tri, h0, h1]

private lemma wpBranch2Tri_l4 {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) :
    wpBranch2Tri j k l hj hk hl (l - 4) =
      {.path ⟨l - 6, by omega⟩, .path ⟨l - 5, by omega⟩, .path ⟨l - 4, by omega⟩} := by
  simp only [wpBranch2Tri]; split_ifs <;> first | rfl | omega

private lemma wpBranch2Tri_l3 {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) :
    wpBranch2Tri j k l hj hk hl (l - 3) =
      {.rim ⟨j + 1, by omega⟩, .path ⟨l - 5, by omega⟩, .path ⟨l - 4, by omega⟩} := by
  simp only [wpBranch2Tri]; split_ifs <;> first | rfl | omega

private lemma wpBranch2Tri_l2 {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) :
    wpBranch2Tri j k l hj hk hl (l - 2) =
      {.rim ⟨j, by omega⟩, .rim ⟨j + 1, by omega⟩, .path ⟨l - 4, by omega⟩} := by
  simp only [wpBranch2Tri]; split_ifs <;> first | rfl | omega

private def wheelPathTriFn (j k l : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) :
    (Fin 2 ⊕ Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) →
      Finset (WheelPathVert j k l)
  | .inl ⟨0, _⟩ => {.hub, .rim ⟨0, by omega⟩, .rim ⟨1, by omega⟩}
  | .inl ⟨1, _⟩ => {.hub, .rim ⟨j, by omega⟩, .rim ⟨j + 1, by omega⟩}
  | .inr ⟨⟨0, _⟩, i⟩ => {.hub, .rim ⟨i.1 + 1, by have := i.2; dsimp at this; omega⟩,
      .rim ⟨i.1 + 2, by have := i.2; dsimp at this; omega⟩}
  | .inr ⟨⟨1, _⟩, i⟩ =>
      if _ : i.1 = 0 then {.hub, .rim ⟨j + k - 1, by omega⟩, .rim ⟨0, by omega⟩}
      else {.hub, .rim ⟨j + k - 1 - i.1, by have := i.2; dsimp at this; omega⟩,
        .rim ⟨j + k - i.1, by have := i.2; dsimp at this; omega⟩}
  | .inr ⟨⟨2, _⟩, i⟩ => wpBranch2Tri j k l hj hk hl i.1

private def wheelPathExtraTri (j l : ℕ) (hj : 2 ≤ j) (hl : 6 ≤ l) :
    Finset (WheelPathVert j 2 l) :=
  {.rim ⟨0, by omega⟩, .rim ⟨j + 1, by omega⟩, .path ⟨l - 5, by omega⟩}

private lemma wheelPathTriFn_card {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) (u) :
    (wheelPathTriFn j k l hj hk hl u).card = 3 := by
  rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
  · interval_cases u <;> (simp only [wheelPathTriFn]; apply card_triple <;> simp [Fin.ext_iff])
  · have hi := i.2; interval_cases e <;> dsimp at hi
    · simp only [wheelPathTriFn]; apply card_triple <;> simp [Fin.ext_iff]
    · simp only [wheelPathTriFn]; split_ifs <;> (apply card_triple <;> simp [Fin.ext_iff]; omega)
    · simp only [wheelPathTriFn, wpBranch2Tri]
      split_ifs <;> · apply card_triple <;> simp [Fin.ext_iff]; all_goals omega

private lemma wheelPathTriFn_isClique {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) (u) :
    (wheelPathCompl j k l).IsClique (wheelPathTriFn j k l hj hk hl u : Set _) := by
  rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
  · interval_cases u <;>
    · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], ?_⟩
      rw [cycleAdj_iff]; left; left; rfl
  · have hi := i.2; interval_cases e <;> dsimp at hi
    · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], ?_⟩
      rw [cycleAdj_iff]; left; left; rfl
    · simp only [wheelPathTriFn]; split_ifs
      · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff]; omega, ?_⟩
        rw [cycleAdj_iff]; left; right; dsimp; omega
      · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff]; omega, ?_⟩
        rw [cycleAdj_iff]; left; left; dsimp; omega
    · simp only [wheelPathTriFn, wpBranch2Tri]; split_ifs
      · refine isClique_triple ⟨by simp [Fin.ext_iff], ?_⟩
          (Or.inl ⟨rfl, by dsimp; omega⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        rw [cycleAdj_iff]; left; left; rfl
      · exact isClique_triple (Or.inl ⟨rfl, by dsimp; omega⟩)
          (Or.inl ⟨rfl, by dsimp; omega⟩) (Or.inl (by dsimp; omega))
      · exact isClique_triple (Or.inl (by dsimp; omega))
          (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))) (Or.inl (by dsimp; omega))
      · exact isClique_triple (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩)))
          (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩))) (Or.inl (by dsimp; omega))
      · refine isClique_triple ⟨by simp [Fin.ext_iff], ?_⟩
          (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))
          (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩)))
        rw [cycleAdj_iff]; left; left; rfl

private lemma wpTri_complete_hub {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l)
    (a b : Fin (j + k)) (hab : (wheelPathCompl j k l).Adj (.rim a) (.rim b)) :
    ∃ u, wheelPathTriFn j k l hj hk hl u = {.hub, .rim a, .rim b} :=
  wheel_hub_complete hj (by omega) .hub .rim (wheelPathTriFn j k l hj hk hl)
    ⟨.inl 0, rfl⟩ ⟨.inl 1, rfl⟩ (fun m hm ↦ ⟨.inr ⟨0, ⟨m, by dsimp; omega⟩⟩, rfl⟩)
    ⟨.inr ⟨1, ⟨0, by dsimp; omega⟩⟩, by simp [wheelPathTriFn]⟩
    (fun m hm0 hm ↦ ⟨.inr ⟨1, ⟨m, by dsimp; omega⟩⟩, by simp [wheelPathTriFn, hm0]⟩) hab.2

private lemma wpTri_complete_2r1p {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l)
    (a b : Fin (j + k)) (p : Fin (l - 3))
    (hab : (wheelPathCompl j k l).Adj (.rim a) (.rim b))
    (hap : wpCrossAdj j k l a p) (hbp : wpCrossAdj j k l b p) :
    (k = 2 ∧ ({WheelPathVert.rim a, .rim b, .path p} : Finset (WheelPathVert j k l)) =
      {.rim ⟨0, by omega⟩, .rim ⟨j + 1, by omega⟩, .path ⟨l - 5, by omega⟩}) ∨
      ∃ u, wheelPathTriFn j k l hj hk hl u = {.rim a, .rim b, .path p} := by
  have hord : ∀ x y : Fin (j + k), x.1 < y.1 → cycleAdj (j + k) x y →
      wpCrossAdj j k l x p → wpCrossAdj j k l y p →
      (k = 2 ∧ ({WheelPathVert.rim x, .rim y, .path p} : Finset (WheelPathVert j k l)) =
        {.rim ⟨0, by omega⟩, .rim ⟨j + 1, by omega⟩, .path ⟨l - 5, by omega⟩}) ∨
        ∃ u, wheelPathTriFn j k l hj hk hl u = {.rim x, .rim y, .path p} := by
    intro x y hxy hcyc hxp hyp
    rw [cycleAdj_iff] at hcyc; simp only [wpCrossAdj] at hxp hyp
    rcases (by omega : (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = j ∧ y.1 = j + 1) ∨
        (k = 2 ∧ x.1 = 0 ∧ y.1 = j + 1)) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hk2, hx, hy⟩
    · right; refine ⟨.inr ⟨2, ⟨0, by dsimp; omega⟩⟩, ?_⟩
      simp only [wheelPathTriFn, wpBranch2Tri_zero]
      rw [show (⟨0, by omega⟩ : Fin (j + k)) = x from Fin.ext hx.symm,
        show (⟨1, by omega⟩ : Fin (j + k)) = y from Fin.ext hy.symm,
        show (⟨0, by omega⟩ : Fin (l - 3)) = p from Fin.ext (by dsimp; omega)]
    · right; refine ⟨.inr ⟨2, ⟨l - 2, by dsimp; omega⟩⟩, ?_⟩
      simp only [wheelPathTriFn, wpBranch2Tri_l2]
      rw [show (⟨j, by omega⟩ : Fin (j + k)) = x from Fin.ext hx.symm,
        show (⟨j + 1, by omega⟩ : Fin (j + k)) = y from Fin.ext hy.symm,
        show (⟨l - 4, by omega⟩ : Fin (l - 3)) = p from Fin.ext (by dsimp; omega)]
    · left; refine ⟨hk2, ?_⟩
      have hx' : x = ⟨0, by omega⟩ := Fin.ext hx
      have hy' : y = ⟨j + 1, by omega⟩ := Fin.ext hy
      have hp' : p = ⟨l - 5, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [hx', hy', hp']
  rcases lt_or_gt_of_ne (fun h ↦ hab.1 (Fin.ext h)) with h | h
  · exact hord a b h hab.2 hap hbp
  · rw [Finset.insert_comm]; exact hord b a h (cycleAdj_symm hab.2) hbp hap

private lemma wpTri_complete_1r2p {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l)
    (a : Fin (j + k)) (p q : Fin (l - 3))
    (hap : wpCrossAdj j k l a p) (haq : wpCrossAdj j k l a q) (hpq : wpPathAdj l p q) :
    ∃ u, wheelPathTriFn j k l hj hk hl u = {.rim a, .path p, .path q} := by
  have hord : ∀ x y : Fin (l - 3), x.1 < y.1 → wpCrossAdj j k l a x → wpCrossAdj j k l a y →
      wpPathAdj l x y → ∃ u, wheelPathTriFn j k l hj hk hl u = {.rim a, .path x, .path y} := by
    intro x y hxy hax hay hpath; have hy2 := y.2
    simp only [wpCrossAdj, wpPathAdj] at hax hay hpath
    by_cases ha0 : a.1 = 0
    · refine ⟨.inr ⟨2, ⟨y.1, by dsimp; omega⟩⟩, ?_⟩
      simp only [wheelPathTriFn]
      rw [wpBranch2Tri_mid (i := y.1) hj hk hl (by omega) (by omega)]
      rw [show (⟨0, by omega⟩ : Fin (j + k)) = a from Fin.ext ha0.symm,
        show (⟨y.1 - 1, by omega⟩ : Fin (l - 3)) = x from Fin.ext (by dsimp; omega),
        show (⟨y.1, by omega⟩ : Fin (l - 3)) = y from Fin.ext rfl]
    · refine ⟨.inr ⟨2, ⟨l - 3, by dsimp; omega⟩⟩, ?_⟩
      simp only [wheelPathTriFn, wpBranch2Tri_l3]
      rw [show (⟨j + 1, by omega⟩ : Fin (j + k)) = a from Fin.ext (by dsimp; omega),
        show (⟨l - 5, by omega⟩ : Fin (l - 3)) = x from Fin.ext (by dsimp; omega),
        show (⟨l - 4, by omega⟩ : Fin (l - 3)) = y from Fin.ext (by dsimp; omega)]
  rcases lt_or_gt_of_ne (by simp only [wpPathAdj] at hpq; omega : p.1 ≠ q.1) with h | h
  · exact hord p q h hap haq hpq
  · rw [Finset.pair_comm]; exact hord q p h haq hap (wpPathAdj_symm hpq)

private lemma wheelPathTriFn_complete {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l)
    (T : Finset (WheelPathVert j k l)) (hTcl : (wheelPathCompl j k l).IsClique (T : Set _))
    (hT3 : T.card = 3) :
    (k = 2 ∧ T = {.rim ⟨0, by omega⟩, .rim ⟨j + 1, by omega⟩, .path ⟨l - 5, by omega⟩}) ∨
      ∃ u, wheelPathTriFn j k l hj hk hl u = T := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hrx, hry, rfl⟩ := triple_card_three_sorted
    (fun | WheelPathVert.hub => 0 | .rim _ => 1 | .path _ => 2) hT3
  have h1 : (wheelPathCompl j k l).Adj x y := hTcl (by simp) (by simp) hxy
  have h2 : (wheelPathCompl j k l).Adj x z := hTcl (by simp) (by simp) hxz
  have h3 : (wheelPathCompl j k l).Adj y z := hTcl (by simp) (by simp) hyz
  cases x with
  | hub => cases y with
    | hub => exact (hxy rfl).elim | path _ => exact h1.elim
    | rim a => cases z with
      | hub | path _ => first | exact (hxz rfl).elim | exact h2.elim
      | rim b => exact Or.inr (wpTri_complete_hub hj hk hl a b h3)
  | rim a => cases y with
    | hub => simp at hrx
    | rim b => cases z with
      | hub => simp at hry
      | rim c => exact (cycleAdj_triangle_free (by omega) h1.2 h3.2 h2.2).elim
      | path p => exact wpTri_complete_2r1p hj hk hl a b p h1 h2 h3
    | path p => cases z with
      | hub | rim _ => simp at hry
      | path q => exact Or.inr (wpTri_complete_1r2p hj hk hl a p q h1 h2 h3)
  | path p => cases y with
    | hub | rim _ => simp at hrx
    | path q => cases z with
      | hub | rim _ => simp at hry
      | path r =>
        right; simp only [wheelPathCompl, wpPathAdj] at h1 h2 h3
        refine ⟨.inr ⟨2, ⟨l - 4, by dsimp; omega⟩⟩, ?_⟩
        simp only [wheelPathTriFn, wpBranch2Tri_l4]; ext w; cases w with
        | hub | rim _ => simp
        | path s => simp only [Finset.mem_insert, Finset.mem_singleton, WheelPathVert.path.injEq,
            Fin.ext_iff]; omega

private lemma wpBranch2_inter_iff {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l)
    {a b : ℕ} (ha : a < l - 1) (hb : b < l - 1) :
    (a + 1 = b ∨ b + 1 = a) ↔
      (wpBranch2Tri j k l hj hk hl a ∩ wpBranch2Tri j k l hj hk hl b).card = 2 := by
  have hle : ∀ x y : ℕ, x < l - 1 → y < l - 1 → x ≤ y → ((x + 1 = y ∨ y + 1 = x) ↔
      (wpBranch2Tri j k l hj hk hl x ∩ wpBranch2Tri j k l hj hk hl y).card = 2) := by
    intro x y hx hy hxy
    by_cases hx0 : x = 0
    · subst hx0; rw [wpBranch2Tri_zero, card_inter_triple_eq_two_iff (by simp [Fin.ext_iff])
        (by simp) (by simp)]; simp only [wpBranch2Tri]; split_ifs <;> (simp [Fin.ext_iff]; omega)
    · by_cases hx1 : x ≤ l - 5
      · rw [wpBranch2Tri_mid hj hk hl hx0 hx1, card_inter_triple_eq_two_iff (by simp) (by simp)
          (by simp [Fin.ext_iff]; omega)]
        simp only [wpBranch2Tri]; split_ifs <;> (simp [Fin.ext_iff]; omega)
      · by_cases hx2 : x = l - 4
        · subst hx2; rw [wpBranch2Tri_l4, card_inter_triple_eq_two_iff
            (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega)]
          simp only [wpBranch2Tri]; split_ifs <;> (simp [Fin.ext_iff]; omega)
        · by_cases hx3 : x = l - 3
          · subst hx3; rw [wpBranch2Tri_l3, card_inter_triple_eq_two_iff (by simp) (by simp)
              (by simp [Fin.ext_iff]; omega)]
            simp only [wpBranch2Tri]; split_ifs <;> (simp [Fin.ext_iff]; omega)
          · have hx4 : x = l - 2 := by omega
            subst hx4; rw [wpBranch2Tri_l2, card_inter_triple_eq_two_iff (by simp [Fin.ext_iff])
              (by simp) (by simp)]; simp only [wpBranch2Tri]
            split_ifs <;> (simp [Fin.ext_iff]; omega)
  rcases le_total a b with h | h
  · exact hle a b ha hb h
  · rw [or_comm, Finset.inter_comm]; exact hle b a hb ha h

private lemma wheelPathTriFn_adj_iff {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) :
    ∀ u v, (theta3 j k l).Adj u v ↔
      (wheelPathTriFn j k l hj hk hl u ∩ wheelPathTriFn j k l hj hk hl v).card = 2 :=
  theta3_adj_iff_of_cases hj hk (by omega) (fun _ _ ↦ by rw [Finset.inter_comm])
    (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      interval_cases a <;> interval_cases b <;>
      · simp only [wheelPathTriFn]
        rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp [Fin.ext_iff])]
        first | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
    (fun ⟨a, ha⟩ ⟨e, he⟩ i ↦ by
      have hi := i.2; interval_cases a <;> interval_cases e <;> dsimp at hi <;>
      · simp only [wheelPathTriFn, wpBranch2Tri]
        rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp [Fin.ext_iff])]
        first
        | (simp [Fin.ext_iff]; done)
        | (simp [Fin.ext_iff]; omega)
        | (split_ifs <;> (simp [Fin.ext_iff]; omega)))
    (fun ⟨c, hc⟩ ⟨c', hc'⟩ x y hcc' ↦ by
      have hx := x.2; have hy := y.2
      interval_cases c <;> interval_cases c' <;> dsimp at hx hy
      · simp only [wheelPathTriFn]
        rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp [Fin.ext_iff])]
        simp [Fin.ext_iff]; omega
      · simp only [wheelPathTriFn]
        rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp [Fin.ext_iff])]
        split_ifs <;> (simp [Fin.ext_iff]; omega)
      · simp only [wheelPathTriFn, wpBranch2Tri]
        rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp [Fin.ext_iff])]
        split_ifs <;> first | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega)
      · exact (not_le_of_gt (by decide : (0 : Fin 3) < 1) hcc').elim
      · simp only [wheelPathTriFn]; split_ifs <;>
        · rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp [Fin.ext_iff]; omega)]
          simp [Fin.ext_iff]; omega
      · simp only [wheelPathTriFn, wpBranch2Tri]; split_ifs <;>
        · rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp [Fin.ext_iff]; omega)]
          first | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega)
      · exact (not_le_of_gt (by decide : (0 : Fin 3) < 2) hcc').elim
      · exact (not_le_of_gt (by decide : (1 : Fin 3) < 2) hcc').elim
      · simpa [wheelPathTriFn] using wpBranch2_inter_iff hj hk hl hx hy)

private lemma wheelPathTriFn_injective {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 6 ≤ l) :
    Function.Injective (wheelPathTriFn j k l hj hk hl) :=
  theta3_injective_of_adj_iff hj hk (by omega) (wheelPathTriFn_adj_iff hj hk hl) fun _ _ hEq ↦ by
    have := ((Finset.ext_iff.mp hEq) (.rim ⟨1, by omega⟩)).mp (by simp [wheelPathTriFn])
    simp [wheelPathTriFn, Fin.ext_iff] at this; omega

/-- Unified isomorphism theorem for the wheel-path family: for all `j ≥ 2`, `k ≥ 3`, `l ≥ 6`,
`theta3 j k l` is isomorphic to both `iGraph (wheelPathCompl j k l)ᶜ` and
`alphaGraph (wheelPathCompl j k l)ᶜ`. -/
noncomputable def theta3IsoWheelPathCompl {j k l : ℕ} (hj : 2 ≤ j) (hk : 3 ≤ k) (hl : 6 ≤ l) :
    (theta3 j k l ≃g iGraph (wheelPathCompl j k l)ᶜ) ×
      (theta3 j k l ≃g alphaGraph (wheelPathCompl j k l)ᶜ) := by
  have hk2 : 2 ≤ k := by omega
  let φ : _ ↪ Finset (WheelPathVert j k l) :=
    ⟨wheelPathTriFn j k l hj hk2 hl, wheelPathTriFn_injective hj hk2 hl⟩
  refine iGraphAndAlphaGraphComplIsoOfK4Free (wheelPathCompl j k l) (theta3 j k l) φ
    (wheelPathCompl_cliqueFree_four hj hk2 hl) (wheelPathCompl_cov_v hj hk2)
    (wheelPathCompl_cov_e hj hk2 hl) (wheelPathTriFn_isClique hj hk2 hl)
    (wheelPathTriFn_card hj hk2 hl) (fun T hTcl hT3 ↦ ?_) (wheelPathTriFn_adj_iff hj hk2 hl)
  rcases wheelPathTriFn_complete hj hk2 hl T hTcl hT3 with ⟨hk', _⟩ | ⟨u, hu⟩
  · omega
  · exact ⟨u, hu⟩

/-- Complement seed graph for Construction `con:c:thet22k` ($\ell \ge 6$): `wheelPathCompl 2 2 l`
with triangle-eliminator vertex `z` joined to `{w₁, w₄, v_{l-4}}`. -/
def seedCompl22l (l : ℕ) (hl : 6 ≤ l) : SimpleGraph (Option (WheelPathVert 2 2 l)) :=
  addElimVertex (wheelPathCompl 2 2 l) (wheelPathExtraTri 2 l (by omega) hl)

/-- Lemma `lem:c:thet22l` (case $\ell \ge 6$): the complement of `seedCompl22l l` has $i$-graph
isomorphic to $\Theta\langle 2, 2, \ell\rangle$. -/
theorem lem_c_thet22l_ge_six {l : ℕ} (hl : 6 ≤ l) :
    Nonempty (theta3 2 2 l ≃g iGraph (seedCompl22l l hl)ᶜ) := by
  let φ : _ ↪ Finset (WheelPathVert 2 2 l) :=
    ⟨wheelPathTriFn 2 2 l (by omega) (by omega) hl,
      wheelPathTriFn_injective (by omega) (by omega) hl⟩
  have hScl : (wheelPathCompl 2 2 l).IsClique (wheelPathExtraTri 2 l (by omega) hl : Set _) := by
    refine isClique_triple ⟨by simp [Fin.ext_iff], ?_⟩ (Or.inl ⟨rfl, by dsimp; omega⟩)
      (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩)))
    rw [cycleAdj_iff]; right; right; dsimp; omega
  have hS3 : (wheelPathExtraTri 2 l (by omega) hl).card = 3 := by
    apply card_triple <;> simp [Fin.ext_iff]
  have hneS : ∀ u, φ u ≠ wheelPathExtraTri 2 l (by omega) hl := fun u heq ↦ by
    have hmem := Finset.ext_iff.mp heq
    rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
    · interval_cases u <;>
      · have := (hmem .hub).mp (by simp [φ, wheelPathTriFn]); simp [wheelPathExtraTri] at this
    · have hi := i.2; interval_cases e <;> dsimp at hi
      · have := (hmem .hub).mp (by simp [φ, wheelPathTriFn]); simp [wheelPathExtraTri] at this
      · have := (hmem .hub).mp (by simp [φ, wheelPathTriFn]; split_ifs <;> simp)
        simp [wheelPathExtraTri] at this
      · have h0 := (hmem (.rim ⟨0, by omega⟩)).mpr (by simp [wheelPathExtraTri])
        have h3 := (hmem (.rim ⟨3, by omega⟩)).mpr (by simp [wheelPathExtraTri])
        simp only [φ, Function.Embedding.coeFn_mk, wheelPathTriFn, wpBranch2Tri] at h0 h3
        split_ifs at h0 h3 <;> simp [Fin.ext_iff] at h0 h3
  refine ⟨iGraphComplIsoAddElim (wheelPathCompl 2 2 l) (theta3 2 2 l)
    (wheelPathExtraTri 2 l (by omega) hl) φ
    (wheelPathCompl_cliqueFree_four (by omega) (by omega) hl)
    (wheelPathCompl_cov_v (by omega) (by omega)) (wheelPathCompl_cov_e (by omega) (by omega) hl)
    hScl hS3 (wheelPathTriFn_isClique (by omega) (by omega) hl)
    (wheelPathTriFn_card (by omega) (by omega) hl) hneS (fun T hTcl hT3 ↦ ?_)
    (wheelPathTriFn_adj_iff (by omega) (by omega) hl)⟩
  rcases wheelPathTriFn_complete (by omega) (by omega) hl T hTcl hT3 with ⟨_, hT⟩ | ⟨u, hu⟩
  · exact Or.inl hT
  · exact Or.inr ⟨u, hu⟩

/-- Lemma `lem:c:thet23k` (case $\ell \ge 6$): $\overline{G_{2,3,\ell}}$ realizes
$\Theta\langle 2, 3, \ell\rangle$ as both an $i$-graph and an $\alpha$-graph. -/
theorem lem_c_thet23l_ge_six {l : ℕ} (hl : 6 ≤ l) :
    Nonempty (theta3 2 3 l ≃g iGraph (wheelPathCompl 2 3 l)ᶜ) ∧
      Nonempty (theta3 2 3 l ≃g alphaGraph (wheelPathCompl 2 3 l)ᶜ) :=
  let ⟨hi, ha⟩ := theta3IsoWheelPathCompl (j := 2) (k := 3) (by omega) (by omega) hl; ⟨⟨hi⟩, ⟨ha⟩⟩

/-- Lemma `lem:c:thet2kl`: for $4 \le k$ and $\ell \ge 6$ (in particular $4 \le k \le \ell$),
$\overline{G_{2,k,\ell}}$ realizes $\Theta\langle 2, k, \ell\rangle$ as both an $i$-graph and an
$\alpha$-graph. -/
theorem lem_c_thet2kl {k l : ℕ} (hk : 4 ≤ k) (hl : 6 ≤ l) :
    Nonempty (theta3 2 k l ≃g iGraph (wheelPathCompl 2 k l)ᶜ) ∧
      Nonempty (theta3 2 k l ≃g alphaGraph (wheelPathCompl 2 k l)ᶜ) :=
  let ⟨hi, ha⟩ := theta3IsoWheelPathCompl (j := 2) (by omega) (by omega) hl; ⟨⟨hi⟩, ⟨ha⟩⟩

/-- Lemma `lem:c:thet33k`: for $\ell \ge 6$, $\overline{G_{3,3,\ell}}$ (including the edge
$w_2 v_1$ from Figures `fig:c:thet336` and `fig:c:thet33k`) realizes
$\Theta\langle 3, 3, \ell\rangle$ as both an $i$-graph and an $\alpha$-graph. -/
theorem lem_c_thet33k {l : ℕ} (hl : 6 ≤ l) :
    Nonempty (theta3 3 3 l ≃g iGraph (wheelPathCompl 3 3 l)ᶜ) ∧
      Nonempty (theta3 3 3 l ≃g alphaGraph (wheelPathCompl 3 3 l)ᶜ) :=
  let ⟨hi, ha⟩ := theta3IsoWheelPathCompl (j := 3) (k := 3) (by omega) (by omega) hl; ⟨⟨hi⟩, ⟨ha⟩⟩

/-- Lemma `lem:c:thetjkl`: for $3 \le j$, $3 \le k$, and $\ell \ge 6$ (in particular
$3 \le j \le k \le \ell$), $\overline{G_{j,k,\ell}}$ realizes $\Theta\langle j, k, \ell\rangle$
as both an $i$-graph and an $\alpha$-graph. -/
theorem lem_c_thetjkl {j k l : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ k) (hl : 6 ≤ l) :
    Nonempty (theta3 j k l ≃g iGraph (wheelPathCompl j k l)ᶜ) ∧
      Nonempty (theta3 j k l ≃g alphaGraph (wheelPathCompl j k l)ᶜ) :=
  let ⟨hi, ha⟩ := theta3IsoWheelPathCompl (by omega) hk hl; ⟨⟨hi⟩, ⟨ha⟩⟩

/-- Convenience corollary: for all $j \ge 2$, $k \ge 3$, $\ell \ge 6$,
$\Theta\langle j, k, \ell\rangle$ is an $i$-graph. -/
theorem isIGraph_theta3_of_wheelPath {j k l : ℕ} (hj : 2 ≤ j) (hk : 3 ≤ k) (hl : 6 ≤ l) :
    IsIGraph (theta3 j k l) :=
  isIGraph_of_finite_seed (wheelPathCompl j k l)ᶜ (theta3IsoWheelPathCompl hj hk hl).1

/-- Convenience corollary: for all $j \ge 2$, $k \ge 3$, $\ell \ge 6$,
$\Theta\langle j, k, \ell\rangle$ is an $\alpha$-graph. -/
theorem isAlphaGraph_theta3_of_wheelPath {j k l : ℕ} (hj : 2 ≤ j) (hk : 3 ≤ k) (hl : 6 ≤ l) :
    IsAlphaGraph (theta3 j k l) :=
  isAlphaGraph_of_finite_seed (wheelPathCompl j k l)ᶜ (theta3IsoWheelPathCompl hj hk hl).2

/-- Convenience corollary: for $4 \le k$ and $\ell \ge 6$, $\Theta\langle 2, k, \ell\rangle$ is
both an $i$-graph and an $\alpha$-graph. -/
theorem isIGraph_and_isAlphaGraph_theta3_2kl {k l : ℕ} (hk : 4 ≤ k) (hl : 6 ≤ l) :
    IsIGraph (theta3 2 k l) ∧ IsAlphaGraph (theta3 2 k l) :=
  ⟨isIGraph_theta3_of_wheelPath (by omega) (by omega) hl,
    isAlphaGraph_theta3_of_wheelPath (by omega) (by omega) hl⟩

/-- Convenience corollary: for $\ell \ge 6$, $\Theta\langle 3, 3, \ell\rangle$ is both an
$i$-graph and an $\alpha$-graph. -/
theorem isIGraph_and_isAlphaGraph_theta3_33k {l : ℕ} (hl : 6 ≤ l) :
    IsIGraph (theta3 3 3 l) ∧ IsAlphaGraph (theta3 3 3 l) :=
  ⟨isIGraph_theta3_of_wheelPath (by omega) (by omega) hl,
    isAlphaGraph_theta3_of_wheelPath (by omega) (by omega) hl⟩

/-- Convenience corollary: for $3 \le j$, $3 \le k$, and $\ell \ge 6$,
$\Theta\langle j, k, \ell\rangle$ is both an $i$-graph and an $\alpha$-graph. -/
theorem isIGraph_and_isAlphaGraph_theta3_jkl {j k l : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ k) (hl : 6 ≤ l) :
    IsIGraph (theta3 j k l) ∧ IsAlphaGraph (theta3 j k l) :=
  ⟨isIGraph_theta3_of_wheelPath (by omega) hk hl,
    isAlphaGraph_theta3_of_wheelPath (by omega) hk hl⟩

end

end Papers.arxiv_2305_17814
