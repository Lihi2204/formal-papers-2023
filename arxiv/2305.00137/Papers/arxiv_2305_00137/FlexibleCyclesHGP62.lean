module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.FlexibleCyclesC6K2Lift

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# `(6, 2)` Flexible 8-Cycle Lifting in Arbitrary HGP Codes

Lifting of the `30` flexible `(6, 2)` simple 8-cycles of `C₆ □ K₂` to
`(tannerGraph A) □ (tannerGraph B)` for arbitrary binary base matrices `A, B`:

1. Canonical graph embeddings `c6HomOfSimple6` and `k2HomOfEdge`.
2. `hgp62LiftMap` lifting `(γA, (i₂, j₂), p)` to simple 8-cycles with `boxLeftLength = 6`,
   preserving 2D modular zero alternating sum, flexibility, and injectivity.
3. Exact cardinality `hgp62Lift_card`:
   `30 * numSimpleCyclesAltSum L₁ L₂ Pa A 3 (0, 0) * numEdges B`
   under the no-zero-4-cycle assumption on `A`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00137

section HGP62Lift

private theorem fin6_ofNat_injOn_lt_six_hgp62 {a b : ℕ} (ha : a < 6) (hb : b < 6)
    (heq : Fin.ofNat 6 a = Fin.ofNat 6 b) : a = b := by
  have hval := congrArg Fin.val heq
  simpa [Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval

private theorem fin6_ofNat_add_hgp62 (a b : ℕ) :
    Fin.ofNat 6 (a + b) = Fin.ofNat 6 a + Fin.ofNat 6 b := by
  ext; simp [Fin.val_add]

private theorem walk_support_eq_map_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v),
      w.support = (List.range (w.length + 1)).map w.getVert
  | _, _, .nil => rfl
  | u, _, .cons h rest => by
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, walk_support_eq_map_getVert rest]
    rfl

/-- `c6FwdPath 0 6` is a simple 6-cycle in `C₆`. -/
theorem c6FwdPath_six_isCycle : (c6FwdPath 0 6).IsCycle := by
  refine isCycle_of_three_le_length_nodup _ (by simp) ?_
  have hsup : (c6FwdPath 0 6).support =
      (List.range 7).map fun t ↦ c6Vertex (Fin.ofNat 6 t) := by
    rw [walk_support_eq_map_getVert, c6FwdPath_length]
    refine List.map_congr_left fun t ht ↦ ?_
    rw [List.mem_range] at ht
    rw [c6FwdPath_getVert 0 6 t (by omega), zero_add]
  have htail : (c6FwdPath 0 6).support.tail =
      (List.range 6).map fun t ↦ c6Vertex (Fin.ofNat 6 (t + 1)) := by
    rw [hsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  rw [htail]
  refine List.Nodup.map_on (fun a ha b hb heq ↦ ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have h := congrArg Fin.val (c6Vertex.injective heq)
  simp only [Fin.ofNat, Fin.val_mk] at h
  omega

private theorem walkAltSum_c6FwdPath_start_eq_zero {m : ℕ}
    (P : Matrix (Fin 3) (Fin 3) (Fin (m + 1))) (start : Fin 6) :
    walkAltSum P (c6FwdPath start 6) = walkAltSum P (c6FwdPath 0 6) := by
  have hsum : ∀ s : Fin 6, walkAltSum P (c6FwdPath s 6) =
      ∑ t : Fin 6, tannerEdgeWeight P (c6Vertex (s + t)) (c6Vertex (s + t + 1)) := by
    intro s
    rw [walkAltSum_eq_sum_range_getVert, c6FwdPath_length, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [c6FwdPath_getVert s 6 t.val (by omega), c6FwdPath_getVert s 6 (t.val + 1) (by omega)]
    have hft : Fin.ofNat 6 t.val = t := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt t.isLt])
    have hft1 : Fin.ofNat 6 (t.val + 1) = t + 1 := by
      rw [fin6_ofNat_add_hgp62, hft]; rfl
    rw [hft, hft1, ← add_assoc]
  rw [hsum start, hsum 0]
  have h0 : (∑ t : Fin 6, tannerEdgeWeight P (c6Vertex (0 + t)) (c6Vertex (0 + t + 1))) =
      ∑ t : Fin 6, tannerEdgeWeight P (c6Vertex t) (c6Vertex (t + 1)) := by
    simp only [zero_add]
  rw [h0]
  exact Equiv.sum_comp (Equiv.addLeft start)
    (fun t : Fin 6 ↦ tannerEdgeWeight P (c6Vertex t) (c6Vertex (t + 1)))

/-- Embedding of `K₂ = tannerGraph ex12bBaseB` onto edge `B i₂ j₂ = 1` of `tannerGraph B`. -/
def k2HomOfEdge {r₂ n₂ : ℕ} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) :
    tannerGraph ex12bBaseB →g tannerGraph B where
  toFun := Sum.map (fun _ ↦ i₂) (fun _ ↦ j₂)
  map_rel' {u v} huv := by
    rcases u with a | a <;> rcases v with b | b
    · exact absurd huv (tannerGraph_adj_inl_inl _ a b)
    · exact (tannerGraph_adj_inl_inr B i₂ j₂).mpr hij
    · exact (tannerGraph_adj_inr_inl B j₂ i₂).mpr hij
    · exact absurd huv (tannerGraph_adj_inr_inr _ a b)

theorem k2HomOfEdge_injective {r₂ n₂ : ℕ} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) :
    Function.Injective (k2HomOfEdge i₂ j₂ hij) := by
  intro u v h
  rcases u with a | a <;> rcases v with b | b
  · fin_cases a; fin_cases b; rfl
  · exact absurd h (by simp [k2HomOfEdge])
  · exact absurd h (by simp [k2HomOfEdge])
  · fin_cases a; fin_cases b; rfl

private theorem exists_c6HomData_aux {r₁ n₁ : ℕ} {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A))
    {j₀ : Fin n₁} {v₀ : Fin r₁ ⊕ Fin n₁} (hv₀ : v₀ = Sum.inr j₀)
    (w : (tannerGraph A).Walk (Sum.inr j₀) v₀) (hw : (w.copy rfl hv₀).IsCycle)
    (hlen : w.length = 6)
    (hγ : SimpleGraph.SimpleCycle.ofWalk (w.copy rfl hv₀) hw = γA) :
    ∃ (fL : Fin 3 → Fin r₁) (fR : Fin 3 → Fin n₁),
      Function.Injective fL ∧ Function.Injective fR ∧
      A (fL 0) (fR 0) = 1 ∧ A (fL 0) (fR 1) = 1 ∧ A (fL 1) (fR 1) = 1 ∧
      A (fL 1) (fR 2) = 1 ∧ A (fL 2) (fR 2) = 1 ∧ A (fL 2) (fR 0) = 1 ∧
      (∀ e, e ∈ γA.edges ↔
        e ∈ ({s(Sum.inr (fR 0), Sum.inl (fL 0)), s(Sum.inl (fL 0), Sum.inr (fR 1)),
              s(Sum.inr (fR 1), Sum.inl (fL 1)), s(Sum.inl (fL 1), Sum.inr (fR 2)),
              s(Sum.inr (fR 2), Sum.inl (fL 2)), s(Sum.inl (fL 2), Sum.inr (fR 0))} :
            Finset (Sym2 (Fin r₁ ⊕ Fin n₁)))) := by
  rcases w with _ | ⟨h01, w1⟩; · simp at hlen
  rcases w1 with _ | ⟨h12, w2⟩; · simp at hlen
  rcases w2 with _ | ⟨h23, w3⟩; · simp at hlen
  rcases w3 with _ | ⟨h34, w4⟩; · simp at hlen
  rcases w4 with _ | ⟨h45, w5⟩; · simp at hlen
  rcases w5 with _ | ⟨h50, w6⟩; · simp at hlen
  cases w6 with
  | cons _ _ => simp at hlen
  | nil =>
    subst hv₀
    rename_i v₁ v₂ v₃ v₄ v₅
    rcases v₁ with i₀ | k₁
    · rcases v₂ with k₂ | j₁
      · exact absurd h12 (tannerGraph_adj_inl_inl A i₀ k₂)
      · rcases v₃ with i₁ | k₃
        · rcases v₄ with k₄ | j₂
          · exact absurd h34 (tannerGraph_adj_inl_inl A i₁ k₄)
          · rcases v₅ with i₂ | k₅
            · have hnd : ([Sum.inl i₀, Sum.inr j₁, Sum.inl i₁, Sum.inr j₂,
                  Sum.inl i₂, Sum.inr j₀] : List (Fin r₁ ⊕ Fin n₁)).Nodup := hw.support_nodup
              simp only [List.nodup_cons, List.mem_cons, not_or,
                Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, true_and,
                List.not_mem_nil, or_false] at hnd
              let fL : Fin 3 → Fin r₁
                | 0 => i₀
                | 1 => i₁
                | 2 => i₂
              let fR : Fin 3 → Fin n₁
                | 0 => j₀
                | 1 => j₁
                | 2 => j₂
              refine ⟨fL, fR, ?_, ?_,
                (tannerGraph_adj_inr_inl A j₀ i₀).mp h01,
                (tannerGraph_adj_inl_inr A i₀ j₁).mp h12,
                (tannerGraph_adj_inr_inl A j₁ i₁).mp h23,
                (tannerGraph_adj_inl_inr A i₁ j₂).mp h34,
                (tannerGraph_adj_inr_inl A j₂ i₂).mp h45,
                (tannerGraph_adj_inl_inr A i₂ j₀).mp h50, ?_⟩
              · intro a b hab
                fin_cases a <;> fin_cases b <;> dsimp [fL] at hab <;> simp_all
              · intro a b hab
                fin_cases a <;> fin_cases b <;> dsimp [fR] at hab <;> simp_all
              · intro e
                rw [← hγ, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
                simp only [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons,
                  SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
                  Finset.mem_insert, Finset.mem_singleton]
                rfl
            · exact absurd h50 (tannerGraph_adj_inr_inr A k₅ j₀)
        · exact absurd h23 (tannerGraph_adj_inr_inr A j₁ k₃)
    · exact absurd h01 (tannerGraph_adj_inr_inr A j₀ k₁)

private theorem exists_c6HomData {r₁ n₁ : ℕ} {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6) :
    ∃ (fL : Fin 3 → Fin r₁) (fR : Fin 3 → Fin n₁),
      Function.Injective fL ∧ Function.Injective fR ∧
      A (fL 0) (fR 0) = 1 ∧ A (fL 0) (fR 1) = 1 ∧ A (fL 1) (fR 1) = 1 ∧
      A (fL 1) (fR 2) = 1 ∧ A (fL 2) (fR 2) = 1 ∧ A (fL 2) (fR 0) = 1 ∧
      (∀ e, e ∈ γA.edges ↔
        e ∈ ({s(Sum.inr (fR 0), Sum.inl (fL 0)), s(Sum.inl (fL 0), Sum.inr (fR 1)),
              s(Sum.inr (fR 1), Sum.inl (fL 1)), s(Sum.inl (fL 1), Sum.inr (fR 2)),
              s(Sum.inr (fR 2), Sum.inl (fL 2)), s(Sum.inl (fL 2), Sum.inr (fR 0))} :
            Finset (Sym2 (Fin r₁ ⊕ Fin n₁)))) :=
  exists_c6HomData_aux γA rfl (tannerVnWalk γA) (tannerVnWalk_isCycle γA)
    (by rw [tannerVnWalk_length, hγA]) (ofWalk_tannerVnWalk γA)

/-- Canonical `C₆` embedding `tannerGraph ex12bBaseA →g tannerGraph A` onto `γA`. -/
noncomputable def c6HomOfSimple6 {r₁ n₁ : ℕ} {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6) :
    tannerGraph ex12bBaseA →g tannerGraph A where
  toFun := Sum.map (Classical.choose (exists_c6HomData γA hγA))
    (Classical.choose (Classical.choose_spec (exists_c6HomData γA hγA)))
  map_rel' {u v} huv := by
    have hsp := Classical.choose_spec (Classical.choose_spec (exists_c6HomData γA hγA))
    rcases u with a | a <;> rcases v with b | b
    · exact absurd huv (tannerGraph_adj_inl_inl _ a b)
    · have ha : ex12bBaseA a b = 1 := (tannerGraph_adj_inl_inr _ a b).mp huv
      fin_cases a <;> fin_cases b <;> simp [ex12bBaseA_def] at ha
      all_goals exact (tannerGraph_adj_inl_inr A _ _).mpr (by tauto)
    · have ha : ex12bBaseA b a = 1 := (tannerGraph_adj_inr_inl _ a b).mp huv
      fin_cases a <;> fin_cases b <;> simp [ex12bBaseA_def] at ha
      all_goals exact (tannerGraph_adj_inr_inl A _ _).mpr (by tauto)
    · exact absurd huv (tannerGraph_adj_inr_inr _ a b)

theorem c6HomOfSimple6_injective {r₁ n₁ : ℕ} {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6) :
    Function.Injective (c6HomOfSimple6 γA hγA) := by
  have hsp := Classical.choose_spec (Classical.choose_spec (exists_c6HomData γA hγA))
  intro u v h
  rcases u with a | a <;> rcases v with b | b
  · exact congrArg Sum.inl (hsp.1 (Sum.inl.inj h))
  · exact absurd h (by simp [c6HomOfSimple6])
  · exact absurd h (by simp [c6HomOfSimple6])
  · exact congrArg Sum.inr (hsp.2.1 (Sum.inr.inj h))

theorem c6HomOfSimple6_edges {r₁ n₁ : ℕ} {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6) :
    simpleCycleMap (c6HomOfSimple6 γA hγA) (c6HomOfSimple6_injective γA hγA)
      (SimpleGraph.SimpleCycle.ofWalk (c6FwdPath 0 6) c6FwdPath_six_isCycle) = γA := by
  let fL := Classical.choose (exists_c6HomData γA hγA)
  let fR := Classical.choose (Classical.choose_spec (exists_c6HomData γA hγA))
  have hsp := Classical.choose_spec (Classical.choose_spec (exists_c6HomData γA hγA))
  have he0 : Sym2.map (c6HomOfSimple6 γA hγA)
      s(c6Vertex ((0 : Fin 6) + Fin.ofNat 6 0), c6Vertex ((0 : Fin 6) + Fin.ofNat 6 0 + 1)) =
      s(Sum.inr (fR 0), Sum.inl (fL 0)) := by
    rw [show (0 : Fin 6) + Fin.ofNat 6 0 = 0 by decide,
      show (0 : Fin 6) + 1 = 1 by decide]
    simp [c6HomOfSimple6, fL, fR]
  have he1 : Sym2.map (c6HomOfSimple6 γA hγA)
      s(c6Vertex ((0 : Fin 6) + Fin.ofNat 6 1), c6Vertex ((0 : Fin 6) + Fin.ofNat 6 1 + 1)) =
      s(Sum.inl (fL 0), Sum.inr (fR 1)) := by
    rw [show (0 : Fin 6) + Fin.ofNat 6 1 = 1 by decide,
      show (1 : Fin 6) + 1 = 2 by decide]
    simp [c6HomOfSimple6, fL, fR]
  have he2 : Sym2.map (c6HomOfSimple6 γA hγA)
      s(c6Vertex ((0 : Fin 6) + Fin.ofNat 6 2), c6Vertex ((0 : Fin 6) + Fin.ofNat 6 2 + 1)) =
      s(Sum.inr (fR 1), Sum.inl (fL 1)) := by
    rw [show (0 : Fin 6) + Fin.ofNat 6 2 = 2 by decide,
      show (2 : Fin 6) + 1 = 3 by decide]
    simp [c6HomOfSimple6, fL, fR]
  have he3 : Sym2.map (c6HomOfSimple6 γA hγA)
      s(c6Vertex ((0 : Fin 6) + Fin.ofNat 6 3), c6Vertex ((0 : Fin 6) + Fin.ofNat 6 3 + 1)) =
      s(Sum.inl (fL 1), Sum.inr (fR 2)) := by
    rw [show (0 : Fin 6) + Fin.ofNat 6 3 = 3 by decide,
      show (3 : Fin 6) + 1 = 4 by decide]
    simp [c6HomOfSimple6, fL, fR]
  have he4 : Sym2.map (c6HomOfSimple6 γA hγA)
      s(c6Vertex ((0 : Fin 6) + Fin.ofNat 6 4), c6Vertex ((0 : Fin 6) + Fin.ofNat 6 4 + 1)) =
      s(Sum.inr (fR 2), Sum.inl (fL 2)) := by
    rw [show (0 : Fin 6) + Fin.ofNat 6 4 = 4 by decide,
      show (4 : Fin 6) + 1 = 5 by decide]
    simp [c6HomOfSimple6, fL, fR]
  have he5 : Sym2.map (c6HomOfSimple6 γA hγA)
      s(c6Vertex ((0 : Fin 6) + Fin.ofNat 6 5), c6Vertex ((0 : Fin 6) + Fin.ofNat 6 5 + 1)) =
      s(Sum.inl (fL 2), Sum.inr (fR 0)) := by
    rw [show (0 : Fin 6) + Fin.ofNat 6 5 = 5 by decide,
      show (5 : Fin 6) + 1 = 0 by decide]
    simp [c6HomOfSimple6, fL, fR]
  ext e
  rw [simpleCycleMap_ofWalk, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hsp.2.2.2.2.2.2.2.2]
  simp only [SimpleGraph.Walk.edges_map, List.mem_map, mem_edges_c6FwdPath_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e₀, ⟨t, ht, rfl⟩, rfl⟩
    interval_cases t
    · exact Or.inl he0
    · exact Or.inr (Or.inl he1)
    · exact Or.inr (Or.inr (Or.inl he2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl he3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he5))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, ⟨0, by decide, rfl⟩, he0⟩
    · exact ⟨_, ⟨1, by decide, rfl⟩, he1⟩
    · exact ⟨_, ⟨2, by decide, rfl⟩, he2⟩
    · exact ⟨_, ⟨3, by decide, rfl⟩, he3⟩
    · exact ⟨_, ⟨4, by decide, rfl⟩, he4⟩
    · exact ⟨_, ⟨5, by decide, rfl⟩, he5⟩

/-- Lifting of the `30` flexible `(6, 2)` simple 8-cycles in `C₆ □ K₂` into `(tannerGraph A) □
(tannerGraph B)` for a simple 6-cycle `γA` in `A` and an edge `B i₂ j₂ = 1` in `B`. -/
noncomputable def hgp62LiftMap {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B)) :=
  simpleCycleMap (boxProdHom (c6HomOfSimple6 γA hγA) (k2HomOfEdge i₂ j₂ hij))
    (boxProdHom_injective (c6HomOfSimple6_injective γA hγA) (k2HomOfEdge_injective i₂ j₂ hij))
    (c6k2FlexSimple p.1 p.2)

@[simp]
theorem hgp62LiftMap_length {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    (hgp62LiftMap γA hγA i₂ j₂ hij p).length = 8 := by
  simp [hgp62LiftMap]

private theorem c6k2FlexSimple_boxLeftEdges (k : Fin 5) (start : Fin 6) :
    boxLeftEdges (c6k2FlexSimple k start) =
      (SimpleGraph.SimpleCycle.ofWalk (c6FwdPath 0 6) c6FwdPath_six_isCycle).edges := by
  ext e
  rw [mem_boxLeftEdges_iff, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, mem_edges_c6FwdPath_iff]
  constructor
  · rintro ⟨e₀, he₀, hdiag, rfl⟩
    rw [mem_edges_c6k2FlexSimple_iff] at he₀
    rcases he₀ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl
    · refine ⟨(start.val + t) % 6, Nat.mod_lt _ (by decide), ?_⟩
      have hmod : (0 : Fin 6) + Fin.ofNat 6 ((start.val + t) % 6) = start + Fin.ofNat 6 t := by
        ext
        simp only [Fin.val_add, Fin.val_zero, Fin.ofNat]
        omega
      rw [hmod]; rfl
    · refine ⟨(start.val + (k.val + 1) + t) % 6, Nat.mod_lt _ (by decide), ?_⟩
      have hmod : (0 : Fin 6) + Fin.ofNat 6 ((start.val + (k.val + 1) + t) % 6) =
          start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t := by
        ext
        simp only [Fin.val_add, Fin.val_zero, Fin.ofNat]
        omega
      rw [hmod]; rfl
    · exact absurd (k2Vertex.injective (Sym2.mk_isDiag_iff.mp hdiag)) (by decide)
    · exact absurd (k2Vertex.injective (Sym2.mk_isDiag_iff.mp hdiag)) (by decide)
  · rintro ⟨t, ht, rfl⟩
    let d : Fin 6 := ⟨t, ht⟩ - start
    have hd : start + Fin.ofNat 6 d.val = (0 : Fin 6) + Fin.ofNat 6 t := by
      have h1 : Fin.ofNat 6 d.val = d := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt d.isLt])
      have h2 : Fin.ofNat 6 t = ⟨t, ht⟩ := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt ht])
      rw [h1, h2, zero_add]
      dsimp [d]; abel
    by_cases hlt : d.val < k.val + 1
    · refine ⟨s((c6Vertex (start + Fin.ofNat 6 d.val), k2Vertex 0),
          (c6Vertex (start + Fin.ofNat 6 d.val + 1), k2Vertex 0)), ?_, rfl, ?_⟩
      · rw [mem_edges_c6k2FlexSimple_iff]
        exact Or.inl ⟨d.val, hlt, rfl⟩
      · rw [hd]; rfl
    · let u := d.val - (k.val + 1)
      have hu : u < 5 - k.val := by dsimp [u]; omega
      have hdu : start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 u =
          (0 : Fin 6) + Fin.ofNat 6 t := by
        rw [← hd, add_assoc, ← fin6_ofNat_add_hgp62]
        congr 2; dsimp [u]; omega
      refine ⟨s((c6Vertex (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 u), k2Vertex 1),
          (c6Vertex (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 u + 1), k2Vertex 1)),
        ?_, rfl, ?_⟩
      · rw [mem_edges_c6k2FlexSimple_iff]
        exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
      · rw [hdu]; rfl

private theorem c6k2FlexSimple_boxRightEdges (k : Fin 5) (start : Fin 6) :
    boxRightEdges (c6k2FlexSimple k start) = {s(k2Vertex 0, k2Vertex 1)} := by
  ext e
  rw [mem_boxRightEdges_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨e₀, he₀, hdiag, rfl⟩
    rw [mem_edges_c6k2FlexSimple_iff] at he₀
    rcases he₀ with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | rfl | rfl
    · have h0 := c6Vertex.injective (Sym2.mk_isDiag_iff.mp hdiag)
      have h1 : (0 : Fin 6) = 1 := by
        calc (0 : Fin 6) = (start + Fin.ofNat 6 t) - (start + Fin.ofNat 6 t) := by abel
          _ = (start + Fin.ofNat 6 t + 1) - (start + Fin.ofNat 6 t) := by nth_rw 1 [h0]
          _ = 1 := by abel
      exact absurd h1 (by decide)
    · have h0 := c6Vertex.injective (Sym2.mk_isDiag_iff.mp hdiag)
      have h1 : (0 : Fin 6) = 1 := by
        calc (0 : Fin 6) = (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t) -
              (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t) := by abel
          _ = (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t + 1) -
              (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t) := by nth_rw 1 [h0]
          _ = 1 := by abel
      exact absurd h1 (by decide)
    · rfl
    · rfl
  · rintro rfl
    refine ⟨s((c6Vertex start, k2Vertex 0), (c6Vertex start, k2Vertex 1)), ?_, rfl, rfl⟩
    rw [mem_edges_c6k2FlexSimple_iff]
    exact Or.inr (Or.inr (Or.inl rfl))

/-- Injectivity of the inverse isomorphism `(hgpTannerIsoBoxProd A B).symm.toHom`. -/
theorem hgpTannerIsoBoxProd_symm_injective {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Function.Injective (hgpTannerIsoBoxProd A B).symm.toHom :=
  (hgpTannerIsoBoxProd A B).symm.injective

theorem hgp62LiftMap_boxLeftEdges {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    boxLeftEdges (hgp62LiftMap γA hγA i₂ j₂ hij p) = γA.edges := by
  calc boxLeftEdges (hgp62LiftMap γA hγA i₂ j₂ hij p)
      = Finset.image (Sym2.map ⇑(c6HomOfSimple6 γA hγA))
          (SimpleGraph.SimpleCycle.ofWalk (c6FwdPath 0 6) c6FwdPath_six_isCycle).edges := by
        rw [hgp62LiftMap, boxLeftEdges_map_boxProdHom (c6HomOfSimple6 γA hγA)
          (k2HomOfEdge i₂ j₂ hij) (c6HomOfSimple6_injective γA hγA)
          (k2HomOfEdge_injective i₂ j₂ hij), c6k2FlexSimple_boxLeftEdges]
    _ = (simpleCycleMap (c6HomOfSimple6 γA hγA) (c6HomOfSimple6_injective γA hγA)
          (SimpleGraph.SimpleCycle.ofWalk (c6FwdPath 0 6) c6FwdPath_six_isCycle)).edges := by
        rw [simpleCycleMap_edges, Finset.map_eq_image]; rfl
    _ = γA.edges := by
        rw [c6HomOfSimple6_edges]

theorem hgp62LiftMap_boxRightEdges {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    boxRightEdges (hgp62LiftMap γA hγA i₂ j₂ hij p) = {s(Sum.inl i₂, Sum.inr j₂)} := by
  rw [hgp62LiftMap, boxRightEdges_map_boxProdHom (c6HomOfSimple6 γA hγA)
    (k2HomOfEdge i₂ j₂ hij) (c6HomOfSimple6_injective γA hγA)
    (k2HomOfEdge_injective i₂ j₂ hij), c6k2FlexSimple_boxRightEdges, Finset.image_singleton]
  change {s((k2HomOfEdge i₂ j₂ hij) (k2Vertex 0), (k2HomOfEdge i₂ j₂ hij) (k2Vertex 1))} = _
  have h0 : (k2HomOfEdge i₂ j₂ hij) (k2Vertex 0) = Sum.inr j₂ := by simp [k2HomOfEdge]
  have h1 : (k2HomOfEdge i₂ j₂ hij) (k2Vertex 1) = Sum.inl i₂ := by simp [k2HomOfEdge]
  rw [h0, h1, Sym2.eq_swap]

theorem hgp62LiftMap_boxLeftLength {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    boxLeftLength (hgp62LiftMap γA hγA i₂ j₂ hij p) = 6 := by
  classical
  rw [hgp62LiftMap, c6k2FlexSimple_def, simpleCycleMap_ofWalk, boxLeftLength_ofWalk,
    ofBoxProdLeft_map_boxProdHom]
  simp only [boxProdHom_apply, SimpleGraph.Walk.length_map,
    c6k2FlexBoxWalk_ofBoxProdLeft_eq, SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_copy, c6FwdPath_length]
  omega

theorem hgp62LiftMap_boxRightLength {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    boxRightLength (hgp62LiftMap γA hγA i₂ j₂ hij p) = 2 := by
  have hsum := boxLeftLength_add_boxRightLength (hgp62LiftMap γA hγA i₂ j₂ hij p)
  rw [hgp62LiftMap_boxLeftLength, hgp62LiftMap_length] at hsum
  omega

private theorem walkAltSum_eq_or_neg_of_ofWalk_eq {ι₁ ι₂ : Type*} {m : ℕ}
    {H : Matrix ι₁ ι₂ (ZMod 2)} (P : Matrix ι₁ ι₂ (Fin (m + 1)))
    {u₁ u₂ : ι₁ ⊕ ι₂} {W₁ : (tannerGraph H).Walk u₁ u₁} {W₂ : (tannerGraph H).Walk u₂ u₂}
    (hW₁ : W₁.IsCycle) (hW₂ : W₂.IsCycle)
    (heq : SimpleGraph.SimpleCycle.ofWalk W₁ hW₁ = SimpleGraph.SimpleCycle.ofWalk W₂ hW₂) :
    walkAltSum P W₂ = walkAltSum P W₁ ∨ walkAltSum P W₂ = -walkAltSum P W₁ := by
  classical
  obtain ⟨_, h | h⟩ := (SimpleGraph.SimpleCycle.ofWalk_eq_ofWalk_iff W₁ hW₁ W₂ hW₂).mp heq
  · left; rw [h, walkAltSum_rotate]
  · right; rw [h, walkAltSum_reverse, walkAltSum_rotate]

private theorem c6k2FlexBoxWalk_lift_altSum {r₁ n₁ r₂ n₂ m : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    let φ := boxProdHom (c6HomOfSimple6 γA hγA) (k2HomOfEdge i₂ j₂ hij)
    walkAltSum (hgpPartition m Pa Pb) (ofBoxWalk ((c6k2FlexBoxWalk p.1 p.2).map φ)) =
      walkAltSum Pa ((c6FwdPath 0 6).map (c6HomOfSimple6 γA hγA)) := by
  intro φ
  rw [walkAltSum_ofBoxWalk, ofBoxProdLeft_map_boxProdHom, ofBoxProdRight_map_boxProdHom]
  dsimp only [φ]
  simp only [boxProdHom_apply]
  let fL := Classical.choose (exists_c6HomData γA hγA)
  let fR := Classical.choose (Classical.choose_spec (exists_c6HomData γA hγA))
  let Pa' : Matrix (Fin 3) (Fin 3) (Fin (m + 1)) := Matrix.of fun i j ↦ Pa (fL i) (fR j)
  let Pb' : Matrix (Fin 1) (Fin 1) (Fin (m + 1)) := Matrix.of fun _ _ ↦ Pb i₂ j₂
  have hLA : walkAltSum Pa
      ((c6k2FlexBoxWalk p.1 p.2).ofBoxProdLeft.map (c6HomOfSimple6 γA hγA)) =
      walkAltSum Pa' (c6k2FlexBoxWalk p.1 p.2).ofBoxProdLeft :=
    walkAltSum_map_sideHom fL fR (c6HomOfSimple6 γA hγA) (fun _ ↦ rfl) (fun _ ↦ rfl) Pa _
  have hLA0 : walkAltSum Pa ((c6FwdPath 0 6).map (c6HomOfSimple6 γA hγA)) =
      walkAltSum Pa' (c6FwdPath 0 6) :=
    walkAltSum_map_sideHom fL fR (c6HomOfSimple6 γA hγA) (fun _ ↦ rfl) (fun _ ↦ rfl) Pa _
  have hRB : walkAltSum Pb
      ((c6k2FlexBoxWalk p.1 p.2).ofBoxProdRight.map (k2HomOfEdge i₂ j₂ hij)) =
      walkAltSum Pb' (c6k2FlexBoxWalk p.1 p.2).ofBoxProdRight :=
    walkAltSum_map_sideHom (fun _ ↦ i₂) (fun _ ↦ j₂) (k2HomOfEdge i₂ j₂ hij)
      (fun _ ↦ rfl) (fun _ ↦ rfl) Pb _
  have hL_eq : walkAltSum Pa' (c6k2FlexBoxWalk p.1 p.2).ofBoxProdLeft =
      walkAltSum Pa' (c6FwdPath 0 6) := by
    rw [c6k2FlexBoxWalk_ofBoxProdLeft_eq, walkAltSum_append, walkAltSum_append, walkAltSum_append,
      walkAltSum_nil, walkAltSum_nil, zero_add, add_zero, walkAltSum_copy,
      ← walkAltSum_c6FwdPath_add, show (p.1.val + 1) + (5 - p.1.val) = 6 by omega,
      walkAltSum_c6FwdPath_start_eq_zero]
  have hR_eq : walkAltSum Pb' (c6k2FlexBoxWalk p.1 p.2).ofBoxProdRight = 0 := by
    have h0 := c6k2FlexBoxWalk_altSum_eq_six p.1 p.2 Pa' Pb'
    rw [walkAltSum_ofBoxWalk] at h0
    have hL' : walkAltSum Pa' (c6k2FlexBoxWalk p.1 p.2).ofBoxProdLeft =
        walkAltSum Pa' (c6FwdPath p.2 6) := by
      rw [c6k2FlexBoxWalk_ofBoxProdLeft_eq, walkAltSum_append, walkAltSum_append,
        walkAltSum_append, walkAltSum_nil, walkAltSum_nil, zero_add, add_zero, walkAltSum_copy,
        ← walkAltSum_c6FwdPath_add, show (p.1.val + 1) + (5 - p.1.val) = 6 by omega]
    linarith
  rw [hLA, hLA0, hRB, hL_eq, hR_eq, add_zero]

/-- Predicate asserting that an unoriented simple cycle `γ` in `tannerGraph H` (for general
index types `ι₁, ι₂`) admits a cycle-walk representative with 2D modular alternating sum `s`
under partitioning `P`. -/
def SimpleCycle.HasAltSum2DModGen {ι₁ ι₂ : Type*} {m₁ m₂ : ℕ}
    {H : Matrix ι₁ ι₂ (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix ι₁ ι₂ (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (s : ZMod L₁ × ZMod L₂) : Prop :=
  ∃ (u : ι₁ ⊕ ι₂) (c : (tannerGraph H).Walk u u) (hc : c.IsCycle),
    SimpleGraph.SimpleCycle.ofWalk c hc = γ ∧ walkAltSum2DMod L₁ L₂ P c = s

theorem SimpleCycle.hasAltSum2DModGen_iff {ι₁ ι₂ : Type*} {m₁ m₂ : ℕ}
    {H : Matrix ι₁ ι₂ (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix ι₁ ι₂ (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (s : ZMod L₁ × ZMod L₂) :
    SimpleCycle.HasAltSum2DModGen L₁ L₂ P γ s ↔
      ∃ (u : ι₁ ⊕ ι₂) (c : (tannerGraph H).Walk u u) (hc : c.IsCycle),
        SimpleGraph.SimpleCycle.ofWalk c hc = γ ∧ walkAltSum2DMod L₁ L₂ P c = s := Iff.rfl

theorem hasAltSum2DModGen_of_ofWalk {ι₁ ι₂ : Type*} {m₁ m₂ : ℕ}
    {H : Matrix ι₁ ι₂ (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix ι₁ ι₂ (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u : ι₁ ⊕ ι₂} (c : (tannerGraph H).Walk u u) (hc : c.IsCycle) :
    SimpleCycle.HasAltSum2DModGen L₁ L₂ P (SimpleGraph.SimpleCycle.ofWalk c hc)
      (walkAltSum2DMod L₁ L₂ P c) :=
  ⟨u, c, hc, rfl, rfl⟩

theorem hasAltSum2DModGen_unique {ι₁ ι₂ : Type*}
    {m₁ m₂ : ℕ} {H : Matrix ι₁ ι₂ (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix ι₁ ι₂ (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {γ : SimpleGraph.SimpleCycle (tannerGraph H)} {s₁ s₂ : ZMod L₁ × ZMod L₂}
    (h₁ : SimpleCycle.HasAltSum2DModGen L₁ L₂ P γ s₁)
    (h₂ : SimpleCycle.HasAltSum2DModGen L₁ L₂ P γ s₂) :
    s₂ = s₁ ∨ s₂ = -s₁ := by
  classical
  rcases h₁ with ⟨u₁, c₁, hc₁, rfl, rfl⟩
  rcases h₂ with ⟨u₂, c₂, hc₂, heq, rfl⟩
  obtain ⟨_, hc2 | hc2⟩ :=
    (SimpleGraph.SimpleCycle.ofWalk_eq_ofWalk_iff c₁ hc₁ c₂ hc₂).mp heq.symm
  · left; rw [hc2]; simp [walkAltSum2DMod_def]
  · right; rw [hc2]; ext <;> simp [walkAltSum2DMod_def]

theorem hgp62LiftMap_hasAltSum2DMod_iff {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    SimpleCycle.HasAltSum2DModGen L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B)
        (hgp62LiftMap γA hγA i₂ j₂ hij p)) (0, 0) ↔
    SimpleCycle.HasAltSum2DMod L₁ L₂ Pa γA (0, 0) := by
  let φ := boxProdHom (c6HomOfSimple6 γA hγA) (k2HomOfEdge i₂ j₂ hij)
  let hφ := boxProdHom_injective
    (c6HomOfSimple6_injective γA hγA) (k2HomOfEdge_injective i₂ j₂ hij)
  let W := ofBoxWalk ((c6k2FlexBoxWalk p.1 p.2).map φ)
  have hW : W.IsCycle := ofBoxWalk_isCycle ((c6k2FlexBoxWalk_isCycle p.1 p.2).map hφ)
  have hW_cyc : SimpleGraph.SimpleCycle.ofWalk W hW =
      simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B)
        (hgp62LiftMap γA hγA i₂ j₂ hij p) := by
    rw [hgp62LiftMap, c6k2FlexSimple_def, simpleCycleMap_ofWalk, simpleCycleMap_ofWalk]
    rfl
  let wA := (c6FwdPath 0 6).map (c6HomOfSimple6 γA hγA)
  have hwA : wA.IsCycle := c6FwdPath_six_isCycle.map (c6HomOfSimple6_injective γA hγA)
  have hwA_cyc : SimpleGraph.SimpleCycle.ofWalk wA hwA = γA := by
    rw [← simpleCycleMap_ofWalk (c6HomOfSimple6 γA hγA) (c6HomOfSimple6_injective γA hγA)
      (c6FwdPath 0 6) c6FwdPath_six_isCycle, c6HomOfSimple6_edges]
  have hsum : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W =
      walkAltSum2DMod L₁ L₂ Pa wA := by
    ext
    · simp only [walkAltSum2DMod_def, hgpPartition2D_map_fst]
      rw [c6k2FlexBoxWalk_lift_altSum (Pa.map Prod.fst) (Pb.map Prod.fst) γA hγA i₂ j₂ hij p]
    · simp only [walkAltSum2DMod_def, hgpPartition2D_map_snd]
      rw [c6k2FlexBoxWalk_lift_altSum (Pa.map Prod.snd) (Pb.map Prod.snd) γA hγA i₂ j₂ hij p]
  constructor
  · intro h
    rw [← hW_cyc] at h
    rcases hasAltSum2DModGen_unique L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (hasAltSum2DModGen_of_ofWalk L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W hW) h with
      h0 | h0
    · have hW0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W = (0, 0) := h0.symm
      rw [hsum] at hW0
      rw [← hwA_cyc, ← hW0]
      exact SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ Pa wA hwA
    · have hW0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W = (0, 0) :=
        neg_eq_zero.mp h0.symm
      rw [hsum] at hW0
      rw [← hwA_cyc, ← hW0]
      exact SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ Pa wA hwA
  · intro h
    rw [← hwA_cyc] at h
    rcases SimpleCycle.hasAltSum2DMod_unique L₁ L₂ Pa
      (SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ Pa wA hwA) h with h0 | h0
    · have hwA0 : walkAltSum2DMod L₁ L₂ Pa wA = (0, 0) := h0.symm
      rw [← hsum] at hwA0
      rw [← hW_cyc, ← hwA0]
      exact hasAltSum2DModGen_of_ofWalk L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W hW
    · have hwA0 : walkAltSum2DMod L₁ L₂ Pa wA = (0, 0) := neg_eq_zero.mp h0.symm
      rw [← hsum] at hwA0
      rw [← hW_cyc, ← hwA0]
      exact hasAltSum2DModGen_of_ofWalk L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W hW

theorem hgp62LiftMap_isFlexible {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
    (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6) :
    ∃ (m : ℕ) (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
      (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
      (u : (Fin n₂ × Fin r₁ ⊕ Fin r₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₁ ⊕ Fin r₂ × Fin r₁))
      (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) (hW : W.IsCycle),
      SimpleGraph.SimpleCycle.ofWalk W hW =
        simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
          (hgpTannerIsoBoxProd_symm_injective A B)
          (hgp62LiftMap γA hγA i₂ j₂ hij p) ∧
      walkAltSum (hgpPartition m Pa' Pb') W ≠ 0 := by
  let φ := boxProdHom (c6HomOfSimple6 γA hγA) (k2HomOfEdge i₂ j₂ hij)
  let hφ := boxProdHom_injective
    (c6HomOfSimple6_injective γA hγA) (k2HomOfEdge_injective i₂ j₂ hij)
  let W := ofBoxWalk ((c6k2FlexBoxWalk p.1 p.2).map φ)
  have hW : W.IsCycle := ofBoxWalk_isCycle ((c6k2FlexBoxWalk_isCycle p.1 p.2).map hφ)
  have hW_cyc : SimpleGraph.SimpleCycle.ofWalk W hW =
      simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B)
        (hgp62LiftMap γA hγA i₂ j₂ hij p) := by
    rw [hgp62LiftMap, c6k2FlexSimple_def, simpleCycleMap_ofWalk, simpleCycleMap_ofWalk]
    rfl
  let wA := (c6FwdPath 0 6).map (c6HomOfSimple6 γA hγA)
  have hwA : wA.IsCycle := c6FwdPath_six_isCycle.map (c6HomOfSimple6_injective γA hγA)
  obtain ⟨e, he⟩ := walkSignedEdgeCount_ne_zero_of_isCycle hwA
  let Pa' : Matrix (Fin r₁) (Fin n₁) (Fin 2) :=
    Matrix.of fun i j ↦ if (i, j) = e then (1 : Fin 2) else 0
  refine ⟨1, Pa', 0, _, W, hW, hW_cyc, ?_⟩
  rw [c6k2FlexBoxWalk_lift_altSum Pa' 0 γA hγA i₂ j₂ hij p, walkAltSum_eq_sum_signedEdgeCount,
    Finset.sum_eq_single e]
  · have hval : ((Pa' e.1 e.2).val : ℤ) = 1 := by simp [Pa']
    rw [hval, mul_one]
    exact he
  · intro q _ hqe
    simp [Pa', hqe]
  · intro hm; exact absurd (Finset.mem_univ e) hm

theorem hgp62LiftMap_inj {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {γA γA' : SimpleGraph.SimpleCycle (tannerGraph A)}
    (hγA : γA.length = 6) (hγA' : γA'.length = 6)
    {i₂ i₂' : Fin r₂} {j₂ j₂' : Fin n₂} (hij : B i₂ j₂ = 1) (hij' : B i₂' j₂' = 1)
    {p p' : Fin 5 × Fin 6}
    (heq : hgp62LiftMap γA hγA i₂ j₂ hij p = hgp62LiftMap γA' hγA' i₂' j₂' hij' p') :
    γA = γA' ∧ i₂ = i₂' ∧ j₂ = j₂' ∧ p = p' := by
  have hL : γA = γA' := by
    apply SimpleGraph.SimpleCycle.ext
    rw [← hgp62LiftMap_boxLeftEdges γA hγA i₂ j₂ hij p,
      ← hgp62LiftMap_boxLeftEdges γA' hγA' i₂' j₂' hij' p', heq]
  subst hL
  have hR : s(Sum.inl i₂, Sum.inr j₂) = s(Sum.inl i₂', Sum.inr j₂') := by
    have hset : ({s(Sum.inl i₂, Sum.inr j₂)} : Finset (Sym2 (Fin r₂ ⊕ Fin n₂))) =
        {s(Sum.inl i₂', Sum.inr j₂')} := by
      rw [← hgp62LiftMap_boxRightEdges γA hγA i₂ j₂ hij p,
        ← hgp62LiftMap_boxRightEdges γA hγA' i₂' j₂' hij' p', heq]
    exact Finset.singleton_injective hset
  rw [Sym2.eq_iff] at hR
  have hij_eq : i₂ = i₂' ∧ j₂ = j₂' := by
    rcases hR with ⟨hi, hj⟩ | ⟨habs, _⟩
    · exact ⟨Sum.inl.inj hi, Sum.inr.inj hj⟩
    · exact absurd habs (by simp)
  rcases hij_eq with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, ?_⟩
  have heq' : simpleCycleMap (boxProdHom (c6HomOfSimple6 γA hγA) (k2HomOfEdge i₂ j₂ hij))
      (boxProdHom_injective (c6HomOfSimple6_injective γA hγA) (k2HomOfEdge_injective i₂ j₂ hij))
      (c6k2FlexSimple p.1 p.2) =
    simpleCycleMap (boxProdHom (c6HomOfSimple6 γA hγA) (k2HomOfEdge i₂ j₂ hij))
      (boxProdHom_injective (c6HomOfSimple6_injective γA hγA) (k2HomOfEdge_injective i₂ j₂ hij))
      (c6k2FlexSimple p'.1 p'.2) := heq
  exact c6k2FlexSimple_injective (simpleCycleMap_injective _ _ heq')

private theorem exists_edge_of_len2_tanner {r₂ n₂ : ℕ} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {u : Fin r₂ ⊕ Fin n₂} (w : (tannerGraph B).Walk u u) (hw : w.length = 2) :
    ∃ (i₂ : Fin r₂) (j₂ : Fin n₂), B i₂ j₂ = 1 ∧
      (∀ e ∈ w.edges, e = s(Sum.inl i₂, Sum.inr j₂)) ∧
      (∀ v ∈ w.support, v = Sum.inl i₂ ∨ v = Sum.inr j₂) := by
  rcases w with _ | ⟨h01, w1⟩; · simp at hw
  rcases w1 with _ | ⟨h10, w2⟩; · simp at hw
  cases w2 with
  | cons _ _ => simp at hw
  | nil =>
    rename_i v
    rcases u with i₂ | j₂ <;> rcases v with i' | j'
    · exact absurd h01 (tannerGraph_adj_inl_inl B i₂ i')
    · refine ⟨i₂, j', (tannerGraph_adj_inl_inr B i₂ j').mp h01, ?_, ?_⟩
      · intro e he
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rfl
        · exact Sym2.eq_swap
      · intro x hx
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> tauto
    · refine ⟨i', j₂, (tannerGraph_adj_inr_inl B j₂ i').mp h01, ?_, ?_⟩
      · intro e he
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact Sym2.eq_swap
        · rfl
      · intro x hx
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> tauto
    · exact absurd h01 (tannerGraph_adj_inr_inr B j₂ j')

private theorem exists_preimage_of_edges_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u : W} (w : H.Walk u u) (hw_pos : 0 < w.length)
    (he : ∀ e ∈ w.edges, ∃ a b : V, G.Adj a b ∧ s(f a, f b) = e) :
    ∃ x : V, f x = u := by
  cases w with
  | nil => simp at hw_pos
  | cons h rest =>
    rename_i v
    obtain ⟨a, b, _, hsym⟩ := he s(u, v) (by simp)
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩

private theorem exists_mem_edges_of_mem_support_pos {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {x : V}
    (hx : x ∈ w.support) (hpos : 0 < w.length) : ∃ e ∈ w.edges, x ∈ e := by
  induction w with
  | nil => simp at hpos
  | @cons u₀ z _ h rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨s(x, z), by simp, Sym2.mem_mk_left x z⟩
    · cases rest with
      | nil =>
        have hxz : x = z := by simpa using hx'
        subst hxz
        exact ⟨s(u₀, x), by simp, Sym2.mem_mk_right u₀ x⟩
      | cons h' rest' =>
        obtain ⟨e, he, hxe⟩ := ih hx' (by simp)
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

theorem hgp62LiftMap_surjective {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hno4A : ∀ δ ∈ tannerSimpleCycles A 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pa δ (0, 0))
    {γ : SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B))}
    (hγ8 : γ.length = 8) (hL6 : boxLeftLength γ = 6)
    (hzero : SimpleCycle.HasAltSum2DModGen L₁ L₂
      (hgpPartition2D m₁ m₂ Pa Pb)
      (simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B) γ) (0, 0))
    (hflex : ∃ (m : ℕ) (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
      (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
      (u : (Fin n₂ × Fin r₁ ⊕ Fin r₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₁ ⊕ Fin r₂ × Fin r₁))
      (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) (hW : W.IsCycle),
      SimpleGraph.SimpleCycle.ofWalk W hW =
        simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
          (hgpTannerIsoBoxProd_symm_injective A B) γ ∧
      walkAltSum (hgpPartition m Pa' Pb') W ≠ 0) :
    ∃ (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 6)
      (i₂ : Fin r₂) (j₂ : Fin n₂) (hij : B i₂ j₂ = 1) (p : Fin 5 × Fin 6),
      SimpleCycle.HasAltSum2DMod L₁ L₂ Pa γA (0, 0) ∧
      hgp62LiftMap γA hγA i₂ j₂ hij p = γ := by
  classical
  obtain ⟨q, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  have hlen_w : w.length = 8 := by simpa using hγ8
  have hwL6 : w.ofBoxProdLeft.length = 6 := by
    rw [boxLeftLength_ofWalk] at hL6; exact hL6
  have hwR2 : w.ofBoxProdRight.length = 2 := by
    have hsum := SimpleGraph.Walk.length_boxProd w
    omega
  have hbox_of : SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw) =
      simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B) (SimpleGraph.SimpleCycle.ofWalk w hw) := by
    rw [simpleCycleMap_ofWalk]; rfl
  rcases bipartite_closedWalk_length_six w.ofBoxProdLeft hwL6 with
    hwL | hzig | ⟨u', c, hc, hc4, heq⟩
  · let γA := SimpleGraph.SimpleCycle.ofWalk w.ofBoxProdLeft hwL
    have hγA : γA.length = 6 := by rw [SimpleGraph.SimpleCycle.length_ofWalk, hwL6]
    obtain ⟨i₂, j₂, hij, heR, hvR⟩ := exists_edge_of_len2_tanner w.ofBoxProdRight hwR2
    let φA := c6HomOfSimple6 γA hγA
    let hφA := c6HomOfSimple6_injective γA hγA
    let φB := k2HomOfEdge i₂ j₂ hij
    let hφB := k2HomOfEdge_injective i₂ j₂ hij
    let φ := boxProdHom φA φB
    let hφ := boxProdHom_injective hφA hφB
    have hγA_img : ∀ e₀ ∈ γA.edges,
        ∃ a b : Fin 3 ⊕ Fin 3, (tannerGraph ex12bBaseA).Adj a b ∧ s(φA a, φA b) = e₀ := by
      intro e₀ he₀
      rw [← c6HomOfSimple6_edges γA hγA, simpleCycleMap_edges, Finset.mem_map] at he₀
      rcases he₀ with ⟨e₁, he₁, rfl⟩
      rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he₁
      induction e₁ using Sym2.ind with
      | _ a b => exact ⟨a, b, (c6FwdPath 0 6).adj_of_mem_edges he₁, rfl⟩
    have hq1_img : ∃ a₀ : Fin 3 ⊕ Fin 3, φA a₀ = q.1 := by
      apply exists_preimage_of_edges_map φA w.ofBoxProdLeft (by omega)
      intro e₀ he₀
      apply hγA_img
      rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
      exact he₀
    have hq2_img : ∃ b₀ : Fin 1 ⊕ Fin 1, φB b₀ = q.2 := by
      rcases hvR q.2 (SimpleGraph.Walk.start_mem_support _) with h | h
      · exact ⟨k2Vertex 1, by simp [φB, k2HomOfEdge, h]⟩
      · exact ⟨k2Vertex 0, by simp [φB, k2HomOfEdge, h]⟩
    obtain ⟨a₀, ha₀⟩ := hq1_img
    obtain ⟨b₀, hb₀⟩ := hq2_img
    have hq_img : φ (a₀, b₀) = q := Prod.ext ha₀ hb₀
    have hw_edges_img : ∀ e ∈ (w.copy hq_img.symm hq_img.symm).edges,
        ∃ x y : (Fin 3 ⊕ Fin 3) × (Fin 1 ⊕ Fin 1),
          ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).Adj x y ∧ s(φ x, φ y) = e := by
      intro e he
      rw [SimpleGraph.Walk.edges_copy] at he
      induction e using Sym2.ind with
      | _ p₁ p₂ =>
        have hadj : ((tannerGraph A) □ (tannerGraph B)).Adj p₁ p₂ := w.adj_of_mem_edges he
        have hp₁ : p₁ ∈ w.support := w.fst_mem_support_of_mem_edges he
        have hm := mem_support_ofBoxProd_of_mem_support w hp₁
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hA, h2⟩ | ⟨hB, h1⟩
        · have heL : s(p₁.1, p₂.1) ∈ γA.edges := by
            rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
            have hmem_bl : s(p₁.1, p₂.1) ∈
                boxLeftEdges (SimpleGraph.SimpleCycle.ofWalk w hw) := by
              rw [mem_boxLeftEdges_iff]
              exact ⟨s(p₁, p₂), (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr he,
                Sym2.mk_isDiag_iff.mpr h2, rfl⟩
            rw [boxLeftEdges_ofWalk] at hmem_bl
            exact List.mem_toFinset.mp hmem_bl
          obtain ⟨a, b, hab, hsym⟩ := hγA_img s(p₁.1, p₂.1) heL
          have hb₂ : ∃ b₀ : Fin 1 ⊕ Fin 1, φB b₀ = p₁.2 := by
            rcases hvR p₁.2 hm.2 with h | h
            · exact ⟨k2Vertex 1, by simp [φB, k2HomOfEdge, h]⟩
            · exact ⟨k2Vertex 0, by simp [φB, k2HomOfEdge, h]⟩
          obtain ⟨b_v, hb_v⟩ := hb₂
          refine ⟨(a, b_v), (b, b_v), SimpleGraph.boxProd_adj_left.mpr hab, ?_⟩
          have hsym' : s(φA a, φA b) = s(p₁.1, p₂.1) := hsym
          rw [Sym2.eq_iff] at hsym'
          rcases hsym' with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · apply Sym2.eq_iff.mpr
            left
            refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
            · simp [φ, boxProdHom_apply, ha1]
            · simp [φ, boxProdHom_apply, hb_v]
            · simp [φ, boxProdHom_apply, hb1]
            · simp [φ, boxProdHom_apply, hb_v, h2]
          · apply Sym2.eq_iff.mpr
            right
            refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
            · simp [φ, boxProdHom_apply, ha1]
            · simp [φ, boxProdHom_apply, hb_v, h2]
            · simp [φ, boxProdHom_apply, hb1]
            · simp [φ, boxProdHom_apply, hb_v]
        · have heR : s(p₁.2, p₂.2) = s(Sum.inl i₂, Sum.inr j₂) := by
            apply heR
            have hmem_br : s(p₁.2, p₂.2) ∈
                boxRightEdges (SimpleGraph.SimpleCycle.ofWalk w hw) := by
              rw [mem_boxRightEdges_iff]
              exact ⟨s(p₁, p₂), (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr he,
                Sym2.mk_isDiag_iff.mpr h1, rfl⟩
            rw [boxRightEdges_ofWalk] at hmem_br
            exact List.mem_toFinset.mp hmem_br
          have ha₁ : ∃ a : Fin 3 ⊕ Fin 3, φA a = p₁.1 := by
            obtain ⟨e₀, he₀, hp₀⟩ :=
              exists_mem_edges_of_mem_support_pos w.ofBoxProdLeft hm.1 (by omega)
            have he₀' : e₀ ∈ γA.edges :=
              (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr he₀
            obtain ⟨a, b, _, hsym⟩ := hγA_img e₀ he₀'
            rw [← hsym, Sym2.mem_iff] at hp₀
            rcases hp₀ with h | h
            · exact ⟨a, h.symm⟩
            · exact ⟨b, h.symm⟩
          obtain ⟨a_v, ha_v⟩ := ha₁
          refine ⟨(a_v, k2Vertex 1), (a_v, k2Vertex 0),
            SimpleGraph.boxProd_adj_right.mpr (k2_step 1), ?_⟩
          rw [Sym2.eq_iff] at heR
          rcases heR with ⟨h21, h22⟩ | ⟨h21, h22⟩
          · apply Sym2.eq_iff.mpr
            left
            refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
            · simp [φ, boxProdHom_apply, ha_v]
            · simp [φ, φB, boxProdHom_apply, k2HomOfEdge, h21]
            · simp [φ, boxProdHom_apply, ha_v, h1]
            · simp [φ, φB, boxProdHom_apply, k2HomOfEdge, h22]
          · apply Sym2.eq_iff.mpr
            right
            refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
            · simp [φ, boxProdHom_apply, ha_v, h1]
            · simp [φ, φB, boxProdHom_apply, k2HomOfEdge, h22]
            · simp [φ, boxProdHom_apply, ha_v]
            · simp [φ, φB, boxProdHom_apply, k2HomOfEdge, h21]
    obtain ⟨w₁, hw₁, hpull⟩ := isCycle_pullback_of_hom φ hφ (w.copy hq_img.symm hq_img.symm)
      (by simpa using hw) hw_edges_img
    have hcopy :
        SimpleGraph.SimpleCycle.ofWalk (w.copy hq_img.symm hq_img.symm) (by simpa using hw) =
          SimpleGraph.SimpleCycle.ofWalk w hw := by
      ext e; simp [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
    rw [hcopy] at hpull
    let δ := SimpleGraph.SimpleCycle.ofWalk w₁ hw₁
    have hδ8 : δ.length = 8 := by
      have hlen_m := simpleCycleMap_length φ hφ δ
      rw [hpull] at hlen_m
      rw [← hlen_m, SimpleGraph.SimpleCycle.length_ofWalk, hlen_w]
    have hmem_c6k2 : δ ∈
        ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).allSimpleCycles.filter
          fun γ ↦ γ.length = 8 := by
      simp [SimpleGraph.mem_allSimpleCycles, hδ8]
    rw [c6k2_simple8Cycles_eq, Finset.mem_union] at hmem_c6k2
    rcases hmem_c6k2 with hrig | hflex_c6k2
    · exfalso
      rw [Finset.mem_image] at hrig
      rcases hrig with ⟨i, _, hi⟩
      have hi' : c6k2RigidSimple i = SimpleGraph.SimpleCycle.ofWalk w₁ hw₁ := hi
      let Wr := ofBoxWalk ((c6k2RigidBoxWalk i).map φ)
      have hWr : Wr.IsCycle := ofBoxWalk_isCycle ((c6k2RigidBoxWalk_isCycle i).map hφ)
      have hWr_cyc : SimpleGraph.SimpleCycle.ofWalk Wr hWr =
          simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
            (hgpTannerIsoBoxProd_symm_injective A B) (SimpleGraph.SimpleCycle.ofWalk w hw) := by
        rw [← hpull, ← hi', c6k2RigidSimple_def, simpleCycleMap_ofWalk, simpleCycleMap_ofWalk]
        rfl
      rcases hflex with ⟨m, Pa', Pb', u, W, hW, hW_cyc, hW_ne⟩
      have heq_cyc := hW_cyc.trans hWr_cyc.symm
      rcases walkAltSum_eq_or_neg_of_ofWalk_eq (hgpPartition m Pa' Pb') hWr hW heq_cyc.symm with
        hsum | hsum
      · apply hW_ne
        rw [hsum, walkAltSum_ofBoxWalk, ofBoxProdLeft_map_boxProdHom,
          ofBoxProdRight_map_boxProdHom]
        dsimp only [φ]
        simp only [boxProdHom_apply]
        let fL := Classical.choose (exists_c6HomData γA hγA)
        let fR := Classical.choose (Classical.choose_spec (exists_c6HomData γA hγA))
        have hLA := walkAltSum_map_sideHom fL fR (c6HomOfSimple6 γA hγA)
          (fun _ ↦ rfl) (fun _ ↦ rfl) Pa' (c6k2RigidBoxWalk i).ofBoxProdLeft
        have hRB := walkAltSum_map_sideHom (fun _ ↦ i₂) (fun _ ↦ j₂) (k2HomOfEdge i₂ j₂ hij)
          (fun _ ↦ rfl) (fun _ ↦ rfl) Pb' (c6k2RigidBoxWalk i).ofBoxProdRight
        rw [hLA, hRB, ← walkAltSum_ofBoxWalk, c6k2RigidBoxWalk_altSum_eq_zero]
      · apply hW_ne
        rw [hsum, walkAltSum_ofBoxWalk, ofBoxProdLeft_map_boxProdHom,
          ofBoxProdRight_map_boxProdHom]
        dsimp only [φ]
        simp only [boxProdHom_apply]
        let fL := Classical.choose (exists_c6HomData γA hγA)
        let fR := Classical.choose (Classical.choose_spec (exists_c6HomData γA hγA))
        have hLA := walkAltSum_map_sideHom fL fR (c6HomOfSimple6 γA hγA)
          (fun _ ↦ rfl) (fun _ ↦ rfl) Pa' (c6k2RigidBoxWalk i).ofBoxProdLeft
        have hRB := walkAltSum_map_sideHom (fun _ ↦ i₂) (fun _ ↦ j₂) (k2HomOfEdge i₂ j₂ hij)
          (fun _ ↦ rfl) (fun _ ↦ rfl) Pb' (c6k2RigidBoxWalk i).ofBoxProdRight
        rw [hLA, hRB, ← walkAltSum_ofBoxWalk, c6k2RigidBoxWalk_altSum_eq_zero, neg_zero]
    · rw [Finset.mem_image] at hflex_c6k2
      rcases hflex_c6k2 with ⟨p, _, hp⟩
      have hlift : hgp62LiftMap γA hγA i₂ j₂ hij p = SimpleGraph.SimpleCycle.ofWalk w hw := by
        rw [hgp62LiftMap, hp, hpull]
      refine ⟨γA, hγA, i₂, j₂, hij, p, ?_, hlift⟩
      rw [← hgp62LiftMap_hasAltSum2DMod_iff L₁ L₂ Pa Pb γA hγA i₂ j₂ hij p, hlift]
      exact hzero
  · exfalso
    rcases hflex with ⟨m, Pa', Pb', u, W, hW, hW_cyc, hW_ne⟩
    have hR0 : ∀ q : Fin r₂ × Fin n₂, walkSignedEdgeCount w.ofBoxProdRight q = 0 :=
      walkSignedEdgeCount_eq_zero_of_length_two w.ofBoxProdRight hwR2
    have hW0 : walkAltSum (hgpPartition m Pa' Pb') (ofBoxWalk w) = 0 := by
      rw [walkAltSum_ofBoxWalk, walkAltSum_eq_sum_signedEdgeCount,
        walkAltSum_eq_sum_signedEdgeCount]
      simp_rw [hzig, hR0]; simp
    have heq_cyc := hW_cyc.trans hbox_of.symm
    rcases walkAltSum_eq_or_neg_of_ofWalk_eq (hgpPartition m Pa' Pb')
      (ofBoxWalk_isCycle hw) hW heq_cyc.symm with hsum | hsum
    · exact hW_ne (by rw [hsum, hW0])
    · exact hW_ne (by rw [hsum, hW0, neg_zero])
  · exfalso
    let δ := SimpleGraph.SimpleCycle.ofWalk c hc
    have hδ_mem : δ ∈ tannerSimpleCycles A 2 := by
      rw [mem_tannerSimpleCycles_iff, SimpleGraph.SimpleCycle.length_ofWalk, hc4]
    apply hno4A δ hδ_mem
    rw [← hbox_of] at hzero
    rcases hasAltSum2DModGen_unique L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (hasAltSum2DModGen_of_ofWalk L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
        (ofBoxWalk w) (ofBoxWalk_isCycle hw)) hzero with h0 | h0
    · have hW0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) (ofBoxWalk w) = (0, 0) :=
        h0.symm
      have hR0 : ∀ q : Fin r₂ × Fin n₂, walkSignedEdgeCount w.ofBoxProdRight q = 0 :=
        walkSignedEdgeCount_eq_zero_of_length_two w.ofBoxProdRight hwR2
      have hsum : walkAltSum2DMod L₁ L₂ Pa c = (0, 0) := by
        ext
        · have h1 := congrArg Prod.fst hW0
          simp only [walkAltSum2DMod_def, hgpPartition2D_map_fst, walkAltSum_ofBoxWalk,
            walkAltSum_eq_sum_signedEdgeCount, hR0, heq] at h1
          simpa [walkAltSum2DMod_def, walkAltSum_eq_sum_signedEdgeCount] using h1
        · have h2 := congrArg Prod.snd hW0
          simp only [walkAltSum2DMod_def, hgpPartition2D_map_snd, walkAltSum_ofBoxWalk,
            walkAltSum_eq_sum_signedEdgeCount, hR0, heq] at h2
          simpa [walkAltSum2DMod_def, walkAltSum_eq_sum_signedEdgeCount] using h2
      rw [← hsum]
      exact SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ Pa c hc
    · have hW0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) (ofBoxWalk w) = (0, 0) :=
        neg_eq_zero.mp h0.symm
      have hR0 : ∀ q : Fin r₂ × Fin n₂, walkSignedEdgeCount w.ofBoxProdRight q = 0 :=
        walkSignedEdgeCount_eq_zero_of_length_two w.ofBoxProdRight hwR2
      have hsum : walkAltSum2DMod L₁ L₂ Pa c = (0, 0) := by
        ext
        · have h1 := congrArg Prod.fst hW0
          simp only [walkAltSum2DMod_def, hgpPartition2D_map_fst, walkAltSum_ofBoxWalk,
            walkAltSum_eq_sum_signedEdgeCount, hR0, heq] at h1
          simpa [walkAltSum2DMod_def, walkAltSum_eq_sum_signedEdgeCount] using h1
        · have h2 := congrArg Prod.snd hW0
          simp only [walkAltSum2DMod_def, hgpPartition2D_map_snd, walkAltSum_ofBoxWalk,
            walkAltSum_eq_sum_signedEdgeCount, hR0, heq] at h2
          simpa [walkAltSum2DMod_def, walkAltSum_eq_sum_signedEdgeCount] using h2
      rw [← hsum]
      exact SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ Pa c hc

/-- Exact count of zero-modular-sum flexible `(6, 2)` simple 8-cycles in
`(tannerGraph A) □ (tannerGraph B)` under the no-zero-4-cycle condition on `A`. -/
theorem hgp62Lift_card {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hno4A : ∀ δ ∈ tannerSimpleCycles A 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pa δ (0, 0)) :
    let toHGP := simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
      (hgpTannerIsoBoxProd_symm_injective A B)
    let target := @Finset.filter _ (fun γ ↦
      γ.length = 8 ∧ boxLeftLength γ = 6 ∧
      SimpleCycle.HasAltSum2DModGen L₁ L₂
        (hgpPartition2D m₁ m₂ Pa Pb) (toHGP γ) (0, 0) ∧
      ∃ (m : ℕ) (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
        (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
        (u : (Fin n₂ × Fin r₁ ⊕ Fin r₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₁ ⊕ Fin r₂ × Fin r₁))
        (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) (hW : W.IsCycle),
        SimpleGraph.SimpleCycle.ofWalk W hW = toHGP γ ∧
        walkAltSum (hgpPartition m Pa' Pb') W ≠ 0) (Classical.decPred _)
      ((tannerGraph A) □ (tannerGraph B)).allSimpleCycles
    target.card = 30 * numSimpleCyclesAltSum L₁ L₂ Pa A 3 (0, 0) * numEdges B := by
  classical
  intro toHGP target
  let sA := (tannerSimpleCycles A 3).filter fun γA ↦
    SimpleCycle.HasAltSum2DMod L₁ L₂ Pa γA (0, 0)
  let eB := Finset.univ.filter fun q : Fin r₂ × Fin n₂ ↦ B q.1 q.2 = 1
  let sP : Finset (Fin 5 × Fin 6) := Finset.univ
  have hsA_card : sA.card = numSimpleCyclesAltSum L₁ L₂ Pa A 3 (0, 0) := by
    rw [numSimpleCyclesAltSum_def]
    congr 1
    ext γA
    simp only [sA, Finset.mem_filter, and_congr_right_iff]
    intro _
    exact SimpleCycle.hasAltSum2DMod_zero_iff_canonAltSum2DMod L₁ L₂ Pa γA
  have heB_card : eB.card = numEdges B := by rw [numEdges_def]
  let S := (sA ×ˢ eB) ×ˢ sP
  have hS_card : S.card = 30 * numSimpleCyclesAltSum L₁ L₂ Pa A 3 (0, 0) * numEdges B := by
    rw [Finset.card_product, Finset.card_product, hsA_card, heB_card, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [← hS_card]
  refine (Finset.card_bij
    (fun (x : (SimpleGraph.SimpleCycle (tannerGraph A) × (Fin r₂ × Fin n₂)) × (Fin 5 × Fin 6))
        (hx : x ∈ S) ↦
      have hx1 := Finset.mem_product.mp hx
      have hx11 := Finset.mem_product.mp hx1.1
      have hγA : x.1.1.length = 6 := by
        have hm := (Finset.mem_filter.mp hx11.1).1
        rw [mem_tannerSimpleCycles_iff] at hm
        exact hm
      have hij : B x.1.2.1 x.1.2.2 = 1 := (Finset.mem_filter.mp hx11.2).2
      hgp62LiftMap x.1.1 hγA x.1.2.1 x.1.2.2 hij x.2)
    ?_ ?_ ?_).symm
  · intro x hx
    dsimp only
    have hx1 := Finset.mem_product.mp hx
    have hx11 := Finset.mem_product.mp hx1.1
    have hγA : x.1.1.length = 6 := by
      have hm := (Finset.mem_filter.mp hx11.1).1
      rw [mem_tannerSimpleCycles_iff] at hm
      exact hm
    have hγA_0 : SimpleCycle.HasAltSum2DMod L₁ L₂ Pa x.1.1 (0, 0) :=
      (Finset.mem_filter.mp hx11.1).2
    have hij : B x.1.2.1 x.1.2.2 = 1 := (Finset.mem_filter.mp hx11.2).2
    simp only [target, Finset.mem_filter, SimpleGraph.mem_allSimpleCycles, true_and]
    refine ⟨hgp62LiftMap_length _ _ _ _ _ _, hgp62LiftMap_boxLeftLength _ _ _ _ _ _,
      (hgp62LiftMap_hasAltSum2DMod_iff L₁ L₂ Pa Pb x.1.1 hγA x.1.2.1 x.1.2.2 hij x.2).mpr hγA_0,
      hgp62LiftMap_isFlexible x.1.1 hγA x.1.2.1 x.1.2.2 hij x.2⟩
  · intro x hx y hy heq
    dsimp only at heq
    rcases hgp62LiftMap_inj _ _ _ _ heq with ⟨h1, h2, h3, h4⟩
    ext <;> simp [h1, h2, h3, h4]
  · intro γ hγ
    simp only [target, Finset.mem_filter, SimpleGraph.mem_allSimpleCycles, true_and] at hγ
    obtain ⟨γA, hγA, i₂, j₂, hij, p, hγA_0, rfl⟩ :=
      hgp62LiftMap_surjective L₁ L₂ Pa Pb hno4A hγ.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2
    refine ⟨((γA, (i₂, j₂)), p), ?_, rfl⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
    · exact Finset.mem_filter.mpr ⟨(mem_tannerSimpleCycles_iff A 3 γA).mpr hγA, hγA_0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩

end HGP62Lift

end Papers.arxiv_2305_00137
