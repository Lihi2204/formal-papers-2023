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

public import Papers.arxiv_2305_00137.FlexibleCyclesC4C4Classify
public import Papers.arxiv_2305_00137.FlexibleCyclesHGP62

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# `(4, 4)` Flexible 8-Cycle Lifting in Arbitrary HGP Codes

Lifting of the `248 = 2 × 124` flexible `(4, 4)` simple 8-cycles of `C₄ □ C₄` to
`(tannerGraph A) □ (tannerGraph B)` for arbitrary binary base matrices `A, B`:

1. Canonical graph embedding `c4HomOfSimple4` from `C₄ = tannerGraph ex12aBase` onto any simple
   4-cycle `γ` of `tannerGraph H`, preserving bipartite parity and canonical 2D modular alternating
   sum `SimpleCycle.canonAltSum2DMod`.
2. `hgp44LiftMap` lifting `(γA, γB, sgn, y₀, c)` to simple 8-cycles with `boxLeftLength = 4` and
   `boxRightLength = 4`, preserving 2D modular zero alternating sum, flexibility, and injectivity.
3. Exhaustiveness (`hgp44LiftMap_surjective`) and exact cardinality `hgp44Lift_card` under the
   no-zero-4-cycle assumptions on `A` and `B`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00137

section HGP44Lift

/-- Two representative cycle walks of the same unoriented simple cycle have equal or opposite
`walkAltSum`. -/
theorem walkAltSum_eq_or_neg_of_ofWalk_eq {ι₁ ι₂ : Type*} {m : ℕ}
    {H : Matrix ι₁ ι₂ (ZMod 2)} (P : Matrix ι₁ ι₂ (Fin (m + 1)))
    {u₁ u₂ : ι₁ ⊕ ι₂} {W₁ : (tannerGraph H).Walk u₁ u₁} {W₂ : (tannerGraph H).Walk u₂ u₂}
    (hW₁ : W₁.IsCycle) (hW₂ : W₂.IsCycle)
    (heq : SimpleGraph.SimpleCycle.ofWalk W₁ hW₁ = SimpleGraph.SimpleCycle.ofWalk W₂ hW₂) :
    walkAltSum P W₂ = walkAltSum P W₁ ∨ walkAltSum P W₂ = -walkAltSum P W₁ := by
  classical
  obtain ⟨_, h | h⟩ := (SimpleGraph.SimpleCycle.ofWalk_eq_ofWalk_iff W₁ hW₁ W₂ hW₂).mp heq
  · left; rw [h, walkAltSum_rotate]
  · right; rw [h, walkAltSum_reverse, walkAltSum_rotate]

private theorem exists_vn_walk_of_canonWalk {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    ∃ (j : Fin n) (w : (tannerGraph H).Walk (Sum.inr j) (Sum.inr j)) (hw : w.IsCycle),
      SimpleGraph.SimpleCycle.ofWalk w hw = γ ∧
      w.length = γ.length ∧
      ∀ {m : ℕ} (P : Matrix (Fin r) (Fin n) (Fin (m + 1))),
        walkAltSum P w = walkAltSum P (SimpleCycle.canonWalk γ) := by
  classical
  let u := SimpleCycle.canonStart γ
  let c0 := SimpleCycle.canonWalk γ
  have hc0 := SimpleCycle.canonWalk_isCycle γ
  cases h0 : u with
  | inr j =>
    have isCycle_copy : ∀ {a b : Fin r ⊕ Fin n} (ha : a = b) (w : (tannerGraph H).Walk a a),
        w.IsCycle → (w.copy ha ha).IsCycle := fun ha ↦ by cases ha; exact fun _ hw ↦ hw
    have hc := isCycle_copy h0 c0 hc0
    exact ⟨j, c0.copy h0 h0, hc,
      (SimpleGraph.SimpleCycle.ext (Finset.ext fun e ↦ by simp) :
        SimpleGraph.SimpleCycle.ofWalk (c0.copy h0 h0) hc =
          SimpleGraph.SimpleCycle.ofWalk c0 hc0).trans (SimpleCycle.ofWalk_canonWalk γ),
      by rw [SimpleGraph.Walk.length_copy, SimpleCycle.canonWalk_length],
      fun P ↦ walkAltSum_copy P c0 h0 h0⟩
  | inl i =>
    rcases hc0_eq : c0 with _ | ⟨h, q⟩
    · exact absurd hc0_eq hc0.ne_nil
    · rename_i x
      have hx_mem : x ∈ c0.support := by rw [hc0_eq]; simp
      have h' : (tannerGraph H).Adj (Sum.inl i) x := h0 ▸ h
      cases hx : x with
      | inl i' => exact absurd (hx ▸ h') (tannerGraph_adj_inl_inl H i i')
      | inr j =>
        have hx_mem' : Sum.inr j ∈ c0.support := hx ▸ hx_mem
        exact ⟨j, c0.rotate (Sum.inr j) hx_mem', hc0.rotate hx_mem',
          by rw [SimpleGraph.SimpleCycle.ofWalk_rotate c0 hc0 hx_mem',
            SimpleCycle.ofWalk_canonWalk],
          by rw [SimpleGraph.Walk.length_rotate, SimpleCycle.canonWalk_length],
          fun P ↦ walkAltSum_rotate P c0 hx_mem'⟩

private theorem exists_c4HomData {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (hγ : γ.length = 4) :
    ∃ (fL : Fin 2 → Fin r) (fR : Fin 2 → Fin n),
      Function.Injective fL ∧ Function.Injective fR ∧
      H (fL 0) (fR 0) = 1 ∧ H (fL 0) (fR 1) = 1 ∧
      H (fL 1) (fR 1) = 1 ∧ H (fL 1) (fR 0) = 1 ∧
      (∀ e, e ∈ γ.edges ↔
        e ∈ ({s(Sum.inr (fR 0), Sum.inl (fL 0)), s(Sum.inl (fL 0), Sum.inr (fR 1)),
              s(Sum.inr (fR 1), Sum.inl (fL 1)), s(Sum.inl (fL 1), Sum.inr (fR 0))} :
            Finset (Sym2 (Fin r ⊕ Fin n)))) ∧
      (∀ {m : ℕ} (P : Matrix (Fin r) (Fin n) (Fin (m + 1))),
        walkAltSum (Matrix.of fun i j ↦ P (fL i) (fR j)) (c4FwdPath 0 4) =
          walkAltSum P (SimpleCycle.canonWalk γ)) := by
  obtain ⟨j₀, w, hw, hγw, hlenw, halt⟩ := exists_vn_walk_of_canonWalk γ
  have hlen : w.length = 4 := hlenw.trans hγ
  rcases w with _ | ⟨h01, w1⟩; · simp at hlen
  rcases w1 with _ | ⟨h12, w2⟩; · simp at hlen
  rcases w2 with _ | ⟨h23, w3⟩; · simp at hlen
  rcases w3 with _ | ⟨h30, w4⟩; · simp at hlen
  cases w4 with
  | cons _ _ => simp at hlen
  | nil =>
    rename_i v₁ v₂ v₃
    rcases v₁ with i₀ | k₁
    · rcases v₂ with k₂ | j₁
      · exact absurd h12 (tannerGraph_adj_inl_inl H i₀ k₂)
      · rcases v₃ with i₁ | k₃
        · have hnd : ([Sum.inl i₀, Sum.inr j₁, Sum.inl i₁, Sum.inr j₀] :
              List (Fin r ⊕ Fin n)).Nodup := hw.support_nodup
          simp only [List.nodup_cons, List.mem_cons, not_or, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, not_false_eq_true, true_and, List.not_mem_nil, or_false] at hnd
          let fL : Fin 2 → Fin r := ![i₀, i₁]
          let fR : Fin 2 → Fin n := ![j₀, j₁]
          refine ⟨fL, fR, ?_, ?_,
            (tannerGraph_adj_inr_inl H j₀ i₀).mp h01, (tannerGraph_adj_inl_inr H i₀ j₁).mp h12,
            (tannerGraph_adj_inr_inl H j₁ i₁).mp h23, (tannerGraph_adj_inl_inr H i₁ j₀).mp h30,
            ?_, ?_⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [fL] at hab <;> simp_all
          · intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [fR] at hab <;> simp_all
          · intro e; rw [← hγw, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
            simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
              List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
              Finset.mem_singleton]
            rfl
          · intro m P; rw [← halt P]
            have hQ : (Matrix.of fun i j ↦ P (fL i) (fR j)) =
                ex12aPart (P i₀ j₀) (P i₁ j₀) (P i₀ j₁) (P i₁ j₁) := by
              ext i j; fin_cases i <;> fin_cases j <;> rfl
            rw [hQ, walkAltSum_c4FwdPath_four]
            simp only [walkAltSum_cons, walkAltSum_nil, tannerEdgeWeight_inr_inl,
              tannerEdgeWeight_inl_inr]
            ring
        · exact absurd h23 (tannerGraph_adj_inr_inr H j₁ k₃)
    · exact absurd h01 (tannerGraph_adj_inr_inr H j₀ k₁)

/-- Canonical `C₄` embedding `tannerGraph ex12aBase →g tannerGraph H` onto a simple 4-cycle `γ`,
preserving bipartite parity and canonical alternating sum. -/
noncomputable def c4HomOfSimple4 {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (hγ : γ.length = 4) :
    tannerGraph ex12aBase →g tannerGraph H where
  toFun := Sum.map (Classical.choose (exists_c4HomData γ hγ))
    (Classical.choose (Classical.choose_spec (exists_c4HomData γ hγ)))
  map_rel' {u v} huv := by
    have hsp := Classical.choose_spec (Classical.choose_spec (exists_c4HomData γ hγ))
    rcases u with a | a <;> rcases v with b | b
    · exact absurd huv (tannerGraph_adj_inl_inl _ a b)
    · fin_cases a <;> fin_cases b <;> exact (tannerGraph_adj_inl_inr H _ _).mpr (by tauto)
    · fin_cases a <;> fin_cases b <;> exact (tannerGraph_adj_inr_inl H _ _).mpr (by tauto)
    · exact absurd huv (tannerGraph_adj_inr_inr _ a b)

/-- `c4HomOfSimple4 γ hγ` is injective. -/
theorem c4HomOfSimple4_injective {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (hγ : γ.length = 4) :
    Function.Injective (c4HomOfSimple4 γ hγ) := by
  have hsp := Classical.choose_spec (Classical.choose_spec (exists_c4HomData γ hγ))
  intro u v h
  rcases u with a | a <;> rcases v with b | b
  · exact congrArg Sum.inl (hsp.1 (Sum.inl.inj h))
  · exact absurd h (by simp [c4HomOfSimple4])
  · exact absurd h (by simp [c4HomOfSimple4])
  · exact congrArg Sum.inr (hsp.2.1 (Sum.inr.inj h))

/-- Mapping the canonical `C₄` cycle along `c4HomOfSimple4 γ hγ` recovers `γ`. -/
theorem c4HomOfSimple4_edges {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (hγ : γ.length = 4) :
    simpleCycleMap (c4HomOfSimple4 γ hγ) (c4HomOfSimple4_injective γ hγ)
      (SimpleGraph.SimpleCycle.ofWalk (c4FwdPath 0 4) c4FwdPath_four_isCycle) = γ := by
  let fL := Classical.choose (exists_c4HomData γ hγ)
  let fR := Classical.choose (Classical.choose_spec (exists_c4HomData γ hγ))
  have hsp := Classical.choose_spec (Classical.choose_spec (exists_c4HomData γ hγ))
  have he0 : Sym2.map (c4HomOfSimple4 γ hγ)
      s(c4Vertex ((0 : Fin 4) + Fin.ofNat 4 0), c4Vertex ((0 : Fin 4) + Fin.ofNat 4 0 + 1)) =
      s(Sum.inr (fR 0), Sum.inl (fL 0)) := by
    rw [show (0 : Fin 4) + Fin.ofNat 4 0 = 0 by decide, c4Vertex_0,
      show (0 : Fin 4) + 1 = 1 by decide, c4Vertex_1]; rfl
  have he1 : Sym2.map (c4HomOfSimple4 γ hγ)
      s(c4Vertex ((0 : Fin 4) + Fin.ofNat 4 1), c4Vertex ((0 : Fin 4) + Fin.ofNat 4 1 + 1)) =
      s(Sum.inl (fL 0), Sum.inr (fR 1)) := by
    rw [show (0 : Fin 4) + Fin.ofNat 4 1 = 1 by decide, c4Vertex_1,
      show (1 : Fin 4) + 1 = 2 by decide, c4Vertex_2]; rfl
  have he2 : Sym2.map (c4HomOfSimple4 γ hγ)
      s(c4Vertex ((0 : Fin 4) + Fin.ofNat 4 2), c4Vertex ((0 : Fin 4) + Fin.ofNat 4 2 + 1)) =
      s(Sum.inr (fR 1), Sum.inl (fL 1)) := by
    rw [show (0 : Fin 4) + Fin.ofNat 4 2 = 2 by decide, c4Vertex_2,
      show (2 : Fin 4) + 1 = 3 by decide, c4Vertex_3]; rfl
  have he3 : Sym2.map (c4HomOfSimple4 γ hγ)
      s(c4Vertex ((0 : Fin 4) + Fin.ofNat 4 3), c4Vertex ((0 : Fin 4) + Fin.ofNat 4 3 + 1)) =
      s(Sum.inl (fL 1), Sum.inr (fR 0)) := by
    rw [show (0 : Fin 4) + Fin.ofNat 4 3 = 3 by decide, c4Vertex_3,
      show (3 : Fin 4) + 1 = 0 by decide, c4Vertex_0]; rfl
  ext e
  rw [simpleCycleMap_ofWalk, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hsp.2.2.2.2.2.2.1]
  simp only [SimpleGraph.Walk.edges_map, List.mem_map, mem_edges_c4FwdPath_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e₀, ⟨t, ht, rfl⟩, rfl⟩
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl he0
    · exact Or.inr (Or.inl he1)
    · exact Or.inr (Or.inr (Or.inl he2))
    · exact Or.inr (Or.inr (Or.inr he3))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, ⟨0, by decide, rfl⟩, he0⟩
    · exact ⟨_, ⟨1, by decide, rfl⟩, he1⟩
    · exact ⟨_, ⟨2, by decide, rfl⟩, he2⟩
    · exact ⟨_, ⟨3, by decide, rfl⟩, he3⟩

private theorem walkAltSum_c4HomOfSimple4 {r n m : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (hγ : γ.length = 4) :
    walkAltSum P ((c4FwdPath 0 4).map (c4HomOfSimple4 γ hγ)) =
      walkAltSum P (SimpleCycle.canonWalk γ) := by
  let fL := Classical.choose (exists_c4HomData γ hγ)
  let fR := Classical.choose (Classical.choose_spec (exists_c4HomData γ hγ))
  have hsp := Classical.choose_spec (Classical.choose_spec (exists_c4HomData γ hγ))
  rw [walkAltSum_map_sideHom fL fR (c4HomOfSimple4 γ hγ) (fun _ ↦ rfl) (fun _ ↦ rfl) P]
  exact hsp.2.2.2.2.2.2.2 P

/-- Lifting of the `248` flexible `(4, 4)` simple 8-cycles in `C₄ □ C₄` into
`(tannerGraph A) □ (tannerGraph B)` for simple 4-cycles `γA` in `A` and `γB` in `B`. -/
noncomputable def hgp44LiftMap {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B)) :=
  simpleCycleMap (boxProdHom (c4HomOfSimple4 γA hγA) (c4HomOfSimple4 γB hγB))
    (boxProdHom_injective (c4HomOfSimple4_injective γA hγA) (c4HomOfSimple4_injective γB hγB))
    (c4c4FlexSimple sgn y₀ c)

/-- Every lifted `(4, 4)` simple cycle has length `8`. -/
@[simp]
theorem hgp44LiftMap_length {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    (hgp44LiftMap γA hγA γB hγB sgn y₀ c).length = 8 := by
  simp [hgp44LiftMap]

private theorem c4c4FlexSimple_boxLeftEdges (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    boxLeftEdges (c4c4FlexSimple sgn y₀ c) =
      (SimpleGraph.SimpleCycle.ofWalk (c4FwdPath 0 4) c4FwdPath_four_isCycle).edges := by
  classical
  rw [c4c4FlexSimple_def, boxLeftEdges_ofWalk, c4c4FlexBoxWalk_ofBoxProdLeft_eq,
    SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset, SimpleGraph.Walk.edges_copy]

private theorem mem_edges_c4DirPath_four_iff (sgn : Bool) (y₀ : Fin 4)
    (e : Sym2 (Fin 2 ⊕ Fin 2)) :
    e ∈ (c4DirPath sgn y₀ 4).edges ↔ e ∈ (c4FwdPath 0 4).edges := by
  rw [mem_edges_c4DirPath_iff, mem_edges_c4FwdPath_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    set a : Fin 4 := y₀ + Fin.ofNat 4 t * c4Step sgn
    cases sgn
    · refine ⟨(a - 1).val, (a - 1).isLt, ?_⟩
      have ha : (0 : Fin 4) + Fin.ofNat 4 (a - 1).val = a - 1 := by
        rw [zero_add]; exact Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (a - 1).isLt])
      have ha1 : (a - 1) + 1 = a := by abel
      have ha3 : a + c4Step false = a - 1 := by rw [c4Step_false]; abel
      rw [ha, ha1, ha3, Sym2.eq_swap]
    · refine ⟨a.val, a.isLt, ?_⟩
      have ha : (0 : Fin 4) + Fin.ofNat 4 a.val = a := by
        rw [zero_add]; exact Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt a.isLt])
      rw [ha, c4Step_true]
  · rintro ⟨t, ht, rfl⟩
    let a : Fin 4 := (0 : Fin 4) + Fin.ofNat 4 t
    cases sgn
    · refine ⟨(y₀ - (a + 1)).val, (y₀ - (a + 1)).isLt, ?_⟩
      have hfin : Fin.ofNat 4 (y₀ - (a + 1)).val = y₀ - (a + 1) :=
        Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (y₀ - (a + 1)).isLt])
      have hfin3 : ∀ x y : Fin 4, x + (x - (y + 1)) * 3 = y + 1 := by decide
      have hadd3 : ∀ y : Fin 4, (y + 1) + 3 = y := by decide
      rw [hfin, c4Step_false, hfin3 y₀ a, hadd3 a, Sym2.eq_swap]
    · refine ⟨(a - y₀).val, (a - y₀).isLt, ?_⟩
      have hfin : Fin.ofNat 4 (a - y₀).val = a - y₀ :=
        Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (a - y₀).isLt])
      have hadd : y₀ + Fin.ofNat 4 (a - y₀).val * c4Step true = a := by
        rw [hfin, c4Step_true, mul_one]; abel
      rw [hadd, c4Step_true]

private theorem mem_edges_c4DirPath_add (sgn : Bool) (x : Fin 4) (L₁ L₂ : ℕ)
    (e : Sym2 (Fin 2 ⊕ Fin 2)) :
    e ∈ (c4DirPath sgn x L₁).edges ∨
      e ∈ (c4DirPath sgn (x + Fin.ofNat 4 L₁ * c4Step sgn) L₂).edges ↔
      e ∈ (c4DirPath sgn x (L₁ + L₂)).edges := by
  simp only [mem_edges_c4DirPath_iff]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t, Nat.lt_add_right L₂ ht, rfl⟩
    · refine ⟨L₁ + t, by omega, ?_⟩
      rw [fin4_ofNat_add, add_mul, add_assoc]
  · rintro ⟨t, ht, rfl⟩
    by_cases hlt : t < L₁
    · exact Or.inl ⟨t, hlt, rfl⟩
    · refine Or.inr ⟨t - L₁, by omega, ?_⟩
      have hsum : x + Fin.ofNat 4 t * c4Step sgn =
          (x + Fin.ofNat 4 L₁ * c4Step sgn) + Fin.ofNat 4 (t - L₁) * c4Step sgn := by
        rw [add_assoc, ← add_mul, ← fin4_ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
      rw [hsum]

private theorem c4c4FlexSimple_boxRightEdges (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    boxRightEdges (c4c4FlexSimple sgn y₀ c) =
      (SimpleGraph.SimpleCycle.ofWalk (c4FwdPath 0 4) c4FwdPath_four_isCycle).edges := by
  classical
  rw [c4c4FlexSimple_def, boxRightEdges_ofWalk, c4c4FlexBoxWalk_ofBoxProdRight_eq,
    SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset]
  ext e
  simp only [List.mem_toFinset, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append,
    List.mem_append]
  have hsum := c4Comp31_sum_four c
  rw [mem_edges_c4DirPath_add, mem_edges_c4DirPath_add, mem_edges_c4DirPath_add,
    show c.1 0 + (c.1 1 + (c.1 2 + c.1 3)) = 4 by omega, mem_edges_c4DirPath_four_iff]

/-- Left projected edge set of `hgp44LiftMap` equals `γA.edges`. -/
theorem hgp44LiftMap_boxLeftEdges {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    boxLeftEdges (hgp44LiftMap γA hγA γB hγB sgn y₀ c) = γA.edges := by
  rw [hgp44LiftMap, boxLeftEdges_map_boxProdHom _ _ (c4HomOfSimple4_injective γA hγA)
    (c4HomOfSimple4_injective γB hγB), c4c4FlexSimple_boxLeftEdges]
  have he := congrArg SimpleGraph.SimpleCycle.edges (c4HomOfSimple4_edges γA hγA)
  rw [simpleCycleMap_edges, Finset.map_eq_image] at he
  exact he

/-- Right projected edge set of `hgp44LiftMap` equals `γB.edges`. -/
theorem hgp44LiftMap_boxRightEdges {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    boxRightEdges (hgp44LiftMap γA hγA γB hγB sgn y₀ c) = γB.edges := by
  rw [hgp44LiftMap, boxRightEdges_map_boxProdHom _ _ (c4HomOfSimple4_injective γA hγA)
    (c4HomOfSimple4_injective γB hγB), c4c4FlexSimple_boxRightEdges]
  have he := congrArg SimpleGraph.SimpleCycle.edges (c4HomOfSimple4_edges γB hγB)
  rw [simpleCycleMap_edges, Finset.map_eq_image] at he
  exact he

/-- Left box-product factor length of `hgp44LiftMap` is `4`. -/
theorem hgp44LiftMap_boxLeftLength {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    boxLeftLength (hgp44LiftMap γA hγA γB hγB sgn y₀ c) = 4 := by
  classical
  rw [hgp44LiftMap, c4c4FlexSimple_def, simpleCycleMap_ofWalk, boxLeftLength_ofWalk,
    ofBoxProdLeft_map_boxProdHom]
  simp [boxProdHom_apply, c4c4FlexBoxWalk_ofBoxProdLeft_eq]

/-- Right box-product factor length of `hgp44LiftMap` is `4`. -/
theorem hgp44LiftMap_boxRightLength {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    boxRightLength (hgp44LiftMap γA hγA γB hγB sgn y₀ c) = 4 := by
  have hsum := boxLeftLength_add_boxRightLength (hgp44LiftMap γA hγA γB hγB sgn y₀ c)
  rw [hgp44LiftMap_boxLeftLength, hgp44LiftMap_length] at hsum
  omega

private theorem c4c4FlexBoxWalk_lift_altSum {r₁ n₁ r₂ n₂ m : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    let φ := boxProdHom (c4HomOfSimple4 γA hγA) (c4HomOfSimple4 γB hγB)
    walkAltSum (hgpPartition m Pa Pb) (ofBoxWalk ((c4c4FlexBoxWalk sgn y₀ c).map φ)) =
      walkAltSum Pa (SimpleCycle.canonWalk γA) +
        (if sgn then walkAltSum Pb (SimpleCycle.canonWalk γB)
         else -walkAltSum Pb (SimpleCycle.canonWalk γB)) := by
  intro φ
  rw [walkAltSum_ofBoxWalk, ofBoxProdLeft_map_boxProdHom, ofBoxProdRight_map_boxProdHom]
  dsimp only [φ]; simp only [boxProdHom_apply]
  let fLA := Classical.choose (exists_c4HomData γA hγA)
  let fRA := Classical.choose (Classical.choose_spec (exists_c4HomData γA hγA))
  let fLB := Classical.choose (exists_c4HomData γB hγB)
  let fRB := Classical.choose (Classical.choose_spec (exists_c4HomData γB hγB))
  let Pa' : Matrix (Fin 2) (Fin 2) (Fin (m + 1)) := Matrix.of fun i j ↦ Pa (fLA i) (fRA j)
  let Pb' : Matrix (Fin 2) (Fin 2) (Fin (m + 1)) := Matrix.of fun i j ↦ Pb (fLB i) (fRB j)
  have hLA := walkAltSum_map_sideHom fLA fRA (c4HomOfSimple4 γA hγA)
    (fun _ ↦ rfl) (fun _ ↦ rfl) Pa (c4c4FlexBoxWalk sgn y₀ c).ofBoxProdLeft
  have hRB := walkAltSum_map_sideHom fLB fRB (c4HomOfSimple4 γB hγB)
    (fun _ ↦ rfl) (fun _ ↦ rfl) Pb (c4c4FlexBoxWalk sgn y₀ c).ofBoxProdRight
  have hLA0 : walkAltSum Pa' (c4FwdPath 0 4) = walkAltSum Pa (SimpleCycle.canonWalk γA) :=
    (walkAltSum_map_sideHom fLA fRA (c4HomOfSimple4 γA hγA)
      (fun _ ↦ rfl) (fun _ ↦ rfl) Pa _).symm.trans (walkAltSum_c4HomOfSimple4 Pa γA hγA)
  have hRB0 : walkAltSum Pb' (c4FwdPath 0 4) = walkAltSum Pb (SimpleCycle.canonWalk γB) :=
    (walkAltSum_map_sideHom fLB fRB (c4HomOfSimple4 γB hγB)
      (fun _ ↦ rfl) (fun _ ↦ rfl) Pb _).symm.trans (walkAltSum_c4HomOfSimple4 Pb γB hγB)
  have hloc := c4c4FlexBoxWalk_altSum sgn y₀ c Pa' Pb'
  rw [walkAltSum_ofBoxWalk] at hloc
  rw [hLA, hRB, hloc, hLA0, hRB0]

/-- Zero 2D modular alternating-sum equivalence for `hgp44LiftMap`. -/
theorem hgp44LiftMap_hasAltSum2DMod_iff {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    SimpleCycle.HasAltSum2DModGen L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B)
        (hgp44LiftMap γA hγA γB hγB sgn y₀ c)) (0, 0) ↔
    (if sgn then
      SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA + SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB = 0
     else
      SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA - SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB = 0) := by
  let φ := boxProdHom (c4HomOfSimple4 γA hγA) (c4HomOfSimple4 γB hγB)
  let hφ := boxProdHom_injective
    (c4HomOfSimple4_injective γA hγA) (c4HomOfSimple4_injective γB hγB)
  let W := ofBoxWalk ((c4c4FlexBoxWalk sgn y₀ c).map φ)
  have hW : W.IsCycle := ofBoxWalk_isCycle ((c4c4FlexBoxWalk_isCycle sgn y₀ c).map hφ)
  have hW_cyc : SimpleGraph.SimpleCycle.ofWalk W hW =
      simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B)
        (hgp44LiftMap γA hγA γB hγB sgn y₀ c) := by
    rw [hgp44LiftMap, c4c4FlexSimple_def, simpleCycleMap_ofWalk, simpleCycleMap_ofWalk]; rfl
  have hsum : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W =
      if sgn then
        SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA + SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB
      else
        SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA - SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB := by
    cases sgn <;>
    · ext <;> simp only [walkAltSum2DMod_def, hgpPartition2D_map_fst, hgpPartition2D_map_snd,
        SimpleCycle.canonAltSum2DMod_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Bool.false_eq_true, ↓reduceIte]
      · rw [c4c4FlexBoxWalk_lift_altSum (Pa.map Prod.fst) (Pb.map Prod.fst) γA hγA γB hγB _ y₀ c]
        simp [sub_eq_add_neg]
      · rw [c4c4FlexBoxWalk_lift_altSum (Pa.map Prod.snd) (Pb.map Prod.snd) γA hγA γB hγB _ y₀ c]
        simp [sub_eq_add_neg]
  rw [← hW_cyc]
  constructor
  · intro h
    rcases hasAltSum2DModGen_unique L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (hasAltSum2DModGen_of_ofWalk L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W hW) h with
      h0 | h0
    · have hW0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W = (0, 0) := h0.symm
      rw [hsum] at hW0; cases sgn <;> exact hW0.trans Prod.zero_eq_mk.symm
    · have hW0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W = (0, 0) :=
        neg_eq_zero.mp h0.symm
      rw [hsum] at hW0; cases sgn <;> exact hW0.trans Prod.zero_eq_mk.symm
  · intro h
    have hW0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W = (0, 0) := by
      rw [hsum]; cases sgn <;> exact h.trans Prod.zero_eq_mk
    rw [← hW0]
    exact hasAltSum2DModGen_of_ofWalk L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W hW

/-- Every lifted `(4, 4)` simple 8-cycle is flexible. -/
theorem hgp44LiftMap_isFlexible {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
    (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
    (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    ∃ (m : ℕ) (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
      (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
      (u : (Fin n₂ × Fin r₁ ⊕ Fin r₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₁ ⊕ Fin r₂ × Fin r₁))
      (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) (hW : W.IsCycle),
      SimpleGraph.SimpleCycle.ofWalk W hW =
        simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
          (hgpTannerIsoBoxProd_symm_injective A B)
          (hgp44LiftMap γA hγA γB hγB sgn y₀ c) ∧
      walkAltSum (hgpPartition m Pa' Pb') W ≠ 0 := by
  let φ := boxProdHom (c4HomOfSimple4 γA hγA) (c4HomOfSimple4 γB hγB)
  let hφ := boxProdHom_injective (c4HomOfSimple4_injective γA hγA)
    (c4HomOfSimple4_injective γB hγB)
  let W := ofBoxWalk ((c4c4FlexBoxWalk sgn y₀ c).map φ)
  have hW : W.IsCycle := ofBoxWalk_isCycle ((c4c4FlexBoxWalk_isCycle sgn y₀ c).map hφ)
  have hW_cyc : SimpleGraph.SimpleCycle.ofWalk W hW =
    simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
      (hgpTannerIsoBoxProd_symm_injective A B) (hgp44LiftMap γA hγA γB hγB sgn y₀ c) := by
    rw [hgp44LiftMap, c4c4FlexSimple_def, simpleCycleMap_ofWalk, simpleCycleMap_ofWalk]; rfl
  obtain ⟨e, he⟩ := walkSignedEdgeCount_ne_zero_of_isCycle (SimpleCycle.canonWalk_isCycle γA)
  let Pa' : Matrix (Fin r₁) (Fin n₁) (Fin 2) := Matrix.of fun i j ↦ if (i, j) = e then 1 else 0
  have h0 : walkAltSum (0 : Matrix (Fin r₂) (Fin n₂) (Fin 2)) (SimpleCycle.canonWalk γB) = 0 := by
    rw [walkAltSum_eq_sum_signedEdgeCount]; simp
  refine ⟨1, Pa', 0, _, W, hW, hW_cyc, ?_⟩
  rw [c4c4FlexBoxWalk_lift_altSum Pa' 0 γA hγA γB hγB sgn y₀ c, h0]
  have hzero : (if sgn then (0 : ℤ) else -0) = 0 := by cases sgn <;> simp
  rw [hzero, add_zero, walkAltSum_eq_sum_signedEdgeCount, Finset.sum_eq_single e]
  · simp [Pa', he]
  · intro q _ hqe; simp [Pa', hqe]
  · exact fun hm ↦ absurd (Finset.mem_univ e) hm

/-- Injectivity of `hgp44LiftMap` in `(γA, γB, sgn, y₀, c)`. -/
theorem hgp44LiftMap_inj {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {γA γA' : SimpleGraph.SimpleCycle (tannerGraph A)} (hγA : γA.length = 4) (hγA' : γA'.length = 4)
    {γB γB' : SimpleGraph.SimpleCycle (tannerGraph B)} (hγB : γB.length = 4) (hγB' : γB'.length = 4)
    {sgn sgn' : Bool} {y₀ y₀' : Fin 4} {c c' : C4Comp31}
    (heq : hgp44LiftMap γA hγA γB hγB sgn y₀ c =
      hgp44LiftMap γA' hγA' γB' hγB' sgn' y₀' c') :
    γA = γA' ∧ γB = γB' ∧ sgn = sgn' ∧ y₀ = y₀' ∧ c = c' := by
  have hL : γA = γA' := SimpleGraph.SimpleCycle.ext (by
    rw [← hgp44LiftMap_boxLeftEdges γA hγA γB hγB sgn y₀ c,
      ← hgp44LiftMap_boxLeftEdges γA' hγA' γB' hγB' sgn' y₀' c', heq])
  have hR : γB = γB' := SimpleGraph.SimpleCycle.ext (by
    rw [← hgp44LiftMap_boxRightEdges γA hγA γB hγB sgn y₀ c,
      ← hgp44LiftMap_boxRightEdges γA' hγA' γB' hγB' sgn' y₀' c', heq])
  subst hL; subst hR
  obtain ⟨h1, h2⟩ := Prod.mk.inj (c4c4FlexSimple_injective (a₁ := (sgn, y₀, c))
    (a₂ := (sgn', y₀', c')) (simpleCycleMap_injective _ _ heq))
  exact ⟨rfl, rfl, h1, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩

private theorem exists_preimage_of_edges_map_hgp44 {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) {u : W} (w : H.Walk u u) (hw_pos : 0 < w.length)
    (he : ∀ e ∈ w.edges, ∃ a b : V, G.Adj a b ∧ s(f a, f b) = e) :
    ∃ x : V, f x = u := by
  cases w with
  | nil => simp at hw_pos
  | cons h rest =>
    rename_i v
    obtain ⟨a, b, _, hsym⟩ := he s(u, v) (by simp)
    rw [Sym2.eq_iff] at hsym
    exact hsym.elim (fun p ↦ ⟨a, p.1⟩) (fun p ↦ ⟨b, p.2⟩)

private theorem exists_mem_edges_of_mem_support_pos_hgp44 {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {x : V} (hx : x ∈ w.support) (hpos : 0 < w.length) :
    ∃ e ∈ w.edges, x ∈ e := by
  induction w with
  | nil => simp at hpos
  | @cons u₀ z _ h rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨s(x, z), by simp, Sym2.mem_mk_left x z⟩
    · cases rest with
      | nil =>
        have hxz : x = z := by simpa using hx'
        subst hxz; exact ⟨s(u₀, x), by simp, Sym2.mem_mk_right u₀ x⟩
      | cons _ _ =>
        obtain ⟨e, he, hxe⟩ := ih hx' (by simp)
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

private theorem isCycle_of_map_isCycle_hgp44 {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) {u : V} (w : G.Walk u u) (hlen : 3 ≤ w.length)
    (hm : (w.map f).IsCycle) : w.IsCycle :=
  isCycle_of_three_le_length_nodup w hlen (List.Nodup.of_map f
    (by rw [List.map_tail, ← SimpleGraph.Walk.support_map]; exact hm.support_nodup))

private theorem ofBoxProdLeft_copy {V W : Type*} [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] {p p' : V × W} (w : (G □ H).Walk p p) (hp : p = p') :
    (w.copy hp hp).ofBoxProdLeft =
      w.ofBoxProdLeft.copy (congrArg Prod.fst hp) (congrArg Prod.fst hp) := by subst hp; rfl

private theorem ofBoxProdRight_copy {V W : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel H.Adj] {p p' : V × W} (w : (G □ H).Walk p p) (hp : p = p') :
    (w.copy hp hp).ofBoxProdRight =
      w.ofBoxProdRight.copy (congrArg Prod.snd hp) (congrArg Prod.snd hp) := by subst hp; rfl

private theorem hasAltSum2DMod_factor_of_walk_eq {r n r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {q : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)}
    (w : ((tannerGraph A) □ (tannerGraph B)).Walk q q) (hw : w.IsCycle)
    {u : Fin r ⊕ Fin n} (wH : (tannerGraph H).Walk u u) (hwH : wH.IsCycle)
    (hsum_eq : walkAltSum2DMod L₁ L₂ P wH =
      walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) (ofBoxWalk w))
    (hzero : SimpleCycle.HasAltSum2DModGen L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw)) (0, 0)) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ P (SimpleGraph.SimpleCycle.ofWalk wH hwH) (0, 0) := by
  rcases hasAltSum2DModGen_unique L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
    (hasAltSum2DModGen_of_ofWalk L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (ofBoxWalk w) (ofBoxWalk_isCycle hw)) hzero with h0 | h0
  · rw [← hsum_eq.trans h0.symm]; exact SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ P wH hwH
  · have hW0 : walkAltSum2DMod L₁ L₂ P wH = (0, 0) := hsum_eq.trans (neg_eq_zero.mp h0.symm)
    rw [← hW0]; exact SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ P wH hwH

/-- Zero 2D modular alternating sum on a box-product cycle passes to `ofBoxProdLeft` when
the right projection has zero signed edge counts. -/
theorem hasAltSum2DMod_left_of_right_zero {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {q : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)}
    (w : ((tannerGraph A) □ (tannerGraph B)).Walk q q) (hw : w.IsCycle)
    (hwL : w.ofBoxProdLeft.IsCycle) (hzR : ∀ p : Fin r₂ × Fin n₂,
      walkSignedEdgeCount w.ofBoxProdRight p = 0)
    (hzero : SimpleCycle.HasAltSum2DModGen L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw)) (0, 0)) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ Pa (SimpleGraph.SimpleCycle.ofWalk w.ofBoxProdLeft hwL)
      (0, 0) :=
  hasAltSum2DMod_factor_of_walk_eq L₁ L₂ Pa Pa Pb w hw w.ofBoxProdLeft hwL (by
    ext <;> simp [walkAltSum2DMod_def, hgpPartition2D_map_fst, hgpPartition2D_map_snd,
      walkAltSum_ofBoxWalk, walkAltSum_eq_sum_signedEdgeCount, hzR]) hzero

/-- Zero 2D modular alternating sum on a box-product cycle passes to `ofBoxProdRight` when
the left projection has zero signed edge counts. -/
theorem hasAltSum2DMod_right_of_left_zero {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {q : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)}
    (w : ((tannerGraph A) □ (tannerGraph B)).Walk q q) (hw : w.IsCycle)
    (hwR : w.ofBoxProdRight.IsCycle) (hzL : ∀ p : Fin r₁ × Fin n₁,
      walkSignedEdgeCount w.ofBoxProdLeft p = 0)
    (hzero : SimpleCycle.HasAltSum2DModGen L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw)) (0, 0)) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ Pb (SimpleGraph.SimpleCycle.ofWalk w.ofBoxProdRight hwR)
      (0, 0) :=
  hasAltSum2DMod_factor_of_walk_eq L₁ L₂ Pb Pa Pb w hw w.ofBoxProdRight hwR (by
    ext <;> simp [walkAltSum2DMod_def, hgpPartition2D_map_fst, hgpPartition2D_map_snd,
      walkAltSum_ofBoxWalk, walkAltSum_eq_sum_signedEdgeCount, hzL]) hzero

private theorem c4HomOfSimple4_edges_img {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (hγ : γ.length = 4) :
    ∀ e₀ ∈ γ.edges, ∃ a b : Fin 2 ⊕ Fin 2, (tannerGraph ex12aBase).Adj a b ∧
      s(c4HomOfSimple4 γ hγ a, c4HomOfSimple4 γ hγ b) = e₀ := by
  intro e₀ he₀
  rw [← c4HomOfSimple4_edges γ hγ, simpleCycleMap_edges, Finset.mem_map] at he₀
  rcases he₀ with ⟨e₁, he₁, rfl⟩
  rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he₁
  induction e₁ using Sym2.ind with | _ a b => exact ⟨a, b, (c4FwdPath 0 4).adj_of_mem_edges he₁,
    rfl⟩

private theorem preimage_of_mem_support_c4 {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {γ : SimpleGraph.SimpleCycle (tannerGraph H)} (hγ : γ.length = 4)
    {u : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u u) (hw : w.IsCycle)
    (heq : SimpleGraph.SimpleCycle.ofWalk w hw = γ) (hpos : 0 < w.length)
    {x : Fin r ⊕ Fin n} (hx : x ∈ w.support) :
    ∃ a : Fin 2 ⊕ Fin 2, c4HomOfSimple4 γ hγ a = x := by
  obtain ⟨e₀, he₀, hx₀⟩ := exists_mem_edges_of_mem_support_pos_hgp44 w hx hpos
  obtain ⟨a, b, _, hsym⟩ := c4HomOfSimple4_edges_img γ hγ e₀
    (heq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr he₀)
  rw [← hsym, Sym2.mem_iff] at hx₀
  exact hx₀.elim (fun h ↦ ⟨a, h.symm⟩) (fun h ↦ ⟨b, h.symm⟩)

/-- Exhaustiveness of `hgp44LiftMap` for zero-sum flexible `(4, 4)` simple 8-cycles under the
no-zero-4-cycle assumptions on `A` and `B`. -/
theorem hgp44LiftMap_surjective {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hno4A : ∀ δ ∈ tannerSimpleCycles A 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pa δ (0, 0))
    (hno4B : ∀ δ ∈ tannerSimpleCycles B 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pb δ (0, 0))
    {γ : SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B))}
    (hγ8 : γ.length = 8) (hL4 : boxLeftLength γ = 4)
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
    ∃ (γA : SimpleGraph.SimpleCycle (tannerGraph A)) (hγA : γA.length = 4)
      (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (hγB : γB.length = 4)
      (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31),
      (if sgn then
        SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA + SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB = 0
       else
        SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA - SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB = 0) ∧
      hgp44LiftMap γA hγA γB hγB sgn y₀ c = γ := by
  classical
  obtain ⟨q, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  have hlen_w : w.length = 8 := by simpa using hγ8
  have hwL4 : w.ofBoxProdLeft.length = 4 := by rw [boxLeftLength_ofWalk] at hL4; exact hL4
  have hwR4 : w.ofBoxProdRight.length = 4 := by
    have hsum := SimpleGraph.Walk.length_boxProd w; omega
  have hbox_of : SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw) =
      simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B) (SimpleGraph.SimpleCycle.ofWalk w hw) := by
    rw [simpleCycleMap_ofWalk]; rfl
  rcases bipartite_closedWalk_length_four w.ofBoxProdLeft hwL4 with hwL | hzL <;>
    rcases bipartite_closedWalk_length_four w.ofBoxProdRight hwR4 with hwR | hzR
  · let γA := SimpleGraph.SimpleCycle.ofWalk w.ofBoxProdLeft hwL
    let γB := SimpleGraph.SimpleCycle.ofWalk w.ofBoxProdRight hwR
    have hγA : γA.length = 4 := by dsimp only [γA]; simpa using hwL4
    have hγB : γB.length = 4 := by dsimp only [γB]; simpa using hwR4
    let φA := c4HomOfSimple4 γA hγA
    let φB := c4HomOfSimple4 γB hγB
    let φ := boxProdHom φA φB
    let hφ := boxProdHom_injective (c4HomOfSimple4_injective γA hγA)
      (c4HomOfSimple4_injective γB hγB)
    obtain ⟨a₀, ha₀⟩ := exists_preimage_of_edges_map_hgp44 φA w.ofBoxProdLeft (by omega)
      (fun e₀ he₀ ↦ c4HomOfSimple4_edges_img γA hγA e₀
        ((SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr he₀))
    obtain ⟨b₀, hb₀⟩ := exists_preimage_of_edges_map_hgp44 φB w.ofBoxProdRight (by omega)
      (fun e₀ he₀ ↦ c4HomOfSimple4_edges_img γB hγB e₀
        ((SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr he₀))
    have hq_img : φ (a₀, b₀) = q := Prod.ext ha₀ hb₀
    have hw_edges_img : ∀ e ∈ (w.copy hq_img.symm hq_img.symm).edges,
        ∃ x y : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2),
          ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Adj x y ∧ s(φ x, φ y) = e := by
      intro e he; rw [SimpleGraph.Walk.edges_copy] at he
      induction e using Sym2.ind with
      | _ p₁ p₂ =>
        have hadj : ((tannerGraph A) □ (tannerGraph B)).Adj p₁ p₂ := w.adj_of_mem_edges he
        have hm := mem_support_ofBoxProd_of_mem_support w (w.fst_mem_support_of_mem_edges he)
        obtain ⟨a_v, ha_v⟩ := preimage_of_mem_support_c4 hγA w.ofBoxProdLeft hwL rfl (by omega) hm.1
        obtain ⟨b_v, hb_v⟩ :=
          preimage_of_mem_support_c4 hγB w.ofBoxProdRight hwR rfl (by omega) hm.2
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h1⟩
        · have heL : s(p₁.1, p₂.1) ∈ γA.edges := by
            dsimp only [γA]
            rw [SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset, ← boxLeftEdges_ofWalk w hw,
              mem_boxLeftEdges_iff]
            exact ⟨s(p₁, p₂), (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr he,
              Sym2.mk_isDiag_iff.mpr h2, rfl⟩
          obtain ⟨a, b, hab, hsym⟩ := c4HomOfSimple4_edges_img γA hγA s(p₁.1, p₂.1) heL
          refine ⟨(a, b_v), (b, b_v), SimpleGraph.boxProd_adj_left.mpr hab, ?_⟩
          rw [Sym2.eq_iff] at hsym ⊢
          exact hsym.elim (fun h ↦ Or.inl ⟨Prod.ext h.1 hb_v, Prod.ext h.2 (hb_v.trans h2)⟩)
            (fun h ↦ Or.inr ⟨Prod.ext h.1 (hb_v.trans h2), Prod.ext h.2 hb_v⟩)
        · have heR : s(p₁.2, p₂.2) ∈ γB.edges := by
            dsimp only [γB]
            rw [SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset, ← boxRightEdges_ofWalk w hw,
              mem_boxRightEdges_iff]
            exact ⟨s(p₁, p₂), (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr he,
              Sym2.mk_isDiag_iff.mpr h1, rfl⟩
          obtain ⟨a, b, hab, hsym⟩ := c4HomOfSimple4_edges_img γB hγB s(p₁.2, p₂.2) heR
          refine ⟨(a_v, a), (a_v, b), SimpleGraph.boxProd_adj_right.mpr hab, ?_⟩
          rw [Sym2.eq_iff] at hsym ⊢
          exact hsym.elim (fun h ↦ Or.inl ⟨Prod.ext ha_v h.1, Prod.ext (ha_v.trans h1) h.2⟩)
            (fun h ↦ Or.inr ⟨Prod.ext (ha_v.trans h1) h.1, Prod.ext ha_v h.2⟩)
    obtain ⟨w₁, hw₁_map⟩ := walk_pullback_of_hom φ hφ (w.copy hq_img.symm hq_img.symm) hw_edges_img
    have hw₁_len : w₁.length = w.length := by
      have hm := congrArg SimpleGraph.Walk.length hw₁_map
      simpa [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_copy] using hm
    have hw₁ : w₁.IsCycle := isCycle_of_map_isCycle_hgp44 φ w₁
      (hw₁_len.symm ▸ hw.three_le_length) (hw₁_map ▸ (by simpa using hw))
    have hw₁L : w₁.ofBoxProdLeft.IsCycle := by
      have hmL : (w₁.ofBoxProdLeft.map φA).IsCycle := by
        rw [← ofBoxProdLeft_map_boxProdHom φA φB w₁]; change ((w₁.map φ).ofBoxProdLeft).IsCycle
        rw [hw₁_map, ofBoxProdLeft_copy w hq_img.symm]; simpa using hwL
      exact isCycle_of_map_isCycle_hgp44 φA _
        (by simpa [SimpleGraph.Walk.length_map] using hmL.three_le_length) hmL
    have hw₁R : w₁.ofBoxProdRight.IsCycle := by
      have hmR : (w₁.ofBoxProdRight.map φB).IsCycle := by
        rw [← ofBoxProdRight_map_boxProdHom φA φB w₁]; change ((w₁.map φ).ofBoxProdRight).IsCycle
        rw [hw₁_map, ofBoxProdRight_copy w hq_img.symm]; simpa using hwR
      exact isCycle_of_map_isCycle_hgp44 φB _
        (by simpa [SimpleGraph.Walk.length_map] using hmR.three_le_length) hmR
    obtain ⟨sgn, y₀, c, hfl⟩ :=
      c4c4_exists_flex_of_both_isCycle w₁ hw₁ (hw₁_len.trans hlen_w) hw₁L hw₁R
    have hpull : simpleCycleMap φ hφ (SimpleGraph.SimpleCycle.ofWalk w₁ hw₁) =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
      rw [simpleCycleMap_ofWalk]; ext e; simp [hw₁_map]
    have hlift : hgp44LiftMap γA hγA γB hγB sgn y₀ c = SimpleGraph.SimpleCycle.ofWalk w hw := by
      rw [hgp44LiftMap, ← hfl, hpull]
    refine ⟨γA, hγA, γB, hγB, sgn, y₀, c, ?_, hlift⟩
    rw [← hgp44LiftMap_hasAltSum2DMod_iff L₁ L₂ Pa Pb γA hγA γB hγB sgn y₀ c, hlift]
    exact hzero
  · exfalso; rw [← hbox_of] at hzero
    exact hno4A _ ((mem_tannerSimpleCycles_iff A 2 _).mpr (by simpa using hwL4))
      (hasAltSum2DMod_left_of_right_zero L₁ L₂ Pa Pb w hw hwL hzR hzero)
  · exfalso; rw [← hbox_of] at hzero
    exact hno4B _ ((mem_tannerSimpleCycles_iff B 2 _).mpr (by simpa using hwR4))
      (hasAltSum2DMod_right_of_left_zero L₁ L₂ Pa Pb w hw hwR hzL hzero)
  · exfalso; rcases hflex with ⟨m, Pa', Pb', u, W, hW, hW_cyc, hW_ne⟩
    have hW0 : walkAltSum (hgpPartition m Pa' Pb') (ofBoxWalk w) = 0 := by
      rw [walkAltSum_ofBoxWalk, walkAltSum_eq_sum_signedEdgeCount,
        walkAltSum_eq_sum_signedEdgeCount]
      simp_rw [hzL, hzR]; simp
    rcases walkAltSum_eq_or_neg_of_ofWalk_eq (hgpPartition m Pa' Pb') (ofBoxWalk_isCycle hw) hW
      (hW_cyc.trans hbox_of.symm).symm with hsum | hsum
    · exact hW_ne (by rw [hsum, hW0])
    · exact hW_ne (by rw [hsum, hW0, neg_zero])

/-- Exact count of zero-modular-sum flexible `(4, 4)` simple 8-cycles in
`(tannerGraph A) □ (tannerGraph B)` under the no-zero-4-cycle conditions on `A` and `B`. -/
theorem hgp44Lift_card {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hno4A : ∀ δ ∈ tannerSimpleCycles A 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pa δ (0, 0))
    (hno4B : ∀ δ ∈ tannerSimpleCycles B 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pb δ (0, 0)) :
    let toHGP := simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
      (hgpTannerIsoBoxProd_symm_injective A B)
    let target := @Finset.filter _ (fun γ ↦
      γ.length = 8 ∧ boxLeftLength γ = 4 ∧
      SimpleCycle.HasAltSum2DModGen L₁ L₂
        (hgpPartition2D m₁ m₂ Pa Pb) (toHGP γ) (0, 0) ∧
      ∃ (m : ℕ) (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
        (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
        (u : (Fin n₂ × Fin r₁ ⊕ Fin r₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₁ ⊕ Fin r₂ × Fin r₁))
        (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) (hW : W.IsCycle),
        SimpleGraph.SimpleCycle.ofWalk W hW = toHGP γ ∧
        walkAltSum (hgpPartition m Pa' Pb') W ≠ 0) (Classical.decPred _)
      ((tannerGraph A) □ (tannerGraph B)).allSimpleCycles
    target.card = 124 * ∑ v : ZMod L₁ × ZMod L₂,
      numSimpleCyclesAltSum L₁ L₂ Pa A 2 v *
        (numSimpleCyclesAltSum L₁ L₂ Pb B 2 v + numSimpleCyclesAltSum L₁ L₂ Pb B 2 (-v)) := by
  classical
  intro toHGP target
  let cA := tannerSimpleCycles A 2
  let cB := tannerSimpleCycles B 2
  let sgnCond (γA : SimpleGraph.SimpleCycle (tannerGraph A))
      (γB : SimpleGraph.SimpleCycle (tannerGraph B)) (sgn : Bool) : Prop :=
    if sgn then
      SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA + SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB = 0
    else
      SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA - SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB = 0
  let S₀ := ((cA ×ˢ cB) ×ˢ (Finset.univ : Finset Bool)).filter
    fun x ↦ sgnCond x.1.1 x.1.2 x.2
  let S := S₀ ×ˢ (Finset.univ : Finset (Fin 4 × C4Comp31))
  have hsum_pair :
      (∑ v : ZMod L₁ × ZMod L₂, numSimpleCyclesAltSum L₁ L₂ Pa A 2 v *
        (numSimpleCyclesAltSum L₁ L₂ Pb B 2 v + numSimpleCyclesAltSum L₁ L₂ Pb B 2 (-v))) =
      S₀.card := by
    have hS₀ : S₀.card =
        ∑ γA ∈ cA, ∑ γB ∈ cB,
          ((if SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB =
              SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA then 1 else 0) +
           (if SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB =
              -SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA then 1 else 0)) := by
      simp only [S₀, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun γA _ ↦ Finset.sum_congr rfl fun γB _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
      congr 1
      · exact if_congr (by
          simp only [sgnCond, Bool.false_eq_true, ↓reduceIte, sub_eq_zero]
          exact eq_comm) rfl rfl
      · exact if_congr (by
          simp only [sgnCond, ↓reduceIte, add_eq_zero_iff_neg_eq]
          exact eq_comm) rfl rfl
    rw [hS₀]
    simp only [numSimpleCyclesAltSum_def, Finset.card_filter]
    trans (∑ v : ZMod L₁ × ZMod L₂, ∑ γA ∈ cA,
      if SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA = v then
        ∑ γB ∈ cB, ((if SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB = v then 1 else 0) +
          (if SimpleCycle.canonAltSum2DMod L₁ L₂ Pb γB = -v then 1 else 0))
      else 0)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γA _ ↦ ?_
      split_ifs
      · rw [one_mul, ← Finset.sum_add_distrib]
      · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γA _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (SimpleCycle.canonAltSum2DMod L₁ L₂ Pa γA)]
      simp only [Finset.mem_univ, ↓reduceIte]
  have hS_card : S.card = 124 * ∑ v : ZMod L₁ × ZMod L₂,
      numSimpleCyclesAltSum L₁ L₂ Pa A 2 v *
        (numSimpleCyclesAltSum L₁ L₂ Pb B 2 v + numSimpleCyclesAltSum L₁ L₂ Pb B 2 (-v)) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_c4Comp31,
      hsum_pair]
    ring
  rw [← hS_card]
  refine (Finset.card_bij
    (fun (x : ((SimpleGraph.SimpleCycle (tannerGraph A) ×
        SimpleGraph.SimpleCycle (tannerGraph B)) × Bool) × (Fin 4 × C4Comp31))
        (hx : x ∈ S) ↦
      have hx1 := Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1).1
      hgp44LiftMap x.1.1.1 ((mem_tannerSimpleCycles_iff A 2 x.1.1.1).mp hx1.1)
        x.1.1.2 ((mem_tannerSimpleCycles_iff B 2 x.1.1.2).mp hx1.2) x.1.2 x.2.1 x.2.2)
    ?_ ?_ ?_).symm
  · intro x hx; dsimp only
    have hxF := Finset.mem_filter.mp (Finset.mem_product.mp hx).1
    simp only [target, Finset.mem_filter, SimpleGraph.mem_allSimpleCycles, true_and]
    exact ⟨hgp44LiftMap_length _ _ _ _ _ _ _, hgp44LiftMap_boxLeftLength _ _ _ _ _ _ _,
      (hgp44LiftMap_hasAltSum2DMod_iff L₁ L₂ Pa Pb _ _ _ _ x.1.2 x.2.1 x.2.2).mpr hxF.2,
      hgp44LiftMap_isFlexible _ _ _ _ x.1.2 x.2.1 x.2.2⟩
  · intro x _ y _ heq; dsimp only at heq
    rcases hgp44LiftMap_inj _ _ _ _ heq with ⟨h1, h2, h3, h4, h5⟩
    ext <;> simp [h1, h2, h3, h4, h5]
  · intro γ hγ
    simp only [target, Finset.mem_filter, SimpleGraph.mem_allSimpleCycles, true_and] at hγ
    obtain ⟨γA, hγA, γB, hγB, sgn, y₀, c, hcond, rfl⟩ :=
      hgp44LiftMap_surjective L₁ L₂ Pa Pb hno4A hno4B hγ.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2
    exact ⟨(((γA, γB), sgn), (y₀, c)),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨(mem_tannerSimpleCycles_iff A 2 γA).mpr hγA,
          (mem_tannerSimpleCycles_iff B 2 γB).mpr hγB⟩, Finset.mem_univ sgn⟩, hcond⟩,
        Finset.mem_univ _⟩, rfl⟩

end HGP44Lift

end Papers.arxiv_2305_00137
