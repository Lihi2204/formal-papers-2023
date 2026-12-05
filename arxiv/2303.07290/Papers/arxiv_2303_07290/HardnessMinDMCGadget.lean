module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.HardnessTwoFixed
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 2a): Theorem 5.4 Gadget Digraph and Claim 5.5

Construction and structural cut decomposition of the Theorem 5.4 gadget digraph
`buildMin3DMCDigraph m h E0` (`main.tex:1165-1203`), proving **Claim 5.5**
(`claim_5_5_forced_EA_EB`), the `K_{h, h}` gadget bound (`hb_cut_ineq`), its `h = 1` boundary
counterexample (`hb_counterexample_h_eq_one`), and pure Finset submodularity of bipartite cuts
(`bipCutSize_union_add_inter`).

## Main definitions

* `min3EA`, `min3EB`, `min3Mid`, `min3AU`, `min3WB`, `min3HbA`, `min3HbB`, `min3HbMid`: arc blocks
  of the Theorem 5.4 gadget digraph.
* `buildMin3DMCDigraph`, `buildMin3DMC`: the gadget digraph `H(m, h, E0)` and `Min-3-DMC` instance.

## Main results

* `hb_cut_ineq`, `hb_counterexample_h_eq_one`: exact characterization of `H_b = K_{h, h}` minimum
  cuts for `h ≥ 2` and witness that `h = 1` admits a third middle minimum cut.
* `minCutSize_buildMin3DMCDigraph`: exact minimum cut value `m + 1 + h`.
* `claim_5_5_forced_EA_EB`: **Claim 5.5** (`main.tex:1203`).
-/

public section

namespace Papers.arxiv_2303_07290

/-! ### Combinatorial Lemmas for `H_b = K_{h, h}` and Bipartite Cut Submodularity -/

/-- Exact cut-size lower bound and equality characterization on `K_{h, h}` for `h ≥ 2`. -/
theorem hb_cut_ineq {h α β : ℕ} (hh : 2 ≤ h) (hα : α ≤ h) (hβ : β ≤ h) :
    h ≤ (h - α) + β + α * (h - β) ∧
    ((h - α) + β + α * (h - β) = h ↔ (α = 0 ∧ β = 0) ∨ (α = h ∧ β = h)) := by
  by_cases hα0 : α = 0
  · subst hα0
    simp only [Nat.sub_zero, zero_mul, add_zero]
    refine ⟨by omega, ⟨fun h' => Or.inl ⟨trivial, by omega⟩, fun h' => ?_⟩⟩
    rcases h' with ⟨_, hβ0⟩ | ⟨h0, _⟩ <;> omega
  · by_cases hβh : β = h
    · subst hβh
      simp only [Nat.sub_self, mul_zero, add_zero]
      refine ⟨by omega, ⟨fun h' => Or.inr ⟨by omega, trivial⟩, fun h' => ?_⟩⟩
      rcases h' with ⟨_, h0⟩ | ⟨hαh, _⟩ <;> omega
    · have hα1 : 1 ≤ α := by omega
      have hb1 : 1 ≤ h - β := by omega
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le' hα1
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le' hb1
      have hprod : x + y + 1 ≤ α * (h - β) := by
        rw [hx, hy]
        have : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
        omega
      have hgt : h < (h - α) + β + α * (h - β) := by omega
      exact ⟨by omega, by constructor <;> omega⟩

/-- Source-note witness (`main.tex:1287`): for `h = 1`, `K_{1, 1}` (`bipartiteSTDigraph 1 [(0, 0)]`)
has a third minimum `s`–`t` cut `{(a_0, b_0)}` distinct from both `E_A` and `E_B`, so `H_b` uniquely
forces `{E_A^b, E_B^b}` only for `h ≥ 2` (`m ≥ 4`). -/
theorem hb_counterexample_h_eq_one :
    let D := bipartiteSTDigraph 1 [(0, 0)]
    let s' : {v // v ∈ D.verts} := ⟨0, mem_bipartiteSTDigraph_verts (by decide)⟩
    let t' : {v // v ∈ D.verts} := ⟨1, mem_bipartiteSTDigraph_verts (by decide)⟩
    let a0 : {v // v ∈ D.verts} := ⟨2, mem_bipartiteSTDigraph_verts (by decide)⟩
    let b0 : {v // v ∈ D.verts} := ⟨3, mem_bipartiteSTDigraph_verts (by decide)⟩
    IsMinSTCut D.toDigraph s' t' {(a0, b0)} ∧
      {(a0, b0)} ≠ D.liftArcList (bipartiteSTEA 1) ∧
      {(a0, b0)} ≠ D.liftArcList (bipartiteSTEB 1) := by
  classical
  dsimp only
  let D := bipartiteSTDigraph 1 [(0, 0)]
  let s' : {v // v ∈ D.verts} := ⟨0, mem_bipartiteSTDigraph_verts (by decide)⟩
  let t' : {v // v ∈ D.verts} := ⟨1, mem_bipartiteSTDigraph_verts (by decide)⟩
  let a0 : {v // v ∈ D.verts} := ⟨2, mem_bipartiteSTDigraph_verts (by decide)⟩
  let b0 : {v // v ∈ D.verts} := ⟨3, mem_bipartiteSTDigraph_verts (by decide)⟩
  have hE0 : ∀ e ∈ ([(0, 0)] : List (ℕ × ℕ)), e.1 < 1 ∧ e.2 < 1 := by decide
  have hdiag : ∀ i < 1, (i, i) ∈ ([(0, 0)] : List (ℕ × ℕ)) := by decide
  have hsS : s' ∈ ({s', a0} : Finset {v // v ∈ D.verts}) := Finset.mem_insert_self _ _
  have htS : t' ∉ ({s', a0} : Finset {v // v ∈ D.verts}) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> (have := congrArg Subtype.val h; dsimp [s', t', a0] at this; omega)
  have hout : D.toDigraph.outArcs {s', a0} = {(a0, b0)} := by
    ext ⟨u, v⟩
    simp only [Digraph.mem_outArcs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [bipartiteSTDigraph_adj_iff hE0]
    constructor
    · rintro ⟨(rfl | rfl), hv, hadj⟩
      · exfalso
        rcases hadj with ⟨_, h1, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _, _, _⟩
        · have hv2 : v = a0 := Subtype.ext (by dsimp [a0]; omega)
          exact hv (Or.inr hv2)
        · dsimp [s'] at h1; omega
        · dsimp [s'] at h1; omega
      · rcases hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h3, h4, _⟩
        · dsimp [a0] at h1; omega
        · dsimp [a0] at h1; omega
        · exact ⟨rfl, Subtype.ext (by dsimp [b0]; omega)⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨Or.inr rfl, ?_, Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide,
        by dsimp [a0, b0]; decide⟩)⟩
      rintro (h | h) <;> (have := congrArg Subtype.val h; dsimp [s', a0, b0] at this; omega)
  have hcut_lb : ∀ Y, IsSTCut D.toDigraph s' t' Y → 1 ≤ Y.card := by
    intro Y hY
    have hsub := outArcs_reachSet_subset D.toDigraph s' Y
    have hsR : s' ∈ reachSet D.toDigraph Y s' := self_mem_reachSet _ _ _
    have htR : t' ∉ reachSet D.toDigraph Y s' := not_mem_reachSet_of_isSTCut hY
    have hcard := (bipartiteSTDigraph_outArcs_card hE0 hsR htR).1
    exact ((bipartite_cut_card_ge hdiag _ _).trans_eq hcard.symm).trans (Finset.card_le_card hsub)
  obtain ⟨_, hEA_int, hEB_int⟩ := bipartiteSTDigraph_outArcs_card hE0 hsS htS
  have hSA_univ : (Finset.univ.filter fun i : Fin 1 =>
      (⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩ : {v // v ∈ D.verts}) ∈
        ({s', a0} : Finset {v // v ∈ D.verts})) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_insert,
      Finset.mem_singleton]
    right; exact Subtype.ext (by dsimp [a0]; omega)
  have hSB_empty : (Finset.univ.filter fun j : Fin 1 =>
      (⟨2 + 1 + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩ : {v // v ∈ D.verts}) ∈
        ({s', a0} : Finset {v // v ∈ D.verts})) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> (have := congrArg Subtype.val h; dsimp [s', a0] at this; omega)
  rw [hout, hSA_univ, Finset.sdiff_self, Finset.card_empty] at hEA_int
  rw [hout, hSB_empty, Finset.card_empty] at hEB_int
  refine ⟨isMinSTCut_iff.mpr ⟨hout ▸ isSTCut_outArcs _ hsS htS,
      fun Y hY => by rw [Finset.card_singleton]; exact hcut_lb Y hY⟩, ?_, ?_⟩
  · intro heq; rw [← heq, Finset.inter_self, Finset.card_singleton] at hEA_int; omega
  · intro heq; rw [← heq, Finset.inter_self, Finset.card_singleton] at hEB_int; omega

/-- Pure Finset submodularity of the bipartite cut size function `|A \ SA| + |SB| + |Cross(SA, SB)|`
used in the converse of Theorem 5.4 when two cuts both take `(u, w)`. -/
theorem bipCutSize_union_add_inter {m : ℕ} (E0 : List (ℕ × ℕ))
    (SA₁ SB₁ SA₂ SB₂ : Finset (Fin m)) :
    let f : Finset (Fin m) → Finset (Fin m) → ℕ := fun SA SB =>
      (Finset.univ \ SA).card + SB.card +
      ((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB).card
    f (SA₁ ∪ SA₂) (SB₁ ∪ SB₂) + f (SA₁ ∩ SA₂) (SB₁ ∩ SB₂) ≤ f SA₁ SB₁ + f SA₂ SB₂ := by
  classical
  dsimp only
  have hA : (Finset.univ \ (SA₁ ∪ SA₂)).card + (Finset.univ \ (SA₁ ∩ SA₂)).card =
      (Finset.univ \ SA₁).card + (Finset.univ \ SA₂).card := by
    have h1 : Finset.univ \ (SA₁ ∪ SA₂) = (Finset.univ \ SA₁) ∩ (Finset.univ \ SA₂) := by
      ext i; simp
    have h2 : Finset.univ \ (SA₁ ∩ SA₂) = (Finset.univ \ SA₁) ∪ (Finset.univ \ SA₂) := by
      ext i; simp; tauto
    rw [h1, h2, add_comm, Finset.card_union_add_card_inter]
  have hB : (SB₁ ∪ SB₂).card + (SB₁ ∩ SB₂).card = SB₁.card + SB₂.card :=
    Finset.card_union_add_card_inter SB₁ SB₂
  let C1 : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA₁ ∧ p.2 ∉ SB₁
  let C2 : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA₂ ∧ p.2 ∉ SB₂
  let CU : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA₁ ∪ SA₂ ∧ p.2 ∉ SB₁ ∪ SB₂
  let CI : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA₁ ∩ SA₂ ∧ p.2 ∉ SB₁ ∩ SB₂
  have hsubU : CU ∪ CI ⊆ C1 ∪ C2 := by
    intro p hp
    simp only [CU, CI, C1, C2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, not_or, not_and_or] at hp ⊢
    rcases hp with ⟨he, hA1 | hA2, hB1, hB2⟩ | ⟨he, ⟨hA1, hA2⟩, hB1 | hB2⟩
    · exact Or.inl ⟨he, hA1, hB1⟩
    · exact Or.inr ⟨he, hA2, hB2⟩
    · exact Or.inl ⟨he, hA1, hB1⟩
    · exact Or.inr ⟨he, hA2, hB2⟩
  have hsubI : CU ∩ CI ⊆ C1 ∩ C2 := by
    intro p hp
    simp only [CU, CI, C1, C2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, not_or] at hp ⊢
    obtain ⟨⟨he, _, hB1, hB2⟩, ⟨_, ⟨hA1, hA2⟩, _⟩⟩ := hp
    exact ⟨⟨he, hA1, hB1⟩, ⟨he, hA2, hB2⟩⟩
  have hC : CU.card + CI.card ≤ C1.card + C2.card := by
    rw [← Finset.card_union_add_card_inter CU CI, ← Finset.card_union_add_card_inter C1 C2]
    exact Nat.add_le_add (Finset.card_le_card hsubU) (Finset.card_le_card hsubI)
  change ((Finset.univ \ (SA₁ ∪ SA₂)).card + (SB₁ ∪ SB₂).card + CU.card) +
      ((Finset.univ \ (SA₁ ∩ SA₂)).card + (SB₁ ∩ SB₂).card + CI.card) ≤
    ((Finset.univ \ SA₁).card + SB₁.card + C1.card) +
      ((Finset.univ \ SA₂).card + SB₂.card + C2.card)
  omega

/-! ### Theorem 5.4 Gadget Digraph Construction -/

/-- Source-side arcs `E_A = {(0, 4 + i) | i < m}` in the Theorem 5.4 digraph `H`. -/
@[expose]
def min3EA (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun i => (0, 4 + i)

/-- Sink-side arcs `E_B = {(4 + m + j, 1) | j < m}` in the Theorem 5.4 digraph `H`. -/
@[expose]
def min3EB (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun j => (4 + m + j, 1)

/-- Bipartite middle arcs `E_G = {(4 + i, 4 + m + j) | (i, j) ∈ E0}` in `H`. -/
@[expose]
def min3Mid (m : ℕ) (E0 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E0.map fun e => (4 + e.1, 4 + m + e.2)

/-- Forcing arcs `E_Au = {(4 + i, 2) | i < m}` from `A` to `u = 2`. -/
@[expose]
def min3AU (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun i => (4 + i, 2)

/-- Forcing arcs `E_wB = {(3, 4 + m + j) | j < m}` from `w = 3` to `B`. -/
@[expose]
def min3WB (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun j => (3, 4 + m + j)

/-- Source-side arcs `E_A^b = {(0, 4 + 2*m + p) | p < h}` of `H_b = K_{h, h}`. -/
@[expose]
def min3HbA (m h : ℕ) : List (ℕ × ℕ) :=
  (List.range h).map fun p => (0, 4 + 2 * m + p)

/-- Sink-side arcs `E_B^b = {(4 + 2*m + h + q, 1) | q < h}` of `H_b = K_{h, h}`. -/
@[expose]
def min3HbB (m h : ℕ) : List (ℕ × ℕ) :=
  (List.range h).map fun q => (4 + 2 * m + h + q, 1)

/-- Complete bipartite middle arcs `E_mid^b` of `H_b = K_{h, h}`. -/
@[expose]
def min3HbMid (m h : ℕ) : List (ℕ × ℕ) :=
  (List.range h).flatMap fun p =>
    (List.range h).map fun q => (4 + 2 * m + p, 4 + 2 * m + h + q)

/-- Full gadget digraph `H(m, h, E0)` of Theorem 5.4 (`main.tex:1165-1198`) on `4 + 2*m + 2*h`
vertices (`s = 0`, `t = 1`, `u = 2`, `w = 3`, `a_i = 4 + i`, `b_j = 4 + m + j`,
`a'_p = 4 + 2*m + p`, `b'_q = 4 + 2*m + h + q`). -/
@[expose]
def buildMin3DMCDigraph (m h : ℕ) (E0 : List (ℕ × ℕ)) : STDigraph :=
  let arcs :=
    min3EA m ++ min3EB m ++ min3Mid m E0 ++
    [(0, 2), (2, 3), (3, 1)] ++ min3AU m ++ min3WB m ++
    min3HbA m h ++ min3HbB m h ++ min3HbMid m h
  ⟨List.range (4 + 2 * m + 2 * h), arcs, 0, 1⟩

/-- `Min-3-DMC` instance `(H(m, h, E0), h)` of Theorem 5.4 (`main.tex:1141`). -/
@[expose]
def buildMin3DMC (m h : ℕ) (E0 : List (ℕ × ℕ)) : Min3DMCInstance :=
  ⟨buildMin3DMCDigraph m h E0, h⟩

/-- Digraph projection of `buildMin3DMC m h E0`. -/
theorem buildMin3DMC_digraph (m h : ℕ) (E0 : List (ℕ × ℕ)) :
    (buildMin3DMC m h E0).digraph = buildMin3DMCDigraph m h E0 := rfl

/-- Diversity threshold projection of `buildMin3DMC m h E0`. -/
theorem buildMin3DMC_ell (m h : ℕ) (E0 : List (ℕ × ℕ)) :
    (buildMin3DMC m h E0).ell = h := rfl

/-- Shifted-grid factorization of `min3HbMid m h`. -/
theorem min3HbMid_eq_shifted_grid (m h : ℕ) :
    min3HbMid m h =
      (((List.range h).flatMap fun p => (List.range h).map fun q => (p, q)).map
        fun e => (4 + 2 * m + e.1, e.2)).map
        fun e => (e.1, 4 + 2 * m + h + e.2) := by
  simp only [min3HbMid, List.map_flatMap, List.map_map, Function.comp_def]

/-- Vertex membership helper for `buildMin3DMCDigraph` preserving `implicit` transparency. -/
theorem mem_min3DMCDigraph_verts {m h : ℕ} {E0 : List (ℕ × ℕ)} {x : ℕ}
    (hx : x < 4 + 2 * m + 2 * h) : x ∈ (buildMin3DMCDigraph m h E0).verts :=
  List.mem_range.mpr hx

theorem mem_min3EA_iff {m : ℕ} {e : ℕ × ℕ} :
    e ∈ min3EA m ↔ e.1 = 0 ∧ 4 ≤ e.2 ∧ e.2 < 4 + m := by
  simp only [min3EA, List.mem_map, List.mem_range, Prod.ext_iff]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨e.2 - 4, by omega, h1.symm, by omega⟩

theorem mem_min3EB_iff {m : ℕ} {e : ℕ × ℕ} :
    e ∈ min3EB m ↔ 4 + m ≤ e.1 ∧ e.1 < 4 + 2 * m ∧ e.2 = 1 := by
  simp only [min3EB, List.mem_map, List.mem_range, Prod.ext_iff]
  constructor
  · rintro ⟨j, hj, h1, h2⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨e.1 - (4 + m), by omega, by omega, h3.symm⟩

theorem mem_min3HbA_iff {m h : ℕ} {e : ℕ × ℕ} :
    e ∈ min3HbA m h ↔ e.1 = 0 ∧ 4 + 2 * m ≤ e.2 ∧ e.2 < 4 + 2 * m + h := by
  simp only [min3HbA, List.mem_map, List.mem_range, Prod.ext_iff]
  constructor
  · rintro ⟨p, hp, h1, h2⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨e.2 - (4 + 2 * m), by omega, h1.symm, by omega⟩

theorem mem_min3HbB_iff {m h : ℕ} {e : ℕ × ℕ} :
    e ∈ min3HbB m h ↔ 4 + 2 * m + h ≤ e.1 ∧ e.1 < 4 + 2 * m + 2 * h ∧ e.2 = 1 := by
  simp only [min3HbB, List.mem_map, List.mem_range, Prod.ext_iff]
  constructor
  · rintro ⟨q, hq, h1, h2⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨e.1 - (4 + 2 * m + h), by omega, by omega, h3.symm⟩

/-- Exact adjacency characterization of `buildMin3DMCDigraph m h E0` when `E0 ⊆ [0, m)^2`. -/
theorem buildMin3DMCDigraph_adj_iff {m h : ℕ} {E0 : List (ℕ × ℕ)}
    (hE0 : ∀ e ∈ E0, e.1 < m ∧ e.2 < m)
    (u v : {x // x ∈ (buildMin3DMCDigraph m h E0).verts}) :
    (buildMin3DMCDigraph m h E0).toDigraph.Adj u v ↔
      (u.1 = 0 ∧ 4 ≤ v.1 ∧ v.1 < 4 + m) ∨
      (4 + m ≤ u.1 ∧ u.1 < 4 + 2 * m ∧ v.1 = 1) ∨
      (4 ≤ u.1 ∧ u.1 < 4 + m ∧ 4 + m ≤ v.1 ∧ v.1 < 4 + 2 * m ∧
        (u.1 - 4, v.1 - (4 + m)) ∈ E0) ∨
      (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 1) ∨
      (4 ≤ u.1 ∧ u.1 < 4 + m ∧ v.1 = 2) ∨
      (u.1 = 3 ∧ 4 + m ≤ v.1 ∧ v.1 < 4 + 2 * m) ∨
      (u.1 = 0 ∧ 4 + 2 * m ≤ v.1 ∧ v.1 < 4 + 2 * m + h) ∨
      (4 + 2 * m + h ≤ u.1 ∧ u.1 < 4 + 2 * m + 2 * h ∧ v.1 = 1) ∨
      (4 + 2 * m ≤ u.1 ∧ u.1 < 4 + 2 * m + h ∧
        4 + 2 * m + h ≤ v.1 ∧ v.1 < 4 + 2 * m + 2 * h) := by
  rw [STDigraph.toDigraph_adj]
  simp only [buildMin3DMCDigraph, min3EA, min3EB, min3Mid, min3AU, min3WB, min3HbA, min3HbB,
    min3HbMid, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ((((((((⟨i, hi, h1, h2⟩ | ⟨j, hj, h1, h2⟩) | ⟨⟨i, j⟩, he, h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)) | ⟨i, hi, h1, h2⟩) | ⟨j, hj, h1, h2⟩) |
        ⟨p, hp, h1, h2⟩) | ⟨q, hq, h1, h2⟩) | ⟨p, hp, q, hq, h1, h2⟩)
    · exact Or.inl ⟨h1.symm, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, h2.symm⟩)
    · obtain ⟨hi, hj⟩ := hE0 _ he
      refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, ?_⟩))
      have hi_eq : u.1 - 4 = i := by omega
      have hj_eq : v.1 - (4 + m) = j := by omega
      rwa [hi_eq, hj_eq]
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by omega, by omega, h2.symm⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h1.symm, by omega, by omega⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h1.symm, by omega, by omega⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by omega, by omega, h2.symm⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨by omega, by omega, by omega, by omega⟩)))))))))
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, he⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨v.1 - 4, by omega, h1.symm, by omega⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨u.1 - (4 + m), by omega, by omega, h3.symm⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(u.1 - 4, v.1 - (4 + m)), he, by omega, by omega⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u.1 - 4, by omega, by omega, h3.symm⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨v.1 - (4 + m), by omega, h1.symm, by omega⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨v.1 - (4 + 2 * m), by omega, h1.symm, by omega⟩))
    · exact Or.inl (Or.inr ⟨u.1 - (4 + 2 * m + h), by omega, by omega, h3.symm⟩)
    · exact Or.inr ⟨u.1 - (4 + 2 * m), by omega, v.1 - (4 + 2 * m + h), by omega,
        by omega, by omega⟩

/-! ### Cardinalities of Fixed Arc Blocks in `buildMin3DMCDigraph` -/

theorem card_liftArcList_min3EA (m h : ℕ) (E0 : List (ℕ × ℕ)) :
    ((buildMin3DMCDigraph m h E0).liftArcList (min3EA m)).card = m := by
  let H := buildMin3DMCDigraph m h E0
  let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
    (fun e he => ⟨e.2.1 - 4, by
      rw [STDigraph.mem_liftArcList, mem_min3EA_iff] at he; omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rw [STDigraph.mem_liftArcList, mem_min3EA_iff] at h1 h2
    have hv : b₁.1 - 4 = b₂.1 - 4 := congrArg Fin.val heq
    exact Prod.ext (Subtype.ext (by dsimp only at *; omega))
      (Subtype.ext (by dsimp only at *; omega))
  · intro i _
    refine ⟨(s', ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩), ?_, Fin.ext (by dsimp; omega)⟩
    rw [STDigraph.mem_liftArcList, mem_min3EA_iff]
    exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩

theorem card_liftArcList_min3EB (m h : ℕ) (E0 : List (ℕ × ℕ)) :
    ((buildMin3DMCDigraph m h E0).liftArcList (min3EB m)).card = m := by
  let H := buildMin3DMCDigraph m h E0
  let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
    (fun e he => ⟨e.1.1 - (4 + m), by
      rw [STDigraph.mem_liftArcList, mem_min3EB_iff] at he; omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rw [STDigraph.mem_liftArcList, mem_min3EB_iff] at h1 h2
    have hu : a₁.1 - (4 + m) = a₂.1 - (4 + m) := congrArg Fin.val heq
    exact Prod.ext (Subtype.ext (by dsimp only at *; omega))
      (Subtype.ext (by dsimp only at *; omega))
  · intro j _
    refine ⟨(⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩, t'), ?_,
      Fin.ext (by dsimp; omega)⟩
    rw [STDigraph.mem_liftArcList, mem_min3EB_iff]
    exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩

theorem card_liftArcList_min3HbA (m h : ℕ) (E0 : List (ℕ × ℕ)) :
    ((buildMin3DMCDigraph m h E0).liftArcList (min3HbA m h)).card = h := by
  let H := buildMin3DMCDigraph m h E0
  let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin h)))
    (fun e he => ⟨e.2.1 - (4 + 2 * m), by
      rw [STDigraph.mem_liftArcList, mem_min3HbA_iff] at he; omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rw [STDigraph.mem_liftArcList, mem_min3HbA_iff] at h1 h2
    have hv : b₁.1 - (4 + 2 * m) = b₂.1 - (4 + 2 * m) := congrArg Fin.val heq
    exact Prod.ext (Subtype.ext (by dsimp only at *; omega))
      (Subtype.ext (by dsimp only at *; omega))
  · intro p _
    refine ⟨(s', ⟨4 + 2 * m + p.1, mem_min3DMCDigraph_verts (by omega)⟩), ?_,
      Fin.ext (by dsimp; omega)⟩
    rw [STDigraph.mem_liftArcList, mem_min3HbA_iff]
    exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩

theorem card_liftArcList_min3HbB (m h : ℕ) (E0 : List (ℕ × ℕ)) :
    ((buildMin3DMCDigraph m h E0).liftArcList (min3HbB m h)).card = h := by
  let H := buildMin3DMCDigraph m h E0
  let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin h)))
    (fun e he => ⟨e.1.1 - (4 + 2 * m + h), by
      rw [STDigraph.mem_liftArcList, mem_min3HbB_iff] at he; omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rw [STDigraph.mem_liftArcList, mem_min3HbB_iff] at h1 h2
    have hu : a₁.1 - (4 + 2 * m + h) = a₂.1 - (4 + 2 * m + h) := congrArg Fin.val heq
    exact Prod.ext (Subtype.ext (by dsimp only at *; omega))
      (Subtype.ext (by dsimp only at *; omega))
  · intro q _
    refine ⟨(⟨4 + 2 * m + h + q.1, mem_min3DMCDigraph_verts (by omega)⟩, t'), ?_,
      Fin.ext (by dsimp; omega)⟩
    rw [STDigraph.mem_liftArcList, mem_min3HbB_iff]
    exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩

/-! ### Decomposition of Cuts in `H(m, h, E0)` and Claim 5.5 -/

/-- Exact `H_b`-side cardinality and structure for any `s`–`t` vertex set `S` in `H(m, h, E0)`. -/
theorem min3HbArcs_card {m h : ℕ} {E0 : List (ℕ × ℕ)}
    (hE0 : ∀ e ∈ E0, e.1 < m ∧ e.2 < m)
    {S : Finset {v // v ∈ (buildMin3DMCDigraph m h E0).verts}}
    (hs : ⟨0, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S)
    (ht : ⟨1, mem_min3DMCDigraph_verts (by omega)⟩ ∉ S) :
    let H := buildMin3DMCDigraph m h E0
    let Hb_out := (H.toDigraph.outArcs S).filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1
    let SA_b : Finset (Fin h) := Finset.univ.filter fun p =>
      ⟨4 + 2 * m + p.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
    let SB_b : Finset (Fin h) := Finset.univ.filter fun q =>
      ⟨4 + 2 * m + h + q.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
    Hb_out.card = (h - SA_b.card) + SB_b.card + SA_b.card * (h - SB_b.card) ∧
    (SA_b = ∅ ∧ SB_b = ∅ → Hb_out = H.liftArcList (min3HbA m h)) ∧
    (SA_b = Finset.univ ∧ SB_b = Finset.univ → Hb_out = H.liftArcList (min3HbB m h)) := by
  classical
  dsimp only
  let H := buildMin3DMCDigraph m h E0
  let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
  let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
  let Hb_out := (H.toDigraph.outArcs S).filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1
  let SA_b : Finset (Fin h) := Finset.univ.filter fun p =>
    ⟨4 + 2 * m + p.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
  let SB_b : Finset (Fin h) := Finset.univ.filter fun q =>
    ⟨4 + 2 * m + h + q.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
  let HA := Hb_out.filter fun e => e.1.1 = 0
  let HB := Hb_out.filter fun e => e.2.1 = 1
  let HM := Hb_out.filter fun e => 4 + 2 * m ≤ e.1.1 ∧ 4 + 2 * m + h ≤ e.2.1
  have hHA_card : HA.card = (Finset.univ \ SA_b).card := by
    refine Finset.card_bij (fun e he => ⟨e.2.1 - (4 + 2 * m), by
        have h1 := Finset.mem_filter.mp he
        have h2 := Finset.mem_filter.mp h1.1
        have ha := (Digraph.mem_outArcs.mp h2.1).2.2
        rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega⟩) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hHb, hu0⟩ := Finset.mem_filter.mp he
      obtain ⟨hout, hge⟩ := Finset.mem_filter.mp hHb
      obtain ⟨_, hv, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hu0 hge hadj
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      simp only [SA_b, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
      intro hmem
      have hveq : (⟨4 + 2 * m + (v.1 - (4 + 2 * m)), mem_min3DMCDigraph_verts (by omega)⟩ :
          {x // x ∈ H.verts}) = v := Subtype.ext (by dsimp only; omega)
      exact hv (hveq ▸ hmem)
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hu1 : u₁.1 = 0 := (Finset.mem_filter.mp h1).2
      have hu2 : u₂.1 = 0 := (Finset.mem_filter.mp h2).2
      have hg1 : 4 + 2 * m ≤ u₁.1 ∨ 4 + 2 * m ≤ v₁.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hg2 : 4 + 2 * m ≤ u₂.1 ∨ 4 + 2 * m ≤ v₂.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hv : v₁.1 - (4 + 2 * m) = v₂.1 - (4 + 2 * m) := congrArg Fin.val heq
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro p hp
      simp only [SA_b, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      let v' : {x // x ∈ H.verts} := ⟨4 + 2 * m + p.1, mem_min3DMCDigraph_verts (by omega)⟩
      refine ⟨(s', v'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hs, hp, ?_⟩, Or.inr (by dsimp [v']; omega)⟩, rfl⟩,
        Fin.ext (by dsimp [v']; omega)⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, by dsimp [v']; omega, by dsimp [v']; omega⟩))))))))
  have hHB_card : HB.card = SB_b.card := by
    refine Finset.card_bij (fun e he => ⟨e.1.1 - (4 + 2 * m + h), by
        have h1 := Finset.mem_filter.mp he
        have h2 := Finset.mem_filter.mp h1.1
        have ha := (Digraph.mem_outArcs.mp h2.1).2.2
        rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega⟩) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hHb, hv1⟩ := Finset.mem_filter.mp he
      obtain ⟨hout, hge⟩ := Finset.mem_filter.mp hHb
      obtain ⟨hu, _, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hv1 hge hadj
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      simp only [SB_b, Finset.mem_filter, Finset.mem_univ, true_and]
      have hueq : (⟨4 + 2 * m + h + (u.1 - (4 + 2 * m + h)),
          mem_min3DMCDigraph_verts (by omega)⟩ : {x // x ∈ H.verts}) = u :=
        Subtype.ext (by dsimp only; omega)
      rwa [hueq]
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hv1 : v₁.1 = 1 := (Finset.mem_filter.mp h1).2
      have hv2 : v₂.1 = 1 := (Finset.mem_filter.mp h2).2
      have ha1 := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.2
      have ha2 := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2.2
      have hg1 : 4 + 2 * m ≤ u₁.1 ∨ 4 + 2 * m ≤ v₁.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hg2 : 4 + 2 * m ≤ u₂.1 ∨ 4 + 2 * m ≤ v₂.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      dsimp only at ha1 ha2
      rw [buildMin3DMCDigraph_adj_iff hE0] at ha1 ha2
      have hu : u₁.1 - (4 + 2 * m + h) = u₂.1 - (4 + 2 * m + h) := congrArg Fin.val heq
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro q hq
      simp only [SB_b, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let u' : {x // x ∈ H.verts} := ⟨4 + 2 * m + h + q.1, mem_min3DMCDigraph_verts (by omega)⟩
      refine ⟨(u', t'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hq, ht, ?_⟩, Or.inl (by dsimp [u']; omega)⟩, rfl⟩,
        Fin.ext (by dsimp [u']; omega)⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by dsimp [u']; omega, by dsimp [u']; omega, rfl⟩)))))))))
  have hHM_card : HM.card = (SA_b ×ˢ (Finset.univ \ SB_b)).card := by
    refine Finset.card_bij (fun e he => (⟨e.1.1 - (4 + 2 * m), by
        have h1 := Finset.mem_filter.mp he
        have h2 := Finset.mem_filter.mp h1.1
        have ha := (Digraph.mem_outArcs.mp h2.1).2.2
        rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega⟩,
      ⟨e.2.1 - (4 + 2 * m + h), by
        have h1 := Finset.mem_filter.mp he
        have h2 := Finset.mem_filter.mp h1.1
        have ha := (Digraph.mem_outArcs.mp h2.1).2.2
        rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega⟩)) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hHb, hu1, hv1⟩ := Finset.mem_filter.mp he
      obtain ⟨hout, _⟩ := Finset.mem_filter.mp hHb
      obtain ⟨huS, hvS, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hu1 hv1 hadj
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [SA_b, Finset.mem_filter, Finset.mem_univ, true_and]
        have hueq : (⟨4 + 2 * m + (u.1 - (4 + 2 * m)), mem_min3DMCDigraph_verts (by omega)⟩ :
            {x // x ∈ H.verts}) = u := Subtype.ext (by dsimp only; omega)
        rwa [hueq]
      · simp only [SB_b, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
        intro hmem
        have hveq : (⟨4 + 2 * m + h + (v.1 - (4 + 2 * m + h)),
            mem_min3DMCDigraph_verts (by omega)⟩ : {x // x ∈ H.verts}) = v :=
          Subtype.ext (by dsimp only; omega)
        exact hvS (hveq ▸ hmem)
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have hpu : u₁.1 - (4 + 2 * m) = u₂.1 - (4 + 2 * m) :=
        congrArg (fun p : Fin h × Fin h => p.1.1) heq
      have hpv : v₁.1 - (4 + 2 * m + h) = v₂.1 - (4 + 2 * m + h) :=
        congrArg (fun p : Fin h × Fin h => p.2.1) heq
      dsimp only at h1' h2'
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro ⟨p, q⟩ hpq
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
      simp only [SA_b, SB_b, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hp hq
      let u' : {x // x ∈ H.verts} := ⟨4 + 2 * m + p.1, mem_min3DMCDigraph_verts (by omega)⟩
      let v' : {x // x ∈ H.verts} := ⟨4 + 2 * m + h + q.1, mem_min3DMCDigraph_verts (by omega)⟩
      refine ⟨(u', v'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hp, hq, ?_⟩, Or.inl (by dsimp [u']; omega)⟩,
          ⟨by dsimp [u']; omega, by dsimp [v']; omega⟩⟩,
        Prod.ext (Fin.ext (by dsimp [u']; omega)) (Fin.ext (by dsimp [v']; omega))⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨by dsimp [u']; omega, by dsimp [u']; omega,
          by dsimp [v']; omega, by dsimp [v']; omega⟩)))))))))
  have hpart : Hb_out = (HA ∪ HB) ∪ HM := by
    ext ⟨u, v⟩
    simp only [HA, HB, HM, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hHb
      obtain ⟨hout, hge⟩ := Finset.mem_filter.mp hHb
      have hadj := (Digraph.mem_outArcs.mp hout).2.2
      dsimp only at hge hadj
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      rcases hadj with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, _, _, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
        ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _, h3, _⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl (Or.inl ⟨hHb, h1⟩)
      · exact Or.inl (Or.inr ⟨hHb, h3⟩)
      · exact Or.inr ⟨hHb, h1, h3⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint HA HB := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hu := (Finset.mem_filter.mp h1).2
    have hv := (Finset.mem_filter.mp h2).2
    have ha := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.2
    rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega
  have hd2 : Disjoint (HA ∪ HB) HM := by
    rw [Finset.disjoint_left]; intro e h12 h3
    have h3' := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hcard : Hb_out.card = (h - SA_b.card) + SB_b.card + SA_b.card * (h - SB_b.card) := by
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hHA_card, hHB_card, hHM_card, Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_, ?_⟩
  · rintro ⟨hA0, hB0⟩
    have hA0' : SA_b = ∅ := hA0
    have hB0' : SB_b = ∅ := hB0
    change Hb_out = H.liftArcList (min3HbA m h)
    ext ⟨u, v⟩
    simp only [Hb_out, Finset.mem_filter, Digraph.mem_outArcs, STDigraph.mem_liftArcList,
      mem_min3HbA_iff]
    constructor
    · rintro ⟨⟨huS, hvS, hadj⟩, hge⟩
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      rcases hadj with _ | _ | _ | _ | _ | _ | _ | _ | ⟨hu0, hv1, hv2⟩ | ⟨hu1, hu2, hv1⟩ |
        ⟨hu1, hu2, hv1, hv2⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact ⟨hu0, hv1, hv2⟩
      · exfalso
        have hmem : (⟨u.1 - (4 + 2 * m + h), by omega⟩ : Fin h) ∈ SB_b := by
          simp only [SB_b, Finset.mem_filter, Finset.mem_univ, true_and]
          have hueq : (⟨4 + 2 * m + h + (u.1 - (4 + 2 * m + h)),
              mem_min3DMCDigraph_verts (by omega)⟩ : {x // x ∈ H.verts}) = u :=
            Subtype.ext (by dsimp only; omega)
          rwa [hueq]
        rw [hB0'] at hmem; exact Finset.notMem_empty _ hmem
      · exfalso
        have hmem : (⟨u.1 - (4 + 2 * m), by omega⟩ : Fin h) ∈ SA_b := by
          simp only [SA_b, Finset.mem_filter, Finset.mem_univ, true_and]
          have hueq : (⟨4 + 2 * m + (u.1 - (4 + 2 * m)),
              mem_min3DMCDigraph_verts (by omega)⟩ : {x // x ∈ H.verts}) = u :=
            Subtype.ext (by dsimp only; omega)
          rwa [hueq]
        rw [hA0'] at hmem; exact Finset.notMem_empty _ hmem
    · rintro ⟨hu0, hv1, hv2⟩
      have hueq : u = s' := Subtype.ext hu0
      have hv_not : v ∉ S := by
        intro hvS
        have hmem : (⟨v.1 - (4 + 2 * m), by omega⟩ : Fin h) ∈ SA_b := by
          simp only [SA_b, Finset.mem_filter, Finset.mem_univ, true_and]
          have hveq : (⟨4 + 2 * m + (v.1 - (4 + 2 * m)), mem_min3DMCDigraph_verts (by omega)⟩ :
              {x // x ∈ H.verts}) = v := Subtype.ext (by dsimp only; omega)
          rwa [hveq]
        rw [hA0'] at hmem; exact Finset.notMem_empty _ hmem
      refine ⟨⟨hueq ▸ hs, hv_not, ?_⟩, Or.inr hv1⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hu0, hv1, hv2⟩))))))))
  · rintro ⟨hAu, hBu⟩
    have hAu' : SA_b = Finset.univ := hAu
    have hBu' : SB_b = Finset.univ := hBu
    change Hb_out = H.liftArcList (min3HbB m h)
    ext ⟨u, v⟩
    simp only [Hb_out, Finset.mem_filter, Digraph.mem_outArcs, STDigraph.mem_liftArcList,
      mem_min3HbB_iff]
    constructor
    · rintro ⟨⟨huS, hvS, hadj⟩, hge⟩
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      rcases hadj with _ | _ | _ | _ | _ | _ | _ | _ | ⟨hu0, hv1, hv2⟩ | ⟨hu1, hu2, hv1⟩ |
        ⟨hu1, hu2, hv1, hv2⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exfalso
        have hmem : (⟨v.1 - (4 + 2 * m), by omega⟩ : Fin h) ∈ SA_b := by
          rw [hAu']; exact Finset.mem_univ _
        simp only [SA_b, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hveq : (⟨4 + 2 * m + (v.1 - (4 + 2 * m)),
            mem_min3DMCDigraph_verts (by omega)⟩ : {x // x ∈ H.verts}) = v :=
          Subtype.ext (by dsimp only; omega)
        exact hvS (hveq ▸ hmem)
      · exact ⟨hu1, hu2, hv1⟩
      · exfalso
        have hmem : (⟨v.1 - (4 + 2 * m + h), by omega⟩ : Fin h) ∈ SB_b := by
          rw [hBu']; exact Finset.mem_univ _
        simp only [SB_b, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hveq : (⟨4 + 2 * m + h + (v.1 - (4 + 2 * m + h)),
            mem_min3DMCDigraph_verts (by omega)⟩ : {x // x ∈ H.verts}) = v :=
          Subtype.ext (by dsimp only; omega)
        exact hvS (hveq ▸ hmem)
    · rintro ⟨hu1, hu2, hv1⟩
      have hveq : v = t' := Subtype.ext hv1
      have hu_in : u ∈ S := by
        have hmem : (⟨u.1 - (4 + 2 * m + h), by omega⟩ : Fin h) ∈ SB_b := by
          rw [hBu']; exact Finset.mem_univ _
        simp only [SB_b, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hueq : (⟨4 + 2 * m + h + (u.1 - (4 + 2 * m + h)),
            mem_min3DMCDigraph_verts (by omega)⟩ : {x // x ∈ H.verts}) = u :=
          Subtype.ext (by dsimp only; omega)
        rwa [hueq] at hmem
      refine ⟨⟨hu_in, hveq ▸ ht, ?_⟩, Or.inl (by omega)⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hu1, hu2, hv1⟩)))))))))

/-- Exact main-part cardinality, bipartite-part lower bound, and `(u, w)` forcing structure on
`H(m, h, E0)` for any `s`–`t` vertex set `S`. -/
theorem min3MainArcs_decomp {m h : ℕ} {E0 : List (ℕ × ℕ)}
    (hE0 : ∀ e ∈ E0, e.1 < m ∧ e.2 < m) (hdiag : ∀ i < m, (i, i) ∈ E0)
    {S : Finset {v // v ∈ (buildMin3DMCDigraph m h E0).verts}}
    (hs : ⟨0, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S)
    (ht : ⟨1, mem_min3DMCDigraph_verts (by omega)⟩ ∉ S) :
    let H := buildMin3DMCDigraph m h E0
    let Main_out := (H.toDigraph.outArcs S).filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m
    let Bip_out := Main_out.filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3
    let SA : Finset (Fin m) := Finset.univ.filter fun i =>
      ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
    let SB : Finset (Fin m) := Finset.univ.filter fun j =>
      ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
    let u' : {v // v ∈ H.verts} := ⟨2, mem_min3DMCDigraph_verts (by omega)⟩
    let w' : {v // v ∈ H.verts} := ⟨3, mem_min3DMCDigraph_verts (by omega)⟩
    let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
    let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
    Bip_out.card = (Finset.univ \ SA).card + SB.card +
      ((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB).card ∧
    m + 1 ≤ Main_out.card ∧
    (Main_out.card = m + 1 →
      (u' ∉ S ∧ Main_out = insert (s', u') (H.liftArcList (min3EA m)) ∧ SA = ∅ ∧ SB = ∅ ∧ w' ∉ S) ∨
      (u' ∈ S ∧ w' ∈ S ∧ Main_out = insert (w', t') (H.liftArcList (min3EB m)) ∧
        SA = Finset.univ ∧ SB = Finset.univ) ∨
      (u' ∈ S ∧ w' ∉ S ∧ Main_out = insert (u', w') Bip_out ∧ Bip_out.card = m)) ∧
    (H.liftArcList (min3EA m) ∩ Bip_out).card = (Finset.univ \ SA).card ∧
    (H.liftArcList (min3EB m) ∩ Bip_out).card = SB.card := by
  classical
  dsimp only
  let H := buildMin3DMCDigraph m h E0
  let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
  let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
  let u' : {v // v ∈ H.verts} := ⟨2, mem_min3DMCDigraph_verts (by omega)⟩
  let w' : {v // v ∈ H.verts} := ⟨3, mem_min3DMCDigraph_verts (by omega)⟩
  let Main_out := (H.toDigraph.outArcs S).filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m
  let Bip_out := Main_out.filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3
  let UW_out := Main_out.filter fun e => e.1.1 = 2 ∨ e.1.1 = 3 ∨ e.2.1 = 2 ∨ e.2.1 = 3
  let SA : Finset (Fin m) := Finset.univ.filter fun i =>
    ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
  let SB : Finset (Fin m) := Finset.univ.filter fun j =>
    ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
  let Cross : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB
  have hMain_part : Main_out = Bip_out ∪ UW_out := by
    ext e; simp only [Bip_out, UW_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hMain_disj : Disjoint Bip_out UW_out := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hMain_card : Main_out.card = Bip_out.card + UW_out.card := by
    rw [hMain_part, Finset.card_union_of_disjoint hMain_disj]
  let EA_out := Bip_out.filter fun e => e.1.1 = 0
  let EB_out := Bip_out.filter fun e => e.2.1 = 1
  let Mid_out := Bip_out.filter fun e => 4 ≤ e.1.1 ∧ e.1.1 < 4 + m
  have hEA_eq : EA_out = H.liftArcList (min3EA m) ∩ Bip_out := by
    ext ⟨u, v⟩
    simp only [EA_out, Bip_out, Main_out, Finset.mem_filter, Finset.mem_inter,
      STDigraph.mem_liftArcList, Digraph.mem_outArcs, mem_min3EA_iff]
    constructor
    · rintro ⟨⟨⟨⟨huS, hvS, hadj⟩, hlt1, hlt2⟩, hne⟩, hu0⟩
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      exact ⟨⟨hu0, by omega, by omega⟩, ⟨⟨⟨huS, hvS,
        (buildMin3DMCDigraph_adj_iff hE0 u v).mpr hadj⟩, hlt1, hlt2⟩, hne⟩⟩
    · rintro ⟨⟨h1, _, _⟩, h⟩
      exact ⟨h, h1⟩
  have hEB_eq : EB_out = H.liftArcList (min3EB m) ∩ Bip_out := by
    ext ⟨u, v⟩
    simp only [EB_out, Bip_out, Main_out, Finset.mem_filter, Finset.mem_inter,
      STDigraph.mem_liftArcList, Digraph.mem_outArcs, mem_min3EB_iff]
    constructor
    · rintro ⟨⟨⟨⟨huS, hvS, hadj⟩, hlt1, hlt2⟩, hne⟩, hv1⟩
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      exact ⟨⟨by omega, by omega, hv1⟩, ⟨⟨⟨huS, hvS,
        (buildMin3DMCDigraph_adj_iff hE0 u v).mpr hadj⟩, hlt1, hlt2⟩, hne⟩⟩
    · rintro ⟨⟨_, _, h2⟩, h⟩
      exact ⟨h, h2⟩
  have hEA_card : EA_out.card = (Finset.univ \ SA).card := by
    refine Finset.card_bij (fun e he => ⟨e.2.1 - 4, by
        have h1 := Finset.mem_filter.mp he
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1
        have ha := (Digraph.mem_outArcs.mp h3.1).2.2
        rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega⟩) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hBip, hu0⟩ := Finset.mem_filter.mp he
      obtain ⟨hMain, hne⟩ := Finset.mem_filter.mp hBip
      obtain ⟨hout, hlt⟩ := Finset.mem_filter.mp hMain
      obtain ⟨_, hv, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hu0 hne hlt hadj
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      simp only [SA, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
      intro hmem
      have hveq : (⟨4 + (v.1 - 4), mem_min3DMCDigraph_verts (by omega)⟩ :
          {x // x ∈ H.verts}) = v := Subtype.ext (by dsimp only; omega)
      exact hv (hveq ▸ hmem)
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hu1 : u₁.1 = 0 := (Finset.mem_filter.mp h1).2
      have hu2 : u₂.1 = 0 := (Finset.mem_filter.mp h2).2
      have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
      have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
      have ha1 := (Digraph.mem_outArcs.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1).2.2
      have ha2 := (Digraph.mem_outArcs.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1).2.2
      dsimp only at hne1 hne2 hlt1 hlt2 ha1 ha2
      rw [buildMin3DMCDigraph_adj_iff hE0] at ha1 ha2
      have hv : v₁.1 - 4 = v₂.1 - 4 := congrArg Fin.val heq
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro i hi
      simp only [SA, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hi
      let v' : {x // x ∈ H.verts} := ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩
      refine ⟨(s', v'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hs, hi, ?_⟩, by dsimp [s', v']; omega⟩,
          by dsimp [s', v']; omega⟩, rfl⟩,
        Fin.ext (by dsimp [v']; omega)⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      exact Or.inl ⟨rfl, by dsimp [v']; omega, by dsimp [v']; omega⟩
  have hEB_card : EB_out.card = SB.card := by
    refine Finset.card_bij (fun e he => ⟨e.1.1 - (4 + m), by
        have h1 := Finset.mem_filter.mp he
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1
        have ha := (Digraph.mem_outArcs.mp h3.1).2.2
        rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega⟩) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hBip, hv1⟩ := Finset.mem_filter.mp he
      obtain ⟨hMain, hne⟩ := Finset.mem_filter.mp hBip
      obtain ⟨hout, hlt⟩ := Finset.mem_filter.mp hMain
      obtain ⟨hu, _, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hv1 hne hlt hadj
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
      have hueq : (⟨4 + m + (u.1 - (4 + m)), mem_min3DMCDigraph_verts (by omega)⟩ :
          {x // x ∈ H.verts}) = u := Subtype.ext (by dsimp only; omega)
      rwa [hueq]
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hv1 : v₁.1 = 1 := (Finset.mem_filter.mp h1).2
      have hv2 : v₂.1 = 1 := (Finset.mem_filter.mp h2).2
      have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
      have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
      have ha1 := (Digraph.mem_outArcs.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1).2.2
      have ha2 := (Digraph.mem_outArcs.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1).2.2
      dsimp only at hne1 hne2 hlt1 hlt2 ha1 ha2
      rw [buildMin3DMCDigraph_adj_iff hE0] at ha1 ha2
      have hu : u₁.1 - (4 + m) = u₂.1 - (4 + m) := congrArg Fin.val heq
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro j hj
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let u' : {x // x ∈ H.verts} := ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩
      refine ⟨(u', t'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hj, ht, ?_⟩, by dsimp [u', t']; omega⟩,
          by dsimp [u', t']; omega⟩, rfl⟩,
        Fin.ext (by dsimp [u']; omega)⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      exact Or.inr (Or.inl ⟨by dsimp [u']; omega, by dsimp [u']; omega, rfl⟩)
  have hMid_card : Mid_out.card = Cross.card := by
    refine Finset.card_bij (fun e he => (⟨e.1.1 - 4, by
        have := (Finset.mem_filter.mp he).2; omega⟩,
      ⟨e.2.1 - (4 + m), by
        have h1 := Finset.mem_filter.mp he
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1
        have ha := (Digraph.mem_outArcs.mp h3.1).2.2
        rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega⟩)) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hBip, hu1, hu2⟩ := Finset.mem_filter.mp he
      obtain ⟨hMain, hne⟩ := Finset.mem_filter.mp hBip
      obtain ⟨hout, hlt⟩ := Finset.mem_filter.mp hMain
      obtain ⟨huS, hvS, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hu1 hu2 hne hlt hadj
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      rcases hadj with _ | _ | ⟨_, _, hv1, hv2, he0⟩ | _ | _ | _ | _ | _ | _ | _ | _
      · omega
      · omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0, ?_, ?_⟩
        · simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and]
          have hueq : (⟨4 + (u.1 - 4), mem_min3DMCDigraph_verts (by omega)⟩ :
              {x // x ∈ H.verts}) = u := Subtype.ext (by dsimp only; omega)
          rwa [hueq]
        · simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hmem
          have hveq : (⟨4 + m + (v.1 - (4 + m)), mem_min3DMCDigraph_verts (by omega)⟩ :
              {x // x ∈ H.verts}) = v := Subtype.ext (by dsimp only; omega)
          exact hvS (hveq ▸ hmem)
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hu1 : 4 ≤ u₁.1 ∧ u₁.1 < 4 + m := (Finset.mem_filter.mp h1).2
      have hu2 : 4 ≤ u₂.1 ∧ u₂.1 < 4 + m := (Finset.mem_filter.mp h2).2
      have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have ha1 := (Digraph.mem_outArcs.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1).2.2
      have ha2 := (Digraph.mem_outArcs.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1).2.2
      dsimp only at hne1 hne2 ha1 ha2
      rw [buildMin3DMCDigraph_adj_iff hE0] at ha1 ha2
      have hpu : u₁.1 - 4 = u₂.1 - 4 := congrArg (fun p : Fin m × Fin m => p.1.1) heq
      have hpv : v₁.1 - (4 + m) = v₂.1 - (4 + m) := congrArg (fun p : Fin m × Fin m => p.2.1) heq
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro ⟨i, j⟩ hp
      obtain ⟨he0, hiS, hjS⟩ := (Finset.mem_filter.mp hp).2
      simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hjS
      let a' : {x // x ∈ H.verts} := ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩
      let b' : {x // x ∈ H.verts} := ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩
      refine ⟨(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hiS, hjS, ?_⟩, by dsimp [a', b']; omega⟩,
          by dsimp [a', b']; omega⟩, ⟨by dsimp [a']; omega, by dsimp [a']; omega⟩⟩,
        Prod.ext (Fin.ext (by dsimp [a']; omega)) (Fin.ext (by dsimp [b']; omega))⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      refine Or.inr (Or.inr (Or.inl ⟨by dsimp [a']; omega, by dsimp [a']; omega,
        by dsimp [b']; omega, by dsimp [b']; omega, ?_⟩))
      simpa [a', b', show 4 + i.1 - 4 = i.1 by omega,
        show 4 + m + j.1 - (4 + m) = j.1 by omega] using he0
  have hBip_part : Bip_out = (EA_out ∪ EB_out) ∪ Mid_out := by
    ext ⟨u, v⟩
    simp only [EA_out, EB_out, Mid_out, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hBip
      obtain ⟨hMain, hne⟩ := Finset.mem_filter.mp hBip
      obtain ⟨hout, hlt⟩ := Finset.mem_filter.mp hMain
      have hadj := (Digraph.mem_outArcs.mp hout).2.2
      dsimp only at hne hlt hadj
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      rcases hadj with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, _, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _
      · exact Or.inl (Or.inl ⟨hBip, h1⟩)
      · exact Or.inl (Or.inr ⟨hBip, h3⟩)
      · exact Or.inr ⟨hBip, h1, h2⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdB1 : Disjoint EA_out EB_out := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hu := (Finset.mem_filter.mp h1).2
    have hv := (Finset.mem_filter.mp h2).2
    have ha := (Digraph.mem_outArcs.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1).2.2
    rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega
  have hdB2 : Disjoint (EA_out ∪ EB_out) Mid_out := by
    rw [Finset.disjoint_left]; intro e h12 h3
    have hu3 := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have ha := (Digraph.mem_outArcs.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).1).1).2.2
      have hv := (Finset.mem_filter.mp h2).2
      rw [buildMin3DMCDigraph_adj_iff hE0] at ha; omega
  have hBip_card : Bip_out.card = (Finset.univ \ SA).card + SB.card + Cross.card := by
    rw [hBip_part, Finset.card_union_of_disjoint hdB2, Finset.card_union_of_disjoint hdB1,
      hEA_card, hEB_card, hMid_card]
  have hBip_ge : m ≤ Bip_out.card := by
    rw [hBip_card]; exact bipartite_cut_card_ge hdiag SA SB
  have hUW_ge : 1 ≤ UW_out.card := by
    by_cases hu : u' ∈ S
    · by_cases hw : w' ∈ S
      · have hmem : (w', t') ∈ UW_out := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Digraph.mem_outArcs.mpr ⟨hw, ht, ?_⟩, by dsimp [w', t']; omega⟩,
            Or.inr (Or.inl rfl)⟩
          rw [buildMin3DMCDigraph_adj_iff hE0]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      · have hmem : (u', w') ∈ UW_out := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Digraph.mem_outArcs.mpr ⟨hu, hw, ?_⟩, by dsimp [u', w']; omega⟩, Or.inl rfl⟩
          rw [buildMin3DMCDigraph_adj_iff hE0]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        exact Finset.card_pos.mpr ⟨_, hmem⟩
    · have hmem : (s', u') ∈ UW_out := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hs, hu, ?_⟩, by dsimp [s', u']; omega⟩,
          Or.inr (Or.inr (Or.inl rfl))⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      exact Finset.card_pos.mpr ⟨_, hmem⟩
  refine ⟨hBip_card, by change m + 1 ≤ Main_out.card; omega, ?_,
    by rw [← hEA_eq, hEA_card], by rw [← hEB_eq, hEB_card]⟩
  intro hMain_eq
  have hMain_eq' : Main_out.card = m + 1 := hMain_eq
  have hBip_eq : Bip_out.card = m := by omega
  have hUW_eq : UW_out.card = 1 := by omega
  by_cases hu : u' ∈ S
  · by_cases hw : w' ∈ S
    · have hwt_mem : (w', t') ∈ UW_out := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hw, ht, ?_⟩, by dsimp [w', t']; omega⟩, Or.inr (Or.inl rfl)⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      have hUW_sing : UW_out = {(w', t')} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hwt_mem)
          (by rw [hUW_eq, Finset.card_singleton])).symm
      have hSB_univ : SB = Finset.univ := by
        ext j
        simp only [Finset.mem_univ, iff_true]
        by_contra hj
        simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        let b' : {x // x ∈ H.verts} := ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩
        have hwb : (w', b') ∈ UW_out := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Digraph.mem_outArcs.mpr ⟨hw, hj, ?_⟩, by dsimp [w', b']; omega⟩, Or.inr (Or.inl rfl)⟩
          rw [buildMin3DMCDigraph_adj_iff hE0]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, by dsimp [b']; omega, by dsimp [b']; omega⟩)))))))
        rw [hUW_sing, Finset.mem_singleton] at hwb
        have := congrArg (fun p : {x // x ∈ H.verts} × {x // x ∈ H.verts} => p.2.1) hwb
        dsimp [b', t'] at this; omega
      have hSA_univ : SA = Finset.univ := by
        have hSB_card : SB.card = m := by rw [hSB_univ, Finset.card_univ, Fintype.card_fin]
        have hSA_diff : (Finset.univ \ SA).card = 0 := by omega
        have he := Finset.card_eq_zero.mp hSA_diff
        ext i; simp only [Finset.mem_univ, iff_true]
        by_contra hi
        exact Finset.notMem_empty i (he ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
      have hBip_eq_EB : Bip_out = H.liftArcList (min3EB m) := by
        ext ⟨a, b⟩
        simp only [Bip_out, Main_out, Finset.mem_filter, Digraph.mem_outArcs,
          STDigraph.mem_liftArcList, mem_min3EB_iff]
        constructor
        · rintro ⟨⟨⟨haS, hbS, hadj⟩, hlt⟩, hne⟩
          rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
          rcases hadj with ⟨_, hb1, hb2⟩ | ⟨ha1, ha2, hb1⟩ | ⟨_, _, hb1, hb2, _⟩ |
            _ | _ | _ | _ | _ | _ | _ | _
          · exfalso
            have hmem : (⟨b.1 - 4, by omega⟩ : Fin m) ∈ SA := by
              rw [hSA_univ]; exact Finset.mem_univ _
            simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            have hbeq : (⟨4 + (b.1 - 4), mem_min3DMCDigraph_verts (by omega)⟩ :
                {x // x ∈ H.verts}) = b := Subtype.ext (by dsimp only; omega)
            exact hbS (hbeq ▸ hmem)
          · exact ⟨ha1, ha2, hb1⟩
          · exfalso
            have hmem : (⟨b.1 - (4 + m), by omega⟩ : Fin m) ∈ SB := by
              rw [hSB_univ]; exact Finset.mem_univ _
            simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            have hbeq : (⟨4 + m + (b.1 - (4 + m)), mem_min3DMCDigraph_verts (by omega)⟩ :
                {x // x ∈ H.verts}) = b := Subtype.ext (by dsimp only; omega)
            exact hbS (hbeq ▸ hmem)
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · rintro ⟨ha1, ha2, hb1⟩
          have ha_in : a ∈ S := by
            have hmem : (⟨a.1 - (4 + m), by omega⟩ : Fin m) ∈ SB := by
              rw [hSB_univ]; exact Finset.mem_univ _
            simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            have haeq : (⟨4 + m + (a.1 - (4 + m)), mem_min3DMCDigraph_verts (by omega)⟩ :
                {x // x ∈ H.verts}) = a := Subtype.ext (by dsimp only; omega)
            rwa [haeq] at hmem
          have hbeq : b = t' := Subtype.ext hb1
          refine ⟨⟨⟨ha_in, hbeq ▸ ht, ?_⟩, by omega⟩, by omega⟩
          rw [buildMin3DMCDigraph_adj_iff hE0]
          exact Or.inr (Or.inl ⟨ha1, ha2, hb1⟩)
      refine Or.inr (Or.inl ⟨hu, hw, ?_, hSA_univ, hSB_univ⟩)
      change Main_out = insert (w', t') (H.liftArcList (min3EB m))
      rw [hMain_part, hBip_eq_EB, hUW_sing, Finset.union_comm, Finset.singleton_union]
    · have huw_mem : (u', w') ∈ UW_out := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hu, hw, ?_⟩, by dsimp [u', w']; omega⟩, Or.inl rfl⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have hUW_sing : UW_out = {(u', w')} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr huw_mem)
          (by rw [hUW_eq, Finset.card_singleton])).symm
      refine Or.inr (Or.inr ⟨hu, hw, ?_, hBip_eq⟩)
      change Main_out = insert (u', w') Bip_out
      rw [hMain_part, hUW_sing, Finset.union_comm, Finset.singleton_union]
  · have hsu_mem : (s', u') ∈ UW_out := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Digraph.mem_outArcs.mpr ⟨hs, hu, ?_⟩, by dsimp [s', u']; omega⟩,
        Or.inr (Or.inr (Or.inl rfl))⟩
      rw [buildMin3DMCDigraph_adj_iff hE0]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hUW_sing : UW_out = {(s', u')} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hsu_mem)
        (by rw [hUW_eq, Finset.card_singleton])).symm
    have hSA_empty : SA = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let a' : {x // x ∈ H.verts} := ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩
      have hau : (a', u') ∈ UW_out := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hi, hu, ?_⟩, by dsimp [a', u']; omega⟩,
          Or.inr (Or.inr (Or.inl rfl))⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by dsimp [a']; omega, by dsimp [a']; omega, rfl⟩))))))
      rw [hUW_sing, Finset.mem_singleton] at hau
      have := congrArg (fun p : {x // x ∈ H.verts} × {x // x ∈ H.verts} => p.1.1) hau
      dsimp [a', s'] at this; omega
    have hSB_empty : SB = ∅ := by
      have hSA_diff : (Finset.univ \ SA).card = m := by
        rw [hSA_empty, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]
      exact Finset.card_eq_zero.mp (by omega)
    have hw_not : w' ∉ S := by
      intro hw
      have hwt : (w', t') ∈ UW_out := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Digraph.mem_outArcs.mpr ⟨hw, ht, ?_⟩, by dsimp [w', t']; omega⟩, Or.inr (Or.inl rfl)⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      rw [hUW_sing, Finset.mem_singleton] at hwt
      have := congrArg (fun p : {x // x ∈ H.verts} × {x // x ∈ H.verts} => p.1.1) hwt
      dsimp [w', s'] at this; omega
    have hBip_eq_EA : Bip_out = H.liftArcList (min3EA m) := by
      ext ⟨a, b⟩
      simp only [Bip_out, Main_out, Finset.mem_filter, Digraph.mem_outArcs,
        STDigraph.mem_liftArcList, mem_min3EA_iff]
      constructor
      · rintro ⟨⟨⟨haS, hbS, hadj⟩, hlt⟩, hne⟩
        rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
        rcases hadj with ⟨ha0, hb1, hb2⟩ | ⟨ha1, ha2, _⟩ | ⟨ha1, ha2, _, _, _⟩ |
          _ | _ | _ | _ | _ | _ | _ | _
        · exact ⟨ha0, hb1, hb2⟩
        · exfalso
          have hmem : (⟨a.1 - (4 + m), by omega⟩ : Fin m) ∈ SB := by
            simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
            have haeq : (⟨4 + m + (a.1 - (4 + m)), mem_min3DMCDigraph_verts (by omega)⟩ :
                {x // x ∈ H.verts}) = a := Subtype.ext (by dsimp only; omega)
            rwa [haeq]
          rw [hSB_empty] at hmem; exact Finset.notMem_empty _ hmem
        · exfalso
          have hmem : (⟨a.1 - 4, by omega⟩ : Fin m) ∈ SA := by
            simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and]
            have haeq : (⟨4 + (a.1 - 4), mem_min3DMCDigraph_verts (by omega)⟩ :
                {x // x ∈ H.verts}) = a := Subtype.ext (by dsimp only; omega)
            rwa [haeq]
          rw [hSA_empty] at hmem; exact Finset.notMem_empty _ hmem
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · rintro ⟨ha0, hb1, hb2⟩
        have haeq : a = s' := Subtype.ext ha0
        have hb_not : b ∉ S := by
          intro hbS
          have hmem : (⟨b.1 - 4, by omega⟩ : Fin m) ∈ SA := by
            simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and]
            have hbeq : (⟨4 + (b.1 - 4), mem_min3DMCDigraph_verts (by omega)⟩ :
                {x // x ∈ H.verts}) = b := Subtype.ext (by dsimp only; omega)
            rwa [hbeq]
          rw [hSA_empty] at hmem; exact Finset.notMem_empty _ hmem
        refine ⟨⟨⟨haeq ▸ hs, hb_not, ?_⟩, by omega⟩, by omega⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inl ⟨ha0, hb1, hb2⟩
    refine Or.inl ⟨hu, ?_, hSA_empty, hSB_empty, hw_not⟩
    change Main_out = insert (s', u') (H.liftArcList (min3EA m))
    rw [hMain_part, hBip_eq_EA, hUW_sing, Finset.union_comm, Finset.singleton_union]

/-- Exact minimum `s`–`t` cut value of `H(m, h, E0)` for `2 ≤ h` and diagonal-matched `E0`. -/
theorem minCutSize_buildMin3DMCDigraph {m h : ℕ} {E0 : List (ℕ × ℕ)} (hh : 2 ≤ h)
    (hE0 : ∀ e ∈ E0, e.1 < m ∧ e.2 < m) (hdiag : ∀ i < m, (i, i) ∈ E0) :
    let H := buildMin3DMCDigraph m h E0
    minCutSize H.toDigraph
      ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
      ⟨1, mem_min3DMCDigraph_verts (by omega)⟩ = m + 1 + h := by
  classical
  dsimp only
  let H := buildMin3DMCDigraph m h E0
  let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
  let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
  have hpart_all : ∀ S : Finset {v // v ∈ H.verts},
      (H.toDigraph.outArcs S).card =
        ((H.toDigraph.outArcs S).filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m).card +
        ((H.toDigraph.outArcs S).filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1).card := by
    intro S
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : e.1.1 < 4 + 2 * m <;> by_cases h2 : e.2.1 < 4 + 2 * m <;>
        simp [h1, h2] <;> omega
    · rw [Finset.disjoint_left]; intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  have hlb : ∀ Y, IsSTCut H.toDigraph s' t' Y → m + 1 + h ≤ Y.card := by
    intro Y hY
    have hsub := outArcs_reachSet_subset H.toDigraph s' Y
    have hsR : s' ∈ reachSet H.toDigraph Y s' := self_mem_reachSet _ _ _
    have htR : t' ∉ reachSet H.toDigraph Y s' := not_mem_reachSet_of_isSTCut hY
    have hMain : m + 1 ≤ ((H.toDigraph.outArcs (reachSet H.toDigraph Y s')).filter
        fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m).card :=
      (min3MainArcs_decomp hE0 hdiag hsR htR).2.1
    have hHb_card := (min3HbArcs_card hE0 hsR htR).1
    have hHb_ge : h ≤ ((H.toDigraph.outArcs (reachSet H.toDigraph Y s')).filter
        fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1).card := by
      rw [hHb_card]
      exact (hb_cut_ineq hh (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin h))
        (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin h))).1
    have htot := hpart_all (reachSet H.toDigraph Y s')
    have hcard_le := Finset.card_le_card hsub
    omega
  have hs0 : s' ∈ ({s'} : Finset {v // v ∈ H.verts}) := Finset.mem_singleton_self _
  have ht0 : t' ∉ ({s'} : Finset {v // v ∈ H.verts}) := by
    rw [Finset.mem_singleton]; intro heq
    have := congrArg Subtype.val heq; dsimp [s', t'] at this; omega
  have hS0_out : H.toDigraph.outArcs {s'} =
      insert (s', ⟨2, mem_min3DMCDigraph_verts (by omega)⟩)
        (H.liftArcList (min3EA m) ∪ H.liftArcList (min3HbA m h)) := by
    ext ⟨a, b⟩
    simp only [Digraph.mem_outArcs, Finset.mem_singleton, Finset.mem_insert, Finset.mem_union,
      STDigraph.mem_liftArcList, mem_min3EA_iff, mem_min3HbA_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hb, hadj⟩
      rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
      rcases hadj with ⟨_, hb1, hb2⟩ | ⟨ha1, _, _⟩ | ⟨ha1, _, _, _, _⟩ |
        ⟨_, hb2⟩ | ⟨ha2, _⟩ | ⟨ha3, _⟩ | ⟨ha1, _, _⟩ | ⟨ha3, _, _⟩ |
        ⟨_, hb1, hb2⟩ | ⟨ha1, _, _⟩ | ⟨ha1, _, _, _⟩
      · exact Or.inr (Or.inl ⟨rfl, hb1, hb2⟩)
      · dsimp [s'] at ha1; omega
      · dsimp [s'] at ha1; omega
      · exact Or.inl ⟨rfl, Subtype.ext (by dsimp; omega)⟩
      · dsimp [s'] at ha2; omega
      · dsimp [s'] at ha3; omega
      · dsimp [s'] at ha1; omega
      · dsimp [s'] at ha3; omega
      · exact Or.inr (Or.inr ⟨rfl, hb1, hb2⟩)
      · dsimp [s'] at ha1; omega
      · dsimp [s'] at ha1; omega
    · rintro (⟨rfl, rfl⟩ | ⟨ha0, hb1, hb2⟩ | ⟨ha0, hb1, hb2⟩)
      · refine ⟨rfl, fun heq => by have := congrArg Subtype.val heq; dsimp [s'] at this; omega, ?_⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · refine ⟨Subtype.ext ha0, fun heq => by
            have := congrArg Subtype.val heq; dsimp [s'] at this; omega, ?_⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inl ⟨ha0, hb1, hb2⟩
      · refine ⟨Subtype.ext ha0, fun heq => by
            have := congrArg Subtype.val heq; dsimp [s'] at this; omega, ?_⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨ha0, hb1, hb2⟩))))))))
  have hS0_card : (H.toDigraph.outArcs {s'}).card = m + 1 + h := by
    rw [hS0_out, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
      card_liftArcList_min3EA, card_liftArcList_min3HbA]
    · omega
    · rw [Finset.disjoint_left]; intro e h1 h2
      rw [STDigraph.mem_liftArcList, mem_min3EA_iff] at h1
      rw [STDigraph.mem_liftArcList, mem_min3HbA_iff] at h2
      omega
    · simp only [Finset.mem_union, STDigraph.mem_liftArcList, mem_min3EA_iff, mem_min3HbA_iff]
      rintro (⟨_, hb1, _⟩ | ⟨_, hb1, _⟩) <;> omega
  have hmin : IsMinSTCut H.toDigraph s' t' (H.toDigraph.outArcs {s'}) :=
    isMinSTCut_iff.mpr ⟨isSTCut_outArcs _ hs0 ht0, fun Y hY => hS0_card.le.trans (hlb Y hY)⟩
  exact hmin.card_eq_minCutSize.symm.trans hS0_card

/-- **Claim 5.5** (`main.tex:1203`): In the Theorem 5.4 gadget digraph
`H = buildMin3DMCDigraph m h E0` (for `2 ≤ h` and diagonal-matched `E0 ⊆ [0, m)^2`), every minimum
`s`–`t` cut `C` containing `(s, u)` contains all of `E_A`, and every minimum `s`–`t` cut `C`
containing `(w, t)` contains all of `E_B`. -/
theorem claim_5_5_forced_EA_EB {m h : ℕ} {E0 : List (ℕ × ℕ)} (hh : 2 ≤ h)
    (hE0 : ∀ e ∈ E0, e.1 < m ∧ e.2 < m) (hdiag : ∀ i < m, (i, i) ∈ E0)
    {C : Finset ({v // v ∈ (buildMin3DMCDigraph m h E0).verts} ×
      {v // v ∈ (buildMin3DMCDigraph m h E0).verts})}
    (hC : IsMinSTCut (buildMin3DMCDigraph m h E0).toDigraph
      ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
      ⟨1, mem_min3DMCDigraph_verts (by omega)⟩ C) :
    let H := buildMin3DMCDigraph m h E0
    let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
    let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
    let u' : {v // v ∈ H.verts} := ⟨2, mem_min3DMCDigraph_verts (by omega)⟩
    let w' : {v // v ∈ H.verts} := ⟨3, mem_min3DMCDigraph_verts (by omega)⟩
    ((s', u') ∈ C → H.liftArcList (min3EA m) ⊆ C) ∧
    ((w', t') ∈ C → H.liftArcList (min3EB m) ⊆ C) := by
  classical
  dsimp only
  let H := buildMin3DMCDigraph m h E0
  let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
  let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
  let u' : {v // v ∈ H.verts} := ⟨2, mem_min3DMCDigraph_verts (by omega)⟩
  let w' : {v // v ∈ H.verts} := ⟨3, mem_min3DMCDigraph_verts (by omega)⟩
  set S := reachSet H.toDigraph C s'
  have hC_eq : H.toDigraph.outArcs S = C := outArcs_reachSet_eq hC
  have hsS : s' ∈ S := self_mem_reachSet _ _ _
  have htS : t' ∉ S := not_mem_reachSet_of_isSTCut hC.isSTCut
  have hC_card : (H.toDigraph.outArcs S).card = m + 1 + h := by
    rw [hC_eq, hC.card_eq_minCutSize, minCutSize_buildMin3DMCDigraph hh hE0 hdiag]
  let Main_out := (H.toDigraph.outArcs S).filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m
  let Hb_out := (H.toDigraph.outArcs S).filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1
  have htot : (H.toDigraph.outArcs S).card = Main_out.card + Hb_out.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Main_out, Hb_out, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : e.1.1 < 4 + 2 * m <;> by_cases h2 : e.2.1 < 4 + 2 * m <;>
        simp [h1, h2] <;> omega
    · rw [Finset.disjoint_left]; intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  obtain ⟨_, hMain_ge, hMain_cases, _, _⟩ := min3MainArcs_decomp hE0 hdiag hsS htS
  have hMain_ge' : m + 1 ≤ Main_out.card := hMain_ge
  have hHb_card := (min3HbArcs_card hE0 hsS htS).1
  have hHb_ge : h ≤ Hb_out.card := by
    change h ≤ ((H.toDigraph.outArcs S).filter
      fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1).card
    rw [hHb_card]
    exact (hb_cut_ineq hh (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin h))
      (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin h))).1
  have hMain_eq : Main_out.card = m + 1 := by omega
  have hMain_sub : Main_out ⊆ C := by
    rw [← hC_eq]; exact Finset.filter_subset _ _
  rcases hMain_cases hMain_eq with ⟨hu, hM, _, _, hw⟩ | ⟨hu, hw, hM, _, _⟩ | ⟨hu, hw, hM, _⟩
  · constructor
    · intro _
      exact (Finset.subset_insert (s', u') _).trans (hM ▸ hMain_sub)
    · intro hwt
      rw [← hC_eq, Digraph.mem_outArcs] at hwt
      exact absurd hwt.1 hw
  · constructor
    · intro hsu
      rw [← hC_eq, Digraph.mem_outArcs] at hsu
      exact absurd hu hsu.2.1
    · intro _
      exact (Finset.subset_insert (w', t') _).trans (hM ▸ hMain_sub)
  · constructor
    · intro hsu
      rw [← hC_eq, Digraph.mem_outArcs] at hsu
      exact absurd hu hsu.2.1
    · intro hwt
      rw [← hC_eq, Digraph.mem_outArcs] at hwt
      exact absurd hwt.1 hw

/-! ### Main/`H_b` Partition & Disjointness Helpers -/

theorem buildMin3DMC_inter_split {m h : ℕ} {E0 : List (ℕ × ℕ)}
    (X Y : Finset ({v // v ∈ (buildMin3DMCDigraph m h E0).verts} ×
      {v // v ∈ (buildMin3DMCDigraph m h E0).verts})) :
    (X ∩ Y).card =
      ((X.filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m) ∩
        (Y.filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m)).card +
      ((X.filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1) ∩
        (Y.filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hy⟩
      by_cases hlt : e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m
      · exact Or.inl ⟨⟨hx, hlt⟩, ⟨hy, hlt⟩⟩
      · exact Or.inr ⟨⟨hx, by omega⟩, ⟨hy, by omega⟩⟩
    · rintro (⟨⟨hx, _⟩, ⟨hy, _⟩⟩ | ⟨⟨hx, _⟩, ⟨hy, _⟩⟩) <;> exact ⟨hx, hy⟩
  · rw [Finset.disjoint_left]; intro e h1 h2
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
    omega

theorem buildMin3DMC_card_split {m h : ℕ} {E0 : List (ℕ × ℕ)}
    (X : Finset ({v // v ∈ (buildMin3DMCDigraph m h E0).verts} ×
      {v // v ∈ (buildMin3DMCDigraph m h E0).verts})) :
    X.card =
      (X.filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m).card +
      (X.filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1).card := by
  simpa [Finset.inter_self] using buildMin3DMC_inter_split (m := m) (h := h) (E0 := E0) X X

theorem buildMin3DMC_type1_card {m h : ℕ} {E0 : List (ℕ × ℕ)} :
    let H := buildMin3DMCDigraph m h E0
    let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
    let u' : {v // v ∈ H.verts} := ⟨2, mem_min3DMCDigraph_verts (by omega)⟩
    (insert (s', u') (H.liftArcList (min3EA m))).card = m + 1 := by
  dsimp only
  rw [Finset.card_insert_of_notMem, card_liftArcList_min3EA]
  rw [STDigraph.mem_liftArcList, mem_min3EA_iff]
  dsimp only; omega

theorem buildMin3DMC_type2_card {m h : ℕ} {E0 : List (ℕ × ℕ)} :
    let H := buildMin3DMCDigraph m h E0
    let w' : {v // v ∈ H.verts} := ⟨3, mem_min3DMCDigraph_verts (by omega)⟩
    let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
    (insert (w', t') (H.liftArcList (min3EB m))).card = m + 1 := by
  dsimp only
  rw [Finset.card_insert_of_notMem, card_liftArcList_min3EB]
  rw [STDigraph.mem_liftArcList, mem_min3EB_iff]
  dsimp only; omega

theorem buildMin3DMC_type12_disj {m h : ℕ} {E0 : List (ℕ × ℕ)} :
    let H := buildMin3DMCDigraph m h E0
    let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
    let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
    let u' : {v // v ∈ H.verts} := ⟨2, mem_min3DMCDigraph_verts (by omega)⟩
    let w' : {v // v ∈ H.verts} := ⟨3, mem_min3DMCDigraph_verts (by omega)⟩
    Disjoint (insert (s', u') (H.liftArcList (min3EA m)))
      (insert (w', t') (H.liftArcList (min3EB m))) := by
  dsimp only
  rw [Finset.disjoint_left]; intro e h1 h2
  simp only [Finset.mem_insert, STDigraph.mem_liftArcList, mem_min3EA_iff, mem_min3EB_iff] at h1 h2
  rcases h1 with rfl | ⟨ha1, hb1, _⟩
  · rcases h2 with h' | ⟨ha2, _, _⟩
    · have := congrArg (fun p : {x // x ∈ (buildMin3DMCDigraph m h E0).verts} ×
        {x // x ∈ (buildMin3DMCDigraph m h E0).verts} => p.1.1) h'
      dsimp only at this; omega
    · dsimp only at ha2; omega
  · rcases h2 with rfl | ⟨ha2, _, _⟩
    · dsimp only at ha1; omega
    · omega

theorem buildMin3DMC_hb_disj {m h : ℕ} {E0 : List (ℕ × ℕ)} :
    let H := buildMin3DMCDigraph m h E0
    Disjoint (H.liftArcList (min3HbA m h)) (H.liftArcList (min3HbB m h)) := by
  dsimp only
  rw [Finset.disjoint_left]; intro e h1 h2
  rw [STDigraph.mem_liftArcList, mem_min3HbA_iff] at h1
  rw [STDigraph.mem_liftArcList, mem_min3HbB_iff] at h2
  omega

end Papers.arxiv_2303_07290
