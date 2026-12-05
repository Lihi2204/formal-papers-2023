/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.PeriodicGraph

/-!
# The Wakatsuki Periodic Graph

Constructs the `2`-dimensional Wakatsuki periodic graph (`c = 3` vertex orbits, `10` directed edge
orbits of unit weight) from Inoue–Nakamura (`arXiv:2310.19569`, Example 4.11 `\label{ex:inv}` and
Appendix A) together with its canonical periodic realizations and proofs of all standing hypotheses
for the main growth-series theorems:

- `WakatsukiLattice`, `WakatsukiVertex`, `WakatsukiEdge`
- `wakatsukiGraph`, `wakatsukiBasepoint`
- `wakatsukiRealization`, `wakatsukiCenteredRealization`
- `instIsPeriodicGraphWakatsukiGraph` (`wakatsukiGraph.IsPeriodicGraph WakatsukiLattice 2`)
- `wakatsukiGraph_isUnweighted`, `wakatsukiGraph_isUndirected`,
  `wakatsukiGraph_isStronglyConnected`
- `card_quotVertex_wakatsukiGraph`, `card_quotEdge_wakatsukiGraph`
- `isPeriodicRealization_wakatsukiRealization`,
  `isPeriodicRealization_wakatsukiCenteredRealization`
- `wakatsukiGraph_counterexample_chain_eq_without_endpoints`

## Source correspondence

- `bound_v12.tex` Example 4.11 (`\label{ex:inv}`, lines 1506–1578): Wakatsuki graph $\Gamma$ and
  basepoint $x_0 = v'_2 = (2, (0, 0))$.
- `bound_v12.tex` Appendix A (lines 3139–3173): explicit `dim = 2`, `c = 3`, `10`-edge table and
  periodic realization `pos = [(0, 0), (1/2, 1/2), (1/2, 0)]`.

## Formalization notes

`wakatsukiGraph_counterexample_chain_eq_without_endpoints` instantiates the Section 3.2 walkability
endpoint discrepancy (`\label{lem:bunkai}`) directly on the loop-free quotient
`wakatsukiGraph.quotientGraph WakatsukiLattice`.
-/

public section

namespace Papers.arxiv_2310_19569

open WeightedDirectedGraph

/-! ### 1. Carrier Types and Translation Actions -/

/-- The `2`-dimensional integer translation lattice $\mathbb{Z}^2$ (`Fin 2 → ℤ`) of the Wakatsuki
graph (`bound_v12.tex` line 3141, `dim = 2`). -/
abbrev WakatsukiLattice := Fin 2 → ℤ

/-- Vertex type $\{0, 1, 2\} \times \mathbb{Z}^2$ of the Wakatsuki graph (`bound_v12.tex` line
3142, `c = 3`). -/
abbrev WakatsukiVertex := Fin 3 × WakatsukiLattice

/-- Directed edge type $\{0, \dots, 9\} \times \mathbb{Z}^2$ of the Wakatsuki graph (`bound_v12.tex`
lines 3143–3147 and Figure 3, $e'_0, \dots, e'_9$). -/
abbrev WakatsukiEdge := Fin 10 × WakatsukiLattice

/-- Free additive action of `WakatsukiLattice` on `WakatsukiVertex` by lattice translation on the
second factor `u +ᵥ (i, x) = (i, u + x)`. -/
scoped instance instAddActionWakatsukiVertex : AddAction WakatsukiLattice WakatsukiVertex where
  vadd u v := (v.1, u + v.2)
  zero_vadd v := Prod.ext rfl (zero_add v.2)
  add_vadd u₁ u₂ v := Prod.ext rfl (add_assoc u₁ u₂ v.2)

/-- Free additive action of `WakatsukiLattice` on `WakatsukiEdge` by lattice translation on the
second factor `u +ᵥ (k, x) = (k, u + x)`. -/
scoped instance instAddActionWakatsukiEdge : AddAction WakatsukiLattice WakatsukiEdge where
  vadd u e := (e.1, u + e.2)
  zero_vadd e := Prod.ext rfl (zero_add e.2)
  add_vadd u₁ u₂ e := Prod.ext rfl (add_assoc u₁ u₂ e.2)

theorem wakatsukiVertex_vadd_def (u : WakatsukiLattice) (v : WakatsukiVertex) :
    u +ᵥ v = (v.1, u + v.2) := by rfl

theorem wakatsukiEdge_vadd_def (u : WakatsukiLattice) (e : WakatsukiEdge) :
    u +ᵥ e = (e.1, u + e.2) := by rfl

/-! ### 2. Edge Table, Wakatsuki Graph, Basepoint, and Periodic Realizations -/

/-- Source vertex-orbit index in `Fin 3` for each of the `10` edge orbits $e'_0, \dots, e'_9$
(`bound_v12.tex` lines 3143–3147). -/
def wakatsukiEdgeSrcIdx : Fin 10 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2

/-- Target vertex-orbit index in `Fin 3` for each of the `10` edge orbits $e'_0, \dots, e'_9$
(`bound_v12.tex` lines 3143–3147). -/
def wakatsukiEdgeTgtIdx : Fin 10 → Fin 3
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 2
  | 8 => 0
  | 9 => 1

/-- Lattice translation vector in $\mathbb{Z}^2$ for the target of each edge orbit
$e'_0, \dots, e'_9$ (`bound_v12.tex` lines 3143–3147). -/
def wakatsukiEdgeShift : Fin 10 → WakatsukiLattice
  | 0 => ![0, 0]
  | 1 => ![-1, 0]
  | 2 => ![-1, -1]
  | 3 => ![0, 0]
  | 4 => ![0, 0]
  | 5 => ![1, 0]
  | 6 => ![1, 1]
  | 7 => ![0, 0]
  | 8 => ![0, 0]
  | 9 => ![0, 0]

/-- The **Wakatsuki periodic graph** $\Gamma$ (`bound_v12.tex` Example 4.11 and Appendix A, lines
3141–3147): a `2`-dimensional unweighted undirected periodic graph with `3` vertex orbits and `10`
directed edge orbits. -/
def wakatsukiGraph : WeightedDirectedGraph WakatsukiVertex WakatsukiEdge where
  src e := (wakatsukiEdgeSrcIdx e.1, e.2)
  tgt e := (wakatsukiEdgeTgtIdx e.1, e.2 + wakatsukiEdgeShift e.1)
  weight _ := 1

theorem wakatsukiGraph_src (k : Fin 10) (x : WakatsukiLattice) :
    wakatsukiGraph.src (k, x) = (wakatsukiEdgeSrcIdx k, x) := by rfl

theorem wakatsukiGraph_tgt (k : Fin 10) (x : WakatsukiLattice) :
    wakatsukiGraph.tgt (k, x) = (wakatsukiEdgeTgtIdx k, x + wakatsukiEdgeShift k) := by rfl

@[simp]
theorem wakatsukiGraph_weight (e : WakatsukiEdge) : wakatsukiGraph.weight e = 1 := by rfl

@[simp]
theorem wakatsukiGraph_edgeWeight (e : WakatsukiEdge) : wakatsukiGraph.edgeWeight e = 1 := by rfl

private theorem wakatsukiLattice_add_zero_vec (x : WakatsukiLattice) : x + ![0, 0] = x := by
  ext i
  fin_cases i <;> simp

-- Explicit source-target verification matching `bound_v12.tex` lines 3144–3146 verbatim:
@[simp]
theorem wakatsukiGraph_tgt_zero (x : WakatsukiLattice) : wakatsukiGraph.tgt (0, x) = (1, x) :=
  Prod.ext rfl (wakatsukiLattice_add_zero_vec x)

@[simp]
theorem wakatsukiGraph_tgt_one (x : WakatsukiLattice) :
    wakatsukiGraph.tgt (1, x) = (1, x + ![-1, 0]) := by rfl

@[simp]
theorem wakatsukiGraph_tgt_two (x : WakatsukiLattice) :
    wakatsukiGraph.tgt (2, x) = (1, x + ![-1, -1]) := by rfl

@[simp]
theorem wakatsukiGraph_tgt_three (x : WakatsukiLattice) : wakatsukiGraph.tgt (3, x) = (2, x) :=
  Prod.ext rfl (wakatsukiLattice_add_zero_vec x)

@[simp]
theorem wakatsukiGraph_tgt_four (x : WakatsukiLattice) : wakatsukiGraph.tgt (4, x) = (0, x) :=
  Prod.ext rfl (wakatsukiLattice_add_zero_vec x)

@[simp]
theorem wakatsukiGraph_tgt_five (x : WakatsukiLattice) :
    wakatsukiGraph.tgt (5, x) = (0, x + ![1, 0]) := by rfl

@[simp]
theorem wakatsukiGraph_tgt_six (x : WakatsukiLattice) :
    wakatsukiGraph.tgt (6, x) = (0, x + ![1, 1]) := by rfl

@[simp]
theorem wakatsukiGraph_tgt_seven (x : WakatsukiLattice) : wakatsukiGraph.tgt (7, x) = (2, x) :=
  Prod.ext rfl (wakatsukiLattice_add_zero_vec x)

@[simp]
theorem wakatsukiGraph_tgt_eight (x : WakatsukiLattice) : wakatsukiGraph.tgt (8, x) = (0, x) :=
  Prod.ext rfl (wakatsukiLattice_add_zero_vec x)

@[simp]
theorem wakatsukiGraph_tgt_nine (x : WakatsukiLattice) : wakatsukiGraph.tgt (9, x) = (1, x) :=
  Prod.ext rfl (wakatsukiLattice_add_zero_vec x)

/-- Distinguished start vertex $x_0 = v'_2 = (2, (0, 0))$ of Example 4.11
(`bound_v12.tex` line 1507). -/
def wakatsukiBasepoint : WakatsukiVertex := (2, 0)

theorem wakatsukiBasepoint_def : wakatsukiBasepoint = (2, 0) := by rfl

/-- Representative positions `[(0, 0), (1/2, 1/2), (1/2, 0)]` in `LatticeReal WakatsukiLattice` for
$v'_0, v'_1, v'_2$ (`bound_v12.tex` lines 3169–3172). -/
noncomputable def wakatsukiOrbitPos : Fin 3 → LatticeReal WakatsukiLattice
  | 0 => 0
  | 1 => (1 / 2 : ℝ) • LatticeReal.coeLattice WakatsukiLattice ![1, 1]
  | 2 => (1 / 2 : ℝ) • LatticeReal.coeLattice WakatsukiLattice ![1, 0]

/-- Periodic realization $\Phi \colon V_\Gamma \to L_{\mathbb{R}}$ with $\Phi(v'_0) = (0, 0)$,
$\Phi(v'_1) = (1/2, 1/2)$, and $\Phi(v'_2) = (1/2, 0)$ (`bound_v12.tex` lines 3169–3172). -/
noncomputable def wakatsukiRealization (v : WakatsukiVertex) : LatticeReal WakatsukiLattice :=
  v.2 +ᵥ wakatsukiOrbitPos v.1

theorem wakatsukiRealization_def (v : WakatsukiVertex) :
    wakatsukiRealization v = v.2 +ᵥ wakatsukiOrbitPos v.1 := by rfl

/-- Basepoint-centered periodic realization $\Phi_0(v) := \Phi(v) - \Phi(v'_2)$ satisfying
$\Phi_0(x_0) = 0$ (`bound_v12.tex` Section 4.1 standing normalization $\Phi(x_0) = 0$). -/
noncomputable def wakatsukiCenteredRealization (v : WakatsukiVertex) :
    LatticeReal WakatsukiLattice :=
  wakatsukiRealization v - wakatsukiRealization wakatsukiBasepoint

theorem wakatsukiCenteredRealization_def (v : WakatsukiVertex) :
    wakatsukiCenteredRealization v =
      wakatsukiRealization v - wakatsukiRealization wakatsukiBasepoint := by rfl

/-- `wakatsukiRealization` is an `L`-equivariant periodic realization. -/
theorem isPeriodicRealization_wakatsukiRealization :
    IsPeriodicRealization WakatsukiLattice wakatsukiRealization := fun u v ↦ by
  rw [wakatsukiRealization_def, wakatsukiVertex_vadd_def, wakatsukiRealization_def, add_vadd]

/-- `wakatsukiCenteredRealization` is a periodic realization vanishing at `wakatsukiBasepoint`. -/
theorem isPeriodicRealization_wakatsukiCenteredRealization :
    IsPeriodicRealization WakatsukiLattice wakatsukiCenteredRealization ∧
      wakatsukiCenteredRealization wakatsukiBasepoint = 0 := by
  refine ⟨fun u v ↦ ?_, sub_self _⟩
  rw [wakatsukiCenteredRealization_def, wakatsukiCenteredRealization_def,
    isPeriodicRealization_wakatsukiRealization u v, LatticeReal.vadd_def, LatticeReal.vadd_def,
    add_sub_assoc]

/-! ### 3. Quotient Equivalences and `IsPeriodicGraph` Instance -/

/-- Canonical equivalence `(V_Γ / L) ≃ Fin 3` identifying each vertex orbit with its first
projection. -/
def quotVertexWakatsukiEquiv : QuotVertex WakatsukiLattice WakatsukiVertex ≃ Fin 3 where
  toFun := Quotient.lift Prod.fst fun _ _ ⟨_, hu⟩ ↦ (Prod.ext_iff.mp hu).1.symm
  invFun i := quotVertexMk WakatsukiLattice (i, 0)
  left_inv := Quotient.ind fun ⟨i, x⟩ ↦ by
    change quotVertexMk WakatsukiLattice (i, 0) = quotVertexMk WakatsukiLattice (i, x)
    have hx : x +ᵥ ((i, 0) : WakatsukiVertex) = (i, x) := Prod.ext rfl (add_zero x)
    rw [← hx, quotVertexMk_vadd]
  right_inv _ := rfl

/-- Canonical equivalence `(E_Γ / L) ≃ Fin 10` identifying each edge orbit with its first
projection. -/
def quotEdgeWakatsukiEquiv : QuotEdge WakatsukiLattice WakatsukiEdge ≃ Fin 10 where
  toFun := Quotient.lift Prod.fst fun _ _ ⟨_, hu⟩ ↦ (Prod.ext_iff.mp hu).1.symm
  invFun k := quotEdgeMk WakatsukiLattice (k, 0)
  left_inv := Quotient.ind fun ⟨k, x⟩ ↦ by
    change quotEdgeMk WakatsukiLattice (k, 0) = quotEdgeMk WakatsukiLattice (k, x)
    have hx : x +ᵥ ((k, 0) : WakatsukiEdge) = (k, x) := Prod.ext rfl (add_zero x)
    rw [← hx, quotEdgeMk_vadd]
  right_inv _ := rfl

/-- The quotient vertex set $V_\Gamma / L$ of the Wakatsuki graph has cardinality $c = 3$. -/
@[simp]
theorem card_quotVertex_wakatsukiGraph :
    Nat.card (QuotVertex WakatsukiLattice WakatsukiVertex) = 3 :=
  (Nat.card_congr quotVertexWakatsukiEquiv).trans (Nat.card_fin 3)

/-- The quotient edge set $E_\Gamma / L$ of the Wakatsuki graph has cardinality `10`. -/
@[simp]
theorem card_quotEdge_wakatsukiGraph :
    Nat.card (QuotEdge WakatsukiLattice WakatsukiEdge) = 10 :=
  (Nat.card_congr quotEdgeWakatsukiEquiv).trans (Nat.card_fin 10)

/-- `wakatsukiGraph` is a `2`-dimensional periodic graph under `WakatsukiLattice = ℤ²`. -/
instance instIsPeriodicGraphWakatsukiGraph : wakatsukiGraph.IsPeriodicGraph WakatsukiLattice 2 where
  pos_dim := by decide
  free_lattice := inferInstance
  finite_lattice := inferInstance
  finrank_lattice := Module.finrank_fin_fun ℤ
  free_vadd_vertex u v h := by simpa [wakatsukiVertex_vadd_def] using (Prod.ext_iff.mp h).2
  free_vadd_edge u e h := by simpa [wakatsukiEdge_vadd_def] using (Prod.ext_iff.mp h).2
  finite_quotient_vertex := Finite.of_equiv (Fin 3) quotVertexWakatsukiEquiv.symm
  finite_quotient_edge := Finite.of_equiv (Fin 10) quotEdgeWakatsukiEquiv.symm
  src_vadd _ _ := rfl
  tgt_vadd u e := Prod.ext rfl (add_assoc u e.2 (wakatsukiEdgeShift e.1))
  weight_vadd _ _ := rfl

/-! ### 4. Unweighted, Undirected, and Strongly Connected Properties -/

/-- Every edge of `wakatsukiGraph` has weight `1`. -/
theorem wakatsukiGraph_isUnweighted : wakatsukiGraph.IsUnweighted :=
  wakatsukiGraph.isUnweighted_iff.mpr fun _ ↦ rfl

private def wakatsukiEdgeInvIdx : Fin 10 → Fin 10
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | 3 => 8
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 9
  | 8 => 3
  | 9 => 7

private theorem wakatsukiEdgeInvIdx_involutive : Function.Involutive wakatsukiEdgeInvIdx := by
  intro k; fin_cases k <;> rfl

private theorem wakatsukiEdgeSrcIdx_inv (k : Fin 10) :
    wakatsukiEdgeSrcIdx (wakatsukiEdgeInvIdx k) = wakatsukiEdgeTgtIdx k := by
  fin_cases k <;> rfl

private theorem wakatsukiEdgeTgtIdx_inv (k : Fin 10) :
    wakatsukiEdgeTgtIdx (wakatsukiEdgeInvIdx k) = wakatsukiEdgeSrcIdx k := by
  fin_cases k <;> rfl

private theorem wakatsukiEdgeShift_inv (k : Fin 10) :
    wakatsukiEdgeShift (wakatsukiEdgeInvIdx k) = -wakatsukiEdgeShift k := by
  fin_cases k <;> ext i <;> fin_cases i <;> rfl

/-- `wakatsukiGraph` is undirected via the edge-reversing involution swapping
`0 ↔ 4`, `1 ↔ 5`, `2 ↔ 6`, `3 ↔ 8`, and `7 ↔ 9` with opposite lattice shifts. -/
theorem wakatsukiGraph_isUndirected : wakatsukiGraph.IsUndirected := by
  let inv : WakatsukiEdge → WakatsukiEdge := fun e ↦
    (wakatsukiEdgeInvIdx e.1, e.2 + wakatsukiEdgeShift e.1)
  refine ⟨inv, fun ⟨k, x⟩ ↦ ?_, fun ⟨k, x⟩ ↦ ?_, fun ⟨k, x⟩ ↦ ?_, fun _ ↦ rfl⟩
  · refine Prod.ext (wakatsukiEdgeInvIdx_involutive k) ?_
    dsimp only [inv]
    rw [wakatsukiEdgeShift_inv, add_neg_cancel_right]
  · exact Prod.ext (wakatsukiEdgeSrcIdx_inv k) rfl
  · refine Prod.ext (wakatsukiEdgeTgtIdx_inv k) ?_
    dsimp only [inv, wakatsukiGraph]
    rw [wakatsukiEdgeShift_inv, add_neg_cancel_right]

private theorem edist_orbit_zero_step_pos_fst (x : WakatsukiLattice) :
    wakatsukiGraph.edist (0, x) (0, x + ![1, 0]) < ⊤ := by
  let p₁ := Walk.single wakatsukiGraph (0, x)
  let p₂ := Walk.single wakatsukiGraph (5, x)
  have h12 : p₁.tgt = p₂.src := by simp [p₁, p₂, wakatsukiGraph_src]; rfl
  exact lt_of_le_of_lt
    (wakatsukiGraph.edist_le_walk_weight (p₁.append p₂ h12) rfl (by simp [p₂]))
    (ENat.natCast_lt_top _)

private theorem edist_orbit_zero_step_neg_fst (x : WakatsukiLattice) :
    wakatsukiGraph.edist (0, x) (0, x + ![-1, 0]) < ⊤ := by
  let p₁ := Walk.single wakatsukiGraph (1, x)
  let p₂ := Walk.single wakatsukiGraph (4, x + ![-1, 0])
  have h12 : p₁.tgt = p₂.src := by simp [p₁, p₂, wakatsukiGraph_src]; rfl
  exact lt_of_le_of_lt
    (wakatsukiGraph.edist_le_walk_weight (p₁.append p₂ h12) rfl (by simp [p₂]))
    (ENat.natCast_lt_top _)

private theorem edist_orbit_zero_step_pos_snd (x : WakatsukiLattice) :
    wakatsukiGraph.edist (0, x) (0, x + ![0, 1]) < ⊤ := by
  let p₁ := Walk.single wakatsukiGraph (1, x)
  let p₂ := Walk.single wakatsukiGraph (6, x + ![-1, 0])
  have h12 : p₁.tgt = p₂.src := by simp [p₁, p₂, wakatsukiGraph_src]; rfl
  have htgt : (p₁.append p₂ h12).tgt = (0, x + ![0, 1]) := by
    rw [Walk.append_tgt, Walk.single_tgt, wakatsukiGraph_tgt_six, add_assoc]
    refine Prod.ext rfl (congrArg (x + ·) ?_)
    ext i; fin_cases i <;> rfl
  exact lt_of_le_of_lt
    (wakatsukiGraph.edist_le_walk_weight (p₁.append p₂ h12) rfl htgt)
    (ENat.natCast_lt_top _)

private theorem edist_orbit_zero_step_neg_snd (x : WakatsukiLattice) :
    wakatsukiGraph.edist (0, x) (0, x + ![0, -1]) < ⊤ := by
  let p₁ := Walk.single wakatsukiGraph (2, x)
  let p₂ := Walk.single wakatsukiGraph (5, x + ![-1, -1])
  have h12 : p₁.tgt = p₂.src := by simp [p₁, p₂, wakatsukiGraph_src]; rfl
  have htgt : (p₁.append p₂ h12).tgt = (0, x + ![0, -1]) := by
    rw [Walk.append_tgt, Walk.single_tgt, wakatsukiGraph_tgt_five, add_assoc]
    refine Prod.ext rfl (congrArg (x + ·) ?_)
    ext i; fin_cases i <;> rfl
  exact lt_of_le_of_lt
    (wakatsukiGraph.edist_le_walk_weight (p₁.append p₂ h12) rfl htgt)
    (ENat.natCast_lt_top _)

private theorem edist_zero_to_orbit_zero (x : WakatsukiLattice) :
    wakatsukiGraph.edist (0, 0) (0, x) < ⊤ := by
  have hfst : ∀ a : ℤ, wakatsukiGraph.edist (0, ![0, 0]) (0, ![a, 0]) < ⊤ := fun a ↦ by
    induction a using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hvec : (![(k : ℤ), 0] : WakatsukiLattice) + ![1, 0] = ![(k : ℤ) + 1, 0] := by
        ext i; fin_cases i <;> simp
      rw [← hvec]
      exact lt_of_le_of_lt (wakatsukiGraph.edist_triangle _ (0, ![(k : ℤ), 0]) _)
        (ENat.add_lt_top.mpr ⟨ih, edist_orbit_zero_step_pos_fst _⟩)
    | pred k ih =>
      have hvec : (![-(k : ℤ), 0] : WakatsukiLattice) + ![-1, 0] = ![-(k : ℤ) - 1, 0] := by
        ext i; fin_cases i <;> simp; omega
      rw [← hvec]
      exact lt_of_le_of_lt (wakatsukiGraph.edist_triangle _ (0, ![-(k : ℤ), 0]) _)
        (ENat.add_lt_top.mpr ⟨ih, edist_orbit_zero_step_neg_fst _⟩)
  have hsnd : ∀ (a b : ℤ), wakatsukiGraph.edist (0, ![a, 0]) (0, ![a, b]) < ⊤ := fun a b ↦ by
    induction b using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hvec : (![a, (k : ℤ)] : WakatsukiLattice) + ![0, 1] = ![a, (k : ℤ) + 1] := by
        ext i; fin_cases i <;> simp
      rw [← hvec]
      exact lt_of_le_of_lt (wakatsukiGraph.edist_triangle _ (0, ![a, (k : ℤ)]) _)
        (ENat.add_lt_top.mpr ⟨ih, edist_orbit_zero_step_pos_snd _⟩)
    | pred k ih =>
      have hvec : (![a, -(k : ℤ)] : WakatsukiLattice) + ![0, -1] = ![a, -(k : ℤ) - 1] := by
        ext i; fin_cases i <;> simp; omega
      rw [← hvec]
      exact lt_of_le_of_lt (wakatsukiGraph.edist_triangle _ (0, ![a, -(k : ℤ)]) _)
        (ENat.add_lt_top.mpr ⟨ih, edist_orbit_zero_step_neg_snd _⟩)
  have h0_eq : (0 : WakatsukiLattice) = ![0, 0] := by ext i; fin_cases i <;> rfl
  have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [h0_eq, hx_eq]
  exact lt_of_le_of_lt (wakatsukiGraph.edist_triangle _ (0, ![x 0, 0]) _)
    (ENat.add_lt_top.mpr ⟨hfst (x 0), hsnd (x 0) (x 1)⟩)

private theorem edist_zero_to_any (v : WakatsukiVertex) :
    wakatsukiGraph.edist (0, 0) v < ⊤ := by
  rcases v with ⟨i, x⟩
  have horb := edist_zero_to_orbit_zero x
  fin_cases i
  · exact horb
  · have hstep : wakatsukiGraph.edist (0, x) (1, x) < ⊤ :=
      lt_of_le_of_lt
        (wakatsukiGraph.edist_le_walk_weight (Walk.single wakatsukiGraph (0, x)) rfl (by simp))
        (ENat.natCast_lt_top _)
    exact lt_of_le_of_lt (wakatsukiGraph.edist_triangle (0, 0) (0, x) (1, x))
      (ENat.add_lt_top.mpr ⟨horb, hstep⟩)
  · have hstep : wakatsukiGraph.edist (0, x) (2, x) < ⊤ :=
      lt_of_le_of_lt
        (wakatsukiGraph.edist_le_walk_weight (Walk.single wakatsukiGraph (3, x)) rfl (by simp))
        (ENat.natCast_lt_top _)
    exact lt_of_le_of_lt (wakatsukiGraph.edist_triangle (0, 0) (0, x) (2, x))
      (ENat.add_lt_top.mpr ⟨horb, hstep⟩)

/-- `wakatsukiGraph` is strongly connected. -/
theorem wakatsukiGraph_isStronglyConnected : wakatsukiGraph.IsStronglyConnected := by
  rw [wakatsukiGraph.isStronglyConnected_iff]
  intro u v
  refine lt_of_le_of_lt (wakatsukiGraph.edist_triangle u (0, 0) v) ?_
  rw [wakatsukiGraph_isUndirected.edist_comm u (0, 0)]
  exact ENat.add_lt_top.mpr ⟨edist_zero_to_any u, edist_zero_to_any v⟩

/-! ### 5. Periodic-Quotient Walkability Endpoint Counterexample -/

/-- On the loop-free quotient `Q := wakatsukiGraph.quotientGraph WakatsukiLattice` of the strongly
connected, unweighted, undirected `2`-dimensional Wakatsuki periodic graph, taking the zero-length
path `q₀` at orbit `v'_2` and the simple `2`-cycle `c = e'_0 e'_4` between `v'_0` and `v'_1`
produces a walk `q' = c` satisfying `q'.toChain = q₀.toChain + ∑ a(q) q.toChain` without endpoint
matching, while no support-intersecting ordering of `a.support` starting from `q₀.support` exists.
-/
theorem wakatsukiGraph_counterexample_chain_eq_without_endpoints :
    let Q := wakatsukiGraph.quotientGraph WakatsukiLattice
    wakatsukiGraph.IsPeriodicGraph WakatsukiLattice 2 ∧
      wakatsukiGraph.IsUnweighted ∧
      wakatsukiGraph.IsUndirected ∧
      wakatsukiGraph.IsStronglyConnected ∧
      (∀ qe, Q.src qe ≠ Q.tgt qe) ∧
      ∃ (q₀ : Q.Walk) (a : Q.cycles →₀ ℕ),
        q₀.IsPath ∧
        (∃ q' : Q.Walk, q'.toChain = q₀.toChain + a.sum (fun c k ↦ (k : ℤ) • c.1.toChain)) ∧
        ¬ ∃ cs : List Q.cycles,
          {c | c ∈ cs} = (a.support : Set Q.cycles) ∧
          ∀ k : Fin cs.length,
            ((q₀.support ∪ ⋃ (i : Fin cs.length) (_ : i.1 < k.1), (cs.get i).1.support) ∩
              (cs.get k).1.support).Nonempty := by
  classical
  set Q := wakatsukiGraph.quotientGraph WakatsukiLattice
  have hnoloop : ∀ qe, Q.src qe ≠ Q.tgt qe := by
    intro qe
    obtain ⟨⟨i, x⟩, rfl⟩ := quotEdgeMk_surjective WakatsukiLattice qe
    intro hEq
    have hidx : wakatsukiEdgeSrcIdx i = wakatsukiEdgeTgtIdx i :=
      congrArg quotVertexWakatsukiEquiv hEq
    exact (by decide : ∀ k : Fin 10, wakatsukiEdgeSrcIdx k ≠ wakatsukiEdgeTgtIdx k) i hidx
  let v₀ : QuotVertex WakatsukiLattice WakatsukiVertex := quotVertexMk WakatsukiLattice (0, 0)
  let v₁ : QuotVertex WakatsukiLattice WakatsukiVertex := quotVertexMk WakatsukiLattice (1, 0)
  let v₂ : QuotVertex WakatsukiLattice WakatsukiVertex :=
    quotVertexMk WakatsukiLattice wakatsukiBasepoint
  let e₀ : QuotEdge WakatsukiLattice WakatsukiEdge := quotEdgeMk WakatsukiLattice (0, 0)
  let e₄ : QuotEdge WakatsukiLattice WakatsukiEdge := quotEdgeMk WakatsukiLattice (4, 0)
  have he₀_src : Q.src e₀ = v₀ := rfl
  have he₀_tgt : Q.tgt e₀ = v₁ := by
    change quotVertexMk WakatsukiLattice (wakatsukiGraph.tgt (0, 0)) = v₁
    rw [wakatsukiGraph_tgt_zero]
  have he₄_src : Q.src e₄ = v₁ := rfl
  have he₄_tgt : Q.tgt e₄ = v₀ := by
    change quotVertexMk WakatsukiLattice (wakatsukiGraph.tgt (4, 0)) = v₀
    rw [wakatsukiGraph_tgt_four]
  have hv₁₀ : v₁ ≠ v₀ := fun h ↦
    absurd (congrArg quotVertexWakatsukiEquiv h) (by decide)
  let c : Q.Walk := Walk.cons e₀ (Walk.single Q e₄) (he₀_tgt.trans he₄_src.symm)
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨by simp [c], by simp [c, he₀_src, he₄_tgt], ?_⟩
    simp [c, he₀_tgt, he₄_tgt, hv₁₀]
  let cSub : Q.cycles := ⟨c, hc⟩
  let q₀ : Q.Walk := Walk.nil Q v₂
  let a : Q.cycles →₀ ℕ := Finsupp.single cSub 1
  have hchain_eq : c.toChain = q₀.toChain + a.sum (fun d k ↦ (k : ℤ) • d.1.toChain) := by
    dsimp only [q₀, a]
    rw [Walk.toChain_nil, zero_add,
      Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_smul]), Nat.cast_one, one_smul]
  refine ⟨instIsPeriodicGraphWakatsukiGraph, wakatsukiGraph_isUnweighted,
    wakatsukiGraph_isUndirected, wakatsukiGraph_isStronglyConnected, hnoloop, q₀, a,
    Walk.isPath_nil Q v₂, ⟨c, hchain_eq⟩, ?_⟩
  rintro ⟨cs, hset, hchain⟩
  have hc_mem : cSub ∈ {x | x ∈ cs} := by
    rw [hset, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero
  let k0 : Fin cs.length := ⟨0, List.length_pos_of_mem hc_mem⟩
  have hk0_eq : cs.get k0 = cSub := Finset.mem_singleton.mp
    (Finsupp.support_single_subset ((Set.ext_iff.mp hset _).mp (List.get_mem cs k0)))
  obtain ⟨w, hw0, hwc⟩ := hchain k0
  have hw_v₂ : w = v₂ := by
    rcases hw0 with hw_nil | hw_lt
    · exact Set.mem_singleton_iff.mp (by simpa only [q₀, Walk.nil_support] using hw_nil)
    · simp only [k0, Set.mem_iUnion, not_lt_zero, IsEmpty.exists_iff, exists_false] at hw_lt
  rw [hk0_eq, hw_v₂] at hwc
  have hc_supp : v₂ ∈ ({v₀, v₁} : Set (QuotVertex WakatsukiLattice WakatsukiVertex)) := by
    have hmem : v₂ ∈ c.vertexList := hwc
    simp only [c, Walk.cons_vertexList, Walk.single_vertexList, he₀_src, he₄_src, he₄_tgt,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  rcases hc_supp with h20 | h21
  · exact absurd (congrArg quotVertexWakatsukiEquiv h20) (by decide)
  · exact absurd (congrArg quotVertexWakatsukiEquiv h21) (by decide)

end Papers.arxiv_2310_19569
