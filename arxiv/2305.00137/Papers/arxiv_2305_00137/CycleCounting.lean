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

public import Papers.arxiv_2305_00137.ClassicalSC
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Spatially-Coupled HGP Cycle Structure and Coboundary Gauge Decomposition

Formalization of Section V.B of Yang–Calderbank, *Spatially-Coupled QLDPC Codes*
(`arXiv:2305.00137v6`), up through rigid cycle structure and Examples 10–11:

1. HGP base matrix `hgpBaseMatrix`, 1D/2D partitioning matrices `hgpPartition`/`hgpPartition2D`,
   and the graph isomorphism `tannerGraph (hgpBaseMatrix A B) ≃g (tannerGraph A) □ (tannerGraph B)`.
2. Coboundary gauge decomposition (`hgp_edge_weight_gauge`, `hgp_closedWalk_altSum_eq_add`),
   splitting every closed walk's alternating sum into the sum of its `A`- and `B`-factor sums.
3. General rigid 4-cycles (`rigidCycle4_card`), rigid walk characterization
   (`isRigidWalk_iff_signedEdgeCount_eq_zero`), Example 10 (blue/red/green rigid cycles,
   `ex11_*`), and Example 11 (Fig. 5(a)–(b) flexible 6- and 8-cycle decompositions, `ex12_*`).

Flexible 8-cycle enumeration (`C₆ □ K₂` and `C₄ □ C₄` partitioning patterns) and Lemma 2 follow
in `Papers.arxiv_2305_00137.FlexibleCycles`.

All proofs use only standard Lean axioms.
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker

namespace Papers.arxiv_2305_00137

/-! ### 1. HGP base matrix, partitioning matrices, and Tanner graph box product -/

section HGPBoxProd

/-- Decidability of adjacency in `tannerGraph H`. -/
instance instDecidableRelTannerGraphAdj {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) :
    DecidableRel (tannerGraph H).Adj
  | Sum.inl i, Sum.inr j => decidable_of_iff (H i j = 1) (tannerGraph_adj_inl_inr H i j).symm
  | Sum.inr j, Sum.inl i => decidable_of_iff (H i j = 1) (tannerGraph_adj_inr_inl H j i).symm
  | Sum.inl i₁, Sum.inl i₂ => isFalse (tannerGraph_adj_inl_inl H i₁ i₂)
  | Sum.inr j₁, Sum.inr j₂ => isFalse (tannerGraph_adj_inr_inr H j₁ j₂)

/-- Number of nonzero entries (Tanner-graph edges) of a binary matrix `H`. -/
def numEdges {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin n ↦ H p.1 p.2 = 1).card

@[simp] theorem numEdges_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) :
    numEdges H = (Finset.univ.filter fun p : Fin r × Fin n ↦ H p.1 p.2 = 1).card := rfl

section HGPDefs
variable {r₁ n₁ r₂ n₂ : ℕ}

/-- HGP base parity-check matrix matching the four Kronecker blocks in eq. (58)
(`eqn: cyc opt sc hgp`; cf. `cons: HGP` eqs. (45), (48)). -/
def hgpBaseMatrix (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix ((Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁))
      ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) (ZMod 2) :=
  Matrix.fromBlocks
    ((1 : Matrix (Fin n₂) (Fin n₂) (ZMod 2)) ⊗ₖ A)
    (Bᵀ ⊗ₖ (1 : Matrix (Fin r₁) (Fin r₁) (ZMod 2)))
    (B ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) (ZMod 2)))
    ((1 : Matrix (Fin r₂) (Fin r₂) (ZMod 2)) ⊗ₖ Aᵀ)

@[simp] theorem hgpBaseMatrix_inl_inl (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (j₂ j₂' : Fin n₂) (i₁ : Fin r₁) (j₁ : Fin n₁) :
    hgpBaseMatrix A B (Sum.inl (j₂, i₁)) (Sum.inl (j₂', j₁)) =
      if j₂ = j₂' then A i₁ j₁ else 0 := by
  simp [hgpBaseMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

@[simp] theorem hgpBaseMatrix_inl_inr (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (j₂ : Fin n₂) (i₁ i₁' : Fin r₁) (i₂ : Fin r₂) :
    hgpBaseMatrix A B (Sum.inl (j₂, i₁)) (Sum.inr (i₂, i₁')) =
      if i₁ = i₁' then B i₂ j₂ else 0 := by
  simp [hgpBaseMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

@[simp] theorem hgpBaseMatrix_inr_inl (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (i₂ : Fin r₂) (j₁ j₁' : Fin n₁) (j₂ : Fin n₂) :
    hgpBaseMatrix A B (Sum.inr (i₂, j₁)) (Sum.inl (j₂, j₁')) =
      if j₁ = j₁' then B i₂ j₂ else 0 := by
  simp [hgpBaseMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

@[simp] theorem hgpBaseMatrix_inr_inr (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (i₂ i₂' : Fin r₂) (j₁ : Fin n₁) (i₁ : Fin r₁) :
    hgpBaseMatrix A B (Sum.inr (i₂, j₁)) (Sum.inr (i₂', i₁)) =
      if i₂ = i₂' then A i₁ j₁ else 0 := by
  simp [hgpBaseMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Vertex bijection between the HGP Tanner graph and `(Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)`. -/
def hgpVertexEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    (((Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁)) ⊕ ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁))) ≃
      ((Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)) where
  toFun
    | Sum.inl (Sum.inl (j₂, i₁)) => (Sum.inl i₁, Sum.inr j₂)
    | Sum.inl (Sum.inr (i₂, j₁)) => (Sum.inr j₁, Sum.inl i₂)
    | Sum.inr (Sum.inl (j₂, j₁)) => (Sum.inr j₁, Sum.inr j₂)
    | Sum.inr (Sum.inr (i₂, i₁)) => (Sum.inl i₁, Sum.inl i₂)
  invFun
    | (Sum.inl i₁, Sum.inr j₂) => Sum.inl (Sum.inl (j₂, i₁))
    | (Sum.inr j₁, Sum.inl i₂) => Sum.inl (Sum.inr (i₂, j₁))
    | (Sum.inr j₁, Sum.inr j₂) => Sum.inr (Sum.inl (j₂, j₁))
    | (Sum.inl i₁, Sum.inl i₂) => Sum.inr (Sum.inr (i₂, i₁))
  left_inv x := by rcases x with ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)) <;> rfl
  right_inv x := by rcases x with ⟨_ | _, _ | _⟩ <;> rfl

@[simp] theorem hgpVertexEquiv_inl_inl (j₂ : Fin n₂) (i₁ : Fin r₁) :
    hgpVertexEquiv r₁ n₁ r₂ n₂ (Sum.inl (Sum.inl (j₂, i₁))) = (Sum.inl i₁, Sum.inr j₂) := rfl
@[simp] theorem hgpVertexEquiv_inl_inr (i₂ : Fin r₂) (j₁ : Fin n₁) :
    hgpVertexEquiv r₁ n₁ r₂ n₂ (Sum.inl (Sum.inr (i₂, j₁))) = (Sum.inr j₁, Sum.inl i₂) := rfl
@[simp] theorem hgpVertexEquiv_inr_inl (j₂ : Fin n₂) (j₁ : Fin n₁) :
    hgpVertexEquiv r₁ n₁ r₂ n₂ (Sum.inr (Sum.inl (j₂, j₁))) = (Sum.inr j₁, Sum.inr j₂) := rfl
@[simp] theorem hgpVertexEquiv_inr_inr (i₂ : Fin r₂) (i₁ : Fin r₁) :
    hgpVertexEquiv r₁ n₁ r₂ n₂ (Sum.inr (Sum.inr (i₂, i₁))) = (Sum.inl i₁, Sum.inl i₂) := rfl
@[simp] theorem hgpVertexEquiv_symm_inl_inr (i₁ : Fin r₁) (j₂ : Fin n₂) :
    (hgpVertexEquiv r₁ n₁ r₂ n₂).symm (Sum.inl i₁, Sum.inr j₂) = Sum.inl (Sum.inl (j₂, i₁)) := rfl
@[simp] theorem hgpVertexEquiv_symm_inr_inl (j₁ : Fin n₁) (i₂ : Fin r₂) :
    (hgpVertexEquiv r₁ n₁ r₂ n₂).symm (Sum.inr j₁, Sum.inl i₂) = Sum.inl (Sum.inr (i₂, j₁)) := rfl
@[simp] theorem hgpVertexEquiv_symm_inr_inr (j₁ : Fin n₁) (j₂ : Fin n₂) :
    (hgpVertexEquiv r₁ n₁ r₂ n₂).symm (Sum.inr j₁, Sum.inr j₂) = Sum.inr (Sum.inl (j₂, j₁)) := rfl
@[simp] theorem hgpVertexEquiv_symm_inl_inl (i₁ : Fin r₁) (i₂ : Fin r₂) :
    (hgpVertexEquiv r₁ n₁ r₂ n₂).symm (Sum.inl i₁, Sum.inl i₂) = Sum.inr (Sum.inr (i₂, i₁)) := rfl

/-- Graph isomorphism `tannerGraph (hgpBaseMatrix A B) ≃g (tannerGraph A) □ (tannerGraph B)`. -/
def hgpTannerIsoBoxProd (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    tannerGraph (hgpBaseMatrix A B) ≃g (tannerGraph A) □ (tannerGraph B) where
  toEquiv := hgpVertexEquiv r₁ n₁ r₂ n₂
  map_rel_iff' {u v} := by
    rcases u with ((⟨j₂, i₁⟩ | ⟨i₂, j₁⟩) | (⟨j₂, j₁⟩ | ⟨i₂, i₁⟩)) <;>
    rcases v with ((⟨j₂', i₁'⟩ | ⟨i₂', j₁'⟩) | (⟨j₂', j₁'⟩ | ⟨i₂', i₁'⟩)) <;>
    simp [SimpleGraph.boxProd_adj, eq_comm] <;> split_ifs <;> simp [*]

@[simp] theorem hgpTannerIsoBoxProd_toEquiv (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    (hgpTannerIsoBoxProd A B).toEquiv = hgpVertexEquiv r₁ n₁ r₂ n₂ := rfl

/-- 1D HGP partitioning matrix placing `Pa`, `m - Pb`, `Pb`, and `m - Pa` in the four blocks. -/
def hgpPartition (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) :
    Matrix ((Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁))
      ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) (Fin (m + 1)) :=
  Matrix.fromBlocks
    (Matrix.of fun p q ↦ if p.1 = q.1 then Pa p.2 q.2 else 0)
    (Matrix.of fun p q ↦ if p.2 = q.2 then ⟨m - (Pb q.1 p.1 : ℕ), by omega⟩ else 0)
    (Matrix.of fun p q ↦ if p.2 = q.2 then Pb p.1 q.1 else 0)
    (Matrix.of fun p q ↦ if p.1 = q.1 then ⟨m - (Pa q.2 p.2 : ℕ), by omega⟩ else 0)

@[simp] theorem hgpPartition_inl_inl (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) (j₂ j₂' : Fin n₂) (i₁ : Fin r₁) (j₁ : Fin n₁) :
    hgpPartition m Pa Pb (Sum.inl (j₂, i₁)) (Sum.inl (j₂', j₁)) =
      if j₂ = j₂' then Pa i₁ j₁ else 0 := rfl
@[simp] theorem hgpPartition_inl_inr (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) (j₂ : Fin n₂) (i₁ i₁' : Fin r₁) (i₂ : Fin r₂) :
    hgpPartition m Pa Pb (Sum.inl (j₂, i₁)) (Sum.inr (i₂, i₁')) =
      if i₁ = i₁' then ⟨m - (Pb i₂ j₂ : ℕ), by omega⟩ else 0 := rfl
@[simp] theorem hgpPartition_inr_inl (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) (i₂ : Fin r₂) (j₁ j₁' : Fin n₁) (j₂ : Fin n₂) :
    hgpPartition m Pa Pb (Sum.inr (i₂, j₁)) (Sum.inl (j₂, j₁')) =
      if j₁ = j₁' then Pb i₂ j₂ else 0 := rfl
@[simp] theorem hgpPartition_inr_inr (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) (i₂ i₂' : Fin r₂) (j₁ : Fin n₁) (i₁ : Fin r₁) :
    hgpPartition m Pa Pb (Sum.inr (i₂, j₁)) (Sum.inr (i₂', i₁)) =
      if i₂ = i₂' then ⟨m - (Pa i₁ j₁ : ℕ), by omega⟩ else 0 := rfl

/-- 2D HGP partitioning matrix formed coordinatewise from `Pa` and `Pb`. -/
def hgpPartition2D (m₁ m₂ : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    Matrix ((Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁))
      ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) (Fin (m₁ + 1) × Fin (m₂ + 1)) :=
  Matrix.of fun r c ↦
    (hgpPartition m₁ (Pa.map Prod.fst) (Pb.map Prod.fst) r c,
     hgpPartition m₂ (Pa.map Prod.snd) (Pb.map Prod.snd) r c)

@[simp] theorem hgpPartition2D_map_fst (m₁ m₂ : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    (hgpPartition2D m₁ m₂ Pa Pb).map Prod.fst =
      hgpPartition m₁ (Pa.map Prod.fst) (Pb.map Prod.fst) := rfl
@[simp] theorem hgpPartition2D_map_snd (m₁ m₂ : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    (hgpPartition2D m₁ m₂ Pa Pb).map Prod.snd =
      hgpPartition m₂ (Pa.map Prod.snd) (Pb.map Prod.snd) := rfl

end HGPDefs
end HGPBoxProd

/-! ### 2. Oriented edge weights, walk alternating sums, and coboundary gauge -/

section CoboundaryGauge

section WalkWeights
variable {ι κ : Type*} {H : Matrix ι κ (ZMod 2)}

/-- Oriented edge weight on `tannerGraph H`: `+P i j` on `VN j → CN i`, `-P i j` on
`CN i → VN j`, and `0` otherwise. -/
def tannerEdgeWeight {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) : ι ⊕ κ → ι ⊕ κ → ℤ
  | Sum.inr j, Sum.inl i => ((P i j : ℕ) : ℤ)
  | Sum.inl i, Sum.inr j => -((P i j : ℕ) : ℤ)
  | _, _ => 0

@[simp] theorem tannerEdgeWeight_inr_inl {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) (j : κ) (i : ι) :
    tannerEdgeWeight P (Sum.inr j) (Sum.inl i) = ((P i j : ℕ) : ℤ) := rfl
@[simp] theorem tannerEdgeWeight_inl_inr {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) (i : ι) (j : κ) :
    tannerEdgeWeight P (Sum.inl i) (Sum.inr j) = -((P i j : ℕ) : ℤ) := rfl
@[simp] theorem tannerEdgeWeight_inl_inl {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) (i₁ i₂ : ι) :
    tannerEdgeWeight P (Sum.inl i₁) (Sum.inl i₂) = 0 := rfl
@[simp] theorem tannerEdgeWeight_inr_inr {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) (j₁ j₂ : κ) :
    tannerEdgeWeight P (Sum.inr j₁) (Sum.inr j₂) = 0 := rfl

theorem tannerEdgeWeight_symm {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) (u v : ι ⊕ κ) :
    tannerEdgeWeight P v u = -tannerEdgeWeight P u v := by cases u <;> cases v <;> simp

/-- Alternating sum of a walk `w` in `tannerGraph H` for a 1D partitioning `P`. -/
def walkAltSum {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) :
    ∀ {u v : ι ⊕ κ}, (tannerGraph H).Walk u v → ℤ
  | _, _, SimpleGraph.Walk.nil => 0
  | u, _, SimpleGraph.Walk.cons (v := x) _ w => tannerEdgeWeight P u x + walkAltSum P w

@[simp] theorem walkAltSum_nil {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) (u : ι ⊕ κ) :
    walkAltSum P (SimpleGraph.Walk.nil (G := tannerGraph H) (u := u)) = 0 := rfl
@[simp] theorem walkAltSum_cons {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) {u x v : ι ⊕ κ}
    (h : (tannerGraph H).Adj u x) (w : (tannerGraph H).Walk x v) :
    walkAltSum P (SimpleGraph.Walk.cons h w) = tannerEdgeWeight P u x + walkAltSum P w := rfl
@[simp] theorem walkAltSum_copy {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) {u v u' v' : ι ⊕ κ}
    (w : (tannerGraph H).Walk u v) (hu : u = u') (hv : v = v') :
    walkAltSum P (w.copy hu hv) = walkAltSum P w := by subst hu hv; rfl

theorem walkAltSum_eq_sum_darts {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) {u v : ι ⊕ κ}
    (w : (tannerGraph H).Walk u v) :
    walkAltSum P w = (w.darts.map fun d ↦ tannerEdgeWeight P d.fst d.snd).sum := by
  induction w with | nil => simp | cons h w ih => simp [ih]

@[simp] theorem walkAltSum_append {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) {u v x : ι ⊕ κ}
    (w₁ : (tannerGraph H).Walk u v) (w₂ : (tannerGraph H).Walk v x) :
    walkAltSum P (w₁.append w₂) = walkAltSum P w₁ + walkAltSum P w₂ := by
  simp [walkAltSum_eq_sum_darts]

@[simp] theorem walkAltSum_reverse {m : ℕ} (P : Matrix ι κ (Fin (m + 1))) {u v : ι ⊕ κ}
    (w : (tannerGraph H).Walk u v) : walkAltSum P w.reverse = -walkAltSum P w := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkAltSum_append, walkAltSum_cons, walkAltSum_nil,
      add_zero, ih, walkAltSum_cons, tannerEdgeWeight_symm]; omega

@[simp] theorem walkAltSum_rotate [DecidableEq ι] [DecidableEq κ] {m : ℕ}
    (P : Matrix ι κ (Fin (m + 1))) {u v : ι ⊕ κ} (w : (tannerGraph H).Walk u u)
    (hv : v ∈ w.support) : walkAltSum P (w.rotate v hv) = walkAltSum P w := by
  rw [walkAltSum_eq_sum_darts, walkAltSum_eq_sum_darts]
  exact ((w.rotate_darts v hv).perm.map _).sum_eq

/-- 2D integer alternating sum of a walk in `tannerGraph H`. -/
def walkAltSum2D {m₁ m₂ : ℕ} (P : Matrix ι κ (Fin (m₁ + 1) × Fin (m₂ + 1))) {u v : ι ⊕ κ}
    (w : (tannerGraph H).Walk u v) : ℤ × ℤ :=
  (walkAltSum (P.map Prod.fst) w, walkAltSum (P.map Prod.snd) w)

@[simp] theorem walkAltSum2D_def {m₁ m₂ : ℕ} (P : Matrix ι κ (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u v : ι ⊕ κ} (w : (tannerGraph H).Walk u v) :
    walkAltSum2D P w = (walkAltSum (P.map Prod.fst) w, walkAltSum (P.map Prod.snd) w) := rfl

/-- 2D alternating sum reduced modulo `(L₁, L₂)` of a walk in `tannerGraph H`. -/
def walkAltSum2DMod {m₁ m₂ : ℕ} (L₁ L₂ : ℕ) (P : Matrix ι κ (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u v : ι ⊕ κ} (w : (tannerGraph H).Walk u v) : ZMod L₁ × ZMod L₂ :=
  ((walkAltSum (P.map Prod.fst) w : ZMod L₁), (walkAltSum (P.map Prod.snd) w : ZMod L₂))

@[simp] theorem walkAltSum2DMod_def {m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (P : Matrix ι κ (Fin (m₁ + 1) × Fin (m₂ + 1))) {u v : ι ⊕ κ} (w : (tannerGraph H).Walk u v) :
    walkAltSum2DMod L₁ L₂ P w =
      ((walkAltSum (P.map Prod.fst) w : ZMod L₁), (walkAltSum (P.map Prod.snd) w : ZMod L₂)) := rfl

end WalkWeights

/-- Closed base Tanner walk of length `2 * g` associated with a `CycleCandidate`. -/
def CycleCandidate.baseWalk {r n g : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate H g) :
    (tannerGraph H).Walk (Sum.inr (C.cols ⟨0, by have := C.hg; omega⟩))
      (Sum.inr (C.cols ⟨0, by have := C.hg; omega⟩)) :=
  (tannerWalk H g C.colAt C.rows
    (fun k ↦ by rw [CycleCandidate.colAt_castSucc]; exact C.edge_left k)
    (fun k ↦ by rw [CycleCandidate.colAt_succ]; exact C.edge_right_next k)).copy
    (by simp) (by simp)

@[simp] theorem CycleCandidate.baseWalk_length {r n g : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate H g) : C.baseWalk.length = 2 * g := by simp [CycleCandidate.baseWalk]

private theorem walkAltSum_tannerWalk {ι κ : Type*} {H : Matrix ι κ (ZMod 2)} {m : ℕ}
    (P : Matrix ι κ (Fin (m + 1))) :
    ∀ (k : ℕ) (u : Fin (k + 1) → κ) (v : Fin k → ι)
      (hl : ∀ i : Fin k, H (v i) (u i.castSucc) = 1) (hr : ∀ i : Fin k, H (v i) (u i.succ) = 1),
      walkAltSum P (tannerWalk H k u v hl hr) =
        ∑ i : Fin k, (((P (v i) (u i.castSucc) : ℕ) : ℤ) - ((P (v i) (u i.succ) : ℕ) : ℤ))
  | 0, _, _, _, _ => by change walkAltSum P SimpleGraph.Walk.nil = _; simp
  | k + 1, u, v, hl, hr => by
    change tannerEdgeWeight P (Sum.inr (u 0)) (Sum.inl (v 0)) +
      (tannerEdgeWeight P (Sum.inl (v 0)) (Sum.inr (u (Fin.succ 0))) +
        walkAltSum P (tannerWalk H k (fun i ↦ u i.succ) (fun i ↦ v i.succ)
          (fun i ↦ hl i.succ) (fun i ↦ hr i.succ))) = _
    rw [walkAltSum_tannerWalk P k, Fin.sum_univ_succ]
    simp only [tannerEdgeWeight_inr_inl, tannerEdgeWeight_inl_inr, Fin.castSucc_zero,
      Fin.succ_castSucc]; ring

/-- `walkAltSum` on `C.baseWalk` agrees with `CycleCandidate.altSumInt`. -/
theorem walkAltSum_baseWalk_eq_altSumInt {r n g m : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate H g) (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) :
    walkAltSum P C.baseWalk = C.altSumInt P := by
  change walkAltSum P ((tannerWalk H g C.colAt C.rows _ _).copy _ _) = _
  rw [walkAltSum_copy, walkAltSum_tannerWalk]
  change (∑ i : Fin g, (((P (C.rows i) (C.colAt i.castSucc) : ℕ) : ℤ) -
      ((P (C.rows i) (C.colAt i.succ) : ℕ) : ℤ))) =
    ∑ i : Fin g, (((P (C.rows i) (C.cols i) : ℕ) : ℤ) -
      ((P (C.rows i) (C.cols (C.nextIdx i)) : ℕ) : ℤ))
  simp only [CycleCandidate.colAt_castSucc, CycleCandidate.colAt_succ]

section Gauge
variable {r₁ n₁ r₂ n₂ : ℕ}

/-- Oriented HGP edge weight transported to `(Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)`. -/
def hgpEdgeWeight (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    (u v : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)) : ℤ :=
  tannerEdgeWeight (hgpPartition m Pa Pb)
    ((hgpVertexEquiv r₁ n₁ r₂ n₂).symm u) ((hgpVertexEquiv r₁ n₁ r₂ n₂).symm v)

@[simp] theorem hgpEdgeWeight_def (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) (u v : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)) :
    hgpEdgeWeight m Pa Pb u v = tannerEdgeWeight (hgpPartition m Pa Pb)
      ((hgpVertexEquiv r₁ n₁ r₂ n₂).symm u) ((hgpVertexEquiv r₁ n₁ r₂ n₂).symm v) := rfl

/-- Alternating sum of a walk in `(tannerGraph A) □ (tannerGraph B)` for `hgpPartition`. -/
def boxWalkAltSum {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) :
    ∀ {u v : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)},
      ((tannerGraph A) □ (tannerGraph B)).Walk u v → ℤ
  | _, _, SimpleGraph.Walk.nil => 0
  | u, _, SimpleGraph.Walk.cons (v := x) _ w => hgpEdgeWeight m Pa Pb u x + boxWalkAltSum m Pa Pb w

@[simp] theorem boxWalkAltSum_nil {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    (u : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)) :
    boxWalkAltSum m Pa Pb
      (SimpleGraph.Walk.nil (G := (tannerGraph A) □ (tannerGraph B)) (u := u)) = 0 := rfl
@[simp] theorem boxWalkAltSum_cons {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    {u x v : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)}
    (h : ((tannerGraph A) □ (tannerGraph B)).Adj u x)
    (w : ((tannerGraph A) □ (tannerGraph B)).Walk x v) :
    boxWalkAltSum m Pa Pb (SimpleGraph.Walk.cons h w) =
      hgpEdgeWeight m Pa Pb u x + boxWalkAltSum m Pa Pb w := rfl

theorem walkAltSum_eq_boxWalkAltSum_map {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    {u v} (W : (tannerGraph (hgpBaseMatrix A B)).Walk u v) :
    walkAltSum (hgpPartition m Pa Pb) W =
      boxWalkAltSum m Pa Pb (W.map (hgpTannerIsoBoxProd A B).toHom) := by
  induction W with
  | nil => rfl
  | cons h W ih =>
    simp only [SimpleGraph.Walk.map_cons, walkAltSum_cons, boxWalkAltSum_cons, ih,
      hgpEdgeWeight_def]; congr 1
    change tannerEdgeWeight (hgpPartition m Pa Pb) _ _ = tannerEdgeWeight (hgpPartition m Pa Pb)
      ((hgpVertexEquiv r₁ n₁ r₂ n₂).symm (hgpVertexEquiv r₁ n₁ r₂ n₂ _))
      ((hgpVertexEquiv r₁ n₁ r₂ n₂).symm (hgpVertexEquiv r₁ n₁ r₂ n₂ _)); simp

/-- Vertex gauge potential `φ` on `(tannerGraph A) □ (tannerGraph B)`: `m` on `(inl, inl)` VNs,
`0` elsewhere. -/
def hgpGauge (m : ℕ) : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂) → ℤ
  | (Sum.inl _, Sum.inl _) => (m : ℤ)
  | _ => 0

@[simp] theorem hgpGauge_inl_inl (m : ℕ) (i₁ : Fin r₁) (i₂ : Fin r₂) :
    hgpGauge m ((Sum.inl i₁ : Fin r₁ ⊕ Fin n₁), (Sum.inl i₂ : Fin r₂ ⊕ Fin n₂)) = (m : ℤ) := rfl
@[simp] theorem hgpGauge_inl_inr (m : ℕ) (i₁ : Fin r₁) (j₂ : Fin n₂) :
    hgpGauge m ((Sum.inl i₁ : Fin r₁ ⊕ Fin n₁), (Sum.inr j₂ : Fin r₂ ⊕ Fin n₂)) = 0 := rfl
@[simp] theorem hgpGauge_inr_inl (m : ℕ) (j₁ : Fin n₁) (i₂ : Fin r₂) :
    hgpGauge m ((Sum.inr j₁ : Fin r₁ ⊕ Fin n₁), (Sum.inl i₂ : Fin r₂ ⊕ Fin n₂)) = 0 := rfl
@[simp] theorem hgpGauge_inr_inr (m : ℕ) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    hgpGauge m ((Sum.inr j₁ : Fin r₁ ⊕ Fin n₁), (Sum.inr j₂ : Fin r₂ ⊕ Fin n₂)) = 0 := rfl

/-- **Coboundary gauge identity on edges** of `(tannerGraph A) □ (tannerGraph B)`. -/
theorem hgp_edge_weight_gauge {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    {u v : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)}
    (h : ((tannerGraph A) □ (tannerGraph B)).Adj u v) :
    (u.2 = v.2 →
      hgpEdgeWeight m Pa Pb u v + hgpGauge m v - hgpGauge m u = tannerEdgeWeight Pa u.1 v.1) ∧
    (u.1 = v.1 →
      hgpEdgeWeight m Pa Pb u v + hgpGauge m v - hgpGauge m u = tannerEdgeWeight Pb u.2 v.2) := by
  constructor
  · intro h2; rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; dsimp at h2; subst h2
    rcases u1 with i₁ | j₁ <;> rcases v1 with i₁' | j₁' <;> rcases u2 with i₂ | j₂ <;>
      simp [SimpleGraph.boxProd_adj] at h ⊢ <;> omega
  · intro h1; rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; dsimp at h1; subst h1
    rcases u1 with i₁ | j₁ <;> rcases u2 with i₂ | j₂ <;> rcases v2 with i₂' | j₂' <;>
      simp [SimpleGraph.boxProd_adj] at h ⊢ <;> omega

/-- **Coboundary gauge identity on walks** in `(tannerGraph A) □ (tannerGraph B)`. -/
theorem hgp_walk_altSum_gauge {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    {u v : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)}
    (w : ((tannerGraph A) □ (tannerGraph B)).Walk u v) :
    boxWalkAltSum m Pa Pb w + hgpGauge m v - hgpGauge m u =
      walkAltSum Pa w.ofBoxProdLeft + walkAltSum Pb w.ofBoxProdRight := by
  induction w with
  | nil => simp [SimpleGraph.Walk.ofBoxProdLeft, SimpleGraph.Walk.ofBoxProdRight]
  | @cons u x v h w ih =>
    have hg := hgp_edge_weight_gauge m Pa Pb h; rw [SimpleGraph.boxProd_adj] at h
    rcases h with ⟨hA, h2⟩ | ⟨hB, h1⟩
    · have hleft : (SimpleGraph.Walk.cons h w).ofBoxProdLeft =
          SimpleGraph.Walk.cons hA w.ofBoxProdLeft := by
        simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases, hA, h2]
      have hnotB : ¬(tannerGraph B).Adj u.2 x.2 := by
        rw [h2]; exact (tannerGraph B).loopless.irrefl _
      have hright : walkAltSum Pb (SimpleGraph.Walk.cons h w).ofBoxProdRight =
          walkAltSum Pb w.ofBoxProdRight := by
        have hstep : (SimpleGraph.Walk.cons h w).ofBoxProdRight = h2.symm ▸ w.ofBoxProdRight := by
          simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases, hnotB]
        rw [hstep]; rcases u with ⟨u1, u2⟩; rcases x with ⟨x1, x2⟩; dsimp at h2; subst h2; rfl
      rw [boxWalkAltSum_cons, hleft, walkAltSum_cons, hright]; have := hg.1 h2; linarith
    · have hnotA : ¬(tannerGraph A).Adj u.1 x.1 := by
        rw [h1]; exact (tannerGraph A).loopless.irrefl _
      have hleft : walkAltSum Pa (SimpleGraph.Walk.cons h w).ofBoxProdLeft =
          walkAltSum Pa w.ofBoxProdLeft := by
        have hstep : (SimpleGraph.Walk.cons h w).ofBoxProdLeft = h1.symm ▸ w.ofBoxProdLeft := by
          simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases, hnotA]
        rw [hstep]; rcases u with ⟨u1, u2⟩; rcases x with ⟨x1, x2⟩; dsimp at h1; subst h1; rfl
      have hright : (SimpleGraph.Walk.cons h w).ofBoxProdRight =
          SimpleGraph.Walk.cons hB w.ofBoxProdRight := by
        simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases, hB, h1]
      rw [boxWalkAltSum_cons, hleft, hright, walkAltSum_cons]; have := hg.2 h1; linarith

/-- **Fundamental alternating-sum decomposition (1D)** on closed walks in the HGP Tanner graph. -/
theorem hgp_closedWalk_altSum_eq_add {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    {u} (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) :
    walkAltSum (hgpPartition m Pa Pb) W =
      walkAltSum Pa (W.map (hgpTannerIsoBoxProd A B).toHom).ofBoxProdLeft +
        walkAltSum Pb (W.map (hgpTannerIsoBoxProd A B).toHom).ofBoxProdRight := by
  rw [walkAltSum_eq_boxWalkAltSum_map]
  have h := hgp_walk_altSum_gauge m Pa Pb (W.map (hgpTannerIsoBoxProd A B).toHom); linarith

/-- **Fundamental alternating-sum decomposition (2D, integer)**. -/
theorem hgp_closedWalk_altSum2D_eq_add {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m₁ m₂ : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u} (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) :
    walkAltSum2D (hgpPartition2D m₁ m₂ Pa Pb) W =
      walkAltSum2D Pa (W.map (hgpTannerIsoBoxProd A B).toHom).ofBoxProdLeft +
        walkAltSum2D Pb (W.map (hgpTannerIsoBoxProd A B).toHom).ofBoxProdRight := by
  ext
  · simpa [walkAltSum2D_def] using
      hgp_closedWalk_altSum_eq_add m₁ (Pa.map Prod.fst) (Pb.map Prod.fst) W
  · simpa [walkAltSum2D_def] using
      hgp_closedWalk_altSum_eq_add m₂ (Pa.map Prod.snd) (Pb.map Prod.snd) W

/-- **Fundamental alternating-sum decomposition (2D, mod `(L₁, L₂)`)**. -/
theorem hgp_closedWalk_altSum2DMod_eq_add {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m₁ m₂ L₁ L₂ : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u} (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) :
    walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) W =
      walkAltSum2DMod L₁ L₂ Pa (W.map (hgpTannerIsoBoxProd A B).toHom).ofBoxProdLeft +
        walkAltSum2DMod L₁ L₂ Pb (W.map (hgpTannerIsoBoxProd A B).toHom).ofBoxProdRight := by
  ext
  · simp [walkAltSum2DMod_def,
      hgp_closedWalk_altSum_eq_add m₁ (Pa.map Prod.fst) (Pb.map Prod.fst) W]
  · simp [walkAltSum2DMod_def,
      hgp_closedWalk_altSum_eq_add m₂ (Pa.map Prod.snd) (Pb.map Prod.snd) W]

end Gauge

/-- Signed traversal multiplicity of edge `(i, j)` along a walk `w` in `tannerGraph H`. -/
def walkSignedEdgeCount {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u v : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u v) (p : Fin r × Fin n) : ℤ :=
  (w.darts.map fun d ↦
    if d.fst = Sum.inr p.2 ∧ d.snd = Sum.inl p.1 then (1 : ℤ)
    else if d.fst = Sum.inl p.1 ∧ d.snd = Sum.inr p.2 then -1 else 0).sum

@[simp] theorem walkSignedEdgeCount_nil {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (u : Fin r ⊕ Fin n) (p : Fin r × Fin n) :
    walkSignedEdgeCount (SimpleGraph.Walk.nil (G := tannerGraph H) (u := u)) p = 0 := rfl
@[simp] theorem walkSignedEdgeCount_append {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u v x : Fin r ⊕ Fin n} (w₁ : (tannerGraph H).Walk u v) (w₂ : (tannerGraph H).Walk v x)
    (p : Fin r × Fin n) :
    walkSignedEdgeCount (w₁.append w₂) p = walkSignedEdgeCount w₁ p + walkSignedEdgeCount w₂ p := by
  simp [walkSignedEdgeCount]
@[simp] theorem walkSignedEdgeCount_rotate {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u v : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u u) (hv : v ∈ w.support) (p : Fin r × Fin n) :
    walkSignedEdgeCount (w.rotate v hv) p = walkSignedEdgeCount w p := by
  simpa [walkSignedEdgeCount] using ((w.rotate_darts v hv).perm.map _).sum_eq

theorem walkAltSum_eq_sum_signedEdgeCount {r n m : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) {u v : Fin r ⊕ Fin n}
    (w : (tannerGraph H).Walk u v) :
    walkAltSum P w = ∑ p : Fin r × Fin n, walkSignedEdgeCount w p * ((P p.1 p.2 : ℕ) : ℤ) := by
  induction w with
  | nil => simp
  | @cons u x v h w ih =>
    rw [walkAltSum_cons, ih]
    have hstep : ∀ p : Fin r × Fin n, walkSignedEdgeCount (SimpleGraph.Walk.cons h w) p =
        (if u = Sum.inr p.2 ∧ x = Sum.inl p.1 then (1 : ℤ)
         else if u = Sum.inl p.1 ∧ x = Sum.inr p.2 then -1 else 0) +
        walkSignedEdgeCount w p := fun _ ↦ rfl
    simp_rw [hstep, add_mul, Finset.sum_add_distrib]; congr 1
    rcases u with i | j <;> rcases x with i' | j'
    · exact absurd h (tannerGraph_adj_inl_inl H i i')
    · rw [Finset.sum_eq_single (i, j')]
      · simp
      · intro p _ hp
        have : ¬(i = p.1 ∧ j' = p.2) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ (i, j')) hm
    · rw [Finset.sum_eq_single (i', j)]
      · simp
      · intro p _ hp
        have : ¬(j = p.2 ∧ i' = p.1) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h2.symm h1.symm)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ (i', j)) hm
    · exact absurd h (tannerGraph_adj_inr_inr H j j')

private theorem sum_indicator_fin2_eq {r n : ℕ} (f : Fin r × Fin n → ℤ) (p : Fin r × Fin n) :
    (∑ q : Fin r × Fin n,
      f q * (((Matrix.of fun i j ↦ if (i, j) = p then (1 : Fin 2) else 0) q.1 q.2 : ℕ) : ℤ)) =
      f p := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · intro hm; exact absurd (Finset.mem_univ p) hm

/-- A closed walk in `tannerGraph (hgpBaseMatrix A B)` is rigid (alternating sum vanishes for all
`m, Pa, Pb`) iff both projected walks have identically zero signed edge counts. -/
theorem isRigidWalk_iff_signedEdgeCount_eq_zero {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {u} (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) :
    (∀ (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
        (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))),
        walkAltSum (hgpPartition m Pa Pb) W = 0) ↔
      (∀ p, walkSignedEdgeCount (W.map (hgpTannerIsoBoxProd A B).toHom).ofBoxProdLeft p = 0) ∧
      (∀ q, walkSignedEdgeCount (W.map (hgpTannerIsoBoxProd A B).toHom).ofBoxProdRight q = 0) := by
  constructor
  · intro hrigid; refine ⟨fun p ↦ ?_, fun q ↦ ?_⟩
    · have h0 := hrigid 1 (Matrix.of fun i j ↦ if (i, j) = p then 1 else 0) 0
      rw [hgp_closedWalk_altSum_eq_add, walkAltSum_eq_sum_signedEdgeCount,
        walkAltSum_eq_sum_signedEdgeCount, sum_indicator_fin2_eq] at h0
      simpa using h0
    · have h0 := hrigid 1 0 (Matrix.of fun i j ↦ if (i, j) = q then 1 else 0)
      rw [hgp_closedWalk_altSum_eq_add, walkAltSum_eq_sum_signedEdgeCount,
        walkAltSum_eq_sum_signedEdgeCount, sum_indicator_fin2_eq] at h0
      simpa using h0
  · rintro ⟨hA, hB⟩ m Pa Pb
    rw [hgp_closedWalk_altSum_eq_add, walkAltSum_eq_sum_signedEdgeCount,
      walkAltSum_eq_sum_signedEdgeCount]
    simp_rw [hA, hB]; simp

end CoboundaryGauge

/-! ### 3. Rigid cycles, Example 10 (`ex11_*`), and Example 11 (`ex12_*`) -/

section RigidAndExamples

/-- Decidability of adjacency in a graph Cartesian box product `G □ H`. -/
local instance instDecidableRelBoxProdAdj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun _ _ ↦ decidable_of_iff _ SimpleGraph.boxProd_adj.symm

private theorem isCycle_of_length_ge_three_nodup
    {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) : p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    rename_i v; rw [SimpleGraph.Walk.cons_isCycle_iff]
    have hq_support : q.support.Nodup := by simpa using hnodup
    refine ⟨SimpleGraph.Walk.IsPath.mk' hq_support, ?_⟩
    cases q with
    | nil => simp at hlen
    | cons h₁ q₁ =>
      rename_i w; intro hmem; simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem₁
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h.ne rfl
        · have hnil : q₁.Nil := SimpleGraph.Walk.isPath_iff_nil.mp
            (SimpleGraph.Walk.IsPath.mk' (List.nodup_cons.mp hq_support).2)
          cases hnil; simp at hlen
      · exact (List.nodup_cons.mp hq_support).1
          (SimpleGraph.Walk.mem_support_of_mem_edges hmem₁ (Sym2.mem_mk_right u v))

/-- Pull back a walk from `(tannerGraph A) □ (tannerGraph B)` to
`tannerGraph (hgpBaseMatrix A B)`. -/
def ofBoxWalk {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {u v : (Fin r₁ ⊕ Fin n₁) × (Fin r₂ ⊕ Fin n₂)}
    (w : ((tannerGraph A) □ (tannerGraph B)).Walk u v) :
    (tannerGraph (hgpBaseMatrix A B)).Walk
      ((hgpTannerIsoBoxProd A B).symm u) ((hgpTannerIsoBoxProd A B).symm v) :=
  w.map (hgpTannerIsoBoxProd A B).symm.toHom

@[simp] theorem ofBoxWalk_length {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {u v} (w : ((tannerGraph A) □ (tannerGraph B)).Walk u v) :
    (ofBoxWalk w).length = w.length := SimpleGraph.Walk.length_map _ _

theorem ofBoxWalk_isCycle {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {u} {w : ((tannerGraph A) □ (tannerGraph B)).Walk u u} (hw : w.IsCycle) :
    (ofBoxWalk w).IsCycle := hw.map (hgpTannerIsoBoxProd A B).symm.injective

theorem walkAltSum_ofBoxWalk_eq_boxWalkAltSum {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    {u v} (w : ((tannerGraph A) □ (tannerGraph B)).Walk u v) :
    walkAltSum (hgpPartition m Pa Pb) (ofBoxWalk w) = boxWalkAltSum m Pa Pb w := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [ofBoxWalk, SimpleGraph.Walk.map_cons, walkAltSum_cons, ← ofBoxWalk, ih,
      boxWalkAltSum_cons, hgpEdgeWeight_def]; rfl

theorem walkAltSum_ofBoxWalk {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (m : ℕ)
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1))) (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
    {u} (w : ((tannerGraph A) □ (tannerGraph B)).Walk u u) :
    walkAltSum (hgpPartition m Pa Pb) (ofBoxWalk w) =
      walkAltSum Pa w.ofBoxProdLeft + walkAltSum Pb w.ofBoxProdRight := by
  rw [walkAltSum_ofBoxWalk_eq_boxWalkAltSum]
  have h := hgp_walk_altSum_gauge m Pa Pb w; linarith

/-- Canonical rigid 4-cycle in `(tannerGraph A) □ (tannerGraph B)` from edges `(i₁,j₁)`,
`(i₂,j₂)`. -/
def rigidCycle4BoxWalk {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (i₁ : Fin r₁) (j₁ : Fin n₁) (i₂ : Fin r₂) (j₂ : Fin n₂) (hA : A i₁ j₁ = 1) (hB : B i₂ j₂ = 1) :
    ((tannerGraph A) □ (tannerGraph B)).Walk (Sum.inr j₁, Sum.inr j₂) (Sum.inr j₁, Sum.inr j₂) :=
  .cons (SimpleGraph.boxProd_adj_left.mpr ((tannerGraph_adj_inr_inl A j₁ i₁).mpr hA))
    (.cons (SimpleGraph.boxProd_adj_right.mpr ((tannerGraph_adj_inr_inl B j₂ i₂).mpr hB))
      (.cons (SimpleGraph.boxProd_adj_left.mpr ((tannerGraph_adj_inl_inr A i₁ j₁).mpr hA))
        (.cons (SimpleGraph.boxProd_adj_right.mpr ((tannerGraph_adj_inl_inr B i₂ j₂).mpr hB))
          .nil)))

/-- Canonical rigid 4-cycle in `tannerGraph (hgpBaseMatrix A B)`. -/
def rigidCycle4Walk {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (i₁ : Fin r₁) (j₁ : Fin n₁) (i₂ : Fin r₂) (j₂ : Fin n₂) (hA : A i₁ j₁ = 1) (hB : B i₂ j₂ = 1) :=
  ofBoxWalk (rigidCycle4BoxWalk A B i₁ j₁ i₂ j₂ hA hB)

theorem rigidCycle4Walk_isCycle {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (i₁ : Fin r₁) (j₁ : Fin n₁) (i₂ : Fin r₂) (j₂ : Fin n₂) (hA : A i₁ j₁ = 1) (hB : B i₂ j₂ = 1) :
    (rigidCycle4Walk A B i₁ j₁ i₂ j₂ hA hB).IsCycle ∧
      (rigidCycle4Walk A B i₁ j₁ i₂ j₂ hA hB).length = 4 :=
  ⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _
    (by simp [rigidCycle4BoxWalk]) (by simp [rigidCycle4BoxWalk])),
    by simp [rigidCycle4Walk, rigidCycle4BoxWalk]⟩

/-- **General rigid 4-cycle theorem**: every edge pair yields a 4-cycle with zero alternating sum
for all `m, Pa, Pb`. -/
theorem rigidCycle4Walk_altSum_eq_zero {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (i₁ : Fin r₁) (j₁ : Fin n₁) (i₂ : Fin r₂) (j₂ : Fin n₂) (hA : A i₁ j₁ = 1) (hB : B i₂ j₂ = 1)
    (m : ℕ) (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) :
    walkAltSum (hgpPartition m Pa Pb) (rigidCycle4Walk A B i₁ j₁ i₂ j₂ hA hB) = 0 := by
  rw [rigidCycle4Walk, walkAltSum_ofBoxWalk]
  have h1 : walkAltSum Pa (rigidCycle4BoxWalk A B i₁ j₁ i₂ j₂ hA hB).ofBoxProdLeft = 0 := by
    simp [rigidCycle4BoxWalk, SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases, hA]
  have h2 : walkAltSum Pb (rigidCycle4BoxWalk A B i₁ j₁ i₂ j₂ hA hB).ofBoxProdRight = 0 := by
    simp [rigidCycle4BoxWalk, SimpleGraph.Walk.ofBoxProdRight, Or.by_cases, hB]
  omega

/-- Distinct edge pairs in `A` and `B` yield `numEdges A * numEdges B` distinct rigid 4-cycles. -/
theorem rigidCycle4_card {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    let eA := Finset.univ.filter fun p : Fin r₁ × Fin n₁ ↦ A p.1 p.2 = 1
    let eB := Finset.univ.filter fun q : Fin r₂ × Fin n₂ ↦ B q.1 q.2 = 1
    ((eA ×ˢ eB).attach.image fun x ↦
      have hx := Finset.mem_product.mp x.2
      (rigidCycle4BoxWalk A B x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2
        (Finset.mem_filter.mp hx.1).2 (Finset.mem_filter.mp hx.2).2).edges.toFinset).card =
      numEdges A * numEdges B := by
  intro eA eB
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_product, numEdges_def,
    numEdges_def]
  rintro ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hx⟩ ⟨⟨⟨i₁', j₁'⟩, ⟨i₂', j₂'⟩⟩, hx'⟩ heq
  dsimp only at heq
  have hA' : A i₁' j₁' = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx').1).2
  have hB' : B i₂' j₂' = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx').2).2
  have hm1 : s((Sum.inr j₁, Sum.inr j₂), (Sum.inl i₁, Sum.inr j₂)) ∈
      (rigidCycle4BoxWalk A B i₁' j₁' i₂' j₂' hA' hB').edges.toFinset := by
    rw [← heq]; simp [rigidCycle4BoxWalk]
  have hm2 : s((Sum.inl i₁, Sum.inl i₂), (Sum.inr j₁, Sum.inl i₂)) ∈
      (rigidCycle4BoxWalk A B i₁' j₁' i₂' j₂' hA' hB').edges.toFinset := by
    rw [← heq]; simp [rigidCycle4BoxWalk]
  simp only [rigidCycle4BoxWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, Sym2.eq_iff,
    Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false, or_false,
    false_or] at hm1 hm2
  rcases hm1 with ⟨⟨rfl, rfl⟩, rfl, _⟩; rcases hm2 with ⟨⟨_, rfl⟩, _, _⟩; rfl

/-! #### Example 10 (`exam_rigid_cycle.tex`, `ex11_*`) and Example 11 (Fig. 5, `ex12_*`) -/

/-- Base matrix `A` for Example 10 (`SC_QLDPC_QuantumJournal.tex:976`; `ex11BaseA`). -/
def ex11BaseA : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 1], ![1, 1, 0]]
/-- Base matrix `B` for Example 10 (`SC_QLDPC_QuantumJournal.tex:976`; `ex11BaseB`). -/
def ex11BaseB : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 1, 0], ![0, 1, 1]]
/-- Symbolic partitioning matrix `P_a` for Example 10 (`ex11PartA`). -/
def ex11PartA {m : ℕ} (a₁ a₂ a₃ a₄ : Fin (m + 1)) : Matrix (Fin 2) (Fin 3) (Fin (m + 1)) :=
  Matrix.of ![![a₁, 0, a₂], ![a₃, a₄, 0]]
/-- Symbolic partitioning matrix `P_b` for Example 10 (`ex11PartB`). -/
def ex11PartB {m : ℕ} (b₁ b₂ b₃ b₄ : Fin (m + 1)) : Matrix (Fin 2) (Fin 3) (Fin (m + 1)) :=
  Matrix.of ![![b₁, b₂, 0], ![0, b₃, b₄]]

theorem ex11_rigid4_count : numEdges ex11BaseA * numEdges ex11BaseB = 16 := by decide

/-- Blue rigid 4-cycle of Example 10 (eq. (59), `eqn: example rigid cycle`). -/
def ex11BlueWalk := rigidCycle4Walk ex11BaseA ex11BaseB 0 2 1 1 (by decide) (by decide)

/-- Red rigid 6-cycle of Example 10 (eq. (59), `exam_rigid_cycle.tex`) in `boxProd`
coordinates. -/
def ex11RedBoxWalk : ((tannerGraph ex11BaseA) □ (tannerGraph ex11BaseB)).Walk
    (Sum.inr (0 : Fin 3), Sum.inr (2 : Fin 3)) (Sum.inr (0 : Fin 3), Sum.inr (2 : Fin 3)) :=
  .cons (v := (Sum.inl 1, Sum.inr 2)) (by decide) (.cons (v := (Sum.inr 1, Sum.inr 2)) (by decide)
    (.cons (v := (Sum.inr 1, Sum.inl 1)) (by decide) (.cons (v := (Sum.inl 1, Sum.inl 1))
      (by decide) (.cons (v := (Sum.inr 0, Sum.inl 1)) (by decide) (.cons (by decide) .nil)))))

/-- Green rigid 8-cycle of Example 10 (eq. (59), `exam_rigid_cycle.tex`) in `boxProd`
coordinates. -/
def ex11GreenBoxWalk : ((tannerGraph ex11BaseA) □ (tannerGraph ex11BaseB)).Walk
    (Sum.inr (0 : Fin 3), Sum.inr (0 : Fin 3)) (Sum.inr (0 : Fin 3), Sum.inr (0 : Fin 3)) :=
  .cons (v := (Sum.inl 1, Sum.inr 0)) (by decide) (.cons (v := (Sum.inr 1, Sum.inr 0)) (by decide)
    (.cons (v := (Sum.inr 1, Sum.inl 0)) (by decide) (.cons (v := (Sum.inr 1, Sum.inr 1))
      (by decide) (.cons (v := (Sum.inl 1, Sum.inr 1)) (by decide)
        (.cons (v := (Sum.inr 0, Sum.inr 1)) (by decide)
          (.cons (v := (Sum.inr 0, Sum.inl 0)) (by decide) (.cons (by decide) .nil)))))))

/-- Red rigid 6-cycle of Example 10 in HGP Tanner graph coordinates. -/
def ex11RedWalk := ofBoxWalk ex11RedBoxWalk
/-- Green rigid 8-cycle of Example 10 in HGP Tanner graph coordinates. -/
def ex11GreenWalk := ofBoxWalk ex11GreenBoxWalk

/-- All three highlighted cycles of Example 10 (`SC_QLDPC_QuantumJournal.tex:1028`, `ex11_*`)
are genuine simple cycles with zero alternating sum for every partitioning assignment
`a₁..a₄, b₁..b₄, m`. -/
theorem ex11_cycles_rigid {m : ℕ} (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin (m + 1)) :
    let P := hgpPartition m (ex11PartA a₁ a₂ a₃ a₄) (ex11PartB b₁ b₂ b₃ b₄)
    (ex11BlueWalk.IsCycle ∧ ex11BlueWalk.length = 4 ∧ walkAltSum P ex11BlueWalk = 0) ∧
    (ex11RedWalk.IsCycle ∧ ex11RedWalk.length = 6 ∧ walkAltSum P ex11RedWalk = 0) ∧
    (ex11GreenWalk.IsCycle ∧ ex11GreenWalk.length = 8 ∧ walkAltSum P ex11GreenWalk = 0) := by
  have hb := rigidCycle4Walk_isCycle ex11BaseA ex11BaseB 0 2 1 1 (by decide) (by decide)
  refine ⟨⟨hb.1, hb.2, rigidCycle4Walk_altSum_eq_zero _ _ _ _ _ _ _ _ m _ _⟩,
    ⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex11RedWalk, ofBoxWalk_length]; decide, ?_⟩,
    ⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex11GreenWalk, ofBoxWalk_length]; decide, ?_⟩⟩
  · rw [ex11RedWalk, walkAltSum_ofBoxWalk]
    simp [ex11RedBoxWalk, ex11BaseA, ex11BaseB, ex11PartA, ex11PartB,
      SimpleGraph.Walk.ofBoxProdLeft, SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]
  · rw [ex11GreenWalk, walkAltSum_ofBoxWalk]
    simp [ex11GreenBoxWalk, ex11BaseA, ex11BaseB, ex11PartA, ex11PartB,
      SimpleGraph.Walk.ofBoxProdLeft, SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]

/-- Base matrix `1_{2×2}` for Fig. 5(a) of Example 11 (`exam: cycle SC-HGP`; `ex12aBase`). -/
def ex12aBase : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1], ![1, 1]]
/-- Symbolic partitioning `[[a₁,a₃],[a₂,a₄]]` for Fig. 5(a) of Example 11 (`ex12aPart`). -/
def ex12aPart {m : ℕ} (a₁ a₂ a₃ a₄ : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) (Fin (m + 1)) :=
  Matrix.of ![![a₁, a₃], ![a₂, a₄]]

theorem ex12aPart_def {m : ℕ} (a₁ a₂ a₃ a₄ : Fin (m + 1)) :
    ex12aPart a₁ a₂ a₃ a₄ = Matrix.of ![![a₁, a₃], ![a₂, a₄]] := by rfl

/-- Orange flexible 6-cycle of Fig. 5(a) in `boxProd` coordinates. -/
def ex12OrangeBoxWalk : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk
    (Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)) (Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)) :=
  .cons (v := (Sum.inl 0, Sum.inr 1)) (by decide) (.cons (v := (Sum.inr 1, Sum.inr 1)) (by decide)
    (.cons (v := (Sum.inr 1, Sum.inl 0)) (by decide) (.cons (v := (Sum.inl 1, Sum.inl 0))
      (by decide) (.cons (v := (Sum.inr 0, Sum.inl 0)) (by decide) (.cons (by decide) .nil)))))

/-- Green flexible 6-cycle of Fig. 5(a) in `boxProd` coordinates. -/
def ex12GreenBoxWalk : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk
    (Sum.inr (1 : Fin 2), Sum.inr (1 : Fin 2)) (Sum.inr (1 : Fin 2), Sum.inr (1 : Fin 2)) :=
  .cons (v := (Sum.inl 1, Sum.inr 1)) (by decide) (.cons (v := (Sum.inr 0, Sum.inr 1)) (by decide)
    (.cons (v := (Sum.inr 0, Sum.inl 0)) (by decide) (.cons (v := (Sum.inl 0, Sum.inl 0))
      (by decide) (.cons (v := (Sum.inl 0, Sum.inr 1)) (by decide) (.cons (by decide) .nil)))))

/-- Red flexible 8-cycle of Fig. 5(a) in `boxProd` coordinates. -/
def ex12RedBoxWalk : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk
    (Sum.inr (0 : Fin 2), Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2), Sum.inr (0 : Fin 2)) :=
  .cons (v := (Sum.inl 0, Sum.inr 0)) (by decide) (.cons (v := (Sum.inl 0, Sum.inl 0)) (by decide)
    (.cons (v := (Sum.inl 0, Sum.inr 1)) (by decide) (.cons (v := (Sum.inl 0, Sum.inl 1))
      (by decide) (.cons (v := (Sum.inr 1, Sum.inl 1)) (by decide)
        (.cons (v := (Sum.inl 1, Sum.inl 1)) (by decide)
          (.cons (v := (Sum.inl 1, Sum.inr 0)) (by decide) (.cons (by decide) .nil)))))))

/-- Blue flexible 8-cycle of Fig. 5(a) in `boxProd` coordinates. -/
def ex12BlueBoxWalk : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk
    (Sum.inr (0 : Fin 2), Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2), Sum.inr (0 : Fin 2)) :=
  .cons (v := (Sum.inl 0, Sum.inr 0)) (by decide) (.cons (v := (Sum.inl 0, Sum.inl 1)) (by decide)
    (.cons (v := (Sum.inr 1, Sum.inl 1)) (by decide) (.cons (v := (Sum.inl 1, Sum.inl 1))
      (by decide) (.cons (v := (Sum.inl 1, Sum.inr 1)) (by decide)
        (.cons (v := (Sum.inl 1, Sum.inl 0)) (by decide)
          (.cons (v := (Sum.inl 1, Sum.inr 0)) (by decide) (.cons (by decide) .nil)))))))

/-- Orange flexible 6-cycle of Fig. 5(a) in HGP Tanner graph coordinates. -/
def ex12OrangeWalk := ofBoxWalk ex12OrangeBoxWalk
/-- Green flexible 6-cycle of Fig. 5(a) in HGP Tanner graph coordinates. -/
def ex12GreenWalk := ofBoxWalk ex12GreenBoxWalk
/-- Red flexible 8-cycle of Fig. 5(a) in HGP Tanner graph coordinates. -/
def ex12RedWalk := ofBoxWalk ex12RedBoxWalk
/-- Blue flexible 8-cycle of Fig. 5(a) in HGP Tanner graph coordinates. -/
def ex12BlueWalk := ofBoxWalk ex12BlueBoxWalk

/-- Fig. 5(a) of Example 11 (`ex12_*`): orange & green flexible 6-cycles have alternating sum
`s_a`; red & blue flexible 8-cycles have alternating sums `s_a + s_b` and `s_a - s_b`. -/
theorem ex12_fig3a_cycles_and_altSums {m : ℕ} (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin (m + 1)) :
    let P := hgpPartition m (ex12aPart a₁ a₂ a₃ a₄) (ex12aPart b₁ b₂ b₃ b₄)
    let sa : ℤ := (a₁ : ℕ) - (a₂ : ℕ) + (a₄ : ℕ) - (a₃ : ℕ)
    let sb : ℤ := (b₁ : ℕ) - (b₂ : ℕ) + (b₄ : ℕ) - (b₃ : ℕ)
    (ex12OrangeWalk.IsCycle ∧ ex12OrangeWalk.length = 6 ∧ walkAltSum P ex12OrangeWalk = sa) ∧
    (ex12GreenWalk.IsCycle ∧ ex12GreenWalk.length = 6 ∧ walkAltSum P ex12GreenWalk = sa) ∧
    (ex12RedWalk.IsCycle ∧ ex12RedWalk.length = 8 ∧ walkAltSum P ex12RedWalk = sa + sb) ∧
    (ex12BlueWalk.IsCycle ∧ ex12BlueWalk.length = 8 ∧ walkAltSum P ex12BlueWalk = sa - sb) := by
  refine ⟨⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex12OrangeWalk, ofBoxWalk_length]; decide, ?_⟩,
    ⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex12GreenWalk, ofBoxWalk_length]; decide, ?_⟩,
    ⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex12RedWalk, ofBoxWalk_length]; decide, ?_⟩,
    ⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex12BlueWalk, ofBoxWalk_length]; decide, ?_⟩⟩
  · rw [ex12OrangeWalk, walkAltSum_ofBoxWalk]
    simp [ex12OrangeBoxWalk, ex12aBase, ex12aPart, SimpleGraph.Walk.ofBoxProdLeft,
      SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]; ring
  · rw [ex12GreenWalk, walkAltSum_ofBoxWalk]
    simp [ex12GreenBoxWalk, ex12aBase, ex12aPart, SimpleGraph.Walk.ofBoxProdLeft,
      SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]; ring
  · rw [ex12RedWalk, walkAltSum_ofBoxWalk]
    simp [ex12RedBoxWalk, ex12aBase, ex12aPart, SimpleGraph.Walk.ofBoxProdLeft,
      SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]; ring
  · rw [ex12BlueWalk, walkAltSum_ofBoxWalk]
    simp [ex12BlueBoxWalk, ex12aBase, ex12aPart, SimpleGraph.Walk.ofBoxProdLeft,
      SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]; ring

/-- Closure equivalence for the red/blue 8-cycles of Fig. 5(a) modulo `L`
(`ex12_fig3a_closure_iff`). -/
theorem ex12_fig3a_closure_iff {m : ℕ} (L : ℕ) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin (m + 1)) :
    let P := hgpPartition m (ex12aPart a₁ a₂ a₃ a₄) (ex12aPart b₁ b₂ b₃ b₄)
    let sa : ℤ := (a₁ : ℕ) - (a₂ : ℕ) + (a₄ : ℕ) - (a₃ : ℕ)
    let sb : ℤ := (b₁ : ℕ) - (b₂ : ℕ) + (b₄ : ℕ) - (b₃ : ℕ)
    (((walkAltSum P ex12RedWalk : ZMod L) = 0 ∨ (walkAltSum P ex12BlueWalk : ZMod L) = 0) ↔
      ((sa : ZMod L) = (sb : ZMod L) ∨ (sa : ZMod L) = -(sb : ZMod L))) ∧
    (((sa : ZMod L) = 0 ∧ (sb : ZMod L) = 0) →
      (walkAltSum P ex12RedWalk : ZMod L) = 0 ∧ (walkAltSum P ex12BlueWalk : ZMod L) = 0) := by
  have ⟨_, _, ⟨_, _, hred⟩, ⟨_, _, hblue⟩⟩ :=
    ex12_fig3a_cycles_and_altSums a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  dsimp only; rw [hred, hblue]
  generalize (((a₁ : ℕ) : ℤ) - (a₂ : ℕ) + (a₄ : ℕ) - (a₃ : ℕ)) = SA
  generalize (((b₁ : ℕ) : ℤ) - (b₂ : ℕ) + (b₄ : ℕ) - (b₃ : ℕ)) = SB
  rw [Int.cast_add, Int.cast_sub]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2, add_zero], by rw [h1, h2, sub_zero]⟩⟩
  rw [add_eq_zero_iff_eq_neg, sub_eq_zero, or_comm]

/-- Base matrix `A` (`C₆` Tanner graph) for Fig. 5(b) of Example 11 (`flexible_cycle6.tex`;
`ex12bBaseA`). -/
def ex12bBaseA : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]

theorem ex12bBaseA_def :
    ex12bBaseA = Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] := by rfl
/-- Base matrix `B` (`K₂` single edge) for Fig. 5(b) of Example 11 (`ex12bBaseB`). -/
def ex12bBaseB : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of ![![1]]
/-- Symbolic partitioning `P_a` for Fig. 5(b) of Example 11 (`ex12bPartA`). -/
def ex12bPartA {m : ℕ} (a₁ a₂ a₃ a₄ a₅ a₆ : Fin (m + 1)) : Matrix (Fin 3) (Fin 3) (Fin (m + 1)) :=
  Matrix.of ![![a₁, a₂, 0], ![0, a₃, a₄], ![a₆, 0, a₅]]
/-- Symbolic partitioning `P_b` for Fig. 5(b) of Example 11 (`ex12bPartB`). -/
def ex12bPartB {m : ℕ} (b : Fin (m + 1)) : Matrix (Fin 1) (Fin 1) (Fin (m + 1)) := Matrix.of ![![b]]

/-- Red `(4, 2)` flexible 8-cycle of Fig. 5(b) in `boxProd` coordinates. -/
def ex12bRedBoxWalk : ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).Walk
    (Sum.inr (0 : Fin 3), Sum.inr (0 : Fin 1)) (Sum.inr (0 : Fin 3), Sum.inr (0 : Fin 1)) :=
  .cons (v := (Sum.inl 0, Sum.inr 0)) (by decide) (.cons (v := (Sum.inl 0, Sum.inl 0)) (by decide)
    (.cons (v := (Sum.inr 1, Sum.inl 0)) (by decide) (.cons (v := (Sum.inl 1, Sum.inl 0))
      (by decide) (.cons (v := (Sum.inl 1, Sum.inr 0)) (by decide)
        (.cons (v := (Sum.inr 2, Sum.inr 0)) (by decide)
          (.cons (v := (Sum.inl 2, Sum.inr 0)) (by decide) (.cons (by decide) .nil)))))))

/-- Green `(5, 1)` flexible 8-cycle of Fig. 5(b) in `boxProd` coordinates. -/
def ex12bGreenBoxWalk : ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).Walk
    (Sum.inr (0 : Fin 3), Sum.inr (0 : Fin 1)) (Sum.inr (0 : Fin 3), Sum.inr (0 : Fin 1)) :=
  .cons (v := (Sum.inl 0, Sum.inr 0)) (by decide) (.cons (v := (Sum.inr 1, Sum.inr 0)) (by decide)
    (.cons (v := (Sum.inl 1, Sum.inr 0)) (by decide) (.cons (v := (Sum.inl 1, Sum.inl 0))
      (by decide) (.cons (v := (Sum.inr 2, Sum.inl 0)) (by decide)
        (.cons (v := (Sum.inr 2, Sum.inr 0)) (by decide)
          (.cons (v := (Sum.inl 2, Sum.inr 0)) (by decide) (.cons (by decide) .nil)))))))

/-- Blue `(3, 3)` flexible 8-cycle of Fig. 5(b) in `boxProd` coordinates. -/
def ex12bBlueBoxWalk : ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).Walk
    (Sum.inr (0 : Fin 3), Sum.inr (0 : Fin 1)) (Sum.inr (0 : Fin 3), Sum.inr (0 : Fin 1)) :=
  .cons (v := (Sum.inl 0, Sum.inr 0)) (by decide) (.cons (v := (Sum.inr 1, Sum.inr 0)) (by decide)
    (.cons (v := (Sum.inr 1, Sum.inl 0)) (by decide) (.cons (v := (Sum.inl 1, Sum.inl 0))
      (by decide) (.cons (v := (Sum.inr 2, Sum.inl 0)) (by decide)
        (.cons (v := (Sum.inl 2, Sum.inl 0)) (by decide)
          (.cons (v := (Sum.inl 2, Sum.inr 0)) (by decide) (.cons (by decide) .nil)))))))

/-- Red `(4, 2)` flexible 8-cycle of Fig. 5(b) in HGP Tanner graph coordinates. -/
def ex12bRedWalk := ofBoxWalk ex12bRedBoxWalk
/-- Green `(5, 1)` flexible 8-cycle of Fig. 5(b) in HGP Tanner graph coordinates. -/
def ex12bGreenWalk := ofBoxWalk ex12bGreenBoxWalk
/-- Blue `(3, 3)` flexible 8-cycle of Fig. 5(b) in HGP Tanner graph coordinates. -/
def ex12bBlueWalk := ofBoxWalk ex12bBlueBoxWalk

/-- Fig. 5(b) of Example 11 (`ex12_*`): all three flexible 8-cycles (`(4,2)`, `(5,1)`, `(3,3)`)
have alternating sum `a₁ - a₂ + a₃ - a₄ + a₅ - a₆`. -/
theorem ex12_fig3b_cycles_and_altSums {m : ℕ} (a₁ a₂ a₃ a₄ a₅ a₆ b : Fin (m + 1)) :
    let P := hgpPartition m (ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆) (ex12bPartB b)
    let sa : ℤ := (a₁ : ℕ) - (a₂ : ℕ) + (a₃ : ℕ) - (a₄ : ℕ) + (a₅ : ℕ) - (a₆ : ℕ)
    (ex12bRedWalk.IsCycle ∧ ex12bRedWalk.length = 8 ∧ walkAltSum P ex12bRedWalk = sa) ∧
    (ex12bGreenWalk.IsCycle ∧ ex12bGreenWalk.length = 8 ∧ walkAltSum P ex12bGreenWalk = sa) ∧
    (ex12bBlueWalk.IsCycle ∧ ex12bBlueWalk.length = 8 ∧ walkAltSum P ex12bBlueWalk = sa) := by
  refine ⟨⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex12bRedWalk, ofBoxWalk_length]; decide, ?_⟩,
    ⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex12bGreenWalk, ofBoxWalk_length]; decide, ?_⟩,
    ⟨ofBoxWalk_isCycle (isCycle_of_length_ge_three_nodup _ (by decide) (by decide)),
      by rw [ex12bBlueWalk, ofBoxWalk_length]; decide, ?_⟩⟩
  · rw [ex12bRedWalk, walkAltSum_ofBoxWalk]
    simp [ex12bRedBoxWalk, ex12bBaseA, ex12bBaseB, ex12bPartA, ex12bPartB,
      SimpleGraph.Walk.ofBoxProdLeft, SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]; ring
  · rw [ex12bGreenWalk, walkAltSum_ofBoxWalk]
    simp [ex12bGreenBoxWalk, ex12bBaseA, ex12bBaseB, ex12bPartA, ex12bPartB,
      SimpleGraph.Walk.ofBoxProdLeft, SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]; ring
  · rw [ex12bBlueWalk, walkAltSum_ofBoxWalk]
    simp [ex12bBlueBoxWalk, ex12bBaseA, ex12bBaseB, ex12bPartA, ex12bPartB,
      SimpleGraph.Walk.ofBoxProdLeft, SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]; ring

end RigidAndExamples

end Papers.arxiv_2305_00137
