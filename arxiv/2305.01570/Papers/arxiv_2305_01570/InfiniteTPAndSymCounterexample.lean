module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.TPFrameworks
public import Papers.arxiv_2305_01570.SymmetricFlex
public import Papers.arxiv_2305_01570.SymmetricMain
public import Papers.arxiv_2305_01570.InfiniteCounterexample

/-!
# Countably Infinite TP-Framework and $\mathcal{C}_2$-Symmetric TP-Framework Counterexamples

This module upgrades the countably infinite counterexample `(infCounterGraph, infCounterPlacement)`
to a genuine TP-framework (for Theorem 1.24 of Grasegger and Legerský, `arXiv:2305.01570v2`) and
constructs a countably infinite $\mathcal{C}_2$-symmetric TP-framework counterexample (for
Proposition 2.5 and Theorem 2.11), all proved under standard Lean axioms:

* **Part 1 (Infinite TP-Framework)**:
  - `infCounterGraph_tpComplex_simplyConnected`: simple connectedness of
    `tpComplex infCounterGraph`, via a contracting walk homotopy to `vA 0` and the fact that every
    4-cycle in `infCounterGraph` is induced.
  - `infCounterGraph_isTPFramework` and `exists_infinite_TPFramework_counterexample`.
* **Part 2 (Infinite $\mathcal{C}_2$-Symmetric TP-Framework)**:
  - `symCounterGraph` on `Bool × (ℕ × Fin 4)`: two copies of `infCounterGraph` joined by the four
    cross-edges forming a central $K_4$ on `{(false, vA 0), (false, vF 0), (true, vA 0),
    (true, vF 0)}`.
  - `symCounterC2 : CnSymmetry symCounterGraph 2` acting by swapping the two copies via `(!b, x)`.
  - `symCounterPath` and `symCounterPlacement` placing the two copies by half-turn symmetry around
    the origin after shifting by `(-2, 0)`.
  - Verification of connectivity, injectivity, $\mathcal{C}_2$-symmetry, parallelogram and
    non-degenerate triangle conditions, simple connectedness of `tpComplex symCounterGraph`,
    uniqueness of AP-class and $\mathcal{C}_2$-AP-class, $\mathcal{C}_2$-symmetric continuous
    flexibility, and $\mathcal{C}_2$-symmetric infinitesimal rigidity, packaged in
    `exists_infinite_CnSymmetric_TPFramework_counterexample`.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

/-! ### Generic Simplicial-Complex Contraction Helpers -/

section ComplexContraction

variable {V : Type*}

private theorem oneSkeleton_tpComplex_connected {G : SimpleGraph V} (hconn : G.Connected) :
    (oneSkeleton (tpComplex G)).Connected := by
  have _ := hconn.nonempty
  have hle : G ≤ oneSkeleton (tpComplex G) := fun _ _ huv ↦
    (oneSkeleton_adj _ _ _).mpr ⟨G.ne_of_adj huv, isComplexEdge_tpComplex_of_adj huv⟩
  exact ⟨fun u v ↦ (hconn.preconnected u v).mono hle⟩

private theorem complexWalkHomotopic_cons_refl {X : AbstractSimplicialComplex V} {u v : V}
    (h : IsComplexEdge X u u) (W : ComplexWalk X u v) :
    ComplexWalkHomotopic X (.cons h W) W := by
  cases W with
  | step huv =>
    exact ComplexWalkHomotopic.of_omit
      (ComplexMoveOmit.head_step h huv huv (isComplexTriangle_of_edge_left huv))
  | cons huv W' =>
    exact ComplexWalkHomotopic.of_omit
      (ComplexMoveOmit.head_cons h huv huv (isComplexTriangle_of_edge_left huv) W')

private theorem complexWalkHomotopic_step_refl {X : AbstractSimplicialComplex V} {u : V}
    (h : IsComplexEdge X u u) :
    ComplexWalkHomotopic X (.step h) (trivialClosedWalk X u) := by
  have h1 : ComplexWalkHomotopic X (.step h)
      ((ComplexWalk.step h).append (trivialClosedWalk X u)) :=
    (ComplexWalkHomotopic.append_trivial (.step h)).symm
  rw [ComplexWalk.step_append] at h1
  exact h1.trans (complexWalkHomotopic_cons_refl h (trivialClosedWalk X u))

private theorem complexWalkHomotopic_cons_left {X : AbstractSimplicialComplex V} {u v w : V}
    (h : IsComplexEdge X u v) {W₁ W₂ : ComplexWalk X v w}
    (hhom : ComplexWalkHomotopic X W₁ W₂) :
    ComplexWalkHomotopic X (.cons h W₁) (.cons h W₂) := by
  simpa only [ComplexWalk.step_append] using ComplexWalkHomotopic.append_left (.step h) hhom

private theorem complexWalkHomotopic_cons_symm {X : AbstractSimplicialComplex V} {u v w : V}
    {h : IsComplexEdge X u v} {P : ComplexWalk X u w} {Q : ComplexWalk X v w}
    (hhom : ComplexWalkHomotopic X (.cons h Q) P) :
    ComplexWalkHomotopic X (.cons h.symm P) Q := by
  have h1 : ComplexWalkHomotopic X (.cons h.symm P) (.cons h.symm (.cons h Q)) :=
    complexWalkHomotopic_cons_left h.symm hhom.symm
  have h2 : ComplexWalkHomotopic X (.cons h.symm (.cons h Q))
      (.cons (isComplexEdge_refl X v) Q) :=
    ComplexWalkHomotopic.of_omit
      (ComplexMoveOmit.head_cons h.symm h (isComplexEdge_refl X v)
        (isComplexTriangle_of_edge_outer h.symm) Q)
  exact h1.trans (h2.trans (complexWalkHomotopic_cons_refl (isComplexEdge_refl X v) Q))

private theorem complexWalkHomotopic_of_triangle_cons {X : AbstractSimplicialComplex V}
    {u v w z : V} (huv : IsComplexEdge X u v) (hvw : IsComplexEdge X v w)
    (huw : IsComplexEdge X u w) (htri : IsComplexTriangle X u v w)
    (W : ComplexWalk X w z) :
    ComplexWalkHomotopic X (.cons huv (.cons hvw W)) (.cons huw W) :=
  ComplexWalkHomotopic.of_omit (ComplexMoveOmit.head_cons huv hvw huw htri W)

private theorem complexWalkHomotopic_of_triangle_step {X : AbstractSimplicialComplex V}
    {u v w : V} (huv : IsComplexEdge X u v) (hvw : IsComplexEdge X v w)
    (huw : IsComplexEdge X u w) (htri : IsComplexTriangle X u v w) :
    ComplexWalkHomotopic X (.cons huv (.step hvw)) (.step huw) :=
  ComplexWalkHomotopic.of_omit (ComplexMoveOmit.head_step huv hvw huw htri)

private theorem isSimplyConnected_tpComplex_of_contraction {G : SimpleGraph V}
    (hconn : G.Connected) (u₀ : V)
    (toBase : ∀ x : V, ComplexWalk (tpComplex G) x u₀)
    (htoBase_zero : ComplexWalkHomotopic (tpComplex G) (toBase u₀)
      (trivialClosedWalk (tpComplex G) u₀))
    (hnoChord : ∀ x a y b : V, IsFourCycle G x a y b → ¬G.Adj x y → ¬G.Adj a b)
    (hadj : ∀ {x y : V} (h : G.Adj x y),
      ComplexWalkHomotopic (tpComplex G)
        (.cons (isComplexEdge_tpComplex_of_adj h) (toBase y)) (toBase x)) :
    IsSimplyConnectedComplex (tpComplex G) := by
  have hedge : ∀ {x y : V} (h : IsComplexEdge (tpComplex G) x y),
      ComplexWalkHomotopic (tpComplex G) (.cons h (toBase y)) (toBase x) := by
    intro x y h
    rcases isComplexEdge_tpComplex_iff.mp h with rfl | hxy | ⟨a, b, h4⟩
    · exact complexWalkHomotopic_cons_refl h (toBase x)
    · exact hadj hxy
    · by_cases hxy : G.Adj x y
      · exact hadj hxy
      · have hind : IsInducedFourCycle G x a y b := by
          rw [isInducedFourCycle_def]; exact ⟨h4, hxy, hnoChord x a y b h4 hxy⟩
        have h4' := isFourCycle_def G x a y b ▸ h4
        have hxa : G.Adj x a := h4'.2.2.1
        have hay : G.Adj a y := h4'.2.2.2.1
        have htri : IsComplexTriangle (tpComplex G) x a y :=
          (isComplexTriangle_tpComplex_iff (G.ne_of_adj hxa) (G.ne_of_adj hay) h4'.1.symm).mpr
            (Or.inr (Or.inl ⟨b, hind⟩))
        have hsplit := (complexWalkHomotopic_of_triangle_cons (isComplexEdge_tpComplex_of_adj hxa)
          (isComplexEdge_tpComplex_of_adj hay) h htri (toBase y)).symm
        have hstep1 :=
          complexWalkHomotopic_cons_left (isComplexEdge_tpComplex_of_adj hxa) (hadj hay)
        exact hsplit.trans (hstep1.trans (hadj hxa))
  have hwalk : ∀ {x y : V} (W : ComplexWalk (tpComplex G) x y),
      ComplexWalkHomotopic (tpComplex G) (W.append (toBase y)) (toBase x) := by
    intro x y W
    induction W with
    | step h =>
      rw [ComplexWalk.step_append]; exact hedge h
    | cons h W' ih =>
      rw [ComplexWalk.cons_append]
      exact (complexWalkHomotopic_cons_left h ih).trans (hedge h)
  rw [isSimplyConnectedComplex_iff_exists_basepoint]
  refine ⟨oneSkeleton_tpComplex_connected hconn, u₀, fun W ↦ ?_⟩
  have h1 : ComplexWalkHomotopic (tpComplex G) W (W.append (trivialClosedWalk (tpComplex G) u₀)) :=
    (ComplexWalkHomotopic.append_trivial W).symm
  have h2 : ComplexWalkHomotopic (tpComplex G)
      (W.append (trivialClosedWalk (tpComplex G) u₀)) (W.append (toBase u₀)) :=
    ComplexWalkHomotopic.append_left W htoBase_zero.symm
  exact h1.trans (h2.trans ((hwalk W).trans htoBase_zero))

end ComplexContraction

/-! ### Part 1: Countably Infinite TP-Framework Counterexample -/

section InfiniteTPFramework

private theorem infCounterGraph_not_adj_A_succ_F (n : ℕ) :
    ¬infCounterGraph.Adj (vA (n + 1)) (vF n) := by
  rw [adj_vA_iff]
  rintro (h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h) <;> simp at h

private theorem infCounterGraph_not_adj_F_succ_A (n : ℕ) :
    ¬infCounterGraph.Adj (vF (n + 1)) (vA n) := by
  rw [adj_vF_iff]
  rintro (h | ⟨_, h⟩ | h | ⟨_, h⟩) <;> simp at h

private theorem infCounterGraph_not_adj_A_succ_C (n : ℕ) :
    ¬infCounterGraph.Adj (vA (n + 1)) (vC n) := by
  intro h
  have h' : infCounterGraph.Adj (vC n) (vA (n + 1)) := h.symm
  rw [adj_vC_iff] at h'
  rcases h' with h' | h' | ⟨_, h'⟩ <;> simp at h'
  omega

private theorem infCounterGraph_not_adj_B_A (n : ℕ) :
    ¬infCounterGraph.Adj (vB n) (vA n) := by
  rw [adj_vB_iff]
  rintro (h | h | h) <;> simp at h

private theorem infCounterGraph_induced_P (n : ℕ) :
    IsInducedFourCycle infCounterGraph (vA (n + 1)) (vF (n + 1)) (vF n) (vA n) := by
  rw [isInducedFourCycle_def, isFourCycle_def]
  exact ⟨⟨by simp, by simp, infCounterGraph_adj_AF (n + 1),
    (infCounterGraph_adj_FF n).symm, (infCounterGraph_adj_AF n).symm,
    infCounterGraph_adj_AA n⟩, infCounterGraph_not_adj_A_succ_F n,
    infCounterGraph_not_adj_F_succ_A n⟩

private theorem infCounterGraph_induced_Q (n : ℕ) :
    IsInducedFourCycle infCounterGraph (vA (n + 1)) (vB n) (vC n) (vA n) := by
  rw [isInducedFourCycle_def, isFourCycle_def]
  exact ⟨⟨by simp, by simp, infCounterGraph_adj_AB n,
    infCounterGraph_adj_BC n, (infCounterGraph_adj_AC n).symm,
    infCounterGraph_adj_AA n⟩, infCounterGraph_not_adj_A_succ_C n,
    infCounterGraph_not_adj_B_A n⟩

private theorem infCounterGraph_common_neighbor_AA (n : ℕ) {z : ℕ × Fin 4}
    (h1 : infCounterGraph.Adj (vA n) z) (h2 : infCounterGraph.Adj (vA (n + 1)) z) :
    z = vC (n + 1) := by
  rw [adj_vA_iff] at h1 h2
  rcases h1 with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | rfl <;>
    (rcases h2 with h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h <;>
      simp at h <;> try omega)
  rfl

private theorem infCounterGraph_common_neighbor_FF (n : ℕ) {z : ℕ × Fin 4}
    (h1 : infCounterGraph.Adj (vF n) z) (h2 : infCounterGraph.Adj (vF (n + 1)) z) : False := by
  rw [adj_vF_iff] at h1 h2
  rcases h1 with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;>
    (rcases h2 with h | ⟨_, h⟩ | h | ⟨_, h⟩ <;> simp at h <;> omega)

private theorem infCounterGraph_common_neighbor_AF (n : ℕ) {z : ℕ × Fin 4}
    (h1 : infCounterGraph.Adj (vA n) z) (h2 : infCounterGraph.Adj (vF n) z) :
    0 < n ∧ z = vB (n - 1) := by
  rw [adj_vF_iff] at h2
  rcases h2 with rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩
  · exfalso; rw [adj_vA_iff] at h1
    rcases h1 with h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h <;> simp at h
  · exfalso; rw [adj_vA_iff] at h1
    rcases h1 with h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h <;> simp at h; omega
  · exact (infCounterGraph.loopless.irrefl _ h1).elim
  · exact ⟨hn, rfl⟩

private theorem infCounterGraph_common_neighbor_AB (n : ℕ) {z : ℕ × Fin 4}
    (h1 : infCounterGraph.Adj (vA (n + 1)) z) (h2 : infCounterGraph.Adj (vB n) z) :
    z = vF (n + 1) := by
  rw [adj_vB_iff] at h2
  rcases h2 with rfl | rfl | rfl
  · exact (infCounterGraph.loopless.irrefl _ h1).elim
  · rfl
  · exact (infCounterGraph_not_adj_A_succ_C n h1).elim

private theorem infCounterGraph_common_neighbor_BC (n : ℕ) {z : ℕ × Fin 4}
    (h1 : infCounterGraph.Adj (vB n) z) (h2 : infCounterGraph.Adj (vC n) z) : False := by
  rw [adj_vB_iff] at h1
  rcases h1 with rfl | rfl | rfl
  · exact infCounterGraph_not_adj_A_succ_C n h2.symm
  · rw [adj_vC_iff] at h2
    rcases h2 with h | h | ⟨_, h⟩ <;> simp at h
  · exact infCounterGraph.loopless.irrefl _ h2

private theorem infCounterGraph_common_neighbor_AC (n : ℕ) {z : ℕ × Fin 4}
    (h1 : infCounterGraph.Adj (vA n) z) (h2 : infCounterGraph.Adj (vC n) z) :
    0 < n ∧ z = vA (n - 1) := by
  rw [adj_vC_iff] at h2
  rcases h2 with rfl | rfl | ⟨hn, rfl⟩
  · exact (infCounterGraph_not_adj_B_A n h1.symm).elim
  · exact (infCounterGraph.loopless.irrefl _ h1).elim
  · exact ⟨hn, rfl⟩

private theorem infCounterGraph_common_neighbor_BF (n : ℕ) {z : ℕ × Fin 4}
    (h1 : infCounterGraph.Adj (vB n) z) (h2 : infCounterGraph.Adj (vF (n + 1)) z) :
    z = vA (n + 1) := by
  rw [adj_vB_iff] at h1
  rcases h1 with rfl | rfl | rfl
  · rfl
  · exact (infCounterGraph.loopless.irrefl _ h2).elim
  · rw [adj_vF_iff] at h2
    rcases h2 with h | ⟨_, h⟩ | h | ⟨_, h⟩ <;> simp at h

private theorem infCounterGraph_common_neighbor_AC_next (n : ℕ) {z : ℕ × Fin 4}
    (h1 : infCounterGraph.Adj (vA n) z) (h2 : infCounterGraph.Adj (vC (n + 1)) z) :
    z = vA (n + 1) := by
  rw [adj_vC_iff] at h2
  rcases h2 with rfl | rfl | ⟨_, rfl⟩
  · exfalso; have h1' := h1.symm; rw [adj_vB_iff] at h1'
    rcases h1' with h | h | h <;> simp at h; omega
  · rfl
  · exact (infCounterGraph.loopless.irrefl _ h1).elim

/-- Every edge of `infCounterGraph` has at most one common neighbor. -/
private theorem infCounterGraph_unique_common_neighbor {a b x y : ℕ × Fin 4}
    (hab : infCounterGraph.Adj a b)
    (hax : infCounterGraph.Adj a x) (hbx : infCounterGraph.Adj b x)
    (hay : infCounterGraph.Adj a y) (hby : infCounterGraph.Adj b y) : x = y := by
  rcases a with ⟨n, i⟩
  match i with
  | ⟨0, _⟩ =>
    change infCounterGraph.Adj (vA n) b at hab
    change infCounterGraph.Adj (vA n) x at hax
    change infCounterGraph.Adj (vA n) y at hay
    rw [adj_vA_iff] at hab
    rcases hab with rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩ | rfl | rfl
    · exact (infCounterGraph_common_neighbor_AA n hax hbx).trans
        (infCounterGraph_common_neighbor_AA n hay hby).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact (infCounterGraph_common_neighbor_AA k hbx hax).trans
        (infCounterGraph_common_neighbor_AA k hby hay).symm
    · exact (infCounterGraph_common_neighbor_AF n hax hbx).2.trans
        (infCounterGraph_common_neighbor_AF n hay hby).2.symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact (infCounterGraph_common_neighbor_AB k hax hbx).trans
        (infCounterGraph_common_neighbor_AB k hay hby).symm
    · exact (infCounterGraph_common_neighbor_AC n hax hbx).2.trans
        (infCounterGraph_common_neighbor_AC n hay hby).2.symm
    · exact (infCounterGraph_common_neighbor_AC_next n hax hbx).trans
        (infCounterGraph_common_neighbor_AC_next n hay hby).symm
  | ⟨1, _⟩ =>
    change infCounterGraph.Adj (vF n) b at hab
    change infCounterGraph.Adj (vF n) x at hax
    change infCounterGraph.Adj (vF n) y at hay
    rw [adj_vF_iff] at hab
    rcases hab with rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩
    · exact (infCounterGraph_common_neighbor_FF n hax hbx).elim
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact (infCounterGraph_common_neighbor_FF k hbx hax).elim
    · exact (infCounterGraph_common_neighbor_AF n hbx hax).2.trans
        (infCounterGraph_common_neighbor_AF n hby hay).2.symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact (infCounterGraph_common_neighbor_BF k hbx hax).trans
        (infCounterGraph_common_neighbor_BF k hby hay).symm
  | ⟨2, _⟩ =>
    change infCounterGraph.Adj (vB n) b at hab
    change infCounterGraph.Adj (vB n) x at hax
    change infCounterGraph.Adj (vB n) y at hay
    rw [adj_vB_iff] at hab
    rcases hab with rfl | rfl | rfl
    · exact (infCounterGraph_common_neighbor_AB n hbx hax).trans
        (infCounterGraph_common_neighbor_AB n hby hay).symm
    · exact (infCounterGraph_common_neighbor_BF n hax hbx).trans
        (infCounterGraph_common_neighbor_BF n hay hby).symm
    · exact (infCounterGraph_common_neighbor_BC n hax hbx).elim
  | ⟨3, _⟩ =>
    change infCounterGraph.Adj (vC n) b at hab
    change infCounterGraph.Adj (vC n) x at hax
    change infCounterGraph.Adj (vC n) y at hay
    rw [adj_vC_iff] at hab
    rcases hab with rfl | rfl | ⟨hn, rfl⟩
    · exact (infCounterGraph_common_neighbor_BC n hbx hax).elim
    · exact (infCounterGraph_common_neighbor_AC n hbx hax).2.trans
        (infCounterGraph_common_neighbor_AC n hby hay).2.symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact (infCounterGraph_common_neighbor_AC_next k hbx hax).trans
        (infCounterGraph_common_neighbor_AC_next k hby hay).symm

/-- Canonical walk along the spine from `vA n` down to `vA 0`. -/
private def spineToZero : ∀ n : ℕ, ComplexWalk (tpComplex infCounterGraph) (vA n) (vA 0)
  | 0 => .step (isComplexEdge_refl (tpComplex infCounterGraph) (vA 0))
  | n + 1 => .cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AA n).symm) (spineToZero n)

/-- Canonical contracting walk from any vertex of `infCounterGraph` to `vA 0`. -/
private def toBaseInf : ∀ x : ℕ × Fin 4, ComplexWalk (tpComplex infCounterGraph) x (vA 0)
  | (n, ⟨0, _⟩) => spineToZero n
  | (n, ⟨1, _⟩) =>
    .cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AF n).symm) (spineToZero n)
  | (n, ⟨2, _⟩) =>
    .cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AB n).symm) (spineToZero (n + 1))
  | (n, ⟨3, _⟩) =>
    .cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AC n).symm) (spineToZero n)

private theorem toBaseInf_homotopic_of_adj {x y : ℕ × Fin 4} (h : infCounterGraph.Adj x y) :
    ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj h) (toBaseInf y)) (toBaseInf x) := by
  have hAA : ∀ n : ℕ, ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AA n).symm) (toBaseInf (vA n)))
      (toBaseInf (vA (n + 1))) := fun _ ↦ ComplexWalkHomotopic.refl _
  have hAF : ∀ n : ℕ, ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AF n).symm) (toBaseInf (vA n)))
      (toBaseInf (vF n)) := fun _ ↦ ComplexWalkHomotopic.refl _
  have hAB : ∀ n : ℕ, ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AB n).symm)
        (toBaseInf (vA (n + 1))))
      (toBaseInf (vB n)) := fun _ ↦ ComplexWalkHomotopic.refl _
  have hAC : ∀ n : ℕ, ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AC n).symm) (toBaseInf (vA n)))
      (toBaseInf (vC n)) := fun _ ↦ ComplexWalkHomotopic.refl _
  have hBF : ∀ n : ℕ, ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_BF n))
        (toBaseInf (vF (n + 1))))
      (toBaseInf (vB n)) := fun n ↦ by
    have htri : IsComplexTriangle (tpComplex infCounterGraph) (vB n) (vF (n + 1)) (vA (n + 1)) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inl (isThreeCycle_def _ _ _ _ ▸
          ⟨infCounterGraph_adj_BF n, (infCounterGraph_adj_AF (n + 1)).symm,
            infCounterGraph_adj_AB n⟩))
    exact complexWalkHomotopic_of_triangle_cons _ _ _ htri (spineToZero (n + 1))
  have hACn : ∀ n : ℕ, ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_AC_next n).symm)
        (toBaseInf (vA n)))
      (toBaseInf (vC (n + 1))) := fun n ↦ by
    have htri : IsComplexTriangle (tpComplex infCounterGraph) (vC (n + 1)) (vA (n + 1)) (vA n) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inl (isThreeCycle_def _ _ _ _ ▸
          ⟨(infCounterGraph_adj_AC (n + 1)).symm, (infCounterGraph_adj_AA n).symm,
            infCounterGraph_adj_AC_next n⟩))
    exact (complexWalkHomotopic_of_triangle_cons _ _ _ htri (spineToZero n)).symm
  have hFF : ∀ n : ℕ, ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_FF n).symm) (toBaseInf (vF n)))
      (toBaseInf (vF (n + 1))) := fun n ↦ by
    have hP := infCounterGraph_induced_P n
    have hdiag : IsComplexEdge (tpComplex infCounterGraph) (vF (n + 1)) (vA n) :=
      isComplexEdge_tpComplex_of_fourCycle ((isInducedFourCycle_def _ _ _ _ _ ▸ hP).1.rot)
    have htri1 : IsComplexTriangle (tpComplex infCounterGraph) (vF (n + 1)) (vF n) (vA n) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inr (Or.inl ⟨vA (n + 1), hP.rot⟩))
    have htri2 : IsComplexTriangle (tpComplex infCounterGraph) (vF (n + 1)) (vA (n + 1)) (vA n) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inr (Or.inl ⟨vF n, hP.rot.rev⟩))
    exact (complexWalkHomotopic_of_triangle_cons _ _ hdiag htri1 (spineToZero n)).trans
      (complexWalkHomotopic_of_triangle_cons _ _ hdiag htri2 (spineToZero n)).symm
  have hBC : ∀ n : ℕ, ComplexWalkHomotopic (tpComplex infCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj (infCounterGraph_adj_BC n)) (toBaseInf (vC n)))
      (toBaseInf (vB n)) := fun n ↦ by
    have hQ := infCounterGraph_induced_Q n
    have hdiag : IsComplexEdge (tpComplex infCounterGraph) (vB n) (vA n) :=
      isComplexEdge_tpComplex_of_fourCycle ((isInducedFourCycle_def _ _ _ _ _ ▸ hQ).1.rot)
    have htri1 : IsComplexTriangle (tpComplex infCounterGraph) (vB n) (vC n) (vA n) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inr (Or.inl ⟨vA (n + 1), hQ.rot⟩))
    have htri2 : IsComplexTriangle (tpComplex infCounterGraph) (vB n) (vA (n + 1)) (vA n) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inr (Or.inl ⟨vC n, hQ.rot.rev⟩))
    exact (complexWalkHomotopic_of_triangle_cons _ _ hdiag htri1 (spineToZero n)).trans
      (complexWalkHomotopic_of_triangle_cons _ _ hdiag htri2 (spineToZero n)).symm
  rcases x with ⟨n, i⟩
  match i with
  | ⟨0, _⟩ =>
    change infCounterGraph.Adj (vA n) y at h
    rw [adj_vA_iff] at h
    rcases h with rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩ | rfl | rfl
    · exact complexWalkHomotopic_cons_symm (hAA n)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using hAA k
    · exact complexWalkHomotopic_cons_symm (hAF n)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using complexWalkHomotopic_cons_symm (hAB k)
    · exact complexWalkHomotopic_cons_symm (hAC n)
    · exact complexWalkHomotopic_cons_symm (hACn n)
  | ⟨1, _⟩ =>
    change infCounterGraph.Adj (vF n) y at h
    rw [adj_vF_iff] at h
    rcases h with rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩
    · exact complexWalkHomotopic_cons_symm (hFF n)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using hFF k
    · exact hAF n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using complexWalkHomotopic_cons_symm (hBF k)
  | ⟨2, _⟩ =>
    change infCounterGraph.Adj (vB n) y at h
    rw [adj_vB_iff] at h
    rcases h with rfl | rfl | rfl
    · exact hAB n
    · exact hBF n
    · exact hBC n
  | ⟨3, _⟩ =>
    change infCounterGraph.Adj (vC n) y at h
    rw [adj_vC_iff] at h
    rcases h with rfl | rfl | ⟨hn, rfl⟩
    · exact complexWalkHomotopic_cons_symm (hBC n)
    · exact hAC n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using hACn k

/-- The 2-dimensional abstract simplicial complex `tpComplex infCounterGraph` is simply
connected. -/
theorem infCounterGraph_tpComplex_simplyConnected :
    IsSimplyConnectedComplex (tpComplex infCounterGraph) :=
  isSimplyConnected_tpComplex_of_contraction infCounterGraph_connected (vA 0) toBaseInf
    (complexWalkHomotopic_step_refl (isComplexEdge_refl (tpComplex infCounterGraph) (vA 0)))
    (fun _ _ _ _ h4 _ hab ↦ by
      have h4' := isFourCycle_def infCounterGraph _ _ _ _ ▸ h4
      exact h4'.1 (infCounterGraph_unique_common_neighbor hab h4'.2.2.1.symm
        h4'.2.2.2.2.2 h4'.2.2.2.1 h4'.2.2.2.2.1.symm))
    (fun h ↦ toBaseInf_homotopic_of_adj h)

/-- The countably infinite counterexample framework `(infCounterGraph, infCounterPlacement)` is a
TP-framework. -/
theorem infCounterGraph_isTPFramework :
    IsTPFramework infCounterGraph infCounterPlacement := by
  rw [isTPFramework_def]
  exact ⟨(isWalkIndependent_def _ _ ▸ infCounterPlacement_walkIndependent).1,
    fun _ _ _ h ↦ infCounterPlacement_triangles h,
    infCounterGraph_tpComplex_simplyConnected⟩

/-- There exists a countably infinite, connected TP-framework in $\mathbb{R}^2$ that has only one
angle-preserving class (`Subsingleton (APClass G)`) and is infinitesimally rigid
(`¬ IsInfinitesimallyFlexible G ρ`), yet is continuously flexible (`IsFlexible G ρ`). -/
theorem exists_infinite_TPFramework_counterexample :
    ∃ (V : Type) (_ : Infinite V) (_ : Countable V) (G : SimpleGraph V)
      (ρ : V → EuclideanSpace ℝ (Fin 2)),
      G.Connected ∧
      IsTPFramework G ρ ∧
      Subsingleton (APClass G) ∧
      ¬Nontrivial (APClass G) ∧
      IsFlexible G ρ ∧
      ¬IsInfinitesimallyFlexible G ρ :=
  ⟨ℕ × Fin 4, inferInstance, inferInstance, infCounterGraph, infCounterPlacement,
    infCounterGraph_connected, infCounterGraph_isTPFramework,
    subsingleton_apClass_infCounterGraph,
    not_nontrivial_iff_subsingleton.mpr subsingleton_apClass_infCounterGraph,
    infCounterPlacement_flexible,
    infCounterPlacement_not_infinitesimallyFlexible⟩

end InfiniteTPFramework

/-! ### Part 2: Countably Infinite $\mathcal{C}_2$-Symmetric TP-Framework Counterexample -/

section SymmetricInfiniteTPFramework

/-- The countably infinite $\mathcal{C}_2$-symmetric graph on `Bool × (ℕ × Fin 4)` obtained from
two copies of `infCounterGraph` by adding all four cross-edges between `{(false, vA 0),
(false, vF 0)}` and `{(true, vA 0), (true, vF 0)}` to form a central $K_4$. -/
@[nolint defsWithUnderscore]
def symCounterGraph : SimpleGraph (Bool × (ℕ × Fin 4)) where
  Adj u v :=
    (u.1 = v.1 ∧ infCounterGraph.Adj u.2 v.2) ∨
    (u.1 ≠ v.1 ∧ (u.2 = vA 0 ∨ u.2 = vF 0) ∧ (v.2 = vA 0 ∨ v.2 = vF 0))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hb, hadj⟩ | ⟨hb, hu, hv⟩
    · exact Or.inl ⟨hb.symm, hadj.symm⟩
    · exact Or.inr ⟨hb.symm, hv, hu⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hadj⟩ | ⟨hb, _, _⟩
    · exact infCounterGraph.loopless.irrefl u.2 hadj
    · exact hb rfl⟩

theorem symCounterGraph_adj (u v : Bool × (ℕ × Fin 4)) :
    symCounterGraph.Adj u v ↔
      (u.1 = v.1 ∧ infCounterGraph.Adj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧ (u.2 = vA 0 ∨ u.2 = vF 0) ∧ (v.2 = vA 0 ∨ v.2 = vF 0)) := by rfl

private theorem symCounterGraph_adj_copy (b : Bool) {x y : ℕ × Fin 4} :
    symCounterGraph.Adj (b, x) (b, y) ↔ infCounterGraph.Adj x y := by
  simp [symCounterGraph_adj]

private theorem symCounterGraph_adj_cross {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) {x y : ℕ × Fin 4}
    (hx : x = vA 0 ∨ x = vF 0) (hy : y = vA 0 ∨ y = vF 0) :
    symCounterGraph.Adj (b₁, x) (b₂, y) :=
  Or.inr ⟨hb, hx, hy⟩

private theorem symCounterGraph_adj_of_hub {u v : Bool × (ℕ × Fin 4)} (hne : u ≠ v)
    (hu : u.2 = vA 0 ∨ u.2 = vF 0) (hv : v.2 = vA 0 ∨ v.2 = vF 0) :
    symCounterGraph.Adj u v := by
  by_cases hb : u.1 = v.1
  · refine Or.inl ⟨hb, ?_⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne (Prod.ext hb (hu.trans hv.symm))).elim
    · rw [hu, hv]; exact infCounterGraph_adj_AF 0
    · rw [hu, hv]; exact (infCounterGraph_adj_AF 0).symm
    · exact (hne (Prod.ext hb (hu.trans hv.symm))).elim
  · exact Or.inr ⟨hb, hu, hv⟩

/-- The fixed-point-free $\mathcal{C}_2$-symmetry of `symCounterGraph` swapping the two copies. -/
@[nolint defsWithUnderscore]
def symCounterC2 : CnSymmetry symCounterGraph 2 where
  hn := le_rfl
  ω :=
    { toFun := fun p ↦ (!p.1, p.2)
      invFun := fun p ↦ (!p.1, p.2)
      left_inv := fun p ↦ by rcases p with ⟨b, x⟩; cases b <;> rfl
      right_inv := fun p ↦ by rcases p with ⟨b, x⟩; cases b <;> rfl
      map_rel_iff' := by
        rintro ⟨b₁, x⟩ ⟨b₂, y⟩
        cases b₁ <;> cases b₂ <;> simp [symCounterGraph_adj] }
  pow_n := fun p ↦ by rcases p with ⟨b, x⟩; cases b <;> rfl
  order_exact := fun k hk0 hk2 ↦ by
    have hk1 : k = 1 := by omega
    subst hk1
    exact ⟨(false, vA 0), by simp⟩
  partially_invariant_imp_invariant := fun v k hk0 hk2 hfix ↦ by
    have hk1 : k = 1 := by omega
    subst hk1
    exact hfix
  invariant_indep := fun u _ hu _ _ ↦ by
    rcases u with ⟨b, x⟩
    cases b <;> simp at hu

theorem symCounterC2_omega_apply (p : Bool × (ℕ × Fin 4)) :
    symCounterC2.ω p = (!p.1, p.2) := by rfl

/-- Horizontal translation vector `(-2, 0)` separating the two symmetric copies. -/
@[nolint defsWithUnderscore]
def shiftVec : EuclideanSpace ℝ (Fin 2) :=
  !₂[-2, 0]

@[simp] theorem shiftVec_zero : shiftVec 0 = -2 := by rfl
@[simp] theorem shiftVec_one : shiftVec 1 = 0 := by rfl

/-- Explicit $\mathcal{C}_2$-symmetric continuous 1-parameter family of placements on $[0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def symCounterPath (t : ℝ) : Bool × (ℕ × Fin 4) → EuclideanSpace ℝ (Fin 2)
  | (false, x) => infCounterPath t x + shiftVec
  | (true, x) => -(infCounterPath t x + shiftVec)

@[simp] theorem symCounterPath_false (t : ℝ) (x : ℕ × Fin 4) :
    symCounterPath t (false, x) = infCounterPath t x + shiftVec := by rfl

@[simp] theorem symCounterPath_true (t : ℝ) (x : ℕ × Fin 4) :
    symCounterPath t (true, x) = -(infCounterPath t x + shiftVec) := by rfl

/-- The initial $\mathcal{C}_2$-symmetric placement `symCounterPath 0`. -/
@[nolint defsWithUnderscore]
noncomputable def symCounterPlacement : Bool × (ℕ × Fin 4) → EuclideanSpace ℝ (Fin 2) :=
  symCounterPath 0

theorem symCounterPlacement_def : symCounterPlacement = symCounterPath 0 := by rfl

theorem symCounterPlacement_false (x : ℕ × Fin 4) :
    symCounterPlacement (false, x) = infCounterPlacement x + shiftVec := by
  rw [symCounterPlacement_def, symCounterPath_false, infCounterPlacement_def]

theorem symCounterPlacement_true (x : ℕ × Fin 4) :
    symCounterPlacement (true, x) = -(infCounterPlacement x + shiftVec) := by
  rw [symCounterPlacement_def, symCounterPath_true, infCounterPlacement_def]

/-- Rotation by $2\pi / 2 = \pi$ is negation on $\mathbb{R}^2$. -/
private theorem rotCn_two (x : EuclideanSpace ℝ (Fin 2)) : rotCn 2 x = -x := by
  rw [rotCn_def, show (2 * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi by norm_num]
  apply fin2_ext <;> simp [rot2D_apply_zero, rot2D_apply_one, Real.cos_pi, Real.sin_pi]

/-- `symCounterGraph` is connected. -/
theorem symCounterGraph_connected : symCounterGraph.Connected := by
  have hcopy : ∀ (b : Bool) (x y : ℕ × Fin 4),
      symCounterGraph.Reachable (b, x) (b, y) := by
    intro b x y
    obtain ⟨W⟩ := infCounterGraph_connected x y
    exact ⟨W.map ⟨fun z ↦ (b, z), fun hadj ↦ Or.inl ⟨rfl, hadj⟩⟩⟩
  have hcross : symCounterGraph.Reachable (false, vA 0) (true, vA 0) :=
    (symCounterGraph_adj_cross Bool.false_ne_true (Or.inl rfl) (Or.inl rfl)).reachable
  refine ⟨fun u v ↦ ?_⟩
  rcases u with ⟨b₁, x⟩; rcases v with ⟨b₂, y⟩
  cases b₁ <;> cases b₂
  · exact hcopy false x y
  · exact (hcopy false x (vA 0)).trans (hcross.trans (hcopy true (vA 0) y))
  · exact (hcopy true x (vA 0)).trans (hcross.symm.trans (hcopy false (vA 0) y))
  · exact hcopy true x y

private theorem infCounterPlacement_x_le_one (x : ℕ × Fin 4) :
    infCounterPlacement x 0 ≤ 1 := by
  have hcos : 0 ≤ Real.cos baseAngle := by linarith [cos_baseAngle_gt]
  rcases x with ⟨n, i⟩
  match i with
  | ⟨0, _⟩ =>
    change (infCounterPlacement (vA n)) 0 ≤ 1
    simp only [infCounterPlacement_def, infCounterPath_vA, spinePos_zero, PiLp.smul_apply,
      smul_eq_mul, unitVec_zero]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  | ⟨1, _⟩ =>
    change (infCounterPlacement (vF n)) 0 ≤ 1
    simp only [infCounterPlacement_def, infCounterPath_vF, spinePos_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, unitVec_zero, strutVec_zero, add_zero]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  | ⟨2, _⟩ =>
    change (infCounterPlacement (vB n)) 0 ≤ 1
    simp only [infCounterPlacement_def, infCounterPath_vB, spinePos_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, unitVec_zero, Real.cos_zero, mul_one]
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
    have hside := sideLen_le n
    nlinarith
  | ⟨3, _⟩ =>
    change (infCounterPlacement (vC n)) 0 ≤ 1
    simp only [infCounterPlacement_def, infCounterPath_vC, spinePos_zero, betaAngle_zero,
      neg_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero, Real.cos_zero,
      mul_one]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hside := sideLen_le n
    nlinarith

/-- `symCounterPlacement` is injective. -/
theorem symCounterPlacement_injective : Function.Injective symCounterPlacement := by
  rintro ⟨b₁, x⟩ ⟨b₂, y⟩ hEq
  cases b₁ <;> cases b₂
  · rw [symCounterPlacement_false, symCounterPlacement_false] at hEq
    exact Prod.ext rfl (infCounterPlacement_injective (add_right_cancel hEq))
  · exfalso
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    simp only [symCounterPlacement_false, symCounterPlacement_true, PiLp.neg_apply,
      PiLp.add_apply, shiftVec_zero] at hx
    linarith [infCounterPlacement_x_le_one x, infCounterPlacement_x_le_one y]
  · exfalso
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    simp only [symCounterPlacement_false, symCounterPlacement_true, PiLp.neg_apply,
      PiLp.add_apply, shiftVec_zero] at hx
    linarith [infCounterPlacement_x_le_one x, infCounterPlacement_x_le_one y]
  · rw [symCounterPlacement_true, symCounterPlacement_true] at hEq
    exact Prod.ext rfl (infCounterPlacement_injective (add_right_cancel (neg_inj.mp hEq)))

/-- `symCounterPath t` is $\mathcal{C}_2$-symmetric for every $t \in \mathbb{R}$. -/
theorem symCounterPath_isCnSymmetric (t : ℝ) :
    IsCnSymmetricFramework symCounterC2 (symCounterPath t) := by
  rw [isCnSymmetricFramework_def]
  rintro ⟨b, x⟩
  rw [symCounterC2_omega_apply, rotCn_two]
  cases b <;> simp

/-- `(symCounterGraph, symCounterPlacement)` is a $\mathcal{C}_2$-symmetric framework. -/
theorem symCounter_isCnSymmetricFramework :
    IsCnSymmetricFramework symCounterC2 symCounterPlacement :=
  symCounterPath_isCnSymmetric 0

/-- Every induced 4-cycle of `symCounterGraph` lies strictly within a single copy of
`infCounterGraph`. -/
private theorem symCounterGraph_inducedFourCycle_same_copy {u v w z : Bool × (ℕ × Fin 4)}
    (h : IsInducedFourCycle symCounterGraph u v w z) :
    u.1 = v.1 ∧ v.1 = w.1 ∧ w.1 = z.1 := by
  have hnoCross : ∀ {a b c d : Bool × (ℕ × Fin 4)},
      IsInducedFourCycle symCounterGraph a b c d → a.1 = b.1 := by
    intro a b c d h4
    by_contra hab
    have h4' := isInducedFourCycle_def symCounterGraph a b c d ▸ h4
    have hc4 := isFourCycle_def symCounterGraph a b c d ▸ h4'.1
    have h_ab : (a.2 = vA 0 ∨ a.2 = vF 0) ∧ (b.2 = vA 0 ∨ b.2 = vF 0) := by
      rcases hc4.2.2.1 with ⟨heq, _⟩ | ⟨_, ha, hb⟩
      · exact (hab heq).elim
      · exact ⟨ha, hb⟩
    have hbc_eq : b.1 = c.1 := by
      by_contra hbc
      have hc_hub : c.2 = vA 0 ∨ c.2 = vF 0 := by
        rcases hc4.2.2.2.1 with ⟨heq, _⟩ | ⟨_, _, hc⟩
        · exact (hbc heq).elim
        · exact hc
      exact h4'.2.1 (symCounterGraph_adj_of_hub hc4.1 h_ab.1 hc_hub)
    have hda_eq : d.1 = a.1 := by
      by_contra hda
      have hd_hub : d.2 = vA 0 ∨ d.2 = vF 0 := by
        rcases hc4.2.2.2.2.2 with ⟨heq, _⟩ | ⟨_, hd, _⟩
        · exact (hda heq).elim
        · exact hd
      exact h4'.2.2 (symCounterGraph_adj_of_hub hc4.2.1 h_ab.2 hd_hub)
    have hcd_ne : c.1 ≠ d.1 := by rw [← hbc_eq, hda_eq]; exact Ne.symm hab
    have hc_hub : c.2 = vA 0 ∨ c.2 = vF 0 := by
      rcases hc4.2.2.2.2.1 with ⟨heq, _⟩ | ⟨_, hc, _⟩
      · exact (hcd_ne heq).elim
      · exact hc
    exact h4'.2.1 (symCounterGraph_adj_of_hub hc4.1 h_ab.1 hc_hub)
  exact ⟨hnoCross h, hnoCross h.rot, hnoCross h.rot.rot⟩

/-- Every induced 4-cycle of `symCounterGraph` forms a non-degenerate parallelogram under
`symCounterPlacement`. -/
theorem symCounter_parallelograms {u v w z : Bool × (ℕ × Fin 4)}
    (h : IsInducedFourCycle symCounterGraph u v w z) :
    IsNonDegenerateParallelogram symCounterPlacement u v w z := by
  obtain ⟨huv, hvw, hwz⟩ := symCounterGraph_inducedFourCycle_same_copy h
  rcases u with ⟨b, ux⟩; rcases v with ⟨bv, vx⟩; rcases w with ⟨bw, wx⟩; rcases z with ⟨bz, zx⟩
  dsimp only at huv hvw hwz; subst huv; subst hvw; subst hwz
  have hind : IsInducedFourCycle infCounterGraph ux vx wx zx := by
    rw [isInducedFourCycle_def, isFourCycle_def] at h ⊢
    rcases h with ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩
    exact ⟨⟨fun heq ↦ h1 (congrArg (Prod.mk b) heq), fun heq ↦ h2 (congrArg (Prod.mk b) heq),
      (symCounterGraph_adj_copy b).mp h3, (symCounterGraph_adj_copy b).mp h4,
      (symCounterGraph_adj_copy b).mp h5, (symCounterGraph_adj_copy b).mp h6⟩,
      fun hadj ↦ h7 ((symCounterGraph_adj_copy b).mpr hadj),
      fun hadj ↦ h8 ((symCounterGraph_adj_copy b).mpr hadj)⟩
  have hpar := infCounterPlacement_parallelograms hind
  rw [isNonDegenerateParallelogram_def] at hpar ⊢
  cases b
  · simp only [symCounterPlacement_false, add_sub_add_right_eq_sub]
    exact hpar
  · simp only [symCounterPlacement_true]
    have hsub : ∀ p q : ℕ × Fin 4,
        -(infCounterPlacement p + shiftVec) - -(infCounterPlacement q + shiftVec) =
          -(infCounterPlacement p - infCounterPlacement q) := fun _ _ ↦ by abel
    refine ⟨by rw [hsub vx ux, hsub wx zx, hpar.1], ?_⟩
    rw [hsub vx ux, hsub zx ux, det2_neg_left, det2_neg_right, neg_neg]
    exact hpar.2

private theorem symCounterPlacement_hub_coords :
    symCounterPlacement (false, vA 0) = !₂[-2, 0] ∧
    symCounterPlacement (false, vF 0) = !₂[-2, -3] ∧
    symCounterPlacement (true, vA 0) = !₂[2, 0] ∧
    symCounterPlacement (true, vF 0) = !₂[2, 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply fin2_ext <;> simp [symCounterPlacement_false, infCounterPlacement_def,
      infCounterPath_vA, spinePos_zero_index]
  · apply fin2_ext <;> simp [symCounterPlacement_false, infCounterPlacement_def,
      infCounterPath_vF, spinePos_zero_index]
  · apply fin2_ext <;> simp [symCounterPlacement_true, infCounterPlacement_def,
      infCounterPath_vA, spinePos_zero_index]
  · apply fin2_ext <;> simp [symCounterPlacement_true, infCounterPlacement_def,
      infCounterPath_vF, spinePos_zero_index]

private theorem symCounter_hub_triangle_nondeg {u v w : Bool × (ℕ × Fin 4)}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hu : u.2 = vA 0 ∨ u.2 = vF 0) (hv : v.2 = vA 0 ∨ v.2 = vF 0)
    (hw : w.2 = vA 0 ∨ w.2 = vF 0) :
    IsNonDegenerateTriangle symCounterPlacement u v w := by
  have hmem : ∀ p : Bool × (ℕ × Fin 4), p.2 = vA 0 ∨ p.2 = vF 0 →
      p = (false, vA 0) ∨ p = (false, vF 0) ∨ p = (true, vA 0) ∨ p = (true, vF 0) := by
    rintro ⟨b, x⟩ (hx | hx) <;> dsimp only at hx <;> subst hx <;> cases b <;> simp
  have hcoords := symCounterPlacement_hub_coords
  rw [isNonDegenerateTriangle_def, det2_def]
  rcases hmem u hu with rfl | rfl | rfl | rfl <;>
    rcases hmem v hv with rfl | rfl | rfl | rfl <;>
    rcases hmem w hw with rfl | rfl | rfl | rfl
  all_goals try exact (huv rfl).elim
  all_goals try exact (hvw rfl).elim
  all_goals try exact (hwu rfl).elim
  all_goals
    simp only [hcoords.1, hcoords.2.1, hcoords.2.2.1, hcoords.2.2.2,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- Every 3-cycle of `symCounterGraph` forms a non-degenerate triangle under
`symCounterPlacement`. -/
theorem symCounter_triangles {u v w : Bool × (ℕ × Fin 4)}
    (h3 : IsThreeCycle symCounterGraph u v w) :
    IsNonDegenerateTriangle symCounterPlacement u v w := by
  have h3' := isThreeCycle_def symCounterGraph u v w ▸ h3
  by_cases huv : u.1 = v.1
  · by_cases hvw : v.1 = w.1
    · rcases u with ⟨b, ux⟩; rcases v with ⟨bv, vx⟩; rcases w with ⟨bw, wx⟩
      dsimp only at huv hvw; subst huv; subst hvw
      have h3inf : IsThreeCycle infCounterGraph ux vx wx := by
        rw [isThreeCycle_def]
        exact ⟨(symCounterGraph_adj_copy b).mp h3'.1, (symCounterGraph_adj_copy b).mp h3'.2.1,
          (symCounterGraph_adj_copy b).mp h3'.2.2⟩
      have hnd := infCounterPlacement_triangles h3inf
      rw [isNonDegenerateTriangle_def] at hnd ⊢
      cases b
      · simp only [symCounterPlacement_false, add_sub_add_right_eq_sub]; exact hnd
      · simp only [symCounterPlacement_true]
        have hsub : ∀ p q : ℕ × Fin 4,
            -(infCounterPlacement p + shiftVec) - -(infCounterPlacement q + shiftVec) =
              -(infCounterPlacement p - infCounterPlacement q) := fun _ _ ↦ by abel
        rw [hsub vx ux, hsub wx ux, det2_neg_left, det2_neg_right, neg_neg]; exact hnd
    · have hwu : w.1 ≠ u.1 := by rw [huv]; exact Ne.symm hvw
      have hvw_hub : (v.2 = vA 0 ∨ v.2 = vF 0) ∧ (w.2 = vA 0 ∨ w.2 = vF 0) := by
        rcases h3'.2.1 with ⟨heq, _⟩ | ⟨_, hv, hw⟩
        · exact (hvw heq).elim
        · exact ⟨hv, hw⟩
      have hu_hub : u.2 = vA 0 ∨ u.2 = vF 0 := by
        rcases h3'.2.2 with ⟨heq, _⟩ | ⟨_, _, hu⟩
        · exact (hwu heq).elim
        · exact hu
      exact symCounter_hub_triangle_nondeg (symCounterGraph.ne_of_adj h3'.1)
        (symCounterGraph.ne_of_adj h3'.2.1) (symCounterGraph.ne_of_adj h3'.2.2)
        hu_hub hvw_hub.1 hvw_hub.2
  · have huv_hub : (u.2 = vA 0 ∨ u.2 = vF 0) ∧ (v.2 = vA 0 ∨ v.2 = vF 0) := by
      rcases h3'.1 with ⟨heq, _⟩ | ⟨_, hu, hv⟩
      · exact (huv heq).elim
      · exact ⟨hu, hv⟩
    have hw_hub : w.2 = vA 0 ∨ w.2 = vF 0 := by
      by_cases hvw : v.1 = w.1
      · have hwu : w.1 ≠ u.1 := by rw [← hvw]; exact Ne.symm huv
        rcases h3'.2.2 with ⟨heq, _⟩ | ⟨_, hw, _⟩
        · exact (hwu heq).elim
        · exact hw
      · rcases h3'.2.1 with ⟨heq, _⟩ | ⟨_, _, hw⟩
        · exact (hvw heq).elim
        · exact hw
    exact symCounter_hub_triangle_nondeg (symCounterGraph.ne_of_adj h3'.1)
      (symCounterGraph.ne_of_adj h3'.2.1) (symCounterGraph.ne_of_adj h3'.2.2)
      huv_hub.1 huv_hub.2 hw_hub

private theorem symCounterGraph_no_split_common_hub {a b p q : Bool × (ℕ × Fin 4)}
    (hab_b : a.1 = b.1) (hab_ne : a ≠ b) (hp_b : p.1 = a.1) (hq_b : q.1 ≠ a.1)
    (hpa : symCounterGraph.Adj a p) (hpb : symCounterGraph.Adj b p)
    (hqa : symCounterGraph.Adj a q) (hqb : symCounterGraph.Adj b q) : False := by
  have hqb_ne : q.1 ≠ b.1 := by rw [← hab_b]; exact hq_b
  have ha_hub : a.2 = vA 0 ∨ a.2 = vF 0 := by
    rcases hqa with ⟨heq, _⟩ | ⟨_, ha, _⟩
    · exact (hq_b heq.symm).elim
    · exact ha
  have hb_hub : b.2 = vA 0 ∨ b.2 = vF 0 := by
    rcases hqb with ⟨heq, _⟩ | ⟨_, hb, _⟩
    · exact (hqb_ne heq.symm).elim
    · exact hb
  have hap' : infCounterGraph.Adj a.2 p.2 := by
    rcases hpa with ⟨_, h⟩ | ⟨hne, _, _⟩
    · exact h
    · exact (hne hp_b.symm).elim
  have hbp' : infCounterGraph.Adj b.2 p.2 := by
    rcases hpb with ⟨_, h⟩ | ⟨hne, _, _⟩
    · exact h
    · exact (hne (hab_b.symm.trans hp_b.symm)).elim
  have hab_ne2 : a.2 ≠ b.2 := fun heq ↦ hab_ne (Prod.ext hab_b heq)
  have hcommon : infCounterGraph.Adj (vA 0) p.2 ∧ infCounterGraph.Adj (vF 0) p.2 := by
    rcases ha_hub with ha | ha <;> rcases hb_hub with hb | hb
    · exact (hab_ne2 (ha.trans hb.symm)).elim
    · rw [ha] at hap'; rw [hb] at hbp'; exact ⟨hap', hbp'⟩
    · rw [ha] at hap'; rw [hb] at hbp'; exact ⟨hbp', hap'⟩
    · exact (hab_ne2 (ha.trans hb.symm)).elim
  have h0 := (infCounterGraph_common_neighbor_AF 0 hcommon.1 hcommon.2).1
  omega

private theorem symCounterGraph_no_chord_of_nonadj_fourCycle {x a y b : Bool × (ℕ × Fin 4)}
    (h4 : IsFourCycle symCounterGraph x a y b) (hnxy : ¬symCounterGraph.Adj x y) :
    ¬symCounterGraph.Adj a b := by
  intro hab
  have h4' := isFourCycle_def symCounterGraph x a y b ▸ h4
  have hxa := h4'.2.2.1; have hay := h4'.2.2.2.1
  have hyb := h4'.2.2.2.2.1; have hbx := h4'.2.2.2.2.2
  by_cases hab_b : a.1 = b.1
  · by_cases hxa_b : x.1 = a.1
    · by_cases hya_b : y.1 = a.1
      · rcases a with ⟨ac, ax⟩; rcases b with ⟨bc, bx⟩
        rcases x with ⟨xc, xx⟩; rcases y with ⟨yc, yx⟩
        dsimp only at hab_b hxa_b hya_b
        subst bc; subst xc; subst yc
        have heq := infCounterGraph_unique_common_neighbor
          ((symCounterGraph_adj_copy ac).mp hab)
          ((symCounterGraph_adj_copy ac).mp hxa.symm)
          ((symCounterGraph_adj_copy ac).mp hbx)
          ((symCounterGraph_adj_copy ac).mp hay)
          ((symCounterGraph_adj_copy ac).mp hyb.symm)
        exact h4'.1 (congrArg (Prod.mk ac) heq)
      · exact symCounterGraph_no_split_common_hub hab_b h4'.2.1 hxa_b hya_b
          hxa.symm hbx hay hyb.symm
    · by_cases hya_b : y.1 = a.1
      · exact symCounterGraph_no_split_common_hub hab_b h4'.2.1 hya_b hxa_b
          hay hyb.symm hxa.symm hbx
      · have hx_hub : x.2 = vA 0 ∨ x.2 = vF 0 := by
          rcases hxa with ⟨heq, _⟩ | ⟨_, hx, _⟩
          · exact (hxa_b heq).elim
          · exact hx
        have hy_hub : y.2 = vA 0 ∨ y.2 = vF 0 := by
          rcases hay with ⟨heq, _⟩ | ⟨_, _, hy⟩
          · exact (hya_b heq.symm).elim
          · exact hy
        exact hnxy (symCounterGraph_adj_of_hub h4'.1 hx_hub hy_hub)
  · have hx_hub : x.2 = vA 0 ∨ x.2 = vF 0 := by
      by_cases hxa_b : x.1 = a.1
      · have hbx_ne : b.1 ≠ x.1 := by rw [hxa_b]; exact Ne.symm hab_b
        rcases hbx with ⟨heq, _⟩ | ⟨_, _, hx⟩
        · exact (hbx_ne heq).elim
        · exact hx
      · rcases hxa with ⟨heq, _⟩ | ⟨_, hx, _⟩
        · exact (hxa_b heq).elim
        · exact hx
    have hy_hub : y.2 = vA 0 ∨ y.2 = vF 0 := by
      by_cases hya_b : y.1 = a.1
      · have hyb_ne : y.1 ≠ b.1 := by rw [hya_b]; exact hab_b
        rcases hyb with ⟨heq, _⟩ | ⟨_, hy, _⟩
        · exact (hyb_ne heq).elim
        · exact hy
      · rcases hay with ⟨heq, _⟩ | ⟨_, _, hy⟩
        · exact (hya_b heq.symm).elim
        · exact hy
    exact hnxy (symCounterGraph_adj_of_hub h4'.1 hx_hub hy_hub)

private theorem isComplexEdge_liftCopy (b : Bool) {x y : ℕ × Fin 4}
    (h : IsComplexEdge (tpComplex infCounterGraph) x y) :
    IsComplexEdge (tpComplex symCounterGraph) (b, x) (b, y) := by
  rcases isComplexEdge_tpComplex_iff.mp h with rfl | hadj | ⟨p, q, h4⟩
  · exact isComplexEdge_refl (tpComplex symCounterGraph) _
  · exact isComplexEdge_tpComplex_of_adj ((symCounterGraph_adj_copy b).mpr hadj)
  · rw [isFourCycle_def] at h4
    have h4' : IsFourCycle symCounterGraph (b, x) (b, p) (b, y) (b, q) := by
      rw [isFourCycle_def]
      exact ⟨fun heq ↦ h4.1 (Prod.mk.inj heq).2, fun heq ↦ h4.2.1 (Prod.mk.inj heq).2,
        (symCounterGraph_adj_copy b).mpr h4.2.2.1, (symCounterGraph_adj_copy b).mpr h4.2.2.2.1,
        (symCounterGraph_adj_copy b).mpr h4.2.2.2.2.1,
        (symCounterGraph_adj_copy b).mpr h4.2.2.2.2.2⟩
    exact isComplexEdge_tpComplex_of_fourCycle h4'

private theorem isComplexTriangle_liftCopy (b : Bool) {x y z : ℕ × Fin 4}
    (h : IsComplexTriangle (tpComplex infCounterGraph) x y z) :
    IsComplexTriangle (tpComplex symCounterGraph) (b, x) (b, y) (b, z) := by
  by_cases hxy : x = y
  · subst hxy
    have hxz : IsComplexEdge (tpComplex infCounterGraph) x z := by
      rw [isComplexTriangle_def] at h; rw [isComplexEdge_def]
      rcases h with ⟨s, hs, hmem⟩; exact ⟨s, hs, fun p ↦ by rw [hmem]; tauto⟩
    exact isComplexTriangle_of_edge_left (isComplexEdge_liftCopy b hxz)
  by_cases hyz : y = z
  · subst hyz
    have hxy' : IsComplexEdge (tpComplex infCounterGraph) x y := by
      rw [isComplexTriangle_def] at h; rw [isComplexEdge_def]
      rcases h with ⟨s, hs, hmem⟩; exact ⟨s, hs, fun p ↦ by rw [hmem]; tauto⟩
    exact isComplexTriangle_of_edge_right (isComplexEdge_liftCopy b hxy')
  by_cases hzx : z = x
  · subst hzx
    have hxy' : IsComplexEdge (tpComplex infCounterGraph) z y := by
      rw [isComplexTriangle_def] at h; rw [isComplexEdge_def]
      rcases h with ⟨s, hs, hmem⟩; exact ⟨s, hs, fun p ↦ by rw [hmem]; tauto⟩
    exact isComplexTriangle_of_edge_outer (isComplexEdge_liftCopy b hxy')
  have hlift4 : ∀ {p q r s : ℕ × Fin 4}, IsInducedFourCycle infCounterGraph p q r s →
      IsInducedFourCycle symCounterGraph (b, p) (b, q) (b, r) (b, s) := by
    intro p q r s h4
    rw [isInducedFourCycle_def, isFourCycle_def] at h4 ⊢
    exact ⟨⟨fun heq ↦ h4.1.1 (Prod.mk.inj heq).2, fun heq ↦ h4.1.2.1 (Prod.mk.inj heq).2,
      (symCounterGraph_adj_copy b).mpr h4.1.2.2.1,
      (symCounterGraph_adj_copy b).mpr h4.1.2.2.2.1,
      (symCounterGraph_adj_copy b).mpr h4.1.2.2.2.2.1,
      (symCounterGraph_adj_copy b).mpr h4.1.2.2.2.2.2⟩,
      fun hadj ↦ h4.2.1 ((symCounterGraph_adj_copy b).mp hadj),
      fun hadj ↦ h4.2.2 ((symCounterGraph_adj_copy b).mp hadj)⟩
  rw [isComplexTriangle_tpComplex_iff (fun heq ↦ hxy (Prod.mk.inj heq).2)
    (fun heq ↦ hyz (Prod.mk.inj heq).2) (fun heq ↦ hzx (Prod.mk.inj heq).2)]
  rcases (isComplexTriangle_tpComplex_iff hxy hyz hzx).mp h with
    h3 | ⟨w, h4⟩ | ⟨w, h4⟩ | ⟨w, h4⟩
  · rw [isThreeCycle_def] at h3
    exact Or.inl (isThreeCycle_def _ _ _ _ ▸
      ⟨(symCounterGraph_adj_copy b).mpr h3.1, (symCounterGraph_adj_copy b).mpr h3.2.1,
        (symCounterGraph_adj_copy b).mpr h3.2.2⟩)
  · exact Or.inr (Or.inl ⟨(b, w), hlift4 h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(b, w), hlift4 h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(b, w), hlift4 h4⟩))

/-- Lift a simplicial-complex walk in `tpComplex infCounterGraph` into copy `b` of
`tpComplex symCounterGraph`. -/
private def liftCopyWalk (b : Bool) :
    ∀ {x y : ℕ × Fin 4}, ComplexWalk (tpComplex infCounterGraph) x y →
      ComplexWalk (tpComplex symCounterGraph) (b, x) (b, y)
  | _, _, .step h => .step (isComplexEdge_liftCopy b h)
  | _, _, .cons h W => .cons (isComplexEdge_liftCopy b h) (liftCopyWalk b W)

private theorem liftCopyWalk_homotopic (b : Bool) {x y : ℕ × Fin 4}
    {W₁ W₂ : ComplexWalk (tpComplex infCounterGraph) x y}
    (h : ComplexWalkHomotopic (tpComplex infCounterGraph) W₁ W₂) :
    ComplexWalkHomotopic (tpComplex symCounterGraph) (liftCopyWalk b W₁) (liftCopyWalk b W₂) := by
  have homit : ∀ {u v : ℕ × Fin 4} {A B : ComplexWalk (tpComplex infCounterGraph) u v},
      ComplexMoveOmit (tpComplex infCounterGraph) A B →
      ComplexMoveOmit (tpComplex symCounterGraph) (liftCopyWalk b A) (liftCopyWalk b B) := by
    intro u v A B ho
    induction ho with
    | head_step huv hvw huw htri =>
      exact ComplexMoveOmit.head_step _ _ _ (isComplexTriangle_liftCopy b htri)
    | head_cons huv hvw huw htri W =>
      exact ComplexMoveOmit.head_cons _ _ _ (isComplexTriangle_liftCopy b htri) (liftCopyWalk b W)
    | tail huv _ ih =>
      exact ComplexMoveOmit.tail _ ih
  rw [complexWalkHomotopic_def] at h
  induction h with
  | rel _ _ hstep =>
    rw [complexMoveStep_def] at hstep
    rcases hstep with ho | ho
    · exact ComplexWalkHomotopic.of_omit (homit ho)
    · exact (ComplexWalkHomotopic.of_omit (homit ho)).symm
  | refl _ => exact ComplexWalkHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem symCounterGraph_adj_P1_P0 :
    symCounterGraph.Adj (true, vA 0) (false, vA 0) :=
  symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inl rfl) (Or.inl rfl)

/-- Canonical contracting walk from any vertex of `symCounterGraph` to `(false, vA 0)`. -/
private def toBaseSym :
    ∀ p : Bool × (ℕ × Fin 4), ComplexWalk (tpComplex symCounterGraph) p (false, vA 0)
  | (false, x) => liftCopyWalk false (toBaseInf x)
  | (true, x) =>
    (liftCopyWalk true (toBaseInf x)).append
      (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0))

/-- The 2-dimensional abstract simplicial complex `tpComplex symCounterGraph` is simply
connected. -/
theorem symCounter_tpComplex_simplyConnected :
    IsSimplyConnectedComplex (tpComplex symCounterGraph) := by
  have hP1P0 : ComplexWalkHomotopic (tpComplex symCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0)
        (toBaseSym (false, vA 0)))
      (toBaseSym (true, vA 0)) := by
    have hL : ComplexWalkHomotopic (tpComplex symCounterGraph)
        (.cons (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0)
          (toBaseSym (false, vA 0)))
        (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0)) :=
      complexWalkHomotopic_of_triangle_step _ _ _
        (isComplexTriangle_of_edge_right
          (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0))
    have hR : ComplexWalkHomotopic (tpComplex symCounterGraph)
        (toBaseSym (true, vA 0))
        (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0)) := by
      change ComplexWalkHomotopic (tpComplex symCounterGraph)
        ((ComplexWalk.step _).append
          (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0)))
        (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0))
      rw [ComplexWalk.step_append]
      exact complexWalkHomotopic_cons_refl _ _
    exact hL.trans hR.symm
  have hP1Q0_adj : symCounterGraph.Adj (true, vA 0) (false, vF 0) :=
    symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inl rfl) (Or.inr rfl)
  have hQ1P0_adj : symCounterGraph.Adj (true, vF 0) (false, vA 0) :=
    symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inr rfl) (Or.inl rfl)
  have hQ1Q0_adj : symCounterGraph.Adj (true, vF 0) (false, vF 0) :=
    symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inr rfl) (Or.inr rfl)
  have hP1Q0 : ComplexWalkHomotopic (tpComplex symCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj hP1Q0_adj) (toBaseSym (false, vF 0)))
      (toBaseSym (true, vA 0)) := by
    have htri : IsComplexTriangle (tpComplex symCounterGraph)
        (true, vA 0) (false, vF 0) (false, vA 0) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inl (isThreeCycle_def _ _ _ _ ▸
          ⟨hP1Q0_adj, (symCounterGraph_adj_copy false).mpr (infCounterGraph_adj_AF 0).symm,
            symCounterGraph_adj_P1_P0.symm⟩))
    exact (complexWalkHomotopic_of_triangle_cons _ _
      (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0) htri
      (toBaseSym (false, vA 0))).trans hP1P0
  have hQ1P0 : ComplexWalkHomotopic (tpComplex symCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj hQ1P0_adj) (toBaseSym (false, vA 0)))
      (toBaseSym (true, vF 0)) := by
    have htri : IsComplexTriangle (tpComplex symCounterGraph)
        (true, vF 0) (true, vA 0) (false, vA 0) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inl (isThreeCycle_def _ _ _ _ ▸
          ⟨(symCounterGraph_adj_copy true).mpr (infCounterGraph_adj_AF 0).symm,
            symCounterGraph_adj_P1_P0, hQ1P0_adj.symm⟩))
    have hL : ComplexWalkHomotopic (tpComplex symCounterGraph)
        (.cons (isComplexEdge_tpComplex_of_adj hQ1P0_adj) (toBaseSym (false, vA 0)))
        (.step (isComplexEdge_tpComplex_of_adj hQ1P0_adj)) :=
      complexWalkHomotopic_of_triangle_step _ _ _
        (isComplexTriangle_of_edge_right (isComplexEdge_tpComplex_of_adj hQ1P0_adj))
    have hR : ComplexWalkHomotopic (tpComplex symCounterGraph)
        (toBaseSym (true, vF 0))
        (.cons (isComplexEdge_tpComplex_of_adj
            ((symCounterGraph_adj_copy true).mpr (infCounterGraph_adj_AF 0).symm))
          (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0))) := by
      change ComplexWalkHomotopic (tpComplex symCounterGraph)
        ((ComplexWalk.cons _ (.step _)).append
          (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0))) _
      rw [ComplexWalk.cons_append, ComplexWalk.step_append]
      exact complexWalkHomotopic_cons_left _ (complexWalkHomotopic_cons_refl _ _)
    exact hL.trans ((complexWalkHomotopic_of_triangle_step _ _ _ htri).symm.trans hR.symm)
  have hQ1Q0 : ComplexWalkHomotopic (tpComplex symCounterGraph)
      (.cons (isComplexEdge_tpComplex_of_adj hQ1Q0_adj) (toBaseSym (false, vF 0)))
      (toBaseSym (true, vF 0)) := by
    have htri : IsComplexTriangle (tpComplex symCounterGraph)
        (true, vF 0) (false, vF 0) (false, vA 0) :=
      (isComplexTriangle_tpComplex_iff (by simp) (by simp) (by simp)).mpr
        (Or.inl (isThreeCycle_def _ _ _ _ ▸
          ⟨hQ1Q0_adj, (symCounterGraph_adj_copy false).mpr (infCounterGraph_adj_AF 0).symm,
            hQ1P0_adj.symm⟩))
    exact (complexWalkHomotopic_of_triangle_cons _ _
      (isComplexEdge_tpComplex_of_adj hQ1P0_adj) htri (toBaseSym (false, vA 0))).trans hQ1P0
  refine isSimplyConnected_tpComplex_of_contraction symCounterGraph_connected (false, vA 0)
    toBaseSym (complexWalkHomotopic_step_refl _)
    (fun _ _ _ _ h4 hn ↦ symCounterGraph_no_chord_of_nonadj_fourCycle h4 hn) ?_
  rintro ⟨b₁, x⟩ ⟨b₂, y⟩ h
  rcases h with ⟨hb, hadj⟩ | ⟨hb, hx, hy⟩
  · dsimp only at hb; subst hb
    cases b₁
    · exact liftCopyWalk_homotopic false (toBaseInf_homotopic_of_adj hadj)
    · have hstep := ComplexWalkHomotopic.append_right
        (liftCopyWalk_homotopic true (toBaseInf_homotopic_of_adj hadj))
        (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0))
      change ComplexWalkHomotopic (tpComplex symCounterGraph)
        (.cons _ ((liftCopyWalk true (toBaseInf y)).append
          (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0))))
        ((liftCopyWalk true (toBaseInf x)).append
          (.step (isComplexEdge_tpComplex_of_adj symCounterGraph_adj_P1_P0)))
      simpa only [liftCopyWalk, ComplexWalk.cons_append] using hstep
  · dsimp only at hb hx hy
    cases b₁ <;> cases b₂
    · exact (hb rfl).elim
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact complexWalkHomotopic_cons_symm hP1P0
      · exact complexWalkHomotopic_cons_symm hQ1P0
      · exact complexWalkHomotopic_cons_symm hP1Q0
      · exact complexWalkHomotopic_cons_symm hQ1Q0
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hP1P0
      · exact hP1Q0
      · exact hQ1P0
      · exact hQ1Q0
    · exact (hb rfl).elim

/-- `(symCounterGraph, symCounterPlacement)` is a TP-framework. -/
theorem symCounter_isTPFramework :
    IsTPFramework symCounterGraph symCounterPlacement := by
  rw [isTPFramework_def, isParallelogramPlacement_def]
  exact ⟨⟨symCounterPlacement_injective, fun _ _ _ _ h ↦ symCounter_parallelograms h⟩,
    fun _ _ _ h ↦ symCounter_triangles h,
    symCounter_tpComplex_simplyConnected⟩

/-- `(symCounterGraph, symCounterPlacement)` is walk-independent. -/
theorem symCounter_walkIndependent :
    IsWalkIndependent symCounterGraph symCounterPlacement :=
  lem_zeroSumAPclass symCounter_isTPFramework

/-- `symCounterGraph` has a single angle-preserving class. -/
theorem symCounter_subsingleton_APClass : Subsingleton (APClass symCounterGraph) := by
  let liftEdge : Bool → infCounterGraph.edgeSet → symCounterGraph.edgeSet := fun b e ↦
    ⟨Sym2.map (Prod.mk b) e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        exact symCounterGraph.mem_edgeSet.mpr
          ((symCounterGraph_adj_copy b).mpr (infCounterGraph.mem_edgeSet.mp he))⟩
  have hliftAP : ∀ (b : Bool) {e₁ e₂ : infCounterGraph.edgeSet},
      APRel infCounterGraph e₁ e₂ → APRel symCounterGraph (liftEdge b e₁) (liftEdge b e₂) := by
    intro b e₁ e₂ hap
    refine APRel.le_of_equiv
      (R := fun a c ↦ APRel symCounterGraph (liftEdge b a) (liftEdge b c))
      ⟨fun _ ↦ APRel.refl _ _, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      (fun a c ht ↦ APRel.of_tri ?_) (fun a c hp ↦ APRel.of_par ?_) hap
    · rw [triRel_def] at ht ⊢
      rcases ht with ⟨u, v, w, h3, h1, h2⟩
      rw [isThreeCycle_def] at h3
      refine ⟨(b, u), (b, v), (b, w), isThreeCycle_def _ _ _ _ ▸
        ⟨(symCounterGraph_adj_copy b).mpr h3.1, (symCounterGraph_adj_copy b).mpr h3.2.1,
          (symCounterGraph_adj_copy b).mpr h3.2.2⟩, ?_, ?_⟩
      · rcases h1 with h1 | h1 | h1 <;> [left; (right; left); (right; right)] <;>
          exact congrArg (Sym2.map (Prod.mk b)) h1
      · rcases h2 with h2 | h2 | h2 <;> [left; (right; left); (right; right)] <;>
          exact congrArg (Sym2.map (Prod.mk b)) h2
    · rw [parRel_def] at hp ⊢
      rcases hp with ⟨u, v, w, z, h4, h1, h2⟩
      rw [isFourCycle_def] at h4
      refine ⟨(b, u), (b, v), (b, w), (b, z), isFourCycle_def _ _ _ _ _ ▸
        ⟨fun heq ↦ h4.1 (Prod.mk.inj heq).2, fun heq ↦ h4.2.1 (Prod.mk.inj heq).2,
          (symCounterGraph_adj_copy b).mpr h4.2.2.1, (symCounterGraph_adj_copy b).mpr h4.2.2.2.1,
          (symCounterGraph_adj_copy b).mpr h4.2.2.2.2.1,
          (symCounterGraph_adj_copy b).mpr h4.2.2.2.2.2⟩,
        congrArg (Sym2.map (Prod.mk b)) h1, congrArg (Sym2.map (Prod.mk b)) h2⟩
  let eBase : symCounterGraph.edgeSet :=
    ⟨s((false, vA 0), (false, vF 0)),
      symCounterGraph.mem_edgeSet.mpr
        ((symCounterGraph_adj_copy false).mpr (infCounterGraph_adj_AF 0))⟩
  let r₀ : APClass symCounterGraph := apClassOf symCounterGraph eBase
  have hTriEq : ∀ {u v w : Bool × (ℕ × Fin 4)}
      (huv : symCounterGraph.Adj u v) (hvw : symCounterGraph.Adj v w)
      (hwu : symCounterGraph.Adj w u),
      apClassOfAdj symCounterGraph huv = apClassOfAdj symCounterGraph hvw ∧
      apClassOfAdj symCounterGraph hvw = apClassOfAdj symCounterGraph hwu := by
    intro u v w huv hvw hwu
    have h3 : IsThreeCycle symCounterGraph u v w :=
      isThreeCycle_def _ _ _ _ ▸ ⟨huv, hvw, hwu⟩
    constructor
    · rw [apClassOfAdj_def, apClassOfAdj_def, apClassOf_eq_iff]
      exact APRel.of_tri (triRel_def _ _ _ ▸ ⟨u, v, w, h3, Or.inl rfl, Or.inr (Or.inl rfl)⟩)
    · rw [apClassOfAdj_def, apClassOfAdj_def, apClassOf_eq_iff]
      exact APRel.of_tri
        (triRel_def _ _ _ ▸ ⟨u, v, w, h3, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)
  have hP0Q0 : apClassOfAdj symCounterGraph
      ((symCounterGraph_adj_copy false).mpr (infCounterGraph_adj_AF 0)) = r₀ := by
    rw [apClassOfAdj_def]
  have hTri1 := hTriEq ((symCounterGraph_adj_copy false).mpr (infCounterGraph_adj_AF 0))
    (symCounterGraph_adj_cross Bool.false_ne_true (Or.inr rfl) (Or.inl rfl))
    (symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inl rfl) (Or.inl rfl))
  have hTri2 := hTriEq ((symCounterGraph_adj_copy false).mpr (infCounterGraph_adj_AF 0))
    (symCounterGraph_adj_cross Bool.false_ne_true (Or.inr rfl) (Or.inr rfl))
    (symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inr rfl) (Or.inl rfl))
  have hQ0P1 : apClassOfAdj symCounterGraph
      (symCounterGraph_adj_cross Bool.false_ne_true (Or.inr rfl) (Or.inl rfl)) = r₀ :=
    hTri1.1.symm.trans hP0Q0
  have hP0P1 : apClassOfAdj symCounterGraph
      (symCounterGraph_adj_cross Bool.false_ne_true (Or.inl rfl) (Or.inl rfl)) = r₀ :=
    (apClassOfAdj_symm symCounterGraph
      (symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inl rfl) (Or.inl rfl))).trans
      (hTri1.2.symm.trans hQ0P1)
  have hQ0Q1 : apClassOfAdj symCounterGraph
      (symCounterGraph_adj_cross Bool.false_ne_true (Or.inr rfl) (Or.inr rfl)) = r₀ :=
    hTri2.1.symm.trans hP0Q0
  have hP0Q1 : apClassOfAdj symCounterGraph
      (symCounterGraph_adj_cross Bool.false_ne_true (Or.inl rfl) (Or.inr rfl)) = r₀ :=
    (apClassOfAdj_symm symCounterGraph
      (symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inr rfl) (Or.inl rfl))).trans
      (hTri2.2.symm.trans hQ0Q1)
  have hP1Q1 : apClassOfAdj symCounterGraph
      ((symCounterGraph_adj_copy true).mpr (infCounterGraph_adj_AF 0)) = r₀ := by
    have h := hTriEq (symCounterGraph_adj_cross Bool.false_ne_true (Or.inl rfl) (Or.inl rfl))
      ((symCounterGraph_adj_copy true).mpr (infCounterGraph_adj_AF 0))
      (symCounterGraph_adj_cross Bool.false_ne_true.symm (Or.inr rfl) (Or.inl rfl))
    exact h.1.symm.trans hP0P1
  have hcopyAll : ∀ (b : Bool) (x y : ℕ × Fin 4) (hadj : infCounterGraph.Adj x y),
      apClassOfAdj symCounterGraph ((symCounterGraph_adj_copy b).mpr hadj) = r₀ := by
    intro b x y hadj
    let eInf : infCounterGraph.edgeSet := ⟨s(x, y), infCounterGraph.mem_edgeSet.mpr hadj⟩
    let e0 : infCounterGraph.edgeSet :=
      ⟨s(vA 0, vF 0), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_AF 0)⟩
    have hapInf : APRel infCounterGraph eInf e0 := by
      have _ := subsingleton_apClass_infCounterGraph
      exact apClassOf_eq_iff.mp (Subsingleton.elim _ _)
    have heq : apClassOfAdj symCounterGraph ((symCounterGraph_adj_copy b).mpr hadj) =
        apClassOfAdj symCounterGraph
          ((symCounterGraph_adj_copy b).mpr (infCounterGraph_adj_AF 0)) := by
      rw [apClassOfAdj_def, apClassOfAdj_def, apClassOf_eq_iff]
      exact hliftAP b hapInf
    rw [heq]
    cases b
    · exact hP0Q0
    · exact hP1Q1
  have hall : ∀ e : symCounterGraph.edgeSet, apClassOf symCounterGraph e = r₀ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : symCounterGraph.Adj u v := symCounterGraph.mem_edgeSet.mp he
      rw [← apClassOfAdj_def symCounterGraph hadj]
      rcases u with ⟨b₁, x⟩; rcases v with ⟨b₂, y⟩
      rcases (symCounterGraph_adj _ _).mp hadj with ⟨hb, hinf⟩ | ⟨hb, hx, hy⟩
      · dsimp only at hb; subst hb
        exact hcopyAll b₁ x y hinf
      · dsimp only at hb hx hy
        cases b₁ <;> cases b₂
        · exact (hb rfl).elim
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hP0P1
          · exact hP0Q1
          · exact hQ0P1
          · exact hQ0Q1
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (apClassOfAdj_symm symCounterGraph hadj).symm.trans hP0P1
          · exact (apClassOfAdj_symm symCounterGraph hadj).symm.trans hQ0P1
          · exact (apClassOfAdj_symm symCounterGraph hadj).symm.trans hP0Q1
          · exact (apClassOfAdj_symm symCounterGraph hadj).symm.trans hQ0Q1
        · exact (hb rfl).elim
  refine ⟨fun r₁ r₂ ↦ ?_⟩
  obtain ⟨e₁, rfl⟩ := apClassOf_surjective symCounterGraph r₁
  obtain ⟨e₂, rfl⟩ := apClassOf_surjective symCounterGraph r₂
  rw [hall e₁, hall e₂]

/-- `symCounterC2` has a single $\mathcal{C}_2$-AP-class. -/
theorem symCounter_subsingleton_CnAPClass : Subsingleton (CnAPClass symCounterC2) := by
  have _ := symCounter_subsingleton_APClass
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  obtain ⟨r₁, rfl⟩ := cnAPClassOfAP_surjective symCounterC2 c₁
  obtain ⟨r₂, rfl⟩ := cnAPClassOfAP_surjective symCounterC2 c₂
  rw [Subsingleton.elim r₁ r₂]

private theorem continuous_symCounterPath : Continuous symCounterPath := by
  rw [continuous_pi_iff]
  rintro ⟨b, x⟩
  have hx : Continuous (fun t : ℝ ↦ infCounterPath t x) :=
    (continuous_apply x).comp continuous_infCounterPath
  cases b
  · exact hx.add continuous_const
  · exact (hx.add continuous_const).neg

private theorem symCounterPath_hub_const (t : ℝ) {p : Bool × (ℕ × Fin 4)}
    (hp : p.2 = vA 0 ∨ p.2 = vF 0) :
    symCounterPath t p = symCounterPlacement p := by
  rcases p with ⟨b, x⟩
  dsimp only at hp
  have hinf : infCounterPath t x = infCounterPlacement x := by
    rcases hp with rfl | rfl
    · simp [infCounterPlacement_def, infCounterPath_vA, spinePos_zero_index]
    · simp [infCounterPlacement_def, infCounterPath_vF, spinePos_zero_index]
  cases b
  · rw [symCounterPath_false, symCounterPlacement_false, hinf]
  · rw [symCounterPath_true, symCounterPlacement_true, hinf]

/-- Edge length preservation along `symCounterPath t` for all $t \in [0, 1)$. -/
theorem symCounterPath_equivalent {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    EuclideanGeometry.AreFrameworkEquivalent symCounterGraph symCounterPlacement
      (symCounterPath t) := by
  rintro ⟨b₁, x⟩ ⟨b₂, y⟩ hadj
  rcases hadj with ⟨hb, hinf⟩ | ⟨_, hx, hy⟩
  · dsimp only at hb; subst hb
    cases b₁
    · simp only [symCounterPlacement_false, symCounterPath_false, add_sub_add_right_eq_sub]
      exact infCounterPath_equivalent ht hinf
    · simp only [symCounterPlacement_true, symCounterPath_true]
      have hsub : ∀ p q : EuclideanSpace ℝ (Fin 2),
          -(p + shiftVec) - -(q + shiftVec) = -(p - q) := fun _ _ ↦ by abel
      rw [hsub, hsub, norm_neg, norm_neg]
      exact infCounterPath_equivalent ht hinf
  · rw [symCounterPath_hub_const t hx, symCounterPath_hub_const t hy]

/-- For every $t \in (0, 1)$, `symCounterPath t` is not congruent to `symCounterPlacement`. -/
theorem symCounterPath_not_congruent {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ¬EuclideanGeometry.AreFrameworkCongruent symCounterPlacement (symCounterPath t) := by
  intro hcong
  apply infCounterPath_not_congruent ht
  intro x y
  have h := hcong (false, x) (false, y)
  simpa only [symCounterPlacement_false, symCounterPath_false, add_sub_add_right_eq_sub] using h

/-- `(symCounterGraph, symCounterPlacement)` is $\mathcal{C}_2$-symmetric continuously flexible on
$[0, 1)$. -/
theorem symCounter_isCnSymmetricFlexible :
    IsCnSymmetricFlexible symCounterC2 symCounterPlacement := by
  let f : ContinuousFlex symCounterGraph symCounterPlacement :=
    { ε := 1
      ε_pos := zero_lt_one
      path := symCounterPath
      continuousOn_path := continuous_symCounterPath.continuousOn
      path_zero := rfl
      isPlacement := fun t ht ↦ by
        rw [isPlacement_def]
        intro u v huv hEq
        have heq := symCounterPath_equivalent ht huv
        rw [hEq, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at heq
        exact symCounterGraph.ne_of_adj huv (symCounterPlacement_injective heq)
      equivalent := fun _ ht ↦ symCounterPath_equivalent ht }
  rw [isCnSymmetricFlexible_def]
  exact ⟨f,
    ContinuousFlex.isNontrivial_def f ▸ fun _ ht ↦ symCounterPath_not_congruent ht,
    ContinuousFlex.isCnSymmetric_def symCounterC2 f ▸ fun t _ ↦ symCounterPath_isCnSymmetric t⟩

/-- `(symCounterGraph, symCounterPlacement)` is $\mathcal{C}_2$-symmetric infinitesimally rigid. -/
theorem symCounter_not_isCnSymmetricInfFlexible :
    ¬IsCnSymmetricInfFlexible symCounterC2 symCounterPlacement := by
  intro hinf
  have hnt := prop_CnInfFlexImpliesTwoCnAPclasses symCounterC2 symCounterGraph_connected
    (isPlacement_of_injective symCounterGraph symCounterPlacement_injective)
    symCounter_isCnSymmetricFramework hinf
    (fun _ _ _ _ h ↦ symCounter_parallelograms h)
    (fun _ _ _ h ↦ symCounter_triangles h)
  exact (not_nontrivial_iff_subsingleton.mpr symCounter_subsingleton_CnAPClass) hnt

/-- There exists a countably infinite, connected, $\mathcal{C}_2$-symmetric TP-framework
$(G, \rho)$ in $\mathbb{R}^2$ that is walk-independent, has non-degenerate triangles on all
3-cycles, has only one AP-class and only one $\mathcal{C}_2$-AP-class, and is
$\mathcal{C}_2$-symmetric infinitesimally rigid, yet is $\mathcal{C}_2$-symmetric continuously
flexible. -/
theorem exists_infinite_CnSymmetric_TPFramework_counterexample :
    ∃ (V : Type) (_ : Infinite V) (_ : Countable V) (G : SimpleGraph V)
      (sym : CnSymmetry G 2) (ρ : V → EuclideanSpace ℝ (Fin 2)),
      G.Connected ∧
      IsCnSymmetricFramework sym ρ ∧
      IsTPFramework G ρ ∧
      IsWalkIndependent G ρ ∧
      (∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) ∧
      Subsingleton (APClass G) ∧
      Subsingleton (CnAPClass sym) ∧
      ¬Nontrivial (CnAPClass sym) ∧
      IsCnSymmetricFlexible sym ρ ∧
      ¬IsCnSymmetricInfFlexible sym ρ :=
  ⟨Bool × (ℕ × Fin 4), inferInstance, inferInstance, symCounterGraph, symCounterC2,
    symCounterPlacement, symCounterGraph_connected, symCounter_isCnSymmetricFramework,
    symCounter_isTPFramework, symCounter_walkIndependent,
    fun _ _ _ h ↦ symCounter_triangles h,
    symCounter_subsingleton_APClass, symCounter_subsingleton_CnAPClass,
    not_nontrivial_iff_subsingleton.mpr symCounter_subsingleton_CnAPClass,
    symCounter_isCnSymmetricFlexible, symCounter_not_isCnSymmetricInfFlexible⟩

end SymmetricInfiniteTPFramework

end Papers.arxiv_2305_01570
