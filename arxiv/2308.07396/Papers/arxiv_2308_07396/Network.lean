module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.WithBot

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Networks, Differential Flows, Feasibility Polytopes, and Matrix Ranks

Formalization of Section 1 of Brandenberg and Stursberg, *Extremal solutions for Network Flow with
Differential Constraints -- A Generalization of Spanning Trees* (`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.underlyingSimpleGraph`: underlying undirected simple graph of a
  directed edge incidence pair `(src, dst)`.
- `Papers.arxiv_2308_07396.withBotToEReal`, `Papers.arxiv_2308_07396.withTopToEReal`: canonical
  order-preserving embeddings of `WithBot ℝ` and `WithTop ℝ` into `EReal`.
- `Papers.arxiv_2308_07396.Network`: finite weakly connected, anti-symmetric, loopless directed
  network equipped with positive edge elasticities `b` and extended-real vertex and edge bounds.
- `Network.incidenceMatrix`, `Network.elasticityMatrix`, `Network.nodalAdmittanceMatrix`:
  vertex--edge incidence matrix `A`, elasticity matrix `B = A * diag(b)`, and nodal admittance
  matrix `A * Bᵀ`, matched with `ElectricalNetwork.directedIncidenceMatrix` and
  `ElectricalNetwork.busSusceptanceMatrix`.
- `Network.IsDiffFlow`, `Network.IsFeasibleDiffFlow`, `Network.diffFlowPolytope`,
  `Network.potentialPolytope`: differential flows, feasible differential flows, the differential
  flow polytope `Q_f(G)` (proved convex), and the potential polytope `Q_φ(G)` together with its
  linear projection equivalence onto `Q_f(G)`.
- `Papers.arxiv_2308_07396.kernel_equivalence`, `Network.kernel_equivalence`,
  `Network.rank_incidenceMatrix`, `Network.rank_elasticityMatrix`, `Network.rank_nodalAdmittance`:
  common one-dimensional constant-potential kernel of `Aᵀ`, `Bᵀ`, and `A * Bᵀ` on any weakly
  connected directed graph with positive elasticities, and exact rank `|V| - 1` of all three
  matrices.
- `Papers.arxiv_2308_07396.k2Network`, `Papers.arxiv_2308_07396.wheatstoneNetwork`: concrete
  non-degenerate network instantiations on the single-edge two-vertex graph and the four-vertex
  balanced Wheatstone diamond network.

## Source correspondence

Section 1 of `Paper-Flows.tex`:
- `def:network_graph`: `underlyingSimpleGraph`, `Network`.
- `def:feas_diff_flow`: `Network.deltaIn`, `Network.deltaOut`, `Network.IsDiffFlow`,
  `Network.IsFeasibleDiffFlow`, `Network.neg_incidenceMatrix_mulVec_apply`.
- `eq:susceptance_matrix`: `Network.incidenceMatrix`, `Network.elasticityMatrix`,
  `Network.elasticityMatrix_apply`, `Network.elasticityMatrix_transpose_mulVec_apply`,
  `Network.nodalAdmittanceMatrix_eq_busSusceptance`.
- `eq:q_f`, `eq:q_phi`: `Network.diffFlowPolytope`, `Network.convex_diffFlowPolytope`,
  `Network.potentialPolytope`, `Network.mem_diffFlowPolytope_iff_exists_mem_potentialPolytope`.
- `prop:ABprop`: `kernel_equivalence`, `Network.kernel_equivalence`, `Network.rank_incidenceMatrix`,
  `Network.rank_elasticityMatrix`, `Network.rank_nodalAdmittance`.
- `ex:DC_nondeg_fails`, `lem:K2-nondeg-rep`: `k2Network`, `wheatstoneNetwork` and witness theorems.

## Formalization notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2308_07396

/-! ### 1. Extended-Real Coercions for `WithBot ℝ` and `WithTop ℝ` -/

section ExtendedBounds

/-- Canonical order-preserving embedding of `WithBot ℝ` into `EReal`. -/
@[coe]
noncomputable def withBotToEReal : WithBot ℝ → EReal
  | ⊥ => ⊥
  | (r : ℝ) => (r : EReal)

/-- Canonical order-preserving embedding of `WithTop ℝ` into `EReal`. -/
@[coe]
noncomputable def withTopToEReal : WithTop ℝ → EReal
  | ⊤ => ⊤
  | (r : ℝ) => (r : EReal)

/-- Scoped coercion from `WithBot ℝ` into `EReal` via `withBotToEReal`. -/
noncomputable scoped instance instCoeWithBotRealEReal : Coe (WithBot ℝ) EReal := ⟨withBotToEReal⟩
/-- Scoped coercion from `WithTop ℝ` into `EReal` via `withTopToEReal`. -/
noncomputable scoped instance instCoeWithTopRealEReal : Coe (WithTop ℝ) EReal := ⟨withTopToEReal⟩

theorem withBotToEReal_def (x : WithBot ℝ) :
    withBotToEReal x = WithBot.recBotCoe (⊥ : EReal) Real.toEReal x := by
  cases x <;> rfl

theorem withTopToEReal_def (x : WithTop ℝ) :
    withTopToEReal x = WithTop.recTopCoe (⊤ : EReal) Real.toEReal x := by
  cases x <;> rfl

@[simp, grind =]
theorem withBotToEReal_bot : ((⊥ : WithBot ℝ) : EReal) = ⊥ := rfl

@[simp, norm_cast, grind =]
theorem withBotToEReal_coe (r : ℝ) : (((r : WithBot ℝ) : EReal)) = (r : EReal) := rfl

@[simp, norm_cast]
theorem withBotToEReal_zero : (((0 : WithBot ℝ) : EReal)) = 0 := rfl

@[simp, norm_cast]
theorem withBotToEReal_one : (((1 : WithBot ℝ) : EReal)) = 1 := rfl

@[simp]
theorem withBotToEReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    (((ofNat(n) : WithBot ℝ) : EReal)) = ((ofNat(n) : ℝ) : EReal) := rfl

@[simp, grind =]
theorem withTopToEReal_top : ((⊤ : WithTop ℝ) : EReal) = ⊤ := rfl

@[simp, norm_cast, grind =]
theorem withTopToEReal_coe (r : ℝ) : (((r : WithTop ℝ) : EReal)) = (r : EReal) := rfl

@[simp, norm_cast]
theorem withTopToEReal_zero : (((0 : WithTop ℝ) : EReal)) = 0 := rfl

@[simp, norm_cast]
theorem withTopToEReal_one : (((1 : WithTop ℝ) : EReal)) = 1 := rfl

@[simp]
theorem withTopToEReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    (((ofNat(n) : WithTop ℝ) : EReal)) = ((ofNat(n) : ℝ) : EReal) := rfl

@[simp, grind =]
theorem withBotToEReal_le_coe_iff (x : WithBot ℝ) (r : ℝ) :
    (x : EReal) ≤ (r : EReal) ↔ x ≤ (r : WithBot ℝ) := by
  cases x with
  | bot => simp
  | coe a => simp

@[simp, grind =]
theorem coe_le_withTopToEReal_iff (r : ℝ) (x : WithTop ℝ) :
    (r : EReal) ≤ (x : EReal) ↔ (r : WithTop ℝ) ≤ x := by
  cases x with
  | top => simp
  | coe b => simp

/-- `withBotToEReal` is strictly monotone. -/
theorem withBotToEReal_strictMono : StrictMono withBotToEReal := by
  intro x y hxy
  cases x with
  | bot =>
      cases y with
      | bot => exact absurd hxy (lt_irrefl _)
      | coe b => exact EReal.bot_lt_coe b
  | coe a =>
      cases y with
      | bot => exact absurd hxy (not_lt_of_ge bot_le)
      | coe b =>
          rw [withBotToEReal_coe, withBotToEReal_coe, EReal.coe_lt_coe_iff]
          exact WithBot.coe_lt_coe.mp hxy

/-- `withBotToEReal` is monotone. -/
theorem withBotToEReal_mono : Monotone withBotToEReal :=
  withBotToEReal_strictMono.monotone

/-- `withTopToEReal` is strictly monotone. -/
theorem withTopToEReal_strictMono : StrictMono withTopToEReal := by
  intro x y hxy
  cases x with
  | top => exact absurd hxy (not_lt_of_ge le_top)
  | coe a =>
      cases y with
      | top => exact EReal.coe_lt_top a
      | coe b =>
          rw [withTopToEReal_coe, withTopToEReal_coe, EReal.coe_lt_coe_iff]
          exact WithTop.coe_lt_coe.mp hxy

/-- `withTopToEReal` is monotone. -/
theorem withTopToEReal_mono : Monotone withTopToEReal :=
  withTopToEReal_strictMono.monotone

private lemma withBotToEReal_le_convex_comb {l : WithBot ℝ} {x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : (l : EReal) ≤ (x : EReal)) (hy : (l : EReal) ≤ (y : EReal)) :
    (l : EReal) ≤ ((a * x + b * y : ℝ) : EReal) := by
  cases l with
  | bot => simp
  | coe l₀ =>
      simp only [withBotToEReal_coe, EReal.coe_le_coe_iff] at hx hy ⊢
      calc l₀ = (a + b) * l₀ := by rw [hab, one_mul]
        _ = a * l₀ + b * l₀ := add_mul a b l₀
        _ ≤ a * x + b * y :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma convex_comb_le_withTopToEReal {u : WithTop ℝ} {x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : (x : EReal) ≤ (u : EReal)) (hy : (y : EReal) ≤ (u : EReal)) :
    ((a * x + b * y : ℝ) : EReal) ≤ (u : EReal) := by
  cases u with
  | top => simp
  | coe u₀ =>
      simp only [withTopToEReal_coe, EReal.coe_le_coe_iff] at hx hy ⊢
      calc a * x + b * y ≤ a * u₀ + b * u₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * u₀ := (add_mul a b u₀).symm
        _ = u₀ := by rw [hab, one_mul]

end ExtendedBounds

/-! ### 2. Underlying Undirected Graph and Network Structure -/

section GraphAndNetwork

/-- Underlying undirected simple graph of a directed edge incidence pair `(src, dst)`. Two
distinct vertices `u ≠ v` are adjacent iff there exists an edge directed from `u` to `v` or from
`v` to `u`. -/
def underlyingSimpleGraph {V E : Type*} (src dst : E → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem underlyingSimpleGraph_def {V E : Type*} (src dst : E → V) :
    underlyingSimpleGraph src dst =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
        symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem underlyingSimpleGraph_adj {V E : Type*} (src dst : E → V) (u v : V) :
    (underlyingSimpleGraph src dst).Adj u v ↔
      u ≠ v ∧ ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u) := Iff.rfl

/-- Every non-loop directed edge induces an adjacency in `underlyingSimpleGraph`. -/
theorem underlyingSimpleGraph_adj_of_edge {V E : Type*} {src dst : E → V} {e : E}
    (hne : src e ≠ dst e) : (underlyingSimpleGraph src dst).Adj (src e) (dst e) :=
  ⟨hne, e, Or.inl ⟨rfl, rfl⟩⟩

/-- Finite weakly connected, anti-symmetric, loopless directed network `(V, E, b, p̄, f̄)` with
positive edge elasticities `b > 0`, extended-real vertex bounds `(pLower, pUpper)`, and
extended-real edge bounds `(fLower, fUpper)`. -/
@[ext]
structure Network (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] where
  /-- Source (tail) vertex of each directed edge. -/
  src : E → V
  /-- Destination (head) vertex of each directed edge. -/
  dst : E → V
  /-- No self-loops exist in the directed graph. -/
  noLoop : ∀ e, src e ≠ dst e
  /-- Anti-symmetry and simplicity: at most one directed edge connects any pair of vertices. -/
  antiSymm :
    ∀ e₁ e₂, (src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨ (src e₁ = dst e₂ ∧ dst e₁ = src e₂) → e₁ = e₂
  /-- The underlying undirected simple graph is connected (and hence `V` is nonempty). -/
  weaklyConnected : (underlyingSimpleGraph src dst).Connected
  /-- Edge elasticity (susceptance) vector `b : E → ℝ`. -/
  b : E → ℝ
  /-- Strict positivity `b > 0` of every edge elasticity. -/
  hb : ∀ e, 0 < b e
  /-- Lower flow-balance bounds `p⁻ : V → ℝ ∪ {-∞}` at vertices. -/
  pLower : V → WithBot ℝ
  /-- Upper flow-balance bounds `p⁺ : V → ℝ ∪ {+∞}` at vertices. -/
  pUpper : V → WithTop ℝ
  /-- Compatibility of vertex lower and upper bounds (`p⁻ ≤ p⁺`). -/
  hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)
  /-- Lower capacity bounds `f⁻ : E → ℝ ∪ {-∞}` on edges. -/
  fLower : E → WithBot ℝ
  /-- Upper capacity bounds `f⁺ : E → ℝ ∪ {+∞}` on edges. -/
  fUpper : E → WithTop ℝ
  /-- Compatibility of edge lower and upper bounds (`f⁻ ≤ f⁺`). -/
  hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)

end GraphAndNetwork

/-! ### 3. Incidence, Elasticity, Nodal Admittance, Differential Flows, and Polytopes -/

namespace Network

section Core

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Every network has a nonempty vertex set. -/
theorem nonempty_vertex (G : Network V E) : Nonempty V :=
  G.weaklyConnected.nonempty

/-- Set `δ^{in}(v)` of edges entering vertex `v` (`G.dst e = v`). -/
def deltaIn (G : Network V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.dst e = v

theorem deltaIn_def (G : Network V E) (v : V) :
    G.deltaIn v = Finset.univ.filter fun e ↦ G.dst e = v := rfl

@[simp, grind =]
theorem mem_deltaIn (G : Network V E) (v : V) (e : E) :
    e ∈ G.deltaIn v ↔ G.dst e = v := by
  simp [deltaIn_def]

/-- Set `δ^{out}(v)` of edges leaving vertex `v` (`G.src e = v`). -/
def deltaOut (G : Network V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.src e = v

theorem deltaOut_def (G : Network V E) (v : V) :
    G.deltaOut v = Finset.univ.filter fun e ↦ G.src e = v := rfl

@[simp, grind =]
theorem mem_deltaOut (G : Network V E) (v : V) (e : E) :
    e ∈ G.deltaOut v ↔ G.src e = v := by
  simp [deltaOut_def]

/-- Because `G` has no self-loops, `δ^{out}(v)` and `δ^{in}(v)` are disjoint at every vertex. -/
theorem disjoint_deltaOut_deltaIn (G : Network V E) (v : V) :
    Disjoint (G.deltaOut v) (G.deltaIn v) := by
  rw [Finset.disjoint_left]
  intro e hout hin
  rw [mem_deltaOut] at hout
  rw [mem_deltaIn] at hin
  exact G.noLoop e (hout.trans hin.symm)

/-- Vertex--edge incidence matrix `A ∈ ℝ^{V × E}` of `G`, with entry `+1` at `dst e`, `-1` at
`src e`, and `0` elsewhere. -/
def incidenceMatrix (G : Network V E) : Matrix V E ℝ :=
  ElectricalNetwork.directedIncidenceMatrix G.src G.dst

theorem incidenceMatrix_def (G : Network V E) :
    G.incidenceMatrix = ElectricalNetwork.directedIncidenceMatrix G.src G.dst := rfl

@[simp, grind =]
theorem incidenceMatrix_apply (G : Network V E) (v : V) (e : E) :
    G.incidenceMatrix v e =
      (if v = G.dst e then (1 : ℝ) else 0) - (if v = G.src e then 1 else 0) := rfl

/-- At the head of edge `e`, the incidence entry is `+1`. -/
theorem incidenceMatrix_apply_dst (G : Network V E) (e : E) :
    G.incidenceMatrix (G.dst e) e = 1 :=
  ElectricalNetwork.directedIncidenceMatrix_apply_toNode (G.noLoop e)

/-- At the tail of edge `e`, the incidence entry is `-1`. -/
theorem incidenceMatrix_apply_src (G : Network V E) (e : E) :
    G.incidenceMatrix (G.src e) e = -1 :=
  ElectricalNetwork.directedIncidenceMatrix_apply_fromNode (G.noLoop e)

/-- Outside the endpoints of edge `e`, the incidence entry is `0`. -/
theorem incidenceMatrix_apply_of_ne (G : Network V E) {v : V} {e : E}
    (hdst : v ≠ G.dst e) (hsrc : v ≠ G.src e) :
    G.incidenceMatrix v e = 0 :=
  ElectricalNetwork.directedIncidenceMatrix_apply_of_ne hdst hsrc

/-- The transpose incidence matrix acts on a potential `φ` by head-minus-tail differences. -/
theorem incidenceMatrix_transpose_mulVec_apply (G : Network V E) (φ : V → ℝ) (e : E) :
    (G.incidenceMatrixᵀ *ᵥ φ) e = φ (G.dst e) - φ (G.src e) :=
  ElectricalNetwork.directedIncidenceMatrix_transpose_mulVec_apply G.src G.dst φ e

/-- For every vertex `v`, `(-A *ᵥ f) v` equals the net outgoing flow
`∑_{e ∈ δ^{out}(v)} f_e - ∑_{e ∈ δ^{in}(v)} f_e`. -/
theorem neg_incidenceMatrix_mulVec_apply (G : Network V E) (f : E → ℝ) (v : V) :
    (-(G.incidenceMatrix *ᵥ f)) v =
      ∑ e ∈ G.deltaOut v, f e - ∑ e ∈ G.deltaIn v, f e := by
  simp only [Pi.neg_apply, mulVec, dotProduct, incidenceMatrix_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, deltaOut_def, deltaIn_def, Finset.sum_filter]
  simp only [eq_comm (a := v)]
  ring

/-- The elasticity (susceptance) matrix `B = A * diag(b) ∈ ℝ^{V × E}`. -/
def elasticityMatrix (G : Network V E) : Matrix V E ℝ :=
  G.incidenceMatrix * Matrix.diagonal G.b

theorem elasticityMatrix_def (G : Network V E) :
    G.elasticityMatrix = G.incidenceMatrix * Matrix.diagonal G.b := rfl

@[simp, grind =]
theorem elasticityMatrix_apply (G : Network V E) (v : V) (e : E) :
    G.elasticityMatrix v e =
      if v = G.dst e then G.b e else if v = G.src e then -G.b e else 0 := by
  rw [elasticityMatrix_def, Matrix.mul_diagonal, incidenceMatrix_apply]
  split_ifs with hdst hsrc
  · exact absurd (hsrc.symm.trans hdst) (G.noLoop e)
  · simp
  · simp
  · simp

/-- Piecewise formula for `B` on `e ∈ δ^{in}(v)`: `B_{ve} = b_e`. -/
theorem elasticityMatrix_apply_mem_deltaIn (G : Network V E) {v : V} {e : E}
    (he : e ∈ G.deltaIn v) : G.elasticityMatrix v e = G.b e := by
  rw [mem_deltaIn] at he
  simp [he.symm]

/-- Piecewise formula for `B` on `e ∈ δ^{out}(v)`: `B_{ve} = -b_e`. -/
theorem elasticityMatrix_apply_mem_deltaOut (G : Network V E) {v : V} {e : E}
    (he : e ∈ G.deltaOut v) : G.elasticityMatrix v e = -G.b e := by
  rw [mem_deltaOut] at he
  rw [elasticityMatrix_apply]
  split_ifs with hdst hsrc
  · exact absurd (he.trans hdst) (G.noLoop e)
  · rfl
  · exact absurd he.symm hsrc

/-- Piecewise formula for `B` when `e` is not incident with `v`: `B_{ve} = 0`. -/
theorem elasticityMatrix_apply_not_incident (G : Network V E) {v : V} {e : E}
    (hin : e ∉ G.deltaIn v) (hout : e ∉ G.deltaOut v) :
    G.elasticityMatrix v e = 0 := by
  rw [mem_deltaIn] at hin
  rw [mem_deltaOut] at hout
  simp [ne_comm.mp hin, ne_comm.mp hout]

/-- The transpose elasticity matrix computes the differential flow induced by `φ`:
`(Bᵀ *ᵥ φ) e = b_e * (φ (dst e) - φ (src e))`. -/
@[simp, grind =]
theorem elasticityMatrix_transpose_mulVec_apply (G : Network V E) (φ : V → ℝ) (e : E) :
    (G.elasticityMatrixᵀ *ᵥ φ) e = G.b e * (φ (G.dst e) - φ (G.src e)) := by
  rw [elasticityMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, incidenceMatrix_transpose_mulVec_apply]

/-- The nodal admittance matrix `A * Bᵀ ∈ ℝ^{V × V}`. -/
def nodalAdmittanceMatrix (G : Network V E) : Matrix V V ℝ :=
  G.incidenceMatrix * G.elasticityMatrixᵀ

theorem nodalAdmittanceMatrix_def (G : Network V E) :
    G.nodalAdmittanceMatrix = G.incidenceMatrix * G.elasticityMatrixᵀ := rfl

/-- `A * Bᵀ` coincides with `ElectricalNetwork.busSusceptanceMatrix G.src G.dst G.b`. -/
theorem nodalAdmittanceMatrix_eq_busSusceptance (G : Network V E) :
    G.incidenceMatrix * G.elasticityMatrixᵀ =
      ElectricalNetwork.busSusceptanceMatrix G.src G.dst G.b := by
  rw [elasticityMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
    incidenceMatrix_def, ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul]

/-- When `b ≡ 1`, the nodal admittance matrix equals the unweighted Laplacian `A * Aᵀ`. -/
theorem nodalAdmittanceMatrix_eq_incidence_mul_transpose_of_b_eq_one (G : Network V E)
    (hb1 : ∀ e, G.b e = 1) :
    G.incidenceMatrix * G.elasticityMatrixᵀ = G.incidenceMatrix * G.incidenceMatrixᵀ := by
  have hdiag : Matrix.diagonal G.b = (1 : Matrix E E ℝ) := by
    ext e₁ e₂
    by_cases h : e₁ = e₂
    · subst h; simp [hb1]
    · simp [h]
  simp [elasticityMatrix_def, hdiag]

/-- The nodal admittance matrix `A * Bᵀ` is symmetric. -/
theorem isSymm_nodalAdmittanceMatrix (G : Network V E) :
    (G.incidenceMatrix * G.elasticityMatrixᵀ).IsSymm := by
  rw [nodalAdmittanceMatrix_eq_busSusceptance]
  exact ElectricalNetwork.isSymm_busSusceptanceMatrix G.src G.dst G.b

/-- Quadratic energy identity `φ ⬝ᵥ ((A * Bᵀ) *ᵥ φ) = ∑ e, b_e * (φ (src e) - φ (dst e)) ^ 2`. -/
theorem dotProduct_nodalAdmittanceMatrix_mulVec (G : Network V E) (φ : V → ℝ) :
    φ ⬝ᵥ ((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ) =
      ∑ e : E, G.b e * (φ (G.src e) - φ (G.dst e)) ^ 2 := by
  rw [nodalAdmittanceMatrix_eq_busSusceptance]
  exact ElectricalNetwork.dotProduct_busSusceptanceMatrix_mulVec G.src G.dst G.b φ

/-- An edge vector `f : E → ℝ` is a differential flow in `G` if there exists a potential
`φ : V → ℝ` such that `f e = b_e * (φ (dst e) - φ (src e))` for every edge `e`. -/
def IsDiffFlow (G : Network V E) (f : E → ℝ) : Prop :=
  ∃ φ : V → ℝ, ∀ e : E, f e = G.b e * (φ (G.dst e) - φ (G.src e))

theorem isDiffFlow_def (G : Network V E) (f : E → ℝ) :
    G.IsDiffFlow f ↔ ∃ φ : V → ℝ, ∀ e : E, f e = G.b e * (φ (G.dst e) - φ (G.src e)) := Iff.rfl

@[simp, grind =]
theorem isDiffFlow_iff (G : Network V E) (f : E → ℝ) :
    G.IsDiffFlow f ↔ ∃ φ : V → ℝ, ∀ e : E, f e = G.b e * (φ (G.dst e) - φ (G.src e)) := Iff.rfl

/-- Matrix characterization of differential flows: `G.IsDiffFlow f ↔ ∃ φ, Bᵀ *ᵥ φ = f`. -/
theorem isDiffFlow_iff_exists_elasticity_mulVec (G : Network V E) (f : E → ℝ) :
    G.IsDiffFlow f ↔ ∃ φ : V → ℝ, G.elasticityMatrixᵀ *ᵥ φ = f := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, funext fun e ↦ ?_⟩
    rw [elasticityMatrix_transpose_mulVec_apply, hφ e]
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, fun e ↦ elasticityMatrix_transpose_mulVec_apply G φ e⟩

/-- Every vector `Bᵀ *ᵥ φ` is a differential flow in `G`. -/
theorem isDiffFlow_elasticity_mulVec (G : Network V E) (φ : V → ℝ) :
    G.IsDiffFlow (G.elasticityMatrixᵀ *ᵥ φ) :=
  (G.isDiffFlow_iff_exists_elasticity_mulVec _).mpr ⟨φ, rfl⟩

/-- The zero flow is a differential flow in `G`. -/
theorem isDiffFlow_zero (G : Network V E) : G.IsDiffFlow 0 :=
  ⟨0, fun e ↦ by simp⟩

/-- A flow `f : E → ℝ` is a feasible differential flow in `G` if it is a differential flow
satisfying all edge capacity bounds `f⁻ ≤ f ≤ f⁺` and all vertex flow-conservation bounds
`p⁻ ≤ ∑_{δ^{out}(v)} f_e - ∑_{δ^{in}(v)} f_e ≤ p⁺`. -/
def IsFeasibleDiffFlow (G : Network V E) (f : E → ℝ) : Prop :=
  G.IsDiffFlow f ∧
    (∀ e : E, (G.fLower e : EReal) ≤ (f e : EReal) ∧ (f e : EReal) ≤ (G.fUpper e : EReal)) ∧
    (∀ v : V,
      (G.pLower v : EReal) ≤ ((∑ e ∈ G.deltaOut v, f e - ∑ e ∈ G.deltaIn v, f e : ℝ) : EReal) ∧
      ((∑ e ∈ G.deltaOut v, f e - ∑ e ∈ G.deltaIn v, f e : ℝ) : EReal) ≤ (G.pUpper v : EReal))

theorem isFeasibleDiffFlow_def (G : Network V E) (f : E → ℝ) :
    G.IsFeasibleDiffFlow f ↔
      G.IsDiffFlow f ∧
        (∀ e : E, (G.fLower e : EReal) ≤ (f e : EReal) ∧ (f e : EReal) ≤ (G.fUpper e : EReal)) ∧
        (∀ v : V,
          (G.pLower v : EReal) ≤
            ((∑ e ∈ G.deltaOut v, f e - ∑ e ∈ G.deltaIn v, f e : ℝ) : EReal) ∧
          ((∑ e ∈ G.deltaOut v, f e - ∑ e ∈ G.deltaIn v, f e : ℝ) : EReal) ≤
            (G.pUpper v : EReal)) := Iff.rfl

@[simp, grind =]
theorem isFeasibleDiffFlow_iff (G : Network V E) (f : E → ℝ) :
    G.IsFeasibleDiffFlow f ↔
      G.IsDiffFlow f ∧
        (∀ e : E, (G.fLower e : EReal) ≤ (f e : EReal) ∧ (f e : EReal) ≤ (G.fUpper e : EReal)) ∧
        (∀ v : V,
          (G.pLower v : EReal) ≤
            ((∑ e ∈ G.deltaOut v, f e - ∑ e ∈ G.deltaIn v, f e : ℝ) : EReal) ∧
          ((∑ e ∈ G.deltaOut v, f e - ∑ e ∈ G.deltaIn v, f e : ℝ) : EReal) ≤
            (G.pUpper v : EReal)) := Iff.rfl

/-- The differential flow polytope `Q_f(G)` consisting of all `f ∈ ℝ^E` satisfying `Bᵀ *ᵥ φ = f`
for some potential `φ ∈ ℝ^V`, vertex bounds `p⁻ ≤ -A *ᵥ f ≤ p⁺`, and edge bounds
`f⁻ ≤ f ≤ f⁺`. -/
def diffFlowPolytope (G : Network V E) : Set (E → ℝ) :=
  {f : E → ℝ |
    (∃ φ : V → ℝ, G.elasticityMatrixᵀ *ᵥ φ = f) ∧
    (∀ v : V,
      (G.pLower v : EReal) ≤ ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) ∧
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) ≤ (G.pUpper v : EReal)) ∧
    (∀ e : E, (G.fLower e : EReal) ≤ (f e : EReal) ∧ (f e : EReal) ≤ (G.fUpper e : EReal))}

theorem diffFlowPolytope_def (G : Network V E) :
    G.diffFlowPolytope =
      {f : E → ℝ |
        (∃ φ : V → ℝ, G.elasticityMatrixᵀ *ᵥ φ = f) ∧
        (∀ v : V,
          (G.pLower v : EReal) ≤ ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) ∧
          ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) ≤ (G.pUpper v : EReal)) ∧
        (∀ e : E, (G.fLower e : EReal) ≤ (f e : EReal) ∧ (f e : EReal) ≤ (G.fUpper e : EReal))} :=
  rfl

@[simp, grind =]
theorem mem_diffFlowPolytope_iff (G : Network V E) (f : E → ℝ) :
    f ∈ G.diffFlowPolytope ↔
      (∃ φ : V → ℝ, G.elasticityMatrixᵀ *ᵥ φ = f) ∧
      (∀ v : V,
        (G.pLower v : EReal) ≤ ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) ∧
        ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) ≤ (G.pUpper v : EReal)) ∧
      (∀ e : E, (G.fLower e : EReal) ≤ (f e : EReal) ∧ (f e : EReal) ≤ (G.fUpper e : EReal)) :=
  Iff.rfl

/-- Membership in `Q_f(G)` coincides with being a feasible differential flow. -/
theorem mem_diffFlowPolytope_iff_isFeasibleDiffFlow (G : Network V E) (f : E → ℝ) :
    f ∈ G.diffFlowPolytope ↔ G.IsFeasibleDiffFlow f := by
  have hnet : ∀ v : V,
      -(G.incidenceMatrix *ᵥ f) v = ∑ e ∈ G.deltaOut v, f e - ∑ e ∈ G.deltaIn v, f e :=
    fun v ↦ G.neg_incidenceMatrix_mulVec_apply f v
  rw [mem_diffFlowPolytope_iff, isFeasibleDiffFlow_iff, isDiffFlow_iff_exists_elasticity_mulVec]
  simp_rw [hnet]
  tauto

/-- The differential flow polytope `Q_f(G)` is convex. -/
theorem convex_diffFlowPolytope (G : Network V E) : Convex ℝ G.diffFlowPolytope := by
  rw [convex_iff_add_mem]
  rintro f ⟨⟨φ₁, hφ₁⟩, hp₁, hf₁⟩ g ⟨⟨φ₂, hφ₂⟩, hp₂, hf₂⟩ a b ha hb hab
  refine ⟨⟨a • φ₁ + b • φ₂, ?_⟩, fun v ↦ ?_, fun e ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hφ₁, hφ₂]
  · have hlin : -(G.incidenceMatrix *ᵥ (a • f + b • g)) v =
        a * (-(G.incidenceMatrix *ᵥ f) v) + b * (-(G.incidenceMatrix *ᵥ g) v) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    exact ⟨withBotToEReal_le_convex_comb ha hb hab (hp₁ v).1 (hp₂ v).1,
      convex_comb_le_withTopToEReal ha hb hab (hp₁ v).2 (hp₂ v).2⟩
  · change (G.fLower e : EReal) ≤ ((a * f e + b * g e : ℝ) : EReal) ∧
      ((a * f e + b * g e : ℝ) : EReal) ≤ (G.fUpper e : EReal)
    exact ⟨withBotToEReal_le_convex_comb ha hb hab (hf₁ e).1 (hf₂ e).1,
      convex_comb_le_withTopToEReal ha hb hab (hf₁ e).2 (hf₂ e).2⟩

/-- The potential polyhedron `Q_φ(G)` consisting of all `φ ∈ ℝ^V` satisfying `f⁻ ≤ Bᵀ *ᵥ φ ≤ f⁺`
and `p⁻ ≤ -(A * Bᵀ) *ᵥ φ ≤ p⁺`. -/
def potentialPolytope (G : Network V E) : Set (V → ℝ) :=
  {φ : V → ℝ |
    (∀ e : E,
      (G.fLower e : EReal) ≤ (((G.elasticityMatrixᵀ *ᵥ φ) e : ℝ) : EReal) ∧
      (((G.elasticityMatrixᵀ *ᵥ φ) e : ℝ) : EReal) ≤ (G.fUpper e : EReal)) ∧
    (∀ v : V,
      (G.pLower v : EReal) ≤ ((-((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ) v : ℝ) : EReal) ∧
      ((-((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ) v : ℝ) : EReal) ≤
        (G.pUpper v : EReal))}

theorem potentialPolytope_def (G : Network V E) :
    G.potentialPolytope =
      {φ : V → ℝ |
        (∀ e : E,
          (G.fLower e : EReal) ≤ (((G.elasticityMatrixᵀ *ᵥ φ) e : ℝ) : EReal) ∧
          (((G.elasticityMatrixᵀ *ᵥ φ) e : ℝ) : EReal) ≤ (G.fUpper e : EReal)) ∧
        (∀ v : V,
          (G.pLower v : EReal) ≤
            ((-((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ) v : ℝ) : EReal) ∧
          ((-((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ) v : ℝ) : EReal) ≤
            (G.pUpper v : EReal))} := rfl

@[simp, grind =]
theorem mem_potentialPolytope_iff (G : Network V E) (φ : V → ℝ) :
    φ ∈ G.potentialPolytope ↔
      (∀ e : E,
        (G.fLower e : EReal) ≤ (((G.elasticityMatrixᵀ *ᵥ φ) e : ℝ) : EReal) ∧
        (((G.elasticityMatrixᵀ *ᵥ φ) e : ℝ) : EReal) ≤ (G.fUpper e : EReal)) ∧
      (∀ v : V,
        (G.pLower v : EReal) ≤
          ((-((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ) v : ℝ) : EReal) ∧
        ((-((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ) v : ℝ) : EReal) ≤
          (G.pUpper v : EReal)) := Iff.rfl

/-- The potential polyhedron `Q_φ(G)` is convex. -/
theorem convex_potentialPolytope (G : Network V E) : Convex ℝ G.potentialPolytope := by
  rw [convex_iff_add_mem]
  rintro φ₁ ⟨hf₁, hp₁⟩ φ₂ ⟨hf₂, hp₂⟩ a b ha hb hab
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · have hlin : (G.elasticityMatrixᵀ *ᵥ (a • φ₁ + b • φ₂)) e =
        a * (G.elasticityMatrixᵀ *ᵥ φ₁) e + b * (G.elasticityMatrixᵀ *ᵥ φ₂) e := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    exact ⟨withBotToEReal_le_convex_comb ha hb hab (hf₁ e).1 (hf₂ e).1,
      convex_comb_le_withTopToEReal ha hb hab (hf₁ e).2 (hf₂ e).2⟩
  · have hlin : -((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ (a • φ₁ + b • φ₂)) v =
        a * (-((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ₁) v) +
          b * (-((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ₂) v) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    exact ⟨withBotToEReal_le_convex_comb ha hb hab (hp₁ v).1 (hp₂ v).1,
      convex_comb_le_withTopToEReal ha hb hab (hp₁ v).2 (hp₂ v).2⟩

/-- `Q_f(G)` is the exact linear image of `Q_φ(G)` under `Bᵀ`. -/
theorem mem_diffFlowPolytope_iff_exists_mem_potentialPolytope (G : Network V E) (f : E → ℝ) :
    f ∈ G.diffFlowPolytope ↔ ∃ φ ∈ G.potentialPolytope, G.elasticityMatrixᵀ *ᵥ φ = f := by
  rw [mem_diffFlowPolytope_iff]
  constructor
  · rintro ⟨⟨φ, rfl⟩, hp, hf⟩
    refine ⟨φ, ⟨hf, fun v ↦ ?_⟩, rfl⟩
    simpa only [Matrix.mulVec_mulVec] using hp v
  · rintro ⟨φ, ⟨hf, hp⟩, rfl⟩
    refine ⟨⟨φ, rfl⟩, fun v ↦ ?_, hf⟩
    simpa only [← Matrix.mulVec_mulVec] using hp v

/-- Set-equality form of `Q_f(G) = Bᵀ '' Q_φ(G)`. -/
theorem diffFlowPolytope_eq_image_potentialPolytope (G : Network V E) :
    G.diffFlowPolytope = (fun φ ↦ G.elasticityMatrixᵀ *ᵥ φ) '' G.potentialPolytope := by
  ext f
  exact G.mem_diffFlowPolytope_iff_exists_mem_potentialPolytope f

end Core

end Network

/-! ### 4. Kernel Equivalence and Matrix Ranks -/

section KernelAndRank

/-- For any weakly connected directed graph `(src, dst)` with positive edge elasticities `b > 0`,
the kernels of `Aᵀ`, `Bᵀ`, and `A * Bᵀ` all coincide with the one-dimensional space of constant
potentials `φ = λ · 1`. -/
theorem kernel_equivalence {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {src dst : E → V} (hconn : (underlyingSimpleGraph src dst).Connected)
    {b : E → ℝ} (hb : ∀ e, 0 < b e) (φ : V → ℝ) :
    List.TFAE
      [(ElectricalNetwork.directedIncidenceMatrix src dst)ᵀ *ᵥ φ = 0,
       (ElectricalNetwork.directedIncidenceMatrix src dst * Matrix.diagonal b)ᵀ *ᵥ φ = 0,
       (ElectricalNetwork.directedIncidenceMatrix src dst *
         (ElectricalNetwork.directedIncidenceMatrix src dst * Matrix.diagonal b)ᵀ) *ᵥ φ = 0,
       ∃ c : ℝ, φ = fun _ ↦ c] := by
  have hAB : ElectricalNetwork.directedIncidenceMatrix src dst *
      (ElectricalNetwork.directedIncidenceMatrix src dst * Matrix.diagonal b)ᵀ =
      ElectricalNetwork.busSusceptanceMatrix src dst b := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
      ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul]
  tfae_have 1 → 2 := by
    intro h
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_zero]
  tfae_have 2 → 3 := by
    intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  tfae_have 3 → 4 := by
    intro h
    rw [hAB] at h
    have hdot : φ ⬝ᵥ (ElectricalNetwork.busSusceptanceMatrix src dst b *ᵥ φ) = 0 := by
      rw [h, dotProduct_zero]
    rw [ElectricalNetwork.dotProduct_busSusceptanceMatrix_mulVec] at hdot
    have hedge : ∀ e : E, φ (src e) = φ (dst e) := fun e ↦ by
      have hterm : b e * (φ (src e) - φ (dst e)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
          mul_nonneg (hb e').le (sq_nonneg _)).mp hdot e (Finset.mem_univ e)
      have hsq : (φ (src e) - φ (dst e)) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (hb e).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hadj : ∀ u v : V, (underlyingSimpleGraph src dst).Adj u v → φ u = φ v := by
      rintro u v ⟨_, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hedge e
      · exact (hedge e).symm
    have hwalk : ∀ {u v : V}, (underlyingSimpleGraph src dst).Walk u v → φ u = φ v := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hadj' _ ih => exact (hadj _ _ hadj').trans ih
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨φ v₀, funext fun v ↦ ?_⟩
    obtain ⟨p⟩ := hconn v₀ v
    exact (hwalk p).symm
  tfae_have 4 → 1 := by
    rintro ⟨c, rfl⟩
    ext e
    rw [ElectricalNetwork.directedIncidenceMatrix_transpose_mulVec_apply, sub_self]
    rfl
  tfae_finish

private lemma rank_eq_card_sub_one_of_ker_eq_const {V m : Type*} [Fintype V] [Nonempty V]
    (M : Matrix m V ℝ) (hker : ∀ φ : V → ℝ, M *ᵥ φ = 0 ↔ ∃ c : ℝ, φ = fun _ ↦ c) :
    M.rank = Fintype.card V - 1 := by
  let constMap : ℝ →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun c _ ↦ c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective constMap := fun c₁ c₂ hc ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact congrFun hc v₀
  have hkerEq : LinearMap.ker M.mulVecLin = LinearMap.range constMap := by
    ext φ
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.mem_range, constMap,
      LinearMap.coe_mk, AddHom.coe_mk, hker φ, eq_comm]
  have hkerRank : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    rw [hkerEq, LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
  have hrn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card ℝ, hkerRank] at hrn
  change M.rank + 1 = Fintype.card V at hrn
  omega

/-- On any weakly connected directed graph, the incidence matrix `A` has rank `|V| - 1`. -/
theorem rank_directedIncidenceMatrix {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {src dst : E → V} (hconn : (underlyingSimpleGraph src dst).Connected) :
    (ElectricalNetwork.directedIncidenceMatrix src dst).rank = Fintype.card V - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  rw [← Matrix.rank_transpose]
  refine rank_eq_card_sub_one_of_ker_eq_const _ fun φ ↦ ?_
  have htfae := kernel_equivalence hconn (b := fun _ ↦ 1) (fun _ ↦ one_pos) φ
  exact htfae.out 1 4

/-- On any weakly connected directed graph with `b > 0`, the weighted incidence matrix
`B = A * diag(b)` has rank `|V| - 1`. -/
theorem rank_weightedIncidenceMatrix {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {src dst : E → V} (hconn : (underlyingSimpleGraph src dst).Connected)
    {b : E → ℝ} (hb : ∀ e, 0 < b e) :
    (ElectricalNetwork.directedIncidenceMatrix src dst * Matrix.diagonal b).rank =
      Fintype.card V - 1 := by
  have : Nonempty V := hconn.nonempty
  rw [← Matrix.rank_transpose]
  refine rank_eq_card_sub_one_of_ker_eq_const _ fun φ ↦ ?_
  have htfae := kernel_equivalence hconn hb φ
  exact htfae.out 2 4

/-- On any weakly connected directed graph with `b > 0`, the nodal admittance matrix `A * Bᵀ` has
rank `|V| - 1`. -/
theorem rank_busSusceptanceMatrix {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {src dst : E → V} (hconn : (underlyingSimpleGraph src dst).Connected)
    {b : E → ℝ} (hb : ∀ e, 0 < b e) :
    (ElectricalNetwork.busSusceptanceMatrix src dst b).rank = Fintype.card V - 1 := by
  have : Nonempty V := hconn.nonempty
  refine rank_eq_card_sub_one_of_ker_eq_const _ fun φ ↦ ?_
  have h := (kernel_equivalence hconn hb φ).out 3 4
  have hAB : ElectricalNetwork.directedIncidenceMatrix src dst *
      (ElectricalNetwork.directedIncidenceMatrix src dst * Matrix.diagonal b)ᵀ =
      ElectricalNetwork.busSusceptanceMatrix src dst b := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
      ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul]
  rwa [← hAB]

namespace Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Kernel equivalence for a `Network`: `Aᵀ *ᵥ φ = 0`, `Bᵀ *ᵥ φ = 0`, `(A * Bᵀ) *ᵥ φ = 0`, and
`φ` being constant are mutually equivalent. -/
theorem kernel_equivalence (G : Network V E) (φ : V → ℝ) :
    List.TFAE
      [G.incidenceMatrixᵀ *ᵥ φ = 0,
       G.elasticityMatrixᵀ *ᵥ φ = 0,
       (G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ = 0,
       ∃ c : ℝ, φ = fun _ ↦ c] :=
  Papers.arxiv_2308_07396.kernel_equivalence G.weaklyConnected G.hb φ

/-- The incidence matrix `G.incidenceMatrix` has rank `|V| - 1`. -/
theorem rank_incidenceMatrix (G : Network V E) :
    G.incidenceMatrix.rank = Fintype.card V - 1 :=
  rank_directedIncidenceMatrix G.weaklyConnected

/-- The elasticity matrix `G.elasticityMatrix` has rank `|V| - 1`. -/
theorem rank_elasticityMatrix (G : Network V E) :
    G.elasticityMatrix.rank = Fintype.card V - 1 :=
  rank_weightedIncidenceMatrix G.weaklyConnected G.hb

/-- The nodal admittance matrix `G.incidenceMatrix * G.elasticityMatrixᵀ` has rank `|V| - 1`. -/
theorem rank_nodalAdmittance (G : Network V E) :
    (G.incidenceMatrix * G.elasticityMatrixᵀ).rank = Fintype.card V - 1 := by
  rw [G.nodalAdmittanceMatrix_eq_busSusceptance]
  exact rank_busSusceptanceMatrix G.weaklyConnected G.hb

/-- Dot-notation rank theorem for `G.nodalAdmittanceMatrix`. -/
theorem rank_nodalAdmittanceMatrix (G : Network V E) :
    G.nodalAdmittanceMatrix.rank = Fintype.card V - 1 :=
  G.rank_nodalAdmittance

/-- If all vertex bounds vanish (`p⁻ = p⁺ = 0`), then `0` is the unique feasible differential flow
in `G`. -/
theorem eq_zero_of_mem_diffFlowPolytope_of_pBounds_zero (G : Network V E)
    (hpL : G.pLower = fun _ ↦ ((0 : ℝ) : WithBot ℝ))
    (hpU : G.pUpper = fun _ ↦ ((0 : ℝ) : WithTop ℝ))
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) : f = 0 := by
  rw [mem_diffFlowPolytope_iff] at hf
  rcases hf with ⟨⟨φ, rfl⟩, hp, _⟩
  have hker : (G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ = 0 := by
    ext v
    obtain ⟨hlo, hhi⟩ := hp v
    rw [hpL] at hlo
    rw [hpU] at hhi
    simp only [withBotToEReal_coe, withTopToEReal_coe, EReal.coe_le_coe_iff,
      Matrix.mulVec_mulVec] at hlo hhi
    have hneg : -((G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ φ) v = 0 := le_antisymm hhi hlo
    exact neg_eq_zero.mp hneg
  exact ((G.kernel_equivalence φ).out 3 2).mp hker

end Network

end KernelAndRank

/-! ### 5. Concrete Non-Degenerate Network Instantiations -/

section Examples

/-- Parametric constructor for a single-edge network on `Fin 2` (`0 → 1`). -/
def mkK2Network (b₀ : ℝ) (hb₀ : 0 < b₀)
    (pLower : Fin 2 → WithBot ℝ) (pUpper : Fin 2 → WithTop ℝ)
    (hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal))
    (fLower : WithBot ℝ) (fUpper : WithTop ℝ)
    (hf : (fLower : EReal) ≤ (fUpper : EReal)) : Network (Fin 2) (Fin 1) where
  src := fun _ ↦ 0
  dst := fun _ ↦ 1
  noLoop := fun _ ↦ by decide
  antiSymm := fun e₁ e₂ _ ↦ by fin_cases e₁; fin_cases e₂; rfl
  weaklyConnected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h01 : (underlyingSimpleGraph (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ ↦ 1)).Adj 0 1 :=
      underlyingSimpleGraph_adj_of_edge (e := (0 : Fin 1)) (by decide)
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.rfl
  b := fun _ ↦ b₀
  hb := fun _ ↦ hb₀
  pLower := pLower
  pUpper := pUpper
  hp := hp
  fLower := fun _ ↦ fLower
  fUpper := fun _ ↦ fUpper
  hf := fun _ ↦ hf

@[simp]
theorem mkK2Network_src {b₀ : ℝ} {hb₀ : 0 < b₀}
    {pLower : Fin 2 → WithBot ℝ} {pUpper : Fin 2 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : WithBot ℝ} {fUpper : WithTop ℝ}
    {hf : (fLower : EReal) ≤ (fUpper : EReal)} :
    (mkK2Network b₀ hb₀ pLower pUpper hp fLower fUpper hf).src = fun _ ↦ 0 := rfl

@[simp]
theorem mkK2Network_dst {b₀ : ℝ} {hb₀ : 0 < b₀}
    {pLower : Fin 2 → WithBot ℝ} {pUpper : Fin 2 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : WithBot ℝ} {fUpper : WithTop ℝ}
    {hf : (fLower : EReal) ≤ (fUpper : EReal)} :
    (mkK2Network b₀ hb₀ pLower pUpper hp fLower fUpper hf).dst = fun _ ↦ 1 := rfl

@[simp]
theorem mkK2Network_b {b₀ : ℝ} {hb₀ : 0 < b₀}
    {pLower : Fin 2 → WithBot ℝ} {pUpper : Fin 2 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : WithBot ℝ} {fUpper : WithTop ℝ}
    {hf : (fLower : EReal) ≤ (fUpper : EReal)} :
    (mkK2Network b₀ hb₀ pLower pUpper hp fLower fUpper hf).b = fun _ ↦ b₀ := rfl

@[simp]
theorem mkK2Network_pLower {b₀ : ℝ} {hb₀ : 0 < b₀}
    {pLower : Fin 2 → WithBot ℝ} {pUpper : Fin 2 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : WithBot ℝ} {fUpper : WithTop ℝ}
    {hf : (fLower : EReal) ≤ (fUpper : EReal)} :
    (mkK2Network b₀ hb₀ pLower pUpper hp fLower fUpper hf).pLower = pLower := rfl

@[simp]
theorem mkK2Network_pUpper {b₀ : ℝ} {hb₀ : 0 < b₀}
    {pLower : Fin 2 → WithBot ℝ} {pUpper : Fin 2 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : WithBot ℝ} {fUpper : WithTop ℝ}
    {hf : (fLower : EReal) ≤ (fUpper : EReal)} :
    (mkK2Network b₀ hb₀ pLower pUpper hp fLower fUpper hf).pUpper = pUpper := rfl

@[simp]
theorem mkK2Network_fLower {b₀ : ℝ} {hb₀ : 0 < b₀}
    {pLower : Fin 2 → WithBot ℝ} {pUpper : Fin 2 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : WithBot ℝ} {fUpper : WithTop ℝ}
    {hf : (fLower : EReal) ≤ (fUpper : EReal)} :
    (mkK2Network b₀ hb₀ pLower pUpper hp fLower fUpper hf).fLower = fun _ ↦ fLower := rfl

@[simp]
theorem mkK2Network_fUpper {b₀ : ℝ} {hb₀ : 0 < b₀}
    {pLower : Fin 2 → WithBot ℝ} {pUpper : Fin 2 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : WithBot ℝ} {fUpper : WithTop ℝ}
    {hf : (fLower : EReal) ≤ (fUpper : EReal)} :
    (mkK2Network b₀ hb₀ pLower pUpper hp fLower fUpper hf).fUpper = fun _ ↦ fUpper := rfl

/-- Concrete single-edge two-vertex network with elasticity `b₀ = 2`, edge bounds `[-2, 4]`, and
mixed finite/infinite vertex bounds `([-3, +∞], [-∞, 5])`. -/
def k2Network : Network (Fin 2) (Fin 1) :=
  mkK2Network 2 (by norm_num)
    ![((-3 : ℝ) : WithBot ℝ), ⊥]
    ![⊤, ((5 : ℝ) : WithTop ℝ)]
    (fun v ↦ by fin_cases v <;> simp)
    ((-2 : ℝ) : WithBot ℝ) ((4 : ℝ) : WithTop ℝ)
    (by rw [withBotToEReal_coe, withTopToEReal_coe, EReal.coe_le_coe_iff]; norm_num)

theorem k2Network_def :
    k2Network =
      mkK2Network 2 (by norm_num)
        ![((-3 : ℝ) : WithBot ℝ), ⊥]
        ![⊤, ((5 : ℝ) : WithTop ℝ)]
        (fun v ↦ by fin_cases v <;> simp)
        ((-2 : ℝ) : WithBot ℝ) ((4 : ℝ) : WithTop ℝ)
        (by rw [withBotToEReal_coe, withTopToEReal_coe, EReal.coe_le_coe_iff]; norm_num) :=
  rfl

theorem k2Network_src : k2Network.src = fun _ ↦ 0 := rfl

theorem k2Network_dst : k2Network.dst = fun _ ↦ 1 := rfl

theorem k2Network_b : k2Network.b = fun _ ↦ 2 := rfl

theorem k2Network_pLower : k2Network.pLower = ![((-3 : ℝ) : WithBot ℝ), ⊥] := rfl

theorem k2Network_pUpper : k2Network.pUpper = ![⊤, ((5 : ℝ) : WithTop ℝ)] := rfl

theorem k2Network_fLower : k2Network.fLower = fun _ ↦ ((-2 : ℝ) : WithBot ℝ) := rfl

theorem k2Network_fUpper : k2Network.fUpper = fun _ ↦ ((4 : ℝ) : WithTop ℝ) := rfl

/-- The zero flow belongs to `k2Network.diffFlowPolytope`. -/
theorem k2Network_zero_mem_diffFlowPolytope :
    (0 : Fin 1 → ℝ) ∈ k2Network.diffFlowPolytope := by
  refine ⟨⟨0, by ext e; simp⟩, fun v ↦ ?_, fun e ↦ ?_⟩
  · fin_cases v <;> rw [k2Network_def] <;> simp
  · rw [k2Network_def]; simp

/-- The nonzero flow `f ≡ 2` (induced by potential `φ = ![0, 1]`) belongs to
`k2Network.diffFlowPolytope`. -/
theorem k2Network_nonzero_mem_diffFlowPolytope :
    (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ k2Network.diffFlowPolytope ∧
      (fun _ : Fin 1 ↦ (2 : ℝ)) ≠ 0 := by
  let φ : Fin 2 → ℝ := ![0, 1]
  have hflow : k2Network.elasticityMatrixᵀ *ᵥ φ = fun _ : Fin 1 ↦ (2 : ℝ) := by
    ext e
    fin_cases e
    rw [k2Network_def]
    simp [φ]
  refine ⟨⟨⟨φ, hflow⟩, ?_, ?_⟩, fun h0 ↦ by simpa using congrFun h0 0⟩
  · intro v
    fin_cases v
    · have hv : -(k2Network.incidenceMatrix *ᵥ (fun _ : Fin 1 ↦ (2 : ℝ))) 0 = 2 := by
        rw [← Pi.neg_apply, k2Network.neg_incidenceMatrix_mulVec_apply]
        have hout0 : k2Network.deltaOut 0 = Finset.univ := by
          ext x; rw [k2Network_def]; simp [Subsingleton.elim x 0]
        have hin0 : k2Network.deltaIn 0 = ∅ := by
          ext; rw [k2Network_def]; simp
        rw [hout0, hin0]
        simp
      change (k2Network.pLower 0 : EReal) ≤
          ((-(k2Network.incidenceMatrix *ᵥ (fun _ : Fin 1 ↦ (2 : ℝ))) 0 : ℝ) : EReal) ∧
        ((-(k2Network.incidenceMatrix *ᵥ (fun _ : Fin 1 ↦ (2 : ℝ))) 0 : ℝ) : EReal) ≤
          (k2Network.pUpper 0 : EReal)
      rw [hv, k2Network_def]
      simp only [mkK2Network_pLower, mkK2Network_pUpper, Fin.isValue, Matrix.cons_val_zero,
        withBotToEReal_coe, EReal.coe_le_coe_iff, withTopToEReal_top, le_top, and_true]
      norm_num
    · have hv : -(k2Network.incidenceMatrix *ᵥ (fun _ : Fin 1 ↦ (2 : ℝ))) 1 = -2 := by
        rw [← Pi.neg_apply, k2Network.neg_incidenceMatrix_mulVec_apply]
        have hout1 : k2Network.deltaOut 1 = ∅ := by
          ext; rw [k2Network_def]; simp
        have hin1 : k2Network.deltaIn 1 = Finset.univ := by
          ext x; rw [k2Network_def]; simp [Subsingleton.elim x 0]
        rw [hout1, hin1]
        simp
      change (k2Network.pLower 1 : EReal) ≤
          ((-(k2Network.incidenceMatrix *ᵥ (fun _ : Fin 1 ↦ (2 : ℝ))) 1 : ℝ) : EReal) ∧
        ((-(k2Network.incidenceMatrix *ᵥ (fun _ : Fin 1 ↦ (2 : ℝ))) 1 : ℝ) : EReal) ≤
          (k2Network.pUpper 1 : EReal)
      rw [hv, k2Network_def]
      simp only [mkK2Network_pLower, mkK2Network_pUpper, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, withBotToEReal_bot, bot_le, withTopToEReal_coe, true_and]
      exact EReal.coe_le_coe_iff.mpr (by norm_num)
  · intro e
    rw [k2Network_def]
    simp only [mkK2Network_fLower, mkK2Network_fUpper, withBotToEReal_coe, EReal.coe_le_coe_iff,
      withTopToEReal_coe]
    norm_num

/-- All three canonical matrices of `k2Network` have rank `1`. -/
theorem k2Network_ranks :
    k2Network.incidenceMatrix.rank = 1 ∧
      k2Network.elasticityMatrix.rank = 1 ∧
      (k2Network.incidenceMatrix * k2Network.elasticityMatrixᵀ).rank = 1 :=
  ⟨k2Network.rank_incidenceMatrix, k2Network.rank_elasticityMatrix,
    k2Network.rank_nodalAdmittance⟩

/-- Source vertices of the four-vertex, five-edge Wheatstone diamond graph (`0 = w`, `1 = v`,
`2 = s`, `3 = t`, with edges `0: w→v`, `1: w→s`, `2: v→s`, `3: w→t`, `4: v→t`). -/
def wheatstoneSrc : Fin 5 → Fin 4 := ![0, 0, 1, 0, 1]

theorem wheatstoneSrc_def : wheatstoneSrc = ![0, 0, 1, 0, 1] := rfl

@[simp]
theorem wheatstoneSrc_apply (e : Fin 5) :
    wheatstoneSrc e = (![0, 0, 1, 0, 1] : Fin 5 → Fin 4) e := rfl

/-- Destination vertices of the four-vertex, five-edge Wheatstone diamond graph. -/
def wheatstoneDst : Fin 5 → Fin 4 := ![1, 2, 2, 3, 3]

theorem wheatstoneDst_def : wheatstoneDst = ![1, 2, 2, 3, 3] := rfl

@[simp]
theorem wheatstoneDst_apply (e : Fin 5) :
    wheatstoneDst e = (![1, 2, 2, 3, 3] : Fin 5 → Fin 4) e := rfl

/-- Parametric constructor for a network on the Wheatstone diamond graph. -/
def mkWheatstoneNetwork (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e)
    (pLower : Fin 4 → WithBot ℝ) (pUpper : Fin 4 → WithTop ℝ)
    (hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal))
    (fLower : Fin 5 → WithBot ℝ) (fUpper : Fin 5 → WithTop ℝ)
    (hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)) : Network (Fin 4) (Fin 5) where
  src := wheatstoneSrc
  dst := wheatstoneDst
  noLoop := fun e ↦ by fin_cases e <;> decide
  antiSymm := fun e₁ e₂ h ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd h (by decide)
  weaklyConnected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact (underlyingSimpleGraph_adj_of_edge (e := (0 : Fin 5)) (by decide)).reachable
    · exact (underlyingSimpleGraph_adj_of_edge (e := (1 : Fin 5)) (by decide)).reachable
    · exact (underlyingSimpleGraph_adj_of_edge (e := (3 : Fin 5)) (by decide)).reachable
  b := b
  hb := hb
  pLower := pLower
  pUpper := pUpper
  hp := hp
  fLower := fLower
  fUpper := fUpper
  hf := hf

@[simp]
theorem mkWheatstoneNetwork_src {b : Fin 5 → ℝ} {hb : ∀ e, 0 < b e}
    {pLower : Fin 4 → WithBot ℝ} {pUpper : Fin 4 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : Fin 5 → WithBot ℝ} {fUpper : Fin 5 → WithTop ℝ}
    {hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)} :
    (mkWheatstoneNetwork b hb pLower pUpper hp fLower fUpper hf).src = wheatstoneSrc := rfl

@[simp]
theorem mkWheatstoneNetwork_dst {b : Fin 5 → ℝ} {hb : ∀ e, 0 < b e}
    {pLower : Fin 4 → WithBot ℝ} {pUpper : Fin 4 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : Fin 5 → WithBot ℝ} {fUpper : Fin 5 → WithTop ℝ}
    {hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)} :
    (mkWheatstoneNetwork b hb pLower pUpper hp fLower fUpper hf).dst = wheatstoneDst := rfl

@[simp]
theorem mkWheatstoneNetwork_b {b : Fin 5 → ℝ} {hb : ∀ e, 0 < b e}
    {pLower : Fin 4 → WithBot ℝ} {pUpper : Fin 4 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : Fin 5 → WithBot ℝ} {fUpper : Fin 5 → WithTop ℝ}
    {hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)} :
    (mkWheatstoneNetwork b hb pLower pUpper hp fLower fUpper hf).b = b := rfl

@[simp]
theorem mkWheatstoneNetwork_pLower {b : Fin 5 → ℝ} {hb : ∀ e, 0 < b e}
    {pLower : Fin 4 → WithBot ℝ} {pUpper : Fin 4 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : Fin 5 → WithBot ℝ} {fUpper : Fin 5 → WithTop ℝ}
    {hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)} :
    (mkWheatstoneNetwork b hb pLower pUpper hp fLower fUpper hf).pLower = pLower := rfl

@[simp]
theorem mkWheatstoneNetwork_pUpper {b : Fin 5 → ℝ} {hb : ∀ e, 0 < b e}
    {pLower : Fin 4 → WithBot ℝ} {pUpper : Fin 4 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : Fin 5 → WithBot ℝ} {fUpper : Fin 5 → WithTop ℝ}
    {hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)} :
    (mkWheatstoneNetwork b hb pLower pUpper hp fLower fUpper hf).pUpper = pUpper := rfl

@[simp]
theorem mkWheatstoneNetwork_fLower {b : Fin 5 → ℝ} {hb : ∀ e, 0 < b e}
    {pLower : Fin 4 → WithBot ℝ} {pUpper : Fin 4 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : Fin 5 → WithBot ℝ} {fUpper : Fin 5 → WithTop ℝ}
    {hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)} :
    (mkWheatstoneNetwork b hb pLower pUpper hp fLower fUpper hf).fLower = fLower := rfl

@[simp]
theorem mkWheatstoneNetwork_fUpper {b : Fin 5 → ℝ} {hb : ∀ e, 0 < b e}
    {pLower : Fin 4 → WithBot ℝ} {pUpper : Fin 4 → WithTop ℝ}
    {hp : ∀ v, (pLower v : EReal) ≤ (pUpper v : EReal)}
    {fLower : Fin 5 → WithBot ℝ} {fUpper : Fin 5 → WithTop ℝ}
    {hf : ∀ e, (fLower e : EReal) ≤ (fUpper e : EReal)} :
    (mkWheatstoneNetwork b hb pLower pUpper hp fLower fUpper hf).fUpper = fUpper := rfl

/-- Concrete balanced Wheatstone diamond network (`b = ![1, 1, 2, 1, 2]`, so
`b_{wt}/b_{ws} = 1 = b_{vt}/b_{vs}`) with active zero bounds on the bridge edge `w → v` and
endpoints `w, v`, and infinite bounds on the outer edges and terminals `s, t`. -/
def wheatstoneNetwork : Network (Fin 4) (Fin 5) :=
  mkWheatstoneNetwork
    ![1, 1, 2, 1, 2]
    (fun e ↦ by fin_cases e <;> norm_num)
    ![((0 : ℝ) : WithBot ℝ), ((0 : ℝ) : WithBot ℝ), ⊥, ⊥]
    ![((0 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ), ⊤, ⊤]
    (fun v ↦ by fin_cases v <;> simp)
    ![((0 : ℝ) : WithBot ℝ), ⊥, ⊥, ⊥, ⊥]
    ![((0 : ℝ) : WithTop ℝ), ⊤, ⊤, ⊤, ⊤]
    (fun e ↦ by fin_cases e <;> simp)

theorem wheatstoneNetwork_def :
    wheatstoneNetwork =
      mkWheatstoneNetwork
        ![1, 1, 2, 1, 2]
        (fun e ↦ by fin_cases e <;> norm_num)
        ![((0 : ℝ) : WithBot ℝ), ((0 : ℝ) : WithBot ℝ), ⊥, ⊥]
        ![((0 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ), ⊤, ⊤]
        (fun v ↦ by fin_cases v <;> simp)
        ![((0 : ℝ) : WithBot ℝ), ⊥, ⊥, ⊥, ⊥]
        ![((0 : ℝ) : WithTop ℝ), ⊤, ⊤, ⊤, ⊤]
        (fun e ↦ by fin_cases e <;> simp) :=
  rfl

theorem wheatstoneNetwork_src : wheatstoneNetwork.src = wheatstoneSrc := rfl

theorem wheatstoneNetwork_dst : wheatstoneNetwork.dst = wheatstoneDst := rfl

theorem wheatstoneNetwork_b : wheatstoneNetwork.b = ![1, 1, 2, 1, 2] := rfl

theorem wheatstoneNetwork_pLower :
    wheatstoneNetwork.pLower = ![((0 : ℝ) : WithBot ℝ), ((0 : ℝ) : WithBot ℝ), ⊥, ⊥] := rfl

theorem wheatstoneNetwork_pUpper :
    wheatstoneNetwork.pUpper = ![((0 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ), ⊤, ⊤] := rfl

theorem wheatstoneNetwork_fLower :
    wheatstoneNetwork.fLower = ![((0 : ℝ) : WithBot ℝ), ⊥, ⊥, ⊥, ⊥] := rfl

theorem wheatstoneNetwork_fUpper :
    wheatstoneNetwork.fUpper = ![((0 : ℝ) : WithTop ℝ), ⊤, ⊤, ⊤, ⊤] := rfl

/-- The zero flow belongs to `wheatstoneNetwork.diffFlowPolytope`. -/
theorem wheatstoneNetwork_zero_mem_diffFlowPolytope :
    (0 : Fin 5 → ℝ) ∈ wheatstoneNetwork.diffFlowPolytope := by
  refine ⟨⟨0, by ext e; simp⟩, fun v ↦ ?_, fun e ↦ ?_⟩
  · fin_cases v <;> dsimp only <;> rw [wheatstoneNetwork_def] <;> simp
  · fin_cases e <;> dsimp only <;> rw [wheatstoneNetwork_def] <;> simp

private lemma wheatstoneNetwork_neg_incidence_mulVec (f : Fin 5 → ℝ) :
    -(wheatstoneNetwork.incidenceMatrix *ᵥ f) 0 = f 0 + f 1 + f 3 ∧
      -(wheatstoneNetwork.incidenceMatrix *ᵥ f) 1 = f 2 + f 4 - f 0 := by
  constructor <;>
    (rw [wheatstoneNetwork_def];
     simp only [mulVec, dotProduct, Network.incidenceMatrix_apply,
       Fin.sum_univ_five, mkWheatstoneNetwork_src, mkWheatstoneNetwork_dst,
       wheatstoneSrc_apply, wheatstoneDst_apply];
     norm_num; ring)

/-- The nonzero balanced circulating flow `f = ![0, 1, 2, -1, -2]` (induced by `φ = ![0, 0, 1, -1]`)
and its negation `-f` both belong to `wheatstoneNetwork.diffFlowPolytope`, witnessing that `0` is a
strict convex midpoint in the Wheatstone polytope. -/
theorem wheatstoneNetwork_flow_mem_diffFlowPolytope :
    let f : Fin 5 → ℝ := ![0, 1, 2, -1, -2]
    f ∈ wheatstoneNetwork.diffFlowPolytope ∧ (-f) ∈ wheatstoneNetwork.diffFlowPolytope ∧ f ≠ 0 := by
  intro f
  let φ : Fin 4 → ℝ := ![0, 0, 1, -1]
  have hflow : wheatstoneNetwork.elasticityMatrixᵀ *ᵥ φ = f := by
    ext e
    rw [wheatstoneNetwork_def]
    fin_cases e <;> simp [φ, f]
  have hflow_neg : wheatstoneNetwork.elasticityMatrixᵀ *ᵥ (-φ) = -f := by
    rw [Matrix.mulVec_neg, hflow]
  obtain ⟨h0, h1⟩ := wheatstoneNetwork_neg_incidence_mulVec f
  have hv0 : -(wheatstoneNetwork.incidenceMatrix *ᵥ f) 0 = 0 := by
    rw [h0]; norm_num [f]
  have hv1 : -(wheatstoneNetwork.incidenceMatrix *ᵥ f) 1 = 0 := by
    rw [h1]; norm_num [f]
  have hmem : f ∈ wheatstoneNetwork.diffFlowPolytope := by
    refine ⟨⟨φ, hflow⟩, fun v ↦ ?_, fun e ↦ ?_⟩
    · fin_cases v
      · change (wheatstoneNetwork.pLower 0 : EReal) ≤
            ((-(wheatstoneNetwork.incidenceMatrix *ᵥ f) 0 : ℝ) : EReal) ∧
          ((-(wheatstoneNetwork.incidenceMatrix *ᵥ f) 0 : ℝ) : EReal) ≤
            (wheatstoneNetwork.pUpper 0 : EReal)
        rw [hv0, wheatstoneNetwork_def]; simp
      · change (wheatstoneNetwork.pLower 1 : EReal) ≤
            ((-(wheatstoneNetwork.incidenceMatrix *ᵥ f) 1 : ℝ) : EReal) ∧
          ((-(wheatstoneNetwork.incidenceMatrix *ᵥ f) 1 : ℝ) : EReal) ≤
            (wheatstoneNetwork.pUpper 1 : EReal)
        rw [hv1, wheatstoneNetwork_def]; simp
      · rw [wheatstoneNetwork_def]; simp
      · rw [wheatstoneNetwork_def]; simp
    · fin_cases e <;> dsimp only <;> rw [wheatstoneNetwork_def] <;> simp [f]
  have hv0_neg : -(wheatstoneNetwork.incidenceMatrix *ᵥ (-f)) 0 = 0 := by
    rw [Matrix.mulVec_neg, Pi.neg_apply, neg_neg, ← neg_eq_zero]; exact hv0
  have hv1_neg : -(wheatstoneNetwork.incidenceMatrix *ᵥ (-f)) 1 = 0 := by
    rw [Matrix.mulVec_neg, Pi.neg_apply, neg_neg, ← neg_eq_zero]; exact hv1
  have hmem_neg : (-f) ∈ wheatstoneNetwork.diffFlowPolytope := by
    refine ⟨⟨-φ, hflow_neg⟩, fun v ↦ ?_, fun e ↦ ?_⟩
    · fin_cases v
      · change (wheatstoneNetwork.pLower 0 : EReal) ≤
            ((-(wheatstoneNetwork.incidenceMatrix *ᵥ (-f)) 0 : ℝ) : EReal) ∧
          ((-(wheatstoneNetwork.incidenceMatrix *ᵥ (-f)) 0 : ℝ) : EReal) ≤
            (wheatstoneNetwork.pUpper 0 : EReal)
        rw [hv0_neg, wheatstoneNetwork_def]; simp
      · change (wheatstoneNetwork.pLower 1 : EReal) ≤
            ((-(wheatstoneNetwork.incidenceMatrix *ᵥ (-f)) 1 : ℝ) : EReal) ∧
          ((-(wheatstoneNetwork.incidenceMatrix *ᵥ (-f)) 1 : ℝ) : EReal) ≤
            (wheatstoneNetwork.pUpper 1 : EReal)
        rw [hv1_neg, wheatstoneNetwork_def]; simp
      · rw [wheatstoneNetwork_def]; simp
      · rw [wheatstoneNetwork_def]; simp
    · fin_cases e <;> dsimp only <;> rw [wheatstoneNetwork_def] <;> simp [f]
  refine ⟨hmem, hmem_neg, fun hf0 ↦ ?_⟩
  have h10 := congrFun hf0 1
  simp [f] at h10

/-- All three canonical matrices of `wheatstoneNetwork` have rank `3`. -/
theorem wheatstoneNetwork_ranks :
    wheatstoneNetwork.incidenceMatrix.rank = 3 ∧
      wheatstoneNetwork.elasticityMatrix.rank = 3 ∧
      (wheatstoneNetwork.incidenceMatrix * wheatstoneNetwork.elasticityMatrixᵀ).rank = 3 :=
  ⟨wheatstoneNetwork.rank_incidenceMatrix, wheatstoneNetwork.rank_elasticityMatrix,
    wheatstoneNetwork.rank_nodalAdmittance⟩

end Examples

end Papers.arxiv_2308_07396

end
