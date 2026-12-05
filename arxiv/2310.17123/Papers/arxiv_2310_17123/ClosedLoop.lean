module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro F. Ramírez, Santiago Saglietti,
   Lingyun Shao, "A non-oriented first passage percolation model and statistical invariance by
   time reversal", arXiv:2310.17123, https://arxiv.org/abs/2310.17123, DOI:
   https://doi.org/10.1016/j.spa.2024.104413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.DirichletEnvironment.Basic
public import Papers.arxiv_2310_17123.DirichletLimit
public import Papers.arxiv_2310_17123.Model

/-!
# Closed-Loop Property, Vertex Potentials, and Deterministic Time-Reversal Balance

Formalization of the closed-loop property, coboundary characterization via vertex potentials under
strong connectivity, topological closedness of the time-reversal balance locus, finite-scale
Sabot--Tarrès logarithmic balance, and deterministic closed-walk and return-time invariance from
Sections 2 and 4 of Alejandro F. Ramírez, Santiago Saglietti, and Lingyun Shao,
*A non-oriented first passage percolation model and statistical invariance by time reversal*
(`arXiv:2310.17123`, `nofpp-submitted.tex`).

## Main declarations

- `edgeWalkSum`, `HasClosedLoopProperty`, `hasClosedLoopProperty_of_potential`,
  `hasClosedLoopProperty_iff_exists_potential`:
  walk sums of edge functions, the closed-loop property, and equivalence with vertex coboundaries
  under strong connectivity.
- `IsTimeRevBalanced`, `isTimeRevBalanced_neg_iff`, `isClosed_setOf_isTimeRevBalanced`,
  `isTimeRevBalanced_dirichletLogMap_timeRevEnv`:
  time-reversal balance relation, additive sign bridge, closedness in the product topology, and
  finite-scale rescaled Dirichlet balance.
- `walkPassageTime_reverseArrowWalk_eq_sub_edgeWalkSum`,
  `walkPassageTime_reverseArrowWalk_of_potential`, `walkPassageTime_reverseArrowWalk_eq`,
  `firstPassageTime_reverse_eq_of_isTimeRevBalanced`, `bidirCycleFin3_closedLoop_witness`:
  open-walk telescoping, closed-walk passage-time invariance, return-time $T(x, x)$ invariance, and
  non-degenerate positive/negative witnesses on `Fin 3`.

## Source correspondence

- Closed-loop property and balance equations (`\label{tone}`, `\eqref{two}`, lines 341--368,
  500--539): `edgeWalkSum`, `HasClosedLoopProperty`, `hasClosedLoopProperty_iff_exists_potential`,
  `IsTimeRevBalanced`, `isTimeRevBalanced_neg_iff`, `isClosed_setOf_isTimeRevBalanced`,
  `isTimeRevBalanced_dirichletLogMap_timeRevEnv`, `walkPassageTime_reverseArrowWalk_eq`,
  `firstPassageTime_reverse_eq_of_isTimeRevBalanced`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Relation Set Topology
open scoped BigOperators Digraph ENNReal NNReal

namespace Papers.arxiv_2310_17123

/-! ### Section 4: Closed-Loop Property, Potentials, and Time-Reversal Balance -/

section ClosedLoopAndBalance

/-- Sum $\sum_{i=0}^{n-1} \varphi(\Delta x_i)$ of an edge function `φ : G.Edge → ℝ` along a
directed walk `w : TauCeti.ArrowWalk G.AdjHom u v`. -/
def edgeWalkSum {V : Type*} (G : Digraph V) (φ : G.Edge → ℝ) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ b c p e => edgeWalkSum G φ p + φ ⟨(b, c), e.down⟩

/-- Definitional unfolding of `edgeWalkSum`. -/
theorem edgeWalkSum_def {V : Type*} (G : Digraph V) (φ : G.Edge → ℝ) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    edgeWalkSum G φ w =
      match w with
      | @Quiver.Path.nil _ .(_) _ => 0
      | @Quiver.Path.cons _ .(_) _ b c p e => edgeWalkSum G φ p + φ ⟨(b, c), e.down⟩ := by
  cases w <;> rfl

/-- `edgeWalkSum` on the empty walk is `0`. -/
@[simp, grind =]
theorem edgeWalkSum_nil {V : Type*} (G : Digraph V) (φ : G.Edge → ℝ) (u : V) :
    edgeWalkSum G φ (TauCeti.ArrowWalk.nil u) = 0 := rfl

/-- `edgeWalkSum` on `p.cons e` adds `φ ⟨(b, c), e.down⟩`. -/
@[simp, grind =]
theorem edgeWalkSum_cons {V : Type*} (G : Digraph V) (φ : G.Edge → ℝ) {u b c : V}
    (p : TauCeti.ArrowWalk G.AdjHom u b) (e : G.AdjHom b c) :
    edgeWalkSum G φ (p.cons e) = edgeWalkSum G φ p + φ ⟨(b, c), e.down⟩ := rfl

/-- Additivity of `edgeWalkSum` under walk concatenation `ArrowWalk.comp`. -/
@[simp, grind =]
theorem edgeWalkSum_append {V : Type*} (G : Digraph V) (φ : G.Edge → ℝ) {u v z : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (q : TauCeti.ArrowWalk G.AdjHom v z) :
    edgeWalkSum G φ (p.comp q) = edgeWalkSum G φ p + edgeWalkSum G φ q := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | cons q e ih =>
    change edgeWalkSum G φ ((p.comp q).cons e) = edgeWalkSum G φ p + (edgeWalkSum G φ q + _)
    rw [edgeWalkSum_cons, ih, add_assoc]

/-- Negation linearity of `edgeWalkSum`. -/
@[simp, grind =]
theorem edgeWalkSum_neg {V : Type*} (G : Digraph V) (φ : G.Edge → ℝ) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    edgeWalkSum G (-φ) w = -edgeWalkSum G φ w := by
  induction w with
  | nil => simp
  | cons p e ih => simp only [edgeWalkSum_cons, ih, Pi.neg_apply]; ring

/-- Additive linearity of `edgeWalkSum`. -/
@[simp, grind =]
theorem edgeWalkSum_add {V : Type*} (G : Digraph V) (φ ψ : G.Edge → ℝ) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    edgeWalkSum G (φ + ψ) w = edgeWalkSum G φ w + edgeWalkSum G ψ w := by
  induction w with
  | nil => simp
  | cons p e ih => simp only [edgeWalkSum_cons, ih, Pi.add_apply]; ring

/-- Scalar linearity of `edgeWalkSum`. -/
@[simp, grind =]
theorem edgeWalkSum_smul {V : Type*} (G : Digraph V) (c : ℝ) (φ : G.Edge → ℝ) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    edgeWalkSum G (c • φ) w = c * edgeWalkSum G φ w := by
  induction w with
  | nil => simp
  | cons p e ih => simp only [edgeWalkSum_cons, ih, Pi.smul_apply, smul_eq_mul]; ring

/-- Continuity of `φ ↦ edgeWalkSum G φ w` on `G.Edge → ℝ`. -/
@[fun_prop]
theorem continuous_edgeWalkSum {V : Type*} (G : Digraph V) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    Continuous fun φ : G.Edge → ℝ ↦ edgeWalkSum G φ w := by
  induction w with
  | nil => exact continuous_const
  | @cons b c p e ih => exact ih.add (continuous_apply (⟨(b, c), e.down⟩ : G.Edge))

/-- Telescoping of a gradient edge function `φ e = g e.1.2 - g e.1.1` along any walk `u →* v`. -/
theorem edgeWalkSum_of_potential {V : Type*} {G : Digraph V} {φ : G.Edge → ℝ} {g : V → ℝ}
    (hφ : ∀ e : G.Edge, φ e = g e.1.2 - g e.1.1) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    edgeWalkSum G φ w = g v - g u := by
  induction w with
  | nil => simp
  | @cons b c p e ih => rw [edgeWalkSum_cons, ih, hφ ⟨(b, c), e.down⟩]; ring

/-- **Closed-loop property**: an edge function `φ : G.Edge → ℝ`
satisfies $\sum_{i=0}^{n-1} \varphi(\Delta x_i) = 0$ along every closed directed walk. -/
def HasClosedLoopProperty {V : Type*} (G : Digraph V) (φ : G.Edge → ℝ) : Prop :=
  ∀ (x : V) (w : TauCeti.ArrowWalk G.AdjHom x x), edgeWalkSum G φ w = 0

/-- Definitional unfolding of `HasClosedLoopProperty`. -/
theorem hasClosedLoopProperty_def {V : Type*} (G : Digraph V) (φ : G.Edge → ℝ) :
    HasClosedLoopProperty G φ ↔
      ∀ (x : V) (w : TauCeti.ArrowWalk G.AdjHom x x), edgeWalkSum G φ w = 0 := Iff.rfl

/-- Negating `φ` preserves `HasClosedLoopProperty`. -/
theorem HasClosedLoopProperty.neg {V : Type*} {G : Digraph V} {φ : G.Edge → ℝ}
    (h : HasClosedLoopProperty G φ) : HasClosedLoopProperty G (-φ) :=
  fun x w ↦ by rw [edgeWalkSum_neg, h x w, neg_zero]

/-- `HasClosedLoopProperty G (-φ)` holds iff `HasClosedLoopProperty G φ`. -/
@[simp, grind =]
theorem hasClosedLoopProperty_neg_iff {V : Type*} {G : Digraph V} {φ : G.Edge → ℝ} :
    HasClosedLoopProperty G (-φ) ↔ HasClosedLoopProperty G φ :=
  ⟨fun h ↦ neg_neg φ ▸ h.neg, HasClosedLoopProperty.neg⟩

/-- `HasClosedLoopProperty` is closed under addition. -/
theorem HasClosedLoopProperty.add {V : Type*} {G : Digraph V} {φ ψ : G.Edge → ℝ}
    (hφ : HasClosedLoopProperty G φ) (hψ : HasClosedLoopProperty G ψ) :
    HasClosedLoopProperty G (φ + ψ) :=
  fun x w ↦ by rw [edgeWalkSum_add, hφ x w, hψ x w, add_zero]

/-- `HasClosedLoopProperty` is closed under scalar multiplication. -/
theorem HasClosedLoopProperty.smul {V : Type*} {G : Digraph V} {φ : G.Edge → ℝ} (c : ℝ)
    (hφ : HasClosedLoopProperty G φ) : HasClosedLoopProperty G (c • φ) :=
  fun x w ↦ by rw [edgeWalkSum_smul, hφ x w, mul_zero]

/-- Every gradient edge function `φ e = g e.1.2 - g e.1.1` satisfies `HasClosedLoopProperty G φ`. -/
theorem hasClosedLoopProperty_of_potential {V : Type*} {G : Digraph V} {φ : G.Edge → ℝ}
    {g : V → ℝ} (hφ : ∀ e : G.Edge, φ e = g e.1.2 - g e.1.1) :
    HasClosedLoopProperty G φ :=
  fun x w ↦ by rw [edgeWalkSum_of_potential hφ w, sub_self]

/-- **Potential characterization of the closed-loop property**: on a nonempty strongly connected
digraph (`∀ x y, TransGen G.Adj x y`), `HasClosedLoopProperty G φ` holds if and only if `φ` is the
coboundary `φ e = g e.1.2 - g e.1.1` of a vertex potential `g : V → ℝ`. -/
theorem hasClosedLoopProperty_iff_exists_potential {V : Type*} [Nonempty V] {G : Digraph V}
    (hconn : ∀ x y : V, TransGen G.Adj x y) (φ : G.Edge → ℝ) :
    HasClosedLoopProperty G φ ↔ ∃ g : V → ℝ, ∀ e : G.Edge, φ e = g e.1.2 - g e.1.1 := by
  refine ⟨fun hclp ↦ ?_, fun ⟨g, hg⟩ ↦ hasClosedLoopProperty_of_potential hg⟩
  let x₀ : V := Classical.arbitrary V
  have hwalk (x : V) : Nonempty (TauCeti.ArrowWalk G.AdjHom x₀ x) :=
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hconn x₀ x).to_reflTransGen
  let refWalk (x : V) : TauCeti.ArrowWalk G.AdjHom x₀ x := Classical.choice (hwalk x)
  refine ⟨fun x ↦ edgeWalkSum G φ (refWalk x), fun e ↦ ?_⟩
  obtain ⟨r⟩ : Nonempty (TauCeti.ArrowWalk G.AdjHom e.1.2 x₀) :=
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hconn e.1.2 x₀).to_reflTransGen
  have hloop₁ := hclp x₀ (((refWalk e.1.1).cons ⟨e.2⟩).comp r)
  have hloop₂ := hclp x₀ ((refWalk e.1.2).comp r)
  rw [edgeWalkSum_append, edgeWalkSum_cons] at hloop₁
  rw [edgeWalkSum_append] at hloop₂
  have he_eq : (⟨(e.1.1, e.1.2), e.2⟩ : G.Edge) = e := Subtype.ext (Prod.ext rfl rfl)
  rw [he_eq] at hloop₁
  linarith

/-- **Time-reversal balance relation**: `ω` on `G`, `ωr` on
`G.reverse`, and `φ : G.Edge → ℝ` are balanced when `φ` satisfies the closed-loop property and
`ωr y ě = ω x e - φ e` for every `x : V` and `e : G.OutEdge x` (`y = e.1.1.2`). -/
def IsTimeRevBalanced {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G)
    (ωr : ProbabilityTheory.Env G.reverse) (φ : G.Edge → ℝ) : Prop :=
  HasClosedLoopProperty G φ ∧
    ∀ (x : V) (e : G.OutEdge x), ωr e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = ω x e - φ e.1

/-- Definitional unfolding of `IsTimeRevBalanced`. -/
theorem isTimeRevBalanced_def {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G)
    (ωr : ProbabilityTheory.Env G.reverse) (φ : G.Edge → ℝ) :
    IsTimeRevBalanced G ω ωr φ ↔
      HasClosedLoopProperty G φ ∧
        ∀ (x : V) (e : G.OutEdge x), ωr e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = ω x e - φ e.1 := Iff.rfl

/-- Sign-convention bridge (`φ ↦ -φ`) equating `IsTimeRevBalanced G ω ωr (-φ)` with
`HasClosedLoopProperty G φ` and the additive identity `ωr y ě = φ e + ω x e`. -/
theorem isTimeRevBalanced_neg_iff {V : Type*} {G : Digraph V} {ω : ProbabilityTheory.Env G}
    {ωr : ProbabilityTheory.Env G.reverse} {φ : G.Edge → ℝ} :
    IsTimeRevBalanced G ω ωr (-φ) ↔
      HasClosedLoopProperty G φ ∧
        ∀ (x : V) (e : G.OutEdge x), ωr e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = φ e.1 + ω x e := by
  simp only [isTimeRevBalanced_def, hasClosedLoopProperty_neg_iff, Pi.neg_apply, sub_neg_eq_add]
  exact and_congr_right' (forall_congr' fun x ↦ forall_congr' fun e ↦ by rw [add_comm])

/-- The set of balanced triples `(ω, ωr, φ)` in
`ProbabilityTheory.Env G × ProbabilityTheory.Env G.reverse × (G.Edge → ℝ)` is closed in the product
topology. -/
theorem isClosed_setOf_isTimeRevBalanced {V : Type*} (G : Digraph V) :
    IsClosed {p : ProbabilityTheory.Env G × ProbabilityTheory.Env G.reverse × (G.Edge → ℝ) |
      IsTimeRevBalanced G p.1 p.2.1 p.2.2} := by
  have heq : {p : ProbabilityTheory.Env G × ProbabilityTheory.Env G.reverse × (G.Edge → ℝ) |
      IsTimeRevBalanced G p.1 p.2.1 p.2.2} =
      (⋂ (x : V) (w : TauCeti.ArrowWalk G.AdjHom x x), {p | edgeWalkSum G p.2.2 w = 0}) ∩
        (⋂ (x : V) (e : G.OutEdge x),
          {p | p.2.1 e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = p.1 x e - p.2.2 e.1}) := by
    ext p; simp [IsTimeRevBalanced, HasClosedLoopProperty]
  rw [heq]
  refine (isClosed_iInter fun x ↦ isClosed_iInter fun w ↦
      isClosed_eq ((continuous_edgeWalkSum G w).comp (continuous_snd.comp continuous_snd))
        continuous_const).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun e ↦ ?_)
  let er : G.reverse.OutEdge e.1.1.2 := ⟨G.edgeRev e.1, rfl⟩
  have hc_lhs : Continuous
      (fun p : ProbabilityTheory.Env G × ProbabilityTheory.Env G.reverse × (G.Edge → ℝ) ↦
        p.2.1 e.1.1.2 er) :=
    (PiLp.continuous_apply 2 (fun _ : G.reverse.OutEdge e.1.1.2 ↦ ℝ) er).comp
      ((continuous_apply e.1.1.2).comp (continuous_fst.comp continuous_snd))
  have hc_ω : Continuous
      (fun p : ProbabilityTheory.Env G × ProbabilityTheory.Env G.reverse × (G.Edge → ℝ) ↦
        p.1 x e) :=
    (PiLp.continuous_apply 2 (fun _ : G.OutEdge x ↦ ℝ) e).comp
      ((continuous_apply x).comp continuous_fst)
  have hc_φ : Continuous
      (fun p : ProbabilityTheory.Env G × ProbabilityTheory.Env G.reverse × (G.Edge → ℝ) ↦
        p.2.2 e.1) :=
    (continuous_apply e.1).comp (continuous_snd.comp continuous_snd)
  exact isClosed_eq hc_lhs (hc_ω.sub hc_φ)

/-- Finite-$\varepsilon$ Sabot--Tarrès logarithmic balance: for any
`ω ∈ ProbabilityTheory.posSimplexEnv G` on a nonempty strongly connected finite digraph `G` and any
`ε : ℝ`, applying `dirichletLogMap ε` vertexwise to `ω` and `timeRevEnv G ω` satisfies
`IsTimeRevBalanced` with `φ e = ε * log π(e.1.1) - ε * log π(e.1.2)`. -/
theorem isTimeRevBalanced_dirichletLogMap_timeRevEnv {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y)
    {ω : ProbabilityTheory.Env G} (hω : ω ∈ ProbabilityTheory.posSimplexEnv G) (ε : ℝ) :
    IsTimeRevBalanced G
      (fun x ↦ dirichletLogMap ε (ω x))
      (fun y ↦ dirichletLogMap ε (ProbabilityTheory.timeRevEnv G ω y))
      (fun e ↦
        ε * Real.log (ProbabilityTheory.stationaryVec (ProbabilityTheory.envMatrix G ω) e.1.1) -
          ε * Real.log (ProbabilityTheory.stationaryVec (ProbabilityTheory.envMatrix G ω) e.1.2)) :=
  by
  let π := ProbabilityTheory.stationaryVec (ProbabilityTheory.envMatrix G ω)
  have hπ_pos := ProbabilityTheory.stationaryVec_envMatrix_pos hconn hω
  refine ⟨hasClosedLoopProperty_of_potential (g := fun v ↦ -(ε * Real.log (π v)))
    (fun e ↦ by ring), fun x e ↦ ?_⟩
  simp only [dirichletLogMap_apply, ProbabilityTheory.timeRevEnv_apply]
  rcases e with ⟨⟨⟨u, v⟩, huv⟩, rfl⟩
  have hdiv_pos : 0 < π u / π v := div_pos (hπ_pos u) (hπ_pos v)
  have hω_pos : 0 < ω u ⟨⟨(u, v), huv⟩, rfl⟩ := hω.1 u ⟨⟨(u, v), huv⟩, rfl⟩
  change -ε * Real.log ((π u / π v) * ω u ⟨⟨(u, v), huv⟩, rfl⟩) =
    -ε * Real.log (ω u ⟨⟨(u, v), huv⟩, rfl⟩) - (ε * Real.log (π u) - ε * Real.log (π v))
  rw [Real.log_mul hdiv_pos.ne' hω_pos.ne', Real.log_div (hπ_pos u).ne' (hπ_pos v).ne']
  ring

/-- Open-walk passage-time reversal identity: under the edgewise balance equation
`ωr y ě = ω x e - φ e`, reversing any directed walk `w : TauCeti.ArrowWalk G.AdjHom u v` subtracts
`edgeWalkSum G φ w` from `walkPassageTime G ω w`. -/
theorem walkPassageTime_reverseArrowWalk_eq_sub_edgeWalkSum {V : Type*} {G : Digraph V}
    {ω : ProbabilityTheory.Env G} {ωr : ProbabilityTheory.Env G.reverse} {φ : G.Edge → ℝ}
    (hbal : ∀ (x : V) (e : G.OutEdge x), ωr e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = ω x e - φ e.1)
    {u v : V} (w : TauCeti.ArrowWalk G.AdjHom u v) :
    walkPassageTime G.reverse ωr (ProbabilityTheory.reverseArrowWalk w) =
      walkPassageTime G ω w - edgeWalkSum G φ w := by
  induction w with
  | nil => simp
  | @cons b c p e ih =>
    rw [ProbabilityTheory.reverseArrowWalk_cons, walkPassageTime_append, walkPassageTime_cons,
      walkPassageTime_nil, zero_add, ih, walkPassageTime_cons, edgeWalkSum_cons]
    have hstep := hbal b ⟨⟨(b, c), e.down⟩, rfl⟩
    change ωr c ⟨G.edgeRev ⟨(b, c), e.down⟩, rfl⟩ +
        (walkPassageTime G ω p - edgeWalkSum G φ p) =
      walkPassageTime G ω p + ω b ⟨⟨(b, c), e.down⟩, rfl⟩ -
        (edgeWalkSum G φ p + φ ⟨(b, c), e.down⟩)
    rw [hstep]
    ring

/-- Open-walk telescoping under a vertex potential `g`: if `φ e = g e.1.2 - g e.1.1` and
`ωr y ě = ω x e - φ e`, then `walkPassageTime G.reverse ωr (reverseArrowWalk w) =
walkPassageTime G ω w - (g v - g u)`. -/
theorem walkPassageTime_reverseArrowWalk_of_potential {V : Type*} {G : Digraph V}
    {ω : ProbabilityTheory.Env G} {ωr : ProbabilityTheory.Env G.reverse} {φ : G.Edge → ℝ}
    {g : V → ℝ} (hφ : ∀ e : G.Edge, φ e = g e.1.2 - g e.1.1)
    (hbal : ∀ (x : V) (e : G.OutEdge x), ωr e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = ω x e - φ e.1)
    {u v : V} (w : TauCeti.ArrowWalk G.AdjHom u v) :
    walkPassageTime G.reverse ωr (ProbabilityTheory.reverseArrowWalk w) =
      walkPassageTime G ω w - (g v - g u) := by
  rw [walkPassageTime_reverseArrowWalk_eq_sub_edgeWalkSum hbal w, edgeWalkSum_of_potential hφ w]

/-- **Deterministic closed-walk passage-time invariance**: if
`IsTimeRevBalanced G ω ωr φ`, then every closed walk `w : TauCeti.ArrowWalk G.AdjHom x x` has the
exact same passage time in `ω` as its reversal in `ωr`. -/
theorem walkPassageTime_reverseArrowWalk_eq {V : Type*} {G : Digraph V}
    {ω : ProbabilityTheory.Env G} {ωr : ProbabilityTheory.Env G.reverse} {φ : G.Edge → ℝ}
    (h : IsTimeRevBalanced G ω ωr φ) {x : V} (w : TauCeti.ArrowWalk G.AdjHom x x) :
    walkPassageTime G.reverse ωr (ProbabilityTheory.reverseArrowWalk w) =
      walkPassageTime G ω w := by
  rw [walkPassageTime_reverseArrowWalk_eq_sub_edgeWalkSum h.2 w, h.1 x w, sub_zero]

/-- **Deterministic return-time invariance**: if `IsTimeRevBalanced G ω ωr φ`, then for every
vertex `x : V` (without any nonnegativity or connectivity hypothesis), the first passage return
time satisfies `firstPassageTime G.reverse ωr x x = firstPassageTime G ω x x`. -/
theorem firstPassageTime_reverse_eq_of_isTimeRevBalanced {V : Type*} {G : Digraph V}
    {ω : ProbabilityTheory.Env G} {ωr : ProbabilityTheory.Env G.reverse} {φ : G.Edge → ℝ}
    (h : IsTimeRevBalanced G ω ωr φ) (x : V) :
    firstPassageTime G.reverse ωr x x = firstPassageTime G ω x x := by
  rw [firstPassageTime_def, firstPassageTime_def]
  congr 1
  ext t
  simp only [mem_range]
  refine ⟨fun ⟨wr, hwr⟩ ↦ ⟨reverseNonemptyWalk.symm wr, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨reverseNonemptyWalk w, ?_⟩⟩
  · rw [← hwr, ← walkPassageTime_reverseArrowWalk_eq h (reverseNonemptyWalk.symm wr).1,
      reverseNonemptyWalk_symm_coe]
    exact congrArg (walkPassageTime G.reverse ωr)
      (reverseArrowWalk_reverseArrowWalk (G := G.reverse) wr.1)
  · rw [← hw, reverseNonemptyWalk_coe, walkPassageTime_reverseArrowWalk_eq h w.1]

end ClosedLoopAndBalance

/-- Concrete `[Nontrivial]` positive and negative witnesses for `HasClosedLoopProperty` and
`IsTimeRevBalanced` on `ProbabilityTheory.bidirCycleFin3`: a non-zero gradient function
satisfies `HasClosedLoopProperty` and constructs a balanced reversed environment, whereas the
constant `1` edge function fails `HasClosedLoopProperty` and `IsTimeRevBalanced`. -/
theorem bidirCycleFin3_closedLoop_witness :
    let φ_grad : ProbabilityTheory.bidirCycleFin3.Edge → ℝ :=
      fun e ↦ (![0, 1, 3] : Fin 3 → ℝ) e.1.2 - (![0, 1, 3] : Fin 3 → ℝ) e.1.1
    let φ_one : ProbabilityTheory.bidirCycleFin3.Edge → ℝ := fun _ ↦ 1
    HasClosedLoopProperty ProbabilityTheory.bidirCycleFin3 φ_grad ∧
      φ_grad ≠ 0 ∧
      ¬ HasClosedLoopProperty ProbabilityTheory.bidirCycleFin3 φ_one ∧
      (∃ ωr : ProbabilityTheory.Env ProbabilityTheory.bidirCycleFin3.reverse,
        IsTimeRevBalanced ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3 ωr φ_grad) ∧
      ¬ IsTimeRevBalanced ProbabilityTheory.bidirCycleFin3 0 0 φ_one := by
  intro φ_grad φ_one
  have hclp_grad : HasClosedLoopProperty ProbabilityTheory.bidirCycleFin3 φ_grad :=
    hasClosedLoopProperty_of_potential fun _ ↦ rfl
  have h01 : ProbabilityTheory.bidirCycleFin3.Adj 0 1 := by decide
  have h12 : ProbabilityTheory.bidirCycleFin3.Adj 1 2 := by decide
  have h20 : ProbabilityTheory.bidirCycleFin3.Adj 2 0 := by decide
  have hgrad_ne : φ_grad ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨(0, 1), h01⟩
    simp [φ_grad] at hval
  have hnot_clp : ¬ HasClosedLoopProperty ProbabilityTheory.bidirCycleFin3 φ_one := by
    intro hclp
    let c₃ : TauCeti.ArrowWalk ProbabilityTheory.bidirCycleFin3.AdjHom 0 0 :=
      (((TauCeti.ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h20⟩
    have hsum := hclp 0 c₃
    simp [c₃, φ_one] at hsum
    norm_num at hsum
  refine ⟨hclp_grad, hgrad_ne, hnot_clp, ?_, fun hbal ↦ hnot_clp hbal.1⟩
  refine ⟨fun y ↦ WithLp.toLp 2 fun er ↦
    shortcutEnvFin3 er.1.1.2
      ⟨⟨(er.1.1.2, y), ProbabilityTheory.bidirCycleFin3.adj_of_reverse_outEdge er⟩, rfl⟩ -
      φ_grad ⟨(er.1.1.2, y), ProbabilityTheory.bidirCycleFin3.adj_of_reverse_outEdge er⟩,
    hclp_grad, fun x e ↦ ?_⟩
  rcases e with ⟨⟨⟨_, _⟩, _⟩, rfl⟩
  rfl


end Papers.arxiv_2310_17123
