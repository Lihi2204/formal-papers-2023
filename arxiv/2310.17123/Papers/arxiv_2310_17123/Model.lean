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
public import Papers.arxiv_2310_17123.BernoulliExp

/-!
# Generalized Bernoulli--Exponential First Passage Percolation Model

Formalization of the generalized Bernoulli--Exponential environment law
$\mathbb{P}_{\mathrm{BE}}^{(\mathbf{a})}$, directed walk passage times, non-empty
directed walks, comparison with unrestricted walks, bounded-length attainment, Bellman optimality,
and measurability of first passage times $T(x, y)$ in Section 2 of Alejandro F. Ramírez, Santiago
Saglietti, and Lingyun Shao, *A non-oriented first passage percolation model and statistical
invariance by time reversal* (`arXiv:2310.17123`,
`nofpp-submitted.tex`).

## Main declarations

- `beEnvMeasure`, `eval_beEnvMeasure`, `isProbabilityMeasure_beEnvMeasure`,
  `isProbabilityMeasure_beEnvMeasure_of_transGen`, `iIndepFun_eval_beEnvMeasure`,
  `ae_nonneg_beEnvMeasure`, `ae_existsUnique_eq_zero_beEnvMeasure`,
  `ae_eq_zero_of_subsingleton_outEdge_beEnvMeasure`:
  product generalized Bernoulli--Exponential environment law
  $\mathbb{P}_{\mathrm{BE}}^{(\mathbf{a})}$ on `ProbabilityTheory.Env G`.
- `walkPassageTime`, `NonemptyWalk`, `reverseNonemptyWalk`, `nonempty_nonemptyWalk_of_transGen`,
  `firstPassageTime`, `ShortNonemptyWalk`, `shortFirstPassageTime`:
  quenched walk passage time, non-empty directed walk carrier ($n \ge 1$ steps), finite walk-length
  reduction ($1 \le n \le |V|$), and first passage time $T(x, y)$.
- `sInf_walkPassageTime_arrowWalk_of_ne`, `sInf_walkPassageTime_arrowWalk_self`,
  `sInf_walkPassageTime_arrowWalk`:
  comparison between the infimum over unrestricted directed walks ($n \ge 0$ steps) and
  `firstPassageTime` over positive-length walks ($n \ge 1$ steps).
- `firstPassageTime_eq_shortFirstPassageTime_of_nonneg`,
  `firstPassageTime_eq_inf'_shortNonemptyWalk`, `exists_nonemptyWalk_firstPassageTime_eq`,
  `firstPassageTime_le_walkPassageTime`, `le_firstPassageTime_iff`, `firstPassageTime_nonneg`,
  `firstPassageTime_le_add`, `firstPassageTime_eq_inf'_outEdge`,
  `continuous_shortFirstPassageTime`, `aemeasurable_firstPassageTime_beEnvMeasure`,
  `aestronglyMeasurable_firstPassageTime_beEnvMeasure`:
  finite-minimum attainment, triangle inequality, first-step Bellman equation, global continuity of
  the finite-walk minimum, and measurability of $T(x, y)$.
- `shortcutEnvFin3`, `bidirCycleFin3_firstPassageTime_witness`:
  concrete non-degenerate first-passage witness on `ProbabilityTheory.bidirCycleFin3`.

## Source correspondence

- Section 2 (`\label{section-two}`, lines 306--322): `beEnvMeasure`, `walkPassageTime`,
  `NonemptyWalk`, `firstPassageTime`, `sInf_walkPassageTime_arrowWalk_of_ne`,
  `sInf_walkPassageTime_arrowWalk_self`, `sInf_walkPassageTime_arrowWalk`.
- Dual graph, reversed weights `\eqref{eq:defrev}`, and divergence (lines 325--341):
  `Digraph.reverse`, `Digraph.edgeRev`, `Digraph.revWeight`, `Digraph.divergence`
  (`PaperLib.Probability.RandomWalk.DirichletEnvironment.Defs`).

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Relation Set Topology
open scoped BigOperators Digraph ENNReal NNReal

namespace Papers.arxiv_2310_17123

/-! ### Section 1: Generalized Bernoulli--Exponential Environment Law -/

section BeEnvMeasure

private instance sigmaFinite_bernoulliExpMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) : SigmaFinite (bernoulliExpMeasure b) := by
  by_cases hv : Nonempty ι ∧ ∀ i, 0 < b i
  · obtain ⟨hι, hb⟩ := hv
    let _ := @isProbabilityMeasure_bernoulliExpMeasure _ _ _ hι _ hb
    infer_instance
  · rw [bernoulliExpMeasure_eq_zero_of_invalid hv]
    infer_instance

/-- Generalized Bernoulli--Exponential environment law $\mathbb{P}_{\mathrm{BE}}^{(\mathbf{a})}$ on
`ProbabilityTheory.Env G`, defined as the product measure across `x : V` of
`bernoulliExpMeasure (fun e : G.OutEdge x ↦ a e.1)`. -/
noncomputable def beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (a : G.Edge → ℝ) : Measure (ProbabilityTheory.Env G) :=
  Measure.pi fun x ↦ bernoulliExpMeasure (fun e : G.OutEdge x ↦ a e.1)

/-- Definitional unfolding of `beEnvMeasure`. -/
theorem beEnvMeasure_def {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    beEnvMeasure G a =
      Measure.pi fun x ↦ bernoulliExpMeasure (fun e : G.OutEdge x ↦ a e.1) := rfl

/-- When every vertex has at least one outgoing edge and all edge weights `a e` are strictly
positive, `beEnvMeasure G a` is a probability measure on `ProbabilityTheory.Env G`. -/
theorem isProbabilityMeasure_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] [∀ x, Nonempty (G.OutEdge x)]
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) :
    IsProbabilityMeasure (beEnvMeasure G a) := by
  rw [beEnvMeasure_def]
  let _ (x : V) := isProbabilityMeasure_bernoulliExpMeasure
    (a := fun e : G.OutEdge x ↦ a e.1) (fun e ↦ ha e.1)
  infer_instance

/-- Under positive-step strong connectivity (`∀ x y, TransGen G.Adj x y`) and positive edge weights,
`beEnvMeasure G a` is a probability measure on `ProbabilityTheory.Env G`. -/
theorem isProbabilityMeasure_beEnvMeasure_of_transGen {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y)
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) :
    IsProbabilityMeasure (beEnvMeasure G a) := by
  let _ (x : V) : Nonempty (G.OutEdge x) := G.nonempty_outEdge_of_transGen hconn x
  exact isProbabilityMeasure_beEnvMeasure G ha

/-- Coordinate projection at vertex `x` under `beEnvMeasure G a` has law
`bernoulliExpMeasure (fun e : G.OutEdge x ↦ a e.1)`. -/
@[simp]
theorem eval_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] [∀ y, Nonempty (G.OutEdge y)] {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e)
    (x : V) :
    (beEnvMeasure G a).map (Function.eval x) =
      bernoulliExpMeasure (fun e : G.OutEdge x ↦ a e.1) := by
  rw [beEnvMeasure_def]
  let _ (y : V) := isProbabilityMeasure_bernoulliExpMeasure
    (a := fun e : G.OutEdge y ↦ a e.1) (fun e ↦ ha e.1)
  exact (MeasureTheory.measurePreserving_eval _ x).map_eq

/-- Under `beEnvMeasure G a` (with nonempty outgoing edge sets and positive weights), the
vertex environment vectors `ω ↦ ω x` are mutually independent across `x : V`. -/
theorem iIndepFun_eval_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] [∀ x, Nonempty (G.OutEdge x)] {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) :
    iIndepFun (fun x (ω : ProbabilityTheory.Env G) ↦ ω x) (beEnvMeasure G a) := by
  rw [beEnvMeasure_def]
  let _ (x : V) := isProbabilityMeasure_bernoulliExpMeasure
    (a := fun e : G.OutEdge x ↦ a e.1) (fun e ↦ ha e.1)
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Almost every environment drawn from `beEnvMeasure G a` has nonnegative edge passage times
at every vertex and outgoing edge. -/
theorem ae_nonneg_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    ∀ᵐ ω ∂beEnvMeasure G a, ∀ (x : V) (e : G.OutEdge x), 0 ≤ ω x e := by
  rw [beEnvMeasure_def, eventually_all]
  intro x
  exact (Measure.quasiMeasurePreserving_eval
    (fun y ↦ bernoulliExpMeasure (fun e : G.OutEdge y ↦ a e.1)) x).ae
    (ae_nonneg_bernoulliExpMeasure _)

/-- Almost every environment drawn from `beEnvMeasure G a` has, at every vertex `x`, a unique
outgoing edge `e : G.OutEdge x` of zero passage time. -/
theorem ae_existsUnique_eq_zero_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    ∀ᵐ ω ∂beEnvMeasure G a, ∀ x : V, ∃! e : G.OutEdge x, ω x e = 0 := by
  rw [beEnvMeasure_def, eventually_all]
  intro x
  exact (Measure.quasiMeasurePreserving_eval
    (fun y ↦ bernoulliExpMeasure (fun e : G.OutEdge y ↦ a e.1)) x).ae
    (ae_existsUnique_eq_zero_bernoulliExpMeasure _)

/-- At any vertex `x` with at most one outgoing edge (`[Subsingleton (G.OutEdge x)]`), almost every
environment under `beEnvMeasure G a` assigns zero passage time to every outgoing edge from
`x`. -/
theorem ae_eq_zero_of_subsingleton_outEdge_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (x : V)
    [Subsingleton (G.OutEdge x)] :
    ∀ᵐ ω ∂beEnvMeasure G a, ∀ e : G.OutEdge x, ω x e = 0 := by
  rw [beEnvMeasure_def]
  exact (Measure.quasiMeasurePreserving_eval
    (fun y ↦ bernoulliExpMeasure (fun e : G.OutEdge y ↦ a e.1)) x).ae
    (ae_eq_zero_bernoulliExpMeasure_of_subsingleton _)

end BeEnvMeasure

/-! ### Section 2: Directed Walk Passage Times, Non-Empty Walks, and First Passage Time -/

section WalkPassageTime

/-- Total passage time $\sum_{i=0}^{n-1} \omega(x_i, \Delta x_i)$ of a directed walk
`w : TauCeti.ArrowWalk G.AdjHom u v` in environment `ω : ProbabilityTheory.Env G`. -/
def walkPassageTime {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ b c p e =>
    walkPassageTime G ω p + ω b ⟨⟨(b, c), e.down⟩, rfl⟩

/-- Definitional unfolding of `walkPassageTime`. -/
theorem walkPassageTime_def {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    walkPassageTime G ω w =
      match w with
      | @Quiver.Path.nil _ .(_) _ => 0
      | @Quiver.Path.cons _ .(_) _ b c p e =>
        walkPassageTime G ω p + ω b ⟨⟨(b, c), e.down⟩, rfl⟩ := by
  cases w <;> rfl

/-- The empty walk has zero passage time. -/
@[simp, grind =]
theorem walkPassageTime_nil {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G) (u : V) :
    walkPassageTime G ω (TauCeti.ArrowWalk.nil u) = 0 := rfl

/-- Extending a walk by an arc adds that arc's passage time. -/
@[simp, grind =]
theorem walkPassageTime_cons {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G) {u b c : V}
    (p : TauCeti.ArrowWalk G.AdjHom u b) (e : G.AdjHom b c) :
    walkPassageTime G ω (p.cons e) = walkPassageTime G ω p + ω b ⟨⟨(b, c), e.down⟩, rfl⟩ := rfl

/-- Additivity of `walkPassageTime` under walk concatenation `ArrowWalk.comp`. -/
@[simp, grind =]
theorem walkPassageTime_append {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G)
    {u v z : V} (p : TauCeti.ArrowWalk G.AdjHom u v) (q : TauCeti.ArrowWalk G.AdjHom v z) :
    walkPassageTime G ω (p.comp q) = walkPassageTime G ω p + walkPassageTime G ω q := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | cons q e ih =>
    change walkPassageTime G ω ((p.comp q).cons e) =
      walkPassageTime G ω p + (walkPassageTime G ω q + _)
    rw [walkPassageTime_cons, ih, add_assoc]

/-- Representation of `walkPassageTime` as the list sum of edge weights along `w.arrows`. -/
theorem walkPassageTime_eq_sum_arrows {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G)
    {u v : V} (w : TauCeti.ArrowWalk G.AdjHom u v) :
    walkPassageTime G ω w =
      (w.arrows.map fun a ↦ ω a.1 ⟨⟨(a.1, a.2.1), a.2.2.down⟩, rfl⟩).sum := by
  induction w with
  | nil => simp
  | cons p e ih =>
    rw [walkPassageTime_cons, ih, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]

/-- In any nonnegative environment `ω`, every directed walk has nonnegative passage time. -/
theorem walkPassageTime_nonneg {V : Type*} {G : Digraph V} {ω : ProbabilityTheory.Env G}
    (hω : ∀ (x : V) (e : G.OutEdge x), 0 ≤ ω x e) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    0 ≤ walkPassageTime G ω w := by
  induction w with
  | nil => exact le_rfl
  | @cons b c p e ih => exact add_nonneg ih (hω b ⟨⟨(b, c), e.down⟩, rfl⟩)

/-- For any fixed directed walk `w`, `ω ↦ walkPassageTime G ω w` is globally continuous. -/
@[fun_prop]
theorem continuous_walkPassageTime {V : Type*} (G : Digraph V) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    Continuous fun ω : ProbabilityTheory.Env G ↦ walkPassageTime G ω w := by
  induction w with
  | nil => exact continuous_const
  | @cons b c p e ih =>
    let e₀ : G.OutEdge b := ⟨⟨(b, c), e.down⟩, rfl⟩
    exact ih.add ((PiLp.continuous_apply 2 (fun _ : G.OutEdge b ↦ ℝ) e₀).comp (continuous_apply b))

/-- For any fixed directed walk `w`, `ω ↦ walkPassageTime G ω w` is globally Borel measurable. -/
@[fun_prop]
theorem measurable_walkPassageTime {V : Type*} (G : Digraph V) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    Measurable fun ω : ProbabilityTheory.Env G ↦ walkPassageTime G ω w := by
  induction w with
  | nil => exact measurable_const
  | @cons b c p e ih =>
    let e₀ : G.OutEdge b := ⟨⟨(b, c), e.down⟩, rfl⟩
    exact ih.add (((measurable_pi_apply e₀).comp
      (WithLp.measurable_ofLp 2 (G.OutEdge b → ℝ))).comp (measurable_pi_apply b))

private lemma arrowWalk_length_cons {V : Type*} {Q : V → V → Type*} {u b c : V}
    (p : TauCeti.ArrowWalk Q u b) (e : Q b c) :
    (p.cons e).length = p.length + 1 := rfl

private lemma arrowWalk_length_comp {V : Type*} {Q : V → V → Type*} {u v z : V}
    (p : TauCeti.ArrowWalk Q u v) (q : TauCeti.ArrowWalk Q v z) :
    (p.comp q).length = p.length + q.length :=
  @Quiver.Path.length_comp V ⟨Q⟩ u v p z q


/-- Carrier of non-empty directed walks ($n \ge 1$ steps) from `x` to `y` in `G`. -/
abbrev NonemptyWalk {V : Type*} (G : Digraph V) (x y : V) : Type _ :=
  {w : TauCeti.ArrowWalk G.AdjHom x y // 1 ≤ w.length}

/-- Equivalence reversing non-empty directed walks from `x` to `y` in `G` into non-empty directed
walks from `y` to `x` in `G.reverse`. -/
def reverseNonemptyWalk {V : Type*} {G : Digraph V} {x y : V} :
    NonemptyWalk G x y ≃ NonemptyWalk G.reverse y x where
  toFun w := ⟨ProbabilityTheory.reverseArrowWalk w.1, by rw [length_reverseArrowWalk]; exact w.2⟩
  invFun w := ⟨ProbabilityTheory.reverseArrowWalk w.1, by
    change 1 ≤ (ProbabilityTheory.reverseArrowWalk w.1).length
    rw [length_reverseArrowWalk (G := G.reverse)]; exact w.2⟩
  left_inv w := Subtype.ext (reverseArrowWalk_reverseArrowWalk w.1)
  right_inv w := Subtype.ext (reverseArrowWalk_reverseArrowWalk (G := G.reverse) w.1)

/-- Underlying walk of `reverseNonemptyWalk w`. -/
@[simp, grind =]
theorem reverseNonemptyWalk_coe {V : Type*} {G : Digraph V} {x y : V} (w : NonemptyWalk G x y) :
    (reverseNonemptyWalk w : TauCeti.ArrowWalk G.reverse.AdjHom y x) =
      ProbabilityTheory.reverseArrowWalk w.1 := rfl

/-- Underlying walk of `reverseNonemptyWalk.symm w`. -/
@[simp, grind =]
theorem reverseNonemptyWalk_symm_coe {V : Type*} {G : Digraph V} {x y : V}
    (w : NonemptyWalk G.reverse y x) :
    (reverseNonemptyWalk.symm w : TauCeti.ArrowWalk G.AdjHom x y) =
      ProbabilityTheory.reverseArrowWalk w.1 := rfl

/-- Positive-step reachability `TransGen G.Adj x y` yields a non-empty directed walk from `x` to
`y`. -/
theorem nonempty_nonemptyWalk_of_transGen {V : Type*} {G : Digraph V} {x y : V}
    (hxy : TransGen G.Adj x y) : Nonempty (NonemptyWalk G x y) := by
  induction hxy with
  | single hxz => exact ⟨⟨(TauCeti.ArrowWalk.nil x).cons ⟨hxz⟩, Nat.le_refl 1⟩⟩
  | tail _ hbc ih =>
    obtain ⟨⟨p, hp⟩⟩ := ih
    exact ⟨⟨p.cons ⟨hbc⟩, Nat.le_succ_of_le hp⟩⟩

/-- Every non-empty directed walk from `x` to `y` witnesses `TransGen G.Adj x y`. -/
theorem transGen_of_nonemptyWalk {V : Type*} {G : Digraph V} {x y : V}
    (w : NonemptyWalk G x y) : TransGen G.Adj x y := by
  rcases w with ⟨w, hw⟩
  cases w with
  | nil => simp at hw
  | @cons b _ p e =>
    rcases reflTransGen_iff_eq_or_transGen.mp
        (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩) with rfl | hxb
    · exact TransGen.single e.down
    · exact hxb.tail e.down

/-- `NonemptyWalk G x y` is nonempty if and only if `TransGen G.Adj x y`. -/
theorem nonempty_nonemptyWalk_iff_transGen {V : Type*} {G : Digraph V} {x y : V} :
    Nonempty (NonemptyWalk G x y) ↔ TransGen G.Adj x y :=
  ⟨fun ⟨w⟩ ↦ transGen_of_nonemptyWalk w, nonempty_nonemptyWalk_of_transGen⟩

/-- Every `NonemptyWalk G x y` decomposes uniquely into its first outgoing edge `e : G.OutEdge x`
followed by a suffix walk `q : TauCeti.ArrowWalk G.AdjHom e.1.1.2 y`. -/
theorem nonemptyWalk_first_step {V : Type*} {G : Digraph V} {x y : V}
    (w : NonemptyWalk G x y) :
    ∃ (e : G.OutEdge x) (q : TauCeti.ArrowWalk G.AdjHom e.1.1.2 y),
      w.1 = ((TauCeti.ArrowWalk.nil x).cons ⟨Digraph.OutEdge.adj_target e⟩).comp q := by
  suffices ∀ {z : V} (p : TauCeti.ArrowWalk G.AdjHom x z), 1 ≤ p.length →
      ∃ (e : G.OutEdge x) (q : TauCeti.ArrowWalk G.AdjHom e.1.1.2 z),
        p = ((TauCeti.ArrowWalk.nil x).cons ⟨Digraph.OutEdge.adj_target e⟩).comp q from
    this w.1 w.2
  intro z p hp
  induction p with
  | nil => simp at hp
  | @cons b c p e ih =>
    cases p with
    | nil =>
      exact ⟨⟨⟨(x, c), e.down⟩, rfl⟩, TauCeti.ArrowWalk.nil c, rfl⟩
    | cons p₀ e₀ =>
      obtain ⟨e₁, q, hq⟩ := ih (Nat.succ_pos _)
      refine ⟨e₁, q.cons e, ?_⟩
      change TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons p₀ e₀) e =
        TauCeti.ArrowWalk.cons
          (((TauCeti.ArrowWalk.nil x).cons ⟨Digraph.OutEdge.adj_target e₁⟩).comp q) e
      rw [← hq]

/-- First passage time $T(x, y)$ over all non-empty directed walks $\pi \in \Pi(x, y)$ from `x` to
`y` in `G`. -/
noncomputable def firstPassageTime {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G)
    (x y : V) : ℝ :=
  sInf (Set.range fun w : NonemptyWalk G x y ↦ walkPassageTime G ω w.1)

/-- Definitional unfolding of `firstPassageTime`. -/
theorem firstPassageTime_def {V : Type*} (G : Digraph V) (ω : ProbabilityTheory.Env G)
    (x y : V) :
    firstPassageTime G ω x y =
      sInf (Set.range fun w : NonemptyWalk G x y ↦ walkPassageTime G ω w.1) := rfl

/-- For distinct vertices `x ≠ y`, every directed walk `w : TauCeti.ArrowWalk G.AdjHom x y` has
positive length (`1 ≤ w.length`), so the infimum of `walkPassageTime G ω` over all unrestricted
directed walks ($n \ge 0$ steps) unconditionally equals `firstPassageTime G ω x y` over
positive-length directed walks ($n \ge 1$ steps). -/
theorem sInf_walkPassageTime_arrowWalk_of_ne {V : Type*} (G : Digraph V)
    (ω : ProbabilityTheory.Env G) {x y : V} (hxy : x ≠ y) :
    sInf (Set.range fun w : TauCeti.ArrowWalk G.AdjHom x y ↦ walkPassageTime G ω w) =
      firstPassageTime G ω x y := by
  rw [firstPassageTime_def]
  congr 1
  ext t
  constructor
  · rintro ⟨w, rfl⟩
    have hw : 1 ≤ w.length := by
      cases w with
      | nil => exact absurd rfl hxy
      | cons _ _ => exact Nat.succ_pos _
    exact ⟨⟨w, hw⟩, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.1, rfl⟩

/-- In any nonnegative environment `ω`, the infimum of `walkPassageTime G ω` over all unrestricted
directed walks ($n \ge 0$ steps) from `x` to `x` equals `0`, attained at the empty walk
`TauCeti.ArrowWalk.nil x`. -/
theorem sInf_walkPassageTime_arrowWalk_self {V : Type*} {G : Digraph V}
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e) (x : V) :
    sInf (Set.range fun w : TauCeti.ArrowWalk G.AdjHom x x ↦ walkPassageTime G ω w) = 0 := by
  refine IsLeast.csInf_eq ⟨⟨TauCeti.ArrowWalk.nil x, walkPassageTime_nil G ω x⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact walkPassageTime_nonneg hω w

/-- In any nonnegative environment `ω`, the infimum of `walkPassageTime G ω` over all unrestricted
directed walks ($n \ge 0$ steps) from `x` to `y` equals `0` when `x = y` and
`firstPassageTime G ω x y` when `x ≠ y`. -/
theorem sInf_walkPassageTime_arrowWalk {V : Type*} [DecidableEq V] {G : Digraph V}
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e) (x y : V) :
    sInf (Set.range fun w : TauCeti.ArrowWalk G.AdjHom x y ↦ walkPassageTime G ω w) =
      if x = y then 0 else firstPassageTime G ω x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [sInf_walkPassageTime_arrowWalk_self hω x]
  · simp [hxy, sInf_walkPassageTime_arrowWalk_of_ne G ω hxy]

end WalkPassageTime

/-! ### Section 3: Finite Walk-Length Reduction, Bellman Equation, and Measurability -/

section ShortWalkReduction

private lemma list_sum_map_le_of_nodup_subset {α : Type*} {c : α → ℝ} {l₁ l₂ : List α}
    (hl₁ : l₁.Nodup) (hsub : l₁ ⊆ l₂) (hc : ∀ a ∈ l₂, 0 ≤ c a) :
    (l₁.map c).sum ≤ (l₂.map c).sum := by
  induction l₁ generalizing l₂ with
  | nil =>
    exact List.sum_nonneg (by
      intro r hr; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr; exact hc a ha)
  | cons a t ih =>
    rw [List.nodup_cons] at hl₁
    obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem (hsub List.mem_cons_self)
    have hsub' : t ⊆ s₁ ++ s₂ := by
      intro b hb
      have hmem := hsub (List.mem_cons_of_mem a hb)
      rw [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hs₁ | rfl | hs₂
      · exact List.mem_append_left _ hs₁
      · exact absurd hb hl₁.1
      · exact List.mem_append_right _ hs₂
    have hc' : ∀ b ∈ s₁ ++ s₂, 0 ≤ c b := fun b hb ↦ hc b (by
      rw [List.mem_append] at hb ⊢
      exact hb.elim Or.inl (fun h ↦ Or.inr (List.mem_cons_of_mem a h)))
    have hle := ih hl₁.2 hsub' hc'
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hle ⊢
    linarith

/-- Loop-erasure shortening for non-empty walks: on a finite vertex type `V`, any non-empty walk
`w : NonemptyWalk G x y` in a nonnegative environment `ω` admits a non-empty walk `w'` of length
`w'.1.length ≤ Fintype.card V` with `walkPassageTime G ω w'.1 ≤ walkPassageTime G ω w.1`. -/
theorem exists_short_nonemptyWalk_le {V : Type*} [Fintype V] {G : Digraph V}
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e)
    {x y : V} (w : NonemptyWalk G x y) :
    ∃ w' : NonemptyWalk G x y,
      w'.1.length ≤ Fintype.card V ∧ walkPassageTime G ω w'.1 ≤ walkPassageTime G ω w.1 := by
  rcases w with ⟨w, hw⟩
  cases w with
  | nil => simp at hw
  | @cons b _ p e =>
    obtain ⟨p', hp', hsub⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
    have hlen_vert : p'.vertices.length = p'.length + 1 := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
        TauCeti.ArrowWalk.length_arrows]
    have hlen_le : (p'.cons e).length ≤ Fintype.card V := by
      have hcard := ((TauCeti.ArrowWalk.isPath_def p').mp hp').length_le_card
      rw [hlen_vert] at hcard
      exact hcard
    refine ⟨⟨p'.cons e, Nat.succ_pos _⟩, hlen_le, ?_⟩
    rw [walkPassageTime_cons, walkPassageTime_cons]
    refine add_le_add ?_ le_rfl
    rw [walkPassageTime_eq_sum_arrows, walkPassageTime_eq_sum_arrows]
    exact list_sum_map_le_of_nodup_subset hp'.nodup_arrows hsub
      fun a _ ↦ hω a.1 ⟨⟨(a.1, a.2.1), a.2.2.down⟩, rfl⟩

/-- Subtype of non-empty directed walks from `x` to `y` of length at most `Fintype.card V`. -/
abbrev ShortNonemptyWalk {V : Type*} [Fintype V] (G : Digraph V) (x y : V) : Type _ :=
  {w : NonemptyWalk G x y // w.1.length ≤ Fintype.card V}

/-- Decidable equality on `TauCeti.ArrowWalk G.AdjHom u v` via vertex-sequence injectivity. -/
scoped instance instDecidableEqArrowWalk {V : Type*} [DecidableEq V] (G : Digraph V) (u v : V) :
    DecidableEq (TauCeti.ArrowWalk G.AdjHom u v) :=
  TauCeti.ArrowWalk.vertices_injective.decidableEq

/-- Explicit finset of all directed walks of exact length `n` from `x` to `y` in `G`. -/
def walksOfLength {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    ℕ → ∀ x y : V, Finset (TauCeti.ArrowWalk G.AdjHom x y)
  | 0, x, y => if h : x = y then {h ▸ TauCeti.ArrowWalk.nil x} else ∅
  | n + 1, x, y =>
    Finset.univ.biUnion fun b : {b : V // G.Adj b y} ↦
      (walksOfLength G n x b.1).image fun p ↦ p.cons ⟨b.2⟩

/-- Membership in `walksOfLength G n x y` holds iff `w.length = n`. -/
@[simp, grind =]
theorem mem_walksOfLength {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] {n : ℕ} {x y : V} {w : TauCeti.ArrowWalk G.AdjHom x y} :
    w ∈ walksOfLength G n x y ↔ w.length = n := by
  induction n generalizing y with
  | zero =>
    simp only [walksOfLength]
    constructor
    · intro hm
      split_ifs at hm with hxy
      · subst hxy; rw [Finset.mem_singleton.mp hm]; rfl
      · simp at hm
    · intro hlen
      cases w with
      | nil => simp
      | cons p e => simp at hlen
  | succ n ih =>
    simp only [walksOfLength, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨b, p, hp, rfl⟩
      simp [ih.mp hp]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | @cons b _ p e =>
        exact ⟨⟨b, e.down⟩, p, ih.mpr (Nat.succ.inj hlen), rfl⟩

/-- Explicit finset of all `NonemptyWalk G x y` having length at most `Fintype.card V`. -/
def shortNonemptyWalkFinset {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (x y : V) : Finset (NonemptyWalk G x y) :=
  (Finset.Icc 1 (Fintype.card V)).attach.biUnion fun n ↦
    (walksOfLength G n.1 x y).attach.image fun w ↦
      ⟨w.1, by rw [mem_walksOfLength.mp w.2]; exact (Finset.mem_Icc.mp n.2).1⟩

/-- A `NonemptyWalk G x y` belongs to `shortNonemptyWalkFinset G x y` iff its length is at most
`Fintype.card V`. -/
@[simp, grind =]
theorem mem_shortNonemptyWalkFinset {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] {x y : V} {w : NonemptyWalk G x y} :
    w ∈ shortNonemptyWalkFinset G x y ↔ w.1.length ≤ Fintype.card V := by
  simp only [shortNonemptyWalkFinset, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Finset.mem_image, Subtype.exists]
  constructor
  · rintro ⟨n, hn, p, hp, heq⟩
    have hpw : p = w.1 := congrArg Subtype.val heq
    rw [← hpw, mem_walksOfLength.mp hp]
    exact (Finset.mem_Icc.mp hn).2
  · intro hle
    exact ⟨w.1.length, Finset.mem_Icc.mpr ⟨w.2, hle⟩, w.1, mem_walksOfLength.mpr rfl,
      Subtype.ext rfl⟩

/-- Canonical `Fintype` structure on `ShortNonemptyWalk G x y`. -/
scoped instance instFintypeShortNonemptyWalk {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (x y : V) : Fintype (ShortNonemptyWalk G x y) :=
  Fintype.ofEquiv (shortNonemptyWalkFinset G x y)
    (Equiv.subtypeEquivRight fun _ ↦ mem_shortNonemptyWalkFinset)

/-- Under `TransGen G.Adj x y`, `ShortNonemptyWalk G x y` is nonempty. -/
theorem nonempty_shortNonemptyWalk_of_transGen {V : Type*} [Fintype V] {G : Digraph V}
    {x y : V} (hxy : TransGen G.Adj x y) : Nonempty (ShortNonemptyWalk G x y) := by
  obtain ⟨w₀⟩ := nonempty_nonemptyWalk_of_transGen hxy
  obtain ⟨w', hw', -⟩ := exists_short_nonemptyWalk_le (G := G) (ω := 0) (fun _ _ ↦ le_rfl) w₀
  exact ⟨⟨w', hw'⟩⟩

/-- Under `TransGen G.Adj x y`, `shortNonemptyWalkFinset G x y` is nonempty. -/
theorem shortNonemptyWalkFinset_nonempty_of_transGen {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {x y : V} (hxy : TransGen G.Adj x y) :
    (shortNonemptyWalkFinset G x y).Nonempty := by
  obtain ⟨⟨w, hw⟩⟩ := nonempty_shortNonemptyWalk_of_transGen hxy
  exact ⟨w, mem_shortNonemptyWalkFinset.mpr hw⟩

/-- Globally continuous finite-walk minimum over `shortNonemptyWalkFinset G x y` (defaulting to `0`
when no walk of length `1 ≤ n ≤ Fintype.card V` joins `x` to `y`). -/
noncomputable def shortFirstPassageTime {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (ω : ProbabilityTheory.Env G) (x y : V) : ℝ :=
  if h : (shortNonemptyWalkFinset G x y).Nonempty then
    (shortNonemptyWalkFinset G x y).inf' h fun w ↦ walkPassageTime G ω w.1
  else 0

/-- Definitional unfolding of `shortFirstPassageTime`. -/
theorem shortFirstPassageTime_def {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (ω : ProbabilityTheory.Env G) (x y : V) :
    shortFirstPassageTime G ω x y =
      if h : (shortNonemptyWalkFinset G x y).Nonempty then
        (shortNonemptyWalkFinset G x y).inf' h fun w ↦ walkPassageTime G ω w.1
      else 0 := rfl

/-- `ω ↦ shortFirstPassageTime G ω x y` is globally continuous on `ProbabilityTheory.Env G`. -/
@[fun_prop]
theorem continuous_shortFirstPassageTime {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (x y : V) :
    Continuous fun ω : ProbabilityTheory.Env G ↦ shortFirstPassageTime G ω x y := by
  by_cases h : (shortNonemptyWalkFinset G x y).Nonempty
  · simp only [shortFirstPassageTime_def, h, ↓reduceDIte]
    have hfn : (fun ω : ProbabilityTheory.Env G ↦
        (shortNonemptyWalkFinset G x y).inf' h fun w ↦ walkPassageTime G ω w.1) =
        (shortNonemptyWalkFinset G x y).inf' h
          (fun w (ω : ProbabilityTheory.Env G) ↦ walkPassageTime G ω w.1) :=
      funext fun ω ↦ (Finset.inf'_apply h
        (fun w (ω' : ProbabilityTheory.Env G) ↦ walkPassageTime G ω' w.1) ω).symm
    rw [hfn]
    exact Continuous.finset_inf' h fun w _ ↦ continuous_walkPassageTime G w.1
  · simp only [shortFirstPassageTime_def, h, ↓reduceDIte]
    exact continuous_const

/-- `ω ↦ shortFirstPassageTime G ω x y` is globally Borel measurable on
`ProbabilityTheory.Env G`. -/
@[fun_prop]
theorem measurable_shortFirstPassageTime {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (x y : V) :
    Measurable fun ω : ProbabilityTheory.Env G ↦ shortFirstPassageTime G ω x y :=
  (continuous_shortFirstPassageTime G x y).measurable

private lemma isLeast_range_walkPassageTime {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {ω : ProbabilityTheory.Env G}
    (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e) {x y : V} (hxy : TransGen G.Adj x y) :
    IsLeast (Set.range fun w : NonemptyWalk G x y ↦ walkPassageTime G ω w.1)
      (shortFirstPassageTime G ω x y) := by
  have hne := shortNonemptyWalkFinset_nonempty_of_transGen hxy
  have hdef : shortFirstPassageTime G ω x y =
      (shortNonemptyWalkFinset G x y).inf' hne fun w ↦ walkPassageTime G ω w.1 := by
    simp [shortFirstPassageTime_def, hne]
  rw [hdef]
  refine ⟨?_, ?_⟩
  · obtain ⟨w₀, _, hw₀⟩ :=
      Finset.exists_mem_eq_inf' hne fun w : NonemptyWalk G x y ↦ walkPassageTime G ω w.1
    exact ⟨w₀, hw₀.symm⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨w', hw', hle⟩ := exists_short_nonemptyWalk_le hω w
    exact (Finset.inf'_le (fun u : NonemptyWalk G x y ↦ walkPassageTime G ω u.1)
      (mem_shortNonemptyWalkFinset.mpr hw')).trans hle

/-- In any nonnegative environment `ω` with `TransGen G.Adj x y`, `firstPassageTime G ω x y`
coincides with `shortFirstPassageTime G ω x y`. -/
theorem firstPassageTime_eq_shortFirstPassageTime_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {ω : ProbabilityTheory.Env G}
    (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e) {x y : V} (hxy : TransGen G.Adj x y) :
    firstPassageTime G ω x y = shortFirstPassageTime G ω x y :=
  (isLeast_range_walkPassageTime hω hxy).csInf_eq

/-- Under `TransGen G.Adj x y` and nonnegative `ω`, `firstPassageTime G ω x y` equals the finite
`Finset.inf'` over `ShortNonemptyWalk G x y`. -/
theorem firstPassageTime_eq_inf'_shortNonemptyWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {ω : ProbabilityTheory.Env G}
    (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e) {x y : V} (hxy : TransGen G.Adj x y) :
    firstPassageTime G ω x y =
      Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (nonempty_shortNonemptyWalk_of_transGen hxy))
        fun w : ShortNonemptyWalk G x y ↦ walkPassageTime G ω w.1.1 := by
  have hne := shortNonemptyWalkFinset_nonempty_of_transGen hxy
  rw [firstPassageTime_eq_shortFirstPassageTime_of_nonneg hω hxy]
  simp only [shortFirstPassageTime_def, hne, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun w _ ↦ ?_
    exact Finset.inf'_le (fun u : NonemptyWalk G x y ↦ walkPassageTime G ω u.1)
      (mem_shortNonemptyWalkFinset.mpr w.2)
  · refine Finset.le_inf' _ _ fun w hw ↦ ?_
    exact Finset.inf'_le (fun u : ShortNonemptyWalk G x y ↦ walkPassageTime G ω u.1.1)
      (Finset.mem_univ ⟨w, mem_shortNonemptyWalkFinset.mp hw⟩)

/-- **Attainment of first passage time**: on a finite digraph with `TransGen G.Adj x y` and
nonnegative `ω`, there exists a non-empty walk `w` of length `≤ Fintype.card V` achieving
`walkPassageTime G ω w.1 = firstPassageTime G ω x y`. -/
theorem exists_nonemptyWalk_firstPassageTime_eq {V : Type*} [Fintype V] {G : Digraph V}
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e)
    {x y : V} (hxy : TransGen G.Adj x y) :
    ∃ w : NonemptyWalk G x y,
      w.1.length ≤ Fintype.card V ∧ walkPassageTime G ω w.1 = firstPassageTime G ω x y := by
  classical
  have hne := shortNonemptyWalkFinset_nonempty_of_transGen hxy
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hne fun w : NonemptyWalk G x y ↦ walkPassageTime G ω w.1
  refine ⟨w₀, mem_shortNonemptyWalkFinset.mp hw₀_mem, ?_⟩
  rw [firstPassageTime_eq_shortFirstPassageTime_of_nonneg hω hxy]
  simp [shortFirstPassageTime_def, hne, hw₀_eq]

/-- Every non-empty walk from `x` to `y` has passage time at least `firstPassageTime G ω x y` when
`ω` is nonnegative. -/
theorem firstPassageTime_le_walkPassageTime {V : Type*} [Finite V] {G : Digraph V}
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e)
    {x y : V} (w : NonemptyWalk G x y) :
    firstPassageTime G ω x y ≤ walkPassageTime G ω w.1 := by
  classical
  let _ := Fintype.ofFinite V
  have hxy := transGen_of_nonemptyWalk w
  rw [firstPassageTime_eq_shortFirstPassageTime_of_nonneg hω hxy]
  exact (isLeast_range_walkPassageTime hω hxy).2 ⟨w, rfl⟩

/-- Greatest-lower-bound characterization of `firstPassageTime` on a finite digraph with
`TransGen G.Adj x y` and nonnegative `ω`. -/
theorem le_firstPassageTime_iff {V : Type*} [Finite V] {G : Digraph V}
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e)
    {x y : V} (hxy : TransGen G.Adj x y) {c : ℝ} :
    c ≤ firstPassageTime G ω x y ↔ ∀ w : NonemptyWalk G x y, c ≤ walkPassageTime G ω w.1 := by
  let _ := Fintype.ofFinite V
  refine ⟨fun hc w ↦ hc.trans (firstPassageTime_le_walkPassageTime hω w), fun hall ↦ ?_⟩
  obtain ⟨w₀, -, hw₀⟩ := exists_nonemptyWalk_firstPassageTime_eq hω hxy
  exact hw₀ ▸ hall w₀

/-- Nonnegativity of `firstPassageTime G ω x y` under `TransGen G.Adj x y` and nonnegative
`ω`. -/
theorem firstPassageTime_nonneg {V : Type*} [Finite V] {G : Digraph V}
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e)
    {x y : V} (hxy : TransGen G.Adj x y) :
    0 ≤ firstPassageTime G ω x y :=
  (le_firstPassageTime_iff hω hxy).mpr fun w ↦ walkPassageTime_nonneg hω w.1

/-- **Triangle inequality** for `firstPassageTime` over non-empty walks (`x →+ y →+ z`). -/
theorem firstPassageTime_le_add {V : Type*} [Finite V] {G : Digraph V}
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e)
    {x y z : V} (hxy : TransGen G.Adj x y) (hyz : TransGen G.Adj y z) :
    firstPassageTime G ω x z ≤ firstPassageTime G ω x y + firstPassageTime G ω y z := by
  let _ := Fintype.ofFinite V
  obtain ⟨w₁, -, hw₁⟩ := exists_nonemptyWalk_firstPassageTime_eq hω hxy
  obtain ⟨w₂, -, hw₂⟩ := exists_nonemptyWalk_firstPassageTime_eq hω hyz
  let w : NonemptyWalk G x z := ⟨w₁.1.comp w₂.1, by
    rw [arrowWalk_length_comp]
    exact Nat.le_add_right_of_le w₁.2⟩
  calc firstPassageTime G ω x z ≤ walkPassageTime G ω w.1 :=
        firstPassageTime_le_walkPassageTime hω w
    _ = walkPassageTime G ω w₁.1 + walkPassageTime G ω w₂.1 := walkPassageTime_append G ω w₁.1 w₂.1
    _ = firstPassageTime G ω x y + firstPassageTime G ω y z := by rw [hw₁, hw₂]

/-- **First-step Bellman equation** for `firstPassageTime`: on a finite strongly connected
digraph (`∀ u v, TransGen G.Adj u v`) with nonnegative environment `ω`, `firstPassageTime G ω x y`
equals the minimum over `e : G.OutEdge x` of
`ω x e + if e.1.1.2 = y then 0 else firstPassageTime G ω e.1.1.2 y`. -/
theorem firstPassageTime_eq_inf'_outEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ u v : V, TransGen G.Adj u v)
    {ω : ProbabilityTheory.Env G} (hω : ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e) (x y : V) :
    firstPassageTime G ω x y =
      Finset.univ.inf'
        (Digraph.nonempty_outEdge_of_transGen hconn x |> Finset.univ_nonempty_iff.mpr)
        fun e : G.OutEdge x ↦
          ω x e + if e.1.1.2 = y then 0 else firstPassageTime G ω e.1.1.2 y := by
  have hout_eq (e : G.OutEdge x) :
      (⟨⟨(x, e.1.1.2), Digraph.OutEdge.adj_target e⟩, rfl⟩ : G.OutEdge x) = e := by
    rcases e with ⟨⟨⟨_, _⟩, _⟩, rfl⟩; rfl
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun e _ ↦ ?_
    by_cases hey : e.1.1.2 = y
    · simp only [hey, ↓reduceIte, add_zero]
      have hadj : G.Adj x y := hey ▸ Digraph.OutEdge.adj_target e
      let w₁ : NonemptyWalk G x y := ⟨(TauCeti.ArrowWalk.nil x).cons ⟨hadj⟩, Nat.le_refl 1⟩
      have hstep : walkPassageTime G ω w₁.1 = ω x e := by
        rcases e with ⟨⟨⟨_, target⟩, hadj₀⟩, rfl⟩
        cases hey
        simp [w₁]
      exact hstep ▸ firstPassageTime_le_walkPassageTime hω w₁
    · simp only [hey, ↓reduceIte]
      obtain ⟨q, -, hq⟩ := exists_nonemptyWalk_firstPassageTime_eq hω (hconn e.1.1.2 y)
      let step : TauCeti.ArrowWalk G.AdjHom x e.1.1.2 :=
        (TauCeti.ArrowWalk.nil x).cons ⟨Digraph.OutEdge.adj_target e⟩
      let w : NonemptyWalk G x y := ⟨step.comp q.1, by
        rw [arrowWalk_length_comp]
        exact Nat.le_add_left_of_le q.2⟩
      calc firstPassageTime G ω x y ≤ walkPassageTime G ω w.1 :=
            firstPassageTime_le_walkPassageTime hω w
        _ = ω x e + walkPassageTime G ω q.1 := by
            simp [w, step, walkPassageTime_append, hout_eq e]
        _ = ω x e + firstPassageTime G ω e.1.1.2 y := by rw [hq]
  · refine (le_firstPassageTime_iff hω (hconn x y)).mpr fun w ↦ ?_
    obtain ⟨e, q, hq_eq⟩ := nonemptyWalk_first_step w
    have htime : walkPassageTime G ω w.1 = ω x e + walkPassageTime G ω q := by
      rw [hq_eq, walkPassageTime_append, walkPassageTime_cons, walkPassageTime_nil, zero_add,
        hout_eq e]
    rw [htime]
    refine (Finset.inf'_le (fun e' : G.OutEdge x ↦
      ω x e' + if e'.1.1.2 = y then 0 else firstPassageTime G ω e'.1.1.2 y)
      (Finset.mem_univ e)).trans (add_le_add le_rfl ?_)
    by_cases hey : e.1.1.2 = y
    · simp only [hey, ↓reduceIte]
      exact walkPassageTime_nonneg hω q
    · simp only [hey, ↓reduceIte]
      have hq_pos : 1 ≤ q.length := by
        by_contra! hlt
        exact hey (@Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ _ _ q (Nat.lt_one_iff.mp hlt))
      exact firstPassageTime_le_walkPassageTime hω ⟨q, hq_pos⟩

/-- Under `beEnvMeasure G a` and `TransGen G.Adj x y`, `firstPassageTime G · x y` agrees
almost everywhere with the globally continuous function `shortFirstPassageTime G · x y`. -/
theorem ae_firstPassageTime_eq_shortFirstPassageTime_beEnvMeasure {V : Type*} [Fintype V]
    [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] (a : G.Edge → ℝ)
    {x y : V} (hxy : TransGen G.Adj x y) :
    (fun ω ↦ firstPassageTime G ω x y) =ᵐ[beEnvMeasure G a]
      fun ω ↦ shortFirstPassageTime G ω x y := by
  filter_upwards [ae_nonneg_beEnvMeasure G a] with ω hω
  exact firstPassageTime_eq_shortFirstPassageTime_of_nonneg hω hxy

/-- `ω ↦ firstPassageTime G ω x y` is `AEMeasurable` with respect to `beEnvMeasure G a` whenever
`TransGen G.Adj x y`. -/
theorem aemeasurable_firstPassageTime_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (a : G.Edge → ℝ) {x y : V}
    (hxy : TransGen G.Adj x y) :
    AEMeasurable (fun ω ↦ firstPassageTime G ω x y) (beEnvMeasure G a) :=
  (measurable_shortFirstPassageTime G x y).aemeasurable.congr
    (ae_firstPassageTime_eq_shortFirstPassageTime_beEnvMeasure a hxy).symm

/-- `ω ↦ firstPassageTime G ω x y` is `AEStronglyMeasurable` with respect to `beEnvMeasure G a`
whenever `TransGen G.Adj x y`. -/
theorem aestronglyMeasurable_firstPassageTime_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (a : G.Edge → ℝ) {x y : V}
    (hxy : TransGen G.Adj x y) :
    AEStronglyMeasurable (fun ω ↦ firstPassageTime G ω x y) (beEnvMeasure G a) :=
  (continuous_shortFirstPassageTime G x y).aestronglyMeasurable.congr
    (ae_firstPassageTime_eq_shortFirstPassageTime_beEnvMeasure a hxy).symm

/-- `ω ↦ firstPassageTime G ω x y` is `NullMeasurable` with respect to `beEnvMeasure G a` whenever
`TransGen G.Adj x y`. -/
theorem nullMeasurable_firstPassageTime_beEnvMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (a : G.Edge → ℝ) {x y : V}
    (hxy : TransGen G.Adj x y) :
    NullMeasurable (fun ω ↦ firstPassageTime G ω x y) (beEnvMeasure G a) :=
  (aemeasurable_firstPassageTime_beEnvMeasure a hxy).nullMeasurable

end ShortWalkReduction

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

section Fin3Witnesses

/-- Environment on `ProbabilityTheory.bidirCycleFin3` assigning passage time `1` to each clockwise
arc `x → x + 1` and `5` to each counterclockwise arc `x → x + 2`. -/
noncomputable def shortcutEnvFin3 : ProbabilityTheory.Env ProbabilityTheory.bidirCycleFin3 :=
  fun x ↦ WithLp.toLp 2 fun e ↦ if e.1.1.2 = x + 1 then (1 : ℝ) else (5 : ℝ)

/-- Definitional unfolding of `shortcutEnvFin3`. -/
theorem shortcutEnvFin3_def :
    shortcutEnvFin3 =
      fun x ↦ WithLp.toLp 2 fun e ↦ if e.1.1.2 = x + 1 then (1 : ℝ) else (5 : ℝ) := rfl

/-- Pointwise evaluation of `shortcutEnvFin3`. -/
@[simp, grind =]
theorem shortcutEnvFin3_apply (x : Fin 3) (e : ProbabilityTheory.bidirCycleFin3.OutEdge x) :
    shortcutEnvFin3 x e = if e.1.1.2 = x + 1 then (1 : ℝ) else (5 : ℝ) := rfl

private lemma transGen_bidirCycleFin3 (x y : Fin 3) :
    TransGen ProbabilityTheory.bidirCycleFin3.Adj x y := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : ProbabilityTheory.bidirCycleFin3.Adj x (x + 1) := by fin_cases x <;> decide
    have h2 : ProbabilityTheory.bidirCycleFin3.Adj (x + 1) x := by fin_cases x <;> decide
    exact (TransGen.single h1).tail h2
  · exact TransGen.single hxy

private lemma shortcutEnvFin3_nonneg (x : Fin 3)
    (e : ProbabilityTheory.bidirCycleFin3.OutEdge x) :
    0 ≤ shortcutEnvFin3 x e := by
  rw [shortcutEnvFin3_apply]; split_ifs <;> norm_num


/-- Concrete `[Nontrivial]` witness for `firstPassageTime` on `bidirCycleFin3`:
`firstPassageTime bidirCycleFin3 shortcutEnvFin3 0 2 = 2`, strictly positive and strictly smaller
than the direct single-edge cost `5` of `0 → 2` (via the two-step shortcut `0 → 1 → 2` of cost
`1 + 1 = 2`), while the return time `firstPassageTime bidirCycleFin3 shortcutEnvFin3 0 0 = 3` is
achieved by the three-step cycle `0 → 1 → 2 → 0`. -/
theorem bidirCycleFin3_firstPassageTime_witness :
    ∃ h02 : ProbabilityTheory.bidirCycleFin3.Adj 0 2,
      shortcutEnvFin3 0 ⟨⟨(0, 2), h02⟩, rfl⟩ = 5 ∧
        firstPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3 0 2 = 2 ∧
        0 < firstPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3 0 2 ∧
        firstPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3 0 2 <
          shortcutEnvFin3 0 ⟨⟨(0, 2), h02⟩, rfl⟩ ∧
        firstPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3 0 0 = 3 := by
  have h01 : ProbabilityTheory.bidirCycleFin3.Adj 0 1 := by decide
  have h02 : ProbabilityTheory.bidirCycleFin3.Adj 0 2 := by decide
  have h12 : ProbabilityTheory.bidirCycleFin3.Adj 1 2 := by decide
  have h20 : ProbabilityTheory.bidirCycleFin3.Adj 2 0 := by decide
  have hdir : shortcutEnvFin3 0 ⟨⟨(0, 2), h02⟩, rfl⟩ = 5 := by
    simp [shortcutEnvFin3_apply]
  have hge_len {u v : Fin 3} (w : TauCeti.ArrowWalk ProbabilityTheory.bidirCycleFin3.AdjHom u v) :
      (w.length : ℝ) ≤ walkPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3 w := by
    induction w with
    | nil => simp
    | @cons b c p e ih =>
      rw [walkPassageTime_cons, arrowWalk_length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ shortcutEnvFin3 b ⟨⟨(b, c), e.down⟩, rfl⟩ := by
        rw [shortcutEnvFin3_apply]; split_ifs <;> norm_num
      linarith
  have hfpt02 : firstPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3 0 2 = 2 := by
    refine le_antisymm ?_ ?_
    · let w₂ : NonemptyWalk ProbabilityTheory.bidirCycleFin3 0 2 :=
        ⟨((TauCeti.ArrowWalk.nil (Q := ProbabilityTheory.bidirCycleFin3.AdjHom) 0).cons
          ⟨h01⟩).cons ⟨h12⟩, by rw [arrowWalk_length_cons]; exact Nat.le_add_left 1 _⟩
      refine (firstPassageTime_le_walkPassageTime shortcutEnvFin3_nonneg w₂).trans_eq ?_
      simp [w₂, shortcutEnvFin3_apply]
      norm_num
    · refine (le_firstPassageTime_iff shortcutEnvFin3_nonneg (transGen_bidirCycleFin3 0 2)).mpr
        fun ⟨w, hw⟩ ↦ ?_
      cases w with
      | @cons b _ p e =>
        cases p with
        | nil =>
          have h5 : walkPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3
              ((TauCeti.ArrowWalk.nil 0).cons e) = 5 := by
            simp [shortcutEnvFin3_apply]
          linarith
        | cons p₀ e₀ =>
          have hlen : (2 : ℝ) ≤
              TauCeti.ArrowWalk.length (Q := ProbabilityTheory.bidirCycleFin3.AdjHom)
                (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons p₀ e₀) e) := by
            rw [arrowWalk_length_cons, arrowWalk_length_cons]
            exact_mod_cast
              (show 2 ≤ TauCeti.ArrowWalk.length
                (Q := ProbabilityTheory.bidirCycleFin3.AdjHom) p₀ + 1 + 1 by omega)
          exact hlen.trans (hge_len _)
  have hfpt00 : firstPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3 0 0 = 3 := by
    refine le_antisymm ?_ ?_
    · let c₃ : NonemptyWalk ProbabilityTheory.bidirCycleFin3 0 0 :=
        ⟨(((TauCeti.ArrowWalk.nil (Q := ProbabilityTheory.bidirCycleFin3.AdjHom) 0).cons
          ⟨h01⟩).cons ⟨h12⟩).cons ⟨h20⟩,
          by rw [arrowWalk_length_cons]; exact Nat.le_add_left 1 _⟩
      refine (firstPassageTime_le_walkPassageTime shortcutEnvFin3_nonneg c₃).trans_eq ?_
      simp [c₃, shortcutEnvFin3_apply]
      norm_num
    · refine (le_firstPassageTime_iff shortcutEnvFin3_nonneg (transGen_bidirCycleFin3 0 0)).mpr
        fun ⟨w, hw⟩ ↦ ?_
      cases w with
      | nil => simp at hw
      | @cons b _ p e =>
        cases p with
        | nil => exact absurd e.down (by decide)
        | @cons a _ p₀ e₀ =>
          cases p₀ with
          | nil =>
            have h6 : walkPassageTime ProbabilityTheory.bidirCycleFin3 shortcutEnvFin3
                (((TauCeti.ArrowWalk.nil 0).cons e₀).cons e) = 6 := by
              fin_cases b
              · exact absurd e.down (by decide)
              · simp [shortcutEnvFin3_apply]; norm_num
              · simp [shortcutEnvFin3_apply]; norm_num
            linarith
          | cons p₁ e₁ =>
            have hlen : (3 : ℝ) ≤
                TauCeti.ArrowWalk.length (Q := ProbabilityTheory.bidirCycleFin3.AdjHom)
                  (TauCeti.ArrowWalk.cons
                    (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons p₁ e₁) e₀) e) := by
              rw [arrowWalk_length_cons, arrowWalk_length_cons, arrowWalk_length_cons]
              exact_mod_cast
                (show 3 ≤ TauCeti.ArrowWalk.length
                  (Q := ProbabilityTheory.bidirCycleFin3.AdjHom) p₁ + 1 + 1 + 1 by omega)
            exact hlen.trans (hge_len _)
  exact ⟨h02, hdir, hfpt02, by linarith, by linarith, hfpt00⟩

end Fin3Witnesses

end Papers.arxiv_2310_17123
