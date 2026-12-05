module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Combinatorial Characterization for Global Identifiability of Separable Networks with Partial
   Excitation and Measurement", arXiv:2309.14892 (v1), https://arxiv.org/abs/2309.14892v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14892.Separable

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Cyclic Separable Network Benchmark and Nonzero-Repetition Identifiability

This module formalizes the 16-node cyclic separable network example from `arXiv:2309.14892v1`,
computes the exact 3-element monomial fiber `Π_{μ*}` of a realizable edge-multiplicity monomial
`μ*`, evaluates its signed repetition `r(μ*) = +1 + (-1) + (+1) = 1 ≠ 0`, and deduces generic
global, local, and decoupled identifiability under standard Lean axioms.

Notice that in `BijectivePathCollection.monomial`, each monomial records the edge multiplicities
of the prefix and suffix walks (not the unknown bridge edges themselves), matching
`eq:detK_sum_sigma_pi`; accordingly `fig1StarMonomial` assigns multiplicity `1` to the 12 known
edges traversed by the prefix and suffix walks and `0` to the remaining 12 edges (the 4 unknown
edges and 8 unused known edges), while the 4 full `totalWalk`s traverse the 16 edges of
`fig1TotalWalkEdges`.

## Main declarations

* `Fig1Node`, `fig1NodeEquivFin`, `fig1Network`: the 16-vertex dynamical network with
  `n_B = 2` excited nodes, `n_C = 2` measured nodes, `m_∘ = 4 = n_B * n_C` unknown edges, and
  `20` known edges.
* `fig1Network_isSeparablePartition`, `fig1Network_isSeparable`: proof that `fig1Network` is
  separable via the right-subgraph partition `fig1RightPartition`.
* `fig1DirectedCycle`, `fig1Network_hasDirectedCycle`: explicit directed 3-cycle `mr → n4 → nr → mr`
  inside the measured subgraph of `fig1Network`.
* `fig1StarMonomial`, `fig1Coll₁`, `fig1Coll₂`, `fig1Coll₃`: the witness degree-12 monomial `μ*`
  and its three realizing bijective path collections.
* `fig1Network_finsetPathCollectionsWithMonomial_eq`, `fig1Network_repetition_star`,
  `fig1Network_repetition_star_ne_zero`: exact 3-element fiber
  `Π_{μ*} = {fig1Coll₁, fig1Coll₂, fig1Coll₃}` and signed repetition `r(μ*) = 1 ≠ 0`.
* `fig1Network_exists_det_ne_zero`, `fig1Network_isGenericallyGloballyIdentifiable`,
  `fig1Network_isGenericallyLocallyIdentifiable`, `fig1Network_isGenericallyDecoupledIdentifiable`:
  existence of a stable matrix with `det K ≠ 0` and generic global, local, and decoupled
  identifiability of `fig1Network`.

## Source correspondence

From `arXiv:2309.14892v1`:

* Section III (`3-separable.tex`, lines 7–62), Figure 1 (`fig:separable_ex`):
  `Fig1Node`, `fig1Network`, `fig1Network_isSeparable`, `fig1Network_hasDirectedCycle`.
* Section III (`3-separable.tex`), Theorem 3.1 (`thm:identif_separable_detK`), and
  Section IV (`4-combi.tex`), Theorem 4.1 (`thm:combinatorial_charac`):
  `fig1StarMonomial`, `fig1Coll₁`, `fig1Coll₂`, `fig1Coll₃`,
  `fig1Network_finsetPathCollectionsWithMonomial_eq`, `fig1Network_repetition_star`,
  `fig1Network_exists_det_ne_zero`, `fig1Network_isGenericallyGloballyIdentifiable`,
  `fig1Network_isGenericallyLocallyIdentifiable`, `fig1Network_isGenericallyDecoupledIdentifiable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_14892

/-! ### 1. Sixteen-Vertex Cyclic Separable Network -/

/-- The sixteen vertices of the benchmark cyclic separable network: excited nodes `n1`, `n2`,
measured nodes `n3`, `n4`, internal excited-subgraph nodes `ml`, `nl`, unknown-edge sources
`al`, `bl`, `cl`, `dl`, unknown-edge targets `ar`, `br`, `cr`, `dr`, and internal
measured-subgraph nodes `mr`, `nr`. -/
inductive Fig1Node
  | n1 | n2 | ml | nl | al | bl | cl | dl
  | ar | br | cr | dr | mr | nr | n3 | n4
  deriving DecidableEq, Repr

/-- Canonical equivalence between `Fig1Node` and `Fin 16`. -/
def fig1NodeEquivFin : Fig1Node ≃ Fin 16 where
  toFun
    | .n1 => 0
    | .n2 => 1
    | .ml => 2
    | .nl => 3
    | .al => 4
    | .bl => 5
    | .cl => 6
    | .dl => 7
    | .ar => 8
    | .br => 9
    | .cr => 10
    | .dr => 11
    | .mr => 12
    | .nr => 13
    | .n3 => 14
    | .n4 => 15
  invFun i := match i.1 with
    | 0 => .n1
    | 1 => .n2
    | 2 => .ml
    | 3 => .nl
    | 4 => .al
    | 5 => .bl
    | 6 => .cl
    | 7 => .dl
    | 8 => .ar
    | 9 => .br
    | 10 => .cr
    | 11 => .dr
    | 12 => .mr
    | 13 => .nr
    | 14 => .n3
    | _ => .n4
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Fig1Node :=
  Fintype.ofEquiv (Fin 16) fig1NodeEquivFin.symm

/-- The 10 known directed edges internal to the excited subgraph `G_B`. -/
def fig1LeftKnownEdges : Finset (Fig1Node × Fig1Node) :=
  {(.n1, .ml), (.n2, .ml), (.ml, .bl), (.ml, .cl), (.n1, .al),
   (.n2, .dl), (.n2, .nl), (.ml, .nl), (.nl, .dl), (.cl, .nl)}

/-- The 10 known directed edges internal to the measured subgraph `G_C`. -/
def fig1RightKnownEdges : Finset (Fig1Node × Fig1Node) :=
  {(.br, .mr), (.ar, .mr), (.mr, .n3), (.mr, .n4), (.cr, .n3),
   (.dr, .n4), (.n4, .nr), (.dr, .nr), (.nr, .cr), (.nr, .mr)}

/-- The 4 unknown directed bridge edges directed from `G_B` into `G_C`. -/
def fig1UnknownEdges : Finset (Fig1Node × Fig1Node) :=
  {(.al, .ar), (.bl, .br), (.cl, .cr), (.dl, .dr)}

/-- The 16-vertex cyclic separable dynamical network with `n_B = 2` excited nodes, `n_C = 2`
measured nodes, `m_∘ = 4` unknown bridge edges, and `20` known internal edges. -/
def fig1Network : DynamicalNetwork Fig1Node where
  knownEdges := fig1LeftKnownEdges ∪ fig1RightKnownEdges
  unknownEdges := fig1UnknownEdges
  disjoint_edges := by decide
  excitedNodes := {.n1, .n2}
  measuredNodes := {.n3, .n4}

theorem fig1Network_numExcited : fig1Network.numExcited = 2 := by
  decide

theorem fig1Network_numMeasured : fig1Network.numMeasured = 2 := by
  decide

theorem fig1Network_numUnknown : fig1Network.numUnknown = 4 := by
  decide

theorem fig1Network_numUnknown_eq :
    fig1Network.numUnknown = fig1Network.numExcited * fig1Network.numMeasured := by
  decide

theorem fig1Network_card_knownEdges : fig1Network.knownEdges.card = 20 := by
  decide

theorem fig1Network_card_allEdges : fig1Network.allEdges.card = 24 := by
  decide

/-- The 8-vertex measured-side subset isolating `G_C` from `G_B`. -/
def fig1RightPartition : Finset Fig1Node :=
  {.ar, .br, .cr, .dr, .mr, .nr, .n3, .n4}

theorem fig1Network_isSeparablePartition :
    fig1Network.IsSeparablePartition fig1RightPartition := by
  rw [DynamicalNetwork.isSeparablePartition_def]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [fig1Network, fig1LeftKnownEdges, fig1RightKnownEdges, fig1RightPartition]
  · simp [fig1Network, fig1UnknownEdges, fig1RightPartition]

theorem fig1Network_isSeparable : fig1Network.IsSeparable :=
  ⟨fig1RightPartition, fig1Network_isSeparablePartition⟩

/-- Explicit directed 3-cycle `mr → n4 → nr → mr` in the measured subgraph of `fig1Network`. -/
def fig1DirectedCycle : fig1Network.NetworkWalk .mr .mr :=
  (((TauCeti.ArrowWalk.nil Fig1Node.mr).cons
      (⟨by rw [DynamicalNetwork.toDigraph_adj]; decide⟩ :
        fig1Network.toDigraph.AdjHom .mr .n4)).cons
      (⟨by rw [DynamicalNetwork.toDigraph_adj]; decide⟩ :
        fig1Network.toDigraph.AdjHom .n4 .nr)).cons
      (⟨by rw [DynamicalNetwork.toDigraph_adj]; decide⟩ :
        fig1Network.toDigraph.AdjHom .nr .mr)

theorem fig1DirectedCycle_isCycle : TauCeti.ArrowWalk.IsCycle fig1DirectedCycle := by
  rw [TauCeti.ArrowWalk.isCycle_def]
  refine ⟨by decide, ?_⟩
  change ([Fig1Node.n4, .nr, .mr] : List Fig1Node).Nodup
  decide

theorem fig1Network_hasDirectedCycle :
    ∃ (v : Fig1Node) (c : fig1Network.NetworkWalk v v),
      TauCeti.ArrowWalk.IsCycle c ∧ c.length = 3 :=
  ⟨.mr, fig1DirectedCycle, fig1DirectedCycle_isCycle, rfl⟩

/-! ### 2. Witness Monomial and Three Realizing Path Collections -/

/-- Canonical unknown edge `al → ar` in `fig1Network`. -/
def fig1UnkAl : fig1Network.unknownEdges := ⟨(.al, .ar), by decide⟩

/-- Canonical unknown edge `bl → br` in `fig1Network`. -/
def fig1UnkBl : fig1Network.unknownEdges := ⟨(.bl, .br), by decide⟩

/-- Canonical unknown edge `cl → cr` in `fig1Network`. -/
def fig1UnkCl : fig1Network.unknownEdges := ⟨(.cl, .cr), by decide⟩

/-- Canonical unknown edge `dl → dr` in `fig1Network`. -/
def fig1UnkDl : fig1Network.unknownEdges := ⟨(.dl, .dr), by decide⟩

/-- Canonical excited node `n1` in `fig1Network`. -/
def fig1ExcN1 : fig1Network.excitedNodes := ⟨.n1, by decide⟩

/-- Canonical excited node `n2` in `fig1Network`. -/
def fig1ExcN2 : fig1Network.excitedNodes := ⟨.n2, by decide⟩

/-- Canonical measured node `n3` in `fig1Network`. -/
def fig1MeasN3 : fig1Network.measuredNodes := ⟨.n3, by decide⟩

/-- Canonical measured node `n4` in `fig1Network`. -/
def fig1MeasN4 : fig1Network.measuredNodes := ⟨.n4, by decide⟩

private lemma eq_unk_cases (α : fig1Network.unknownEdges) :
    α = fig1UnkAl ∨ α = fig1UnkBl ∨ α = fig1UnkCl ∨ α = fig1UnkDl := by
  have hm := α.2
  simp only [fig1Network, fig1UnknownEdges, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h
  · left; exact Subtype.ext h
  · right; left; exact Subtype.ext h
  · right; right; left; exact Subtype.ext h
  · right; right; right; exact Subtype.ext h

private lemma forall_unknownEdges {P : fig1Network.unknownEdges → Prop}
    (ha : P fig1UnkAl) (hb : P fig1UnkBl) (hc : P fig1UnkCl) (hd : P fig1UnkDl) :
    ∀ α, P α := by
  intro α
  rcases eq_unk_cases α with rfl | rfl | rfl | rfl <;> assumption

private lemma not_all_unk_ne (α : fig1Network.unknownEdges)
    (h1 : α ≠ fig1UnkAl) (h2 : α ≠ fig1UnkBl) (h3 : α ≠ fig1UnkCl) (h4 : α ≠ fig1UnkDl) :
    False := by
  rcases eq_unk_cases α with rfl | rfl | rfl | rfl <;> contradiction

private lemma fig1_sum_unknownEdges {M : Type*} [AddCommMonoid M]
    (f : fig1Network.unknownEdges → M) :
    (∑ α : fig1Network.unknownEdges, f α) =
      f fig1UnkAl + f fig1UnkBl + f fig1UnkCl + f fig1UnkDl := by
  have huniv : (Finset.univ : Finset fig1Network.unknownEdges) =
      {fig1UnkAl, fig1UnkBl, fig1UnkCl, fig1UnkDl} := by decide
  have h1 : fig1UnkAl ∉ ({fig1UnkBl, fig1UnkCl, fig1UnkDl} :
      Finset fig1Network.unknownEdges) := by decide
  have h2 : fig1UnkBl ∉ ({fig1UnkCl, fig1UnkDl} : Finset fig1Network.unknownEdges) := by decide
  have h3 : fig1UnkCl ∉ ({fig1UnkDl} : Finset fig1Network.unknownEdges) := by decide
  rw [huniv, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  abel

/-- The 12 known edges traversed by the prefix and suffix walks of the witness monomial `μ*`. -/
def fig1StarEdges : Finset (Fig1Node × Fig1Node) :=
  {(.n1, .ml), (.n2, .ml), (.ml, .bl), (.ml, .cl), (.n1, .al), (.n2, .dl),
   (.ar, .mr), (.br, .mr), (.cr, .n3), (.dr, .n4), (.mr, .n3), (.mr, .n4)}

/-- The 8 unused known edges receiving multiplicity `0` in `fig1StarMonomial`. -/
def fig1UnusedKnownEdges : Finset (Fig1Node × Fig1Node) :=
  {(.n2, .nl), (.ml, .nl), (.nl, .dl), (.cl, .nl),
   (.n4, .nr), (.dr, .nr), (.nr, .cr), (.nr, .mr)}

/-- The 16 edges traversed by the full `totalWalk`s of the three witness collections (combining
the 12 known edges of `fig1StarEdges` and the 4 unknown bridge edges). -/
def fig1TotalWalkEdges : Finset (Fig1Node × Fig1Node) :=
  fig1StarEdges ∪ fig1UnknownEdges

theorem fig1StarEdges_card : fig1StarEdges.card = 12 := by
  decide

theorem fig1TotalWalkEdges_card : fig1TotalWalkEdges.card = 16 := by
  decide

theorem fig1StarEdges_disjoint_unused : Disjoint fig1StarEdges fig1UnusedKnownEdges := by
  decide

theorem fig1StarEdges_union_unused_eq :
    fig1StarEdges ∪ fig1UnusedKnownEdges = fig1Network.knownEdges := by
  decide

/-- The witness degree-12 edge-multiplicity monomial `μ* : fig1Network.allEdges →₀ ℕ`, giving
multiplicity `1` to each of the 12 known edges in `fig1StarEdges` and `0` to the 4 unknown edges
and 8 unused known edges. -/
noncomputable def fig1StarMonomial : fig1Network.allEdges →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ed ↦ if ed.1 ∈ fig1StarEdges then 1 else 0

theorem fig1StarMonomial_def :
    fig1StarMonomial =
      Finsupp.equivFunOnFinite.symm fun ed ↦ if ed.1 ∈ fig1StarEdges then 1 else 0 := rfl

@[simp, grind =]
theorem fig1StarMonomial_apply (ed : fig1Network.allEdges) :
    fig1StarMonomial ed = if ed.1 ∈ fig1StarEdges then 1 else 0 := rfl

/-- The 12 known edges of `fig1StarEdges` lifted to `fig1Network.allEdges`. -/
def fig1StarAllEdges : Finset fig1Network.allEdges :=
  fig1Network.allEdges.attach.filter fun ed ↦ ed.1 ∈ fig1StarEdges

theorem fig1StarMonomial_eq_sum :
    fig1StarMonomial = ∑ ed ∈ fig1StarAllEdges, Finsupp.single ed 1 := by
  ext ed
  rw [fig1StarMonomial_apply, Finset.sum_apply']
  simp only [Finsupp.single_apply]
  have heq : (∑ x ∈ fig1StarAllEdges, if x = ed then (1 : ℕ) else 0) =
      if ed ∈ fig1StarAllEdges then 1 else 0 := by
    rw [Finset.sum_ite_eq']
  rw [heq]
  by_cases hmem : ed.1 ∈ fig1StarEdges
  · have ha : ed ∈ fig1StarAllEdges := by
      simp [fig1StarAllEdges, hmem]
    simp [hmem, ha]
  · have hna : ed ∉ fig1StarAllEdges := by
      simp [fig1StarAllEdges, hmem]
    simp [hmem, hna]

theorem fig1StarMonomial_sum :
    ∑ ed : fig1Network.allEdges, fig1StarMonomial ed = 12 := by
  rw [fig1StarMonomial_eq_sum]
  simp_rw [Finset.sum_apply']
  rw [Finset.sum_comm]
  have h1 : ∀ x ∈ fig1StarAllEdges,
      (∑ ed : fig1Network.allEdges, Finsupp.single x 1 ed) = 1 := fun x _ ↦ by
    rw [Finset.sum_eq_single x]
    · simp
    · intro ed _ hed; simp [hed]
    · intro hnx; exact False.elim (hnx (Finset.mem_univ x))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  decide

/-- Reference assignation mapping `(al, ar) ↦ (n1, n3)`, `(bl, br) ↦ (n1, n4)`,
`(cl, cr) ↦ (n2, n3)`, `(dl, dr) ↦ (n2, n4)`. -/
def fig1RefAssignation : fig1Network.Assignation where
  toFun α :=
    if α = fig1UnkAl then (fig1ExcN1, fig1MeasN3)
    else if α = fig1UnkBl then (fig1ExcN1, fig1MeasN4)
    else if α = fig1UnkCl then (fig1ExcN2, fig1MeasN3)
    else (fig1ExcN2, fig1MeasN4)
  invFun p :=
    if p.1.1 = .n1 then (if p.2.1 = .n3 then fig1UnkAl else fig1UnkBl)
    else (if p.2.1 = .n3 then fig1UnkCl else fig1UnkDl)
  left_inv α := by
    rcases eq_unk_cases α with rfl | rfl | rfl | rfl <;> decide
  right_inv p := by
    rcases p with ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    have hb' : b = .n1 ∨ b = .n2 := by simpa [fig1Network] using hb
    have hc' : c = .n3 ∨ c = .n4 := by simpa [fig1Network] using hc
    rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      ext <;> simp [fig1ExcN1, fig1ExcN2, fig1MeasN3, fig1MeasN4,
        fig1UnkAl, fig1UnkBl, fig1UnkCl, fig1UnkDl]

private lemma fig1RefAssignation_al :
    fig1RefAssignation fig1UnkAl = (fig1ExcN1, fig1MeasN3) := by
  simp [fig1RefAssignation]

private lemma fig1RefAssignation_bl :
    fig1RefAssignation fig1UnkBl = (fig1ExcN1, fig1MeasN4) := by
  have h1 : fig1UnkBl ≠ fig1UnkAl := by decide
  simp [fig1RefAssignation, h1]

private lemma fig1RefAssignation_cl :
    fig1RefAssignation fig1UnkCl = (fig1ExcN2, fig1MeasN3) := by
  have h1 : fig1UnkCl ≠ fig1UnkAl := by decide
  have h2 : fig1UnkCl ≠ fig1UnkBl := by decide
  simp [fig1RefAssignation, h1, h2]

private lemma fig1RefAssignation_dl :
    fig1RefAssignation fig1UnkDl = (fig1ExcN2, fig1MeasN4) := by
  have h1 : fig1UnkDl ≠ fig1UnkAl := by decide
  have h2 : fig1UnkDl ≠ fig1UnkBl := by decide
  have h3 : fig1UnkDl ≠ fig1UnkCl := by decide
  simp [fig1RefAssignation, h1, h2, h3]

private lemma fig1RefAssignation_symm_n1_n3 :
    fig1RefAssignation.symm (fig1ExcN1, fig1MeasN3) = fig1UnkAl :=
  fig1RefAssignation.symm_apply_eq.mpr fig1RefAssignation_al.symm

private lemma fig1RefAssignation_symm_n1_n4 :
    fig1RefAssignation.symm (fig1ExcN1, fig1MeasN4) = fig1UnkBl :=
  fig1RefAssignation.symm_apply_eq.mpr fig1RefAssignation_bl.symm

private lemma fig1RefAssignation_symm_n2_n3 :
    fig1RefAssignation.symm (fig1ExcN2, fig1MeasN3) = fig1UnkCl :=
  fig1RefAssignation.symm_apply_eq.mpr fig1RefAssignation_cl.symm

private lemma fig1RefAssignation_symm_n2_n4 :
    fig1RefAssignation.symm (fig1ExcN2, fig1MeasN4) = fig1UnkDl :=
  fig1RefAssignation.symm_apply_eq.mpr fig1RefAssignation_dl.symm

private def chooseUnk {C : fig1Network.unknownEdges → Sort*}
    (ha : C fig1UnkAl) (hb : C fig1UnkBl) (hc : C fig1UnkCl) (hd : C fig1UnkDl)
    (α : fig1Network.unknownEdges) : C α :=
  if h1 : α = fig1UnkAl then h1 ▸ ha
  else if h2 : α = fig1UnkBl then h2 ▸ hb
  else if h3 : α = fig1UnkCl then h3 ▸ hc
  else if h4 : α = fig1UnkDl then h4 ▸ hd
  else False.elim (not_all_unk_ne α h1 h2 h3 h4)

private lemma chooseUnk_al {C : fig1Network.unknownEdges → Sort*}
    (ha : C fig1UnkAl) (hb : C fig1UnkBl) (hc : C fig1UnkCl) (hd : C fig1UnkDl) :
    chooseUnk ha hb hc hd fig1UnkAl = ha := by
  simp [chooseUnk]

private lemma chooseUnk_bl {C : fig1Network.unknownEdges → Sort*}
    (ha : C fig1UnkAl) (hb : C fig1UnkBl) (hc : C fig1UnkCl) (hd : C fig1UnkDl) :
    chooseUnk ha hb hc hd fig1UnkBl = hb := by
  have hne : fig1UnkBl ≠ fig1UnkAl := by decide
  simp [chooseUnk, hne]

private lemma chooseUnk_cl {C : fig1Network.unknownEdges → Sort*}
    (ha : C fig1UnkAl) (hb : C fig1UnkBl) (hc : C fig1UnkCl) (hd : C fig1UnkDl) :
    chooseUnk ha hb hc hd fig1UnkCl = hc := by
  have h1 : fig1UnkCl ≠ fig1UnkAl := by decide
  have h2 : fig1UnkCl ≠ fig1UnkBl := by decide
  simp [chooseUnk, h1, h2]

private lemma chooseUnk_dl {C : fig1Network.unknownEdges → Sort*}
    (ha : C fig1UnkAl) (hb : C fig1UnkBl) (hc : C fig1UnkCl) (hd : C fig1UnkDl) :
    chooseUnk ha hb hc hd fig1UnkDl = hd := by
  have h1 : fig1UnkDl ≠ fig1UnkAl := by decide
  have h2 : fig1UnkDl ≠ fig1UnkBl := by decide
  have h3 : fig1UnkDl ≠ fig1UnkCl := by decide
  simp [chooseUnk, h1, h2, h3]

private def walk1 {u v : Fig1Node} (h : (u, v) ∈ fig1Network.allEdges) :
    fig1Network.NetworkWalk u v :=
  (TauCeti.ArrowWalk.nil u).cons ⟨h⟩

private def walk2 {u w v : Fig1Node} (h1 : (u, w) ∈ fig1Network.allEdges)
    (h2 : (w, v) ∈ fig1Network.allEdges) :
    fig1Network.NetworkWalk u v :=
  ((TauCeti.ArrowWalk.nil u).cons ⟨h1⟩).cons ⟨h2⟩

@[simp]
private lemma walkEdgeCount_walk1 {u v : Fig1Node} (h : (u, v) ∈ fig1Network.allEdges) :
    fig1Network.walkEdgeCount (walk1 h) = Finsupp.single ⟨(u, v), h⟩ 1 := by
  simp [walk1]

@[simp]
private lemma walkEdgeCount_walk2 {u w v : Fig1Node} (h1 : (u, w) ∈ fig1Network.allEdges)
    (h2 : (w, v) ∈ fig1Network.allEdges) :
    fig1Network.walkEdgeCount (walk2 h1 h2) =
      Finsupp.single ⟨(u, w), h1⟩ 1 + Finsupp.single ⟨(w, v), h2⟩ 1 := by
  simp [walk2]

@[simp]
private lemma walkEdgeCount_cast_left {u₁ u₂ v : Fig1Node} (h : u₁ = u₂)
    (p : fig1Network.NetworkWalk u₂ v) :
    fig1Network.walkEdgeCount (h ▸ p) = fig1Network.walkEdgeCount p := by
  subst h
  rfl

@[simp]
private lemma walkEdgeCount_cast_right {u v₁ v₂ : Fig1Node} (h : v₁ = v₂)
    (p : fig1Network.NetworkWalk u v₁) :
    fig1Network.walkEdgeCount (h ▸ p) = fig1Network.walkEdgeCount p := by
  subst h
  rfl

@[no_expose] private def mkFig1Coll
    (sa sb sc sd : fig1Network.excitedNodes)
    (ea eb ec ed : fig1Network.measuredNodes)
    (pa : fig1Network.NetworkWalk sa.1 .al)
    (pb : fig1Network.NetworkWalk sb.1 .bl)
    (pc : fig1Network.NetworkWalk sc.1 .cl)
    (pd : fig1Network.NetworkWalk sd.1 .dl)
    (qa : fig1Network.NetworkWalk .ar ea.1)
    (qb : fig1Network.NetworkWalk .br eb.1)
    (qc : fig1Network.NetworkWalk .cr ec.1)
    (qd : fig1Network.NetworkWalk .dr ed.1)
    (hbij : Function.Bijective
      (fun α ↦ (chooseUnk (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd α,
        chooseUnk (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed α))) :
    fig1Network.BijectivePathCollection where
  startNode := chooseUnk (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd
  endNode := chooseUnk (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed
  prefixWalk := chooseUnk
    (C := fun α ↦ fig1Network.NetworkWalk
      (chooseUnk (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd α).1 α.1.1)
    (congrArg Subtype.val
      (chooseUnk_al (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd).symm ▸ pa)
    (congrArg Subtype.val
      (chooseUnk_bl (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd).symm ▸ pb)
    (congrArg Subtype.val
      (chooseUnk_cl (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd).symm ▸ pc)
    (congrArg Subtype.val
      (chooseUnk_dl (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd).symm ▸ pd)
  suffixWalk := chooseUnk
    (C := fun α ↦ fig1Network.NetworkWalk α.1.2
      (chooseUnk (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed α).1)
    (congrArg Subtype.val
      (chooseUnk_al (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed).symm ▸ qa)
    (congrArg Subtype.val
      (chooseUnk_bl (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed).symm ▸ qb)
    (congrArg Subtype.val
      (chooseUnk_cl (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed).symm ▸ qc)
    (congrArg Subtype.val
      (chooseUnk_dl (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed).symm ▸ qd)
  bijective := hbij

private lemma walkEdgeCount_eq_of_heq {u₁ u₂ v₁ v₂ : Fig1Node}
    {p : fig1Network.NetworkWalk u₁ v₁} {q : fig1Network.NetworkWalk u₂ v₂}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hpq : HEq p q) :
    fig1Network.walkEdgeCount p = fig1Network.walkEdgeCount q := by
  subst hu hv
  rw [eq_of_heq hpq]

private lemma vertices_eq_of_heq {u₁ u₂ v₁ v₂ : Fig1Node}
    {p : fig1Network.NetworkWalk u₁ v₁} {q : fig1Network.NetworkWalk u₂ v₂}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hpq : HEq p q) :
    p.vertices = q.vertices := by
  subst hu hv
  rw [eq_of_heq hpq]

private lemma mkFig1Coll_spec
    (sa sb sc sd : fig1Network.excitedNodes) (ea eb ec ed : fig1Network.measuredNodes)
    (pa : fig1Network.NetworkWalk sa.1 .al) (pb : fig1Network.NetworkWalk sb.1 .bl)
    (pc : fig1Network.NetworkWalk sc.1 .cl) (pd : fig1Network.NetworkWalk sd.1 .dl)
    (qa : fig1Network.NetworkWalk .ar ea.1) (qb : fig1Network.NetworkWalk .br eb.1)
    (qc : fig1Network.NetworkWalk .cr ec.1) (qd : fig1Network.NetworkWalk .dr ed.1)
    (hbij : Function.Bijective
      (fun α ↦ (chooseUnk (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd α,
        chooseUnk (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed α))) :
    (mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).monomial =
      (fig1Network.walkEdgeCount pa + fig1Network.walkEdgeCount qa) +
      (fig1Network.walkEdgeCount pb + fig1Network.walkEdgeCount qb) +
      (fig1Network.walkEdgeCount pc + fig1Network.walkEdgeCount qc) +
      (fig1Network.walkEdgeCount pd + fig1Network.walkEdgeCount qd) ∧
    ((mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).prefixWalk
      fig1UnkAl).vertices = pa.vertices ∧
    ((mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).prefixWalk
      fig1UnkBl).vertices = pb.vertices ∧
    ((mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).prefixWalk
      fig1UnkCl).vertices = pc.vertices ∧
    ((mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).prefixWalk
      fig1UnkDl).vertices = pd.vertices ∧
    ((mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).suffixWalk
      fig1UnkAl).vertices = qa.vertices ∧
    ((mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).suffixWalk
      fig1UnkBl).vertices = qb.vertices ∧
    ((mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).suffixWalk
      fig1UnkCl).vertices = qc.vertices ∧
    ((mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij).suffixWalk
      fig1UnkDl).vertices = qd.vertices := by
  let c := mkFig1Coll sa sb sc sd ea eb ec ed pa pb pc pd qa qb qc qd hbij
  have hpa : HEq (c.prefixWalk fig1UnkAl) pa := by
    dsimp only [c, mkFig1Coll]; exact (heq_of_eq (chooseUnk_al _ _ _ _)).trans HEq.rfl
  have hpb : HEq (c.prefixWalk fig1UnkBl) pb := by
    dsimp only [c, mkFig1Coll]; exact (heq_of_eq (chooseUnk_bl _ _ _ _)).trans HEq.rfl
  have hpc : HEq (c.prefixWalk fig1UnkCl) pc := by
    dsimp only [c, mkFig1Coll]; exact (heq_of_eq (chooseUnk_cl _ _ _ _)).trans HEq.rfl
  have hpd : HEq (c.prefixWalk fig1UnkDl) pd := by
    dsimp only [c, mkFig1Coll]; exact (heq_of_eq (chooseUnk_dl _ _ _ _)).trans HEq.rfl
  have hqa : HEq (c.suffixWalk fig1UnkAl) qa := by
    dsimp only [c, mkFig1Coll]; exact (heq_of_eq (chooseUnk_al _ _ _ _)).trans HEq.rfl
  have hqb : HEq (c.suffixWalk fig1UnkBl) qb := by
    dsimp only [c, mkFig1Coll]; exact (heq_of_eq (chooseUnk_bl _ _ _ _)).trans HEq.rfl
  have hqc : HEq (c.suffixWalk fig1UnkCl) qc := by
    dsimp only [c, mkFig1Coll]; exact (heq_of_eq (chooseUnk_cl _ _ _ _)).trans HEq.rfl
  have hqd : HEq (c.suffixWalk fig1UnkDl) qd := by
    dsimp only [c, mkFig1Coll]; exact (heq_of_eq (chooseUnk_dl _ _ _ _)).trans HEq.rfl
  have hsa1 : (c.startNode fig1UnkAl).1 = sa.1 := congrArg Subtype.val
    (chooseUnk_al (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd)
  have hsb1 : (c.startNode fig1UnkBl).1 = sb.1 := congrArg Subtype.val
    (chooseUnk_bl (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd)
  have hsc1 : (c.startNode fig1UnkCl).1 = sc.1 := congrArg Subtype.val
    (chooseUnk_cl (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd)
  have hsd1 : (c.startNode fig1UnkDl).1 = sd.1 := congrArg Subtype.val
    (chooseUnk_dl (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd)
  have hea1 : (c.endNode fig1UnkAl).1 = ea.1 := congrArg Subtype.val
    (chooseUnk_al (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed)
  have heb1 : (c.endNode fig1UnkBl).1 = eb.1 := congrArg Subtype.val
    (chooseUnk_bl (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed)
  have hec1 : (c.endNode fig1UnkCl).1 = ec.1 := congrArg Subtype.val
    (chooseUnk_cl (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed)
  have hed1 : (c.endNode fig1UnkDl).1 = ed.1 := congrArg Subtype.val
    (chooseUnk_dl (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed)
  refine ⟨?_,
    vertices_eq_of_heq hsa1 rfl hpa, vertices_eq_of_heq hsb1 rfl hpb,
    vertices_eq_of_heq hsc1 rfl hpc, vertices_eq_of_heq hsd1 rfl hpd,
    vertices_eq_of_heq rfl hea1 hqa, vertices_eq_of_heq rfl heb1 hqb,
    vertices_eq_of_heq rfl hec1 hqc, vertices_eq_of_heq rfl hed1 hqd⟩
  change c.monomial = _
  rw [DynamicalNetwork.BijectivePathCollection.monomial_def, fig1_sum_unknownEdges,
    walkEdgeCount_eq_of_heq hsa1 rfl hpa, walkEdgeCount_eq_of_heq hsb1 rfl hpb,
    walkEdgeCount_eq_of_heq hsc1 rfl hpc, walkEdgeCount_eq_of_heq hsd1 rfl hpd,
    walkEdgeCount_eq_of_heq rfl hea1 hqa, walkEdgeCount_eq_of_heq rfl heb1 hqb,
    walkEdgeCount_eq_of_heq rfl hec1 hqc, walkEdgeCount_eq_of_heq rfl hed1 hqd]
  rfl

private lemma bijective_of_tuples
    {p₁ p₂ p₃ p₄ : fig1Network.excitedNodes × fig1Network.measuredNodes}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    Function.Bijective
      (fun α ↦ (chooseUnk (C := fun _ ↦ fig1Network.excitedNodes) p₁.1 p₂.1 p₃.1 p₄.1 α,
        chooseUnk (C := fun _ ↦ fig1Network.measuredNodes) p₁.2 p₂.2 p₃.2 p₄.2 α)) := by
  let f : fig1Network.unknownEdges → fig1Network.excitedNodes × fig1Network.measuredNodes :=
    fun α ↦ (chooseUnk (C := fun _ ↦ fig1Network.excitedNodes) p₁.1 p₂.1 p₃.1 p₄.1 α,
      chooseUnk (C := fun _ ↦ fig1Network.measuredNodes) p₁.2 p₂.2 p₃.2 p₄.2 α)
  have hf1 : f fig1UnkAl = p₁ := by
    simp [f, chooseUnk_al]
  have hf2 : f fig1UnkBl = p₂ := by
    simp [f, chooseUnk_bl]
  have hf3 : f fig1UnkCl = p₃ := by
    simp [f, chooseUnk_cl]
  have hf4 : f fig1UnkDl = p₄ := by
    simp [f, chooseUnk_dl]
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases eq_unk_cases x with rfl | rfl | rfl | rfl <;>
      rcases eq_unk_cases y with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (h12 (hf1.symm.trans (hxy.trans hf2)))
    · exact False.elim (h13 (hf1.symm.trans (hxy.trans hf3)))
    · exact False.elim (h14 (hf1.symm.trans (hxy.trans hf4)))
    · exact False.elim (h12.symm (hf2.symm.trans (hxy.trans hf1)))
    · rfl
    · exact False.elim (h23 (hf2.symm.trans (hxy.trans hf3)))
    · exact False.elim (h24 (hf2.symm.trans (hxy.trans hf4)))
    · exact False.elim (h13.symm (hf3.symm.trans (hxy.trans hf1)))
    · exact False.elim (h23.symm (hf3.symm.trans (hxy.trans hf2)))
    · rfl
    · exact False.elim (h34 (hf3.symm.trans (hxy.trans hf4)))
    · exact False.elim (h14.symm (hf4.symm.trans (hxy.trans hf1)))
    · exact False.elim (h24.symm (hf4.symm.trans (hxy.trans hf2)))
    · exact False.elim (h34.symm (hf4.symm.trans (hxy.trans hf3)))
    · rfl
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by decide⟩

/-- First bijective path collection realizing `fig1StarMonomial`, corresponding to the reference
assignation `al ↦ (n1, n3)`, `bl ↦ (n1, n4)`, `cl ↦ (n2, n3)`, `dl ↦ (n2, n4)`. -/
@[no_expose] def fig1Coll₁ : fig1Network.BijectivePathCollection :=
  mkFig1Coll fig1ExcN1 fig1ExcN1 fig1ExcN2 fig1ExcN2
    fig1MeasN3 fig1MeasN4 fig1MeasN3 fig1MeasN4
    (walk1 (u := fig1ExcN1.1) (v := .al) (by dsimp [fig1ExcN1]; decide))
    (walk2 (u := fig1ExcN1.1) (w := .ml) (v := .bl)
      (by dsimp [fig1ExcN1]; decide) (by decide))
    (walk2 (u := fig1ExcN2.1) (w := .ml) (v := .cl)
      (by dsimp [fig1ExcN2]; decide) (by decide))
    (walk1 (u := fig1ExcN2.1) (v := .dl) (by dsimp [fig1ExcN2]; decide))
    (walk2 (u := .ar) (w := .mr) (v := fig1MeasN3.1)
      (by decide) (by dsimp [fig1MeasN3]; decide))
    (walk2 (u := .br) (w := .mr) (v := fig1MeasN4.1)
      (by decide) (by dsimp [fig1MeasN4]; decide))
    (walk1 (u := .cr) (v := fig1MeasN3.1) (by dsimp [fig1MeasN3]; decide))
    (walk1 (u := .dr) (v := fig1MeasN4.1) (by dsimp [fig1MeasN4]; decide))
    (bijective_of_tuples (p₁ := (fig1ExcN1, fig1MeasN3)) (p₂ := (fig1ExcN1, fig1MeasN4))
      (p₃ := (fig1ExcN2, fig1MeasN3)) (p₄ := (fig1ExcN2, fig1MeasN4))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Second bijective path collection realizing `fig1StarMonomial`, obtained from `fig1Coll₁` by
swapping the measurements `n3 ↔ n4` between `al` and `bl`. -/
@[no_expose] def fig1Coll₂ : fig1Network.BijectivePathCollection :=
  mkFig1Coll fig1ExcN1 fig1ExcN1 fig1ExcN2 fig1ExcN2
    fig1MeasN4 fig1MeasN3 fig1MeasN3 fig1MeasN4
    (walk1 (u := fig1ExcN1.1) (v := .al) (by dsimp [fig1ExcN1]; decide))
    (walk2 (u := fig1ExcN1.1) (w := .ml) (v := .bl)
      (by dsimp [fig1ExcN1]; decide) (by decide))
    (walk2 (u := fig1ExcN2.1) (w := .ml) (v := .cl)
      (by dsimp [fig1ExcN2]; decide) (by decide))
    (walk1 (u := fig1ExcN2.1) (v := .dl) (by dsimp [fig1ExcN2]; decide))
    (walk2 (u := .ar) (w := .mr) (v := fig1MeasN4.1)
      (by decide) (by dsimp [fig1MeasN4]; decide))
    (walk2 (u := .br) (w := .mr) (v := fig1MeasN3.1)
      (by decide) (by dsimp [fig1MeasN3]; decide))
    (walk1 (u := .cr) (v := fig1MeasN3.1) (by dsimp [fig1MeasN3]; decide))
    (walk1 (u := .dr) (v := fig1MeasN4.1) (by dsimp [fig1MeasN4]; decide))
    (bijective_of_tuples (p₁ := (fig1ExcN1, fig1MeasN4)) (p₂ := (fig1ExcN1, fig1MeasN3))
      (p₃ := (fig1ExcN2, fig1MeasN3)) (p₄ := (fig1ExcN2, fig1MeasN4))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Third bijective path collection realizing `fig1StarMonomial`, obtained from `fig1Coll₂` by
swapping the excitations `n1 ↔ n2` between `bl` and `cl`. -/
@[no_expose] def fig1Coll₃ : fig1Network.BijectivePathCollection :=
  mkFig1Coll fig1ExcN1 fig1ExcN2 fig1ExcN1 fig1ExcN2
    fig1MeasN4 fig1MeasN3 fig1MeasN3 fig1MeasN4
    (walk1 (u := fig1ExcN1.1) (v := .al) (by dsimp [fig1ExcN1]; decide))
    (walk2 (u := fig1ExcN2.1) (w := .ml) (v := .bl)
      (by dsimp [fig1ExcN2]; decide) (by decide))
    (walk2 (u := fig1ExcN1.1) (w := .ml) (v := .cl)
      (by dsimp [fig1ExcN1]; decide) (by decide))
    (walk1 (u := fig1ExcN2.1) (v := .dl) (by dsimp [fig1ExcN2]; decide))
    (walk2 (u := .ar) (w := .mr) (v := fig1MeasN4.1)
      (by decide) (by dsimp [fig1MeasN4]; decide))
    (walk2 (u := .br) (w := .mr) (v := fig1MeasN3.1)
      (by decide) (by dsimp [fig1MeasN3]; decide))
    (walk1 (u := .cr) (v := fig1MeasN3.1) (by dsimp [fig1MeasN3]; decide))
    (walk1 (u := .dr) (v := fig1MeasN4.1) (by dsimp [fig1MeasN4]; decide))
    (bijective_of_tuples (p₁ := (fig1ExcN1, fig1MeasN4)) (p₂ := (fig1ExcN2, fig1MeasN3))
      (p₃ := (fig1ExcN1, fig1MeasN3)) (p₄ := (fig1ExcN2, fig1MeasN4))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma fig1Coll₁_assignation : fig1Coll₁.assignation = fig1RefAssignation := by
  ext α
  · rcases eq_unk_cases α with rfl | rfl | rfl | rfl <;>
      simp [fig1Coll₁, mkFig1Coll, chooseUnk_al, chooseUnk_bl, chooseUnk_cl, chooseUnk_dl,
        fig1RefAssignation_al, fig1RefAssignation_bl, fig1RefAssignation_cl,
        fig1RefAssignation_dl]
  · rcases eq_unk_cases α with rfl | rfl | rfl | rfl <;>
      simp [fig1Coll₁, mkFig1Coll, chooseUnk_al, chooseUnk_bl, chooseUnk_cl, chooseUnk_dl,
        fig1RefAssignation_al, fig1RefAssignation_bl, fig1RefAssignation_cl,
        fig1RefAssignation_dl]

private lemma fig1StarMonomial_eq_insert_sum :
    fig1StarMonomial =
      Finsupp.single ⟨(.n1, .al), by decide⟩ 1 +
      (Finsupp.single ⟨(.ar, .mr), by decide⟩ 1 +
      (Finsupp.single ⟨(.mr, .n3), by decide⟩ 1 +
      (Finsupp.single ⟨(.n1, .ml), by decide⟩ 1 +
      (Finsupp.single ⟨(.ml, .bl), by decide⟩ 1 +
      (Finsupp.single ⟨(.br, .mr), by decide⟩ 1 +
      (Finsupp.single ⟨(.mr, .n4), by decide⟩ 1 +
      (Finsupp.single ⟨(.n2, .ml), by decide⟩ 1 +
      (Finsupp.single ⟨(.ml, .cl), by decide⟩ 1 +
      (Finsupp.single ⟨(.cr, .n3), by decide⟩ 1 +
      (Finsupp.single ⟨(.n2, .dl), by decide⟩ 1 +
      Finsupp.single ⟨(.dr, .n4), by decide⟩ 1)))))))))) := by
  have h12 : fig1StarAllEdges =
      {⟨(.n1, .al), by decide⟩, ⟨(.ar, .mr), by decide⟩, ⟨(.mr, .n3), by decide⟩,
       ⟨(.n1, .ml), by decide⟩, ⟨(.ml, .bl), by decide⟩, ⟨(.br, .mr), by decide⟩,
       ⟨(.mr, .n4), by decide⟩, ⟨(.n2, .ml), by decide⟩, ⟨(.ml, .cl), by decide⟩,
       ⟨(.cr, .n3), by decide⟩, ⟨(.n2, .dl), by decide⟩, ⟨(.dr, .n4), by decide⟩} := by
    decide
  rw [fig1StarMonomial_eq_sum, h12]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

private lemma mkFig1Coll_walks_monomial
    {sa sb sc sd : fig1Network.excitedNodes} {ea eb ec ed : fig1Network.measuredNodes}
    {h1 : (sa.1, .al) ∈ fig1Network.allEdges}
    {h2 : (sb.1, .ml) ∈ fig1Network.allEdges} {h3 : (.ml, .bl) ∈ fig1Network.allEdges}
    {h4 : (sc.1, .ml) ∈ fig1Network.allEdges} {h5 : (.ml, .cl) ∈ fig1Network.allEdges}
    {h6 : (sd.1, .dl) ∈ fig1Network.allEdges}
    {h7 : (.ar, .mr) ∈ fig1Network.allEdges} {h8 : (.mr, ea.1) ∈ fig1Network.allEdges}
    {h9 : (.br, .mr) ∈ fig1Network.allEdges} {h10 : (.mr, eb.1) ∈ fig1Network.allEdges}
    {h11 : (.cr, ec.1) ∈ fig1Network.allEdges} {h12 : (.dr, ed.1) ∈ fig1Network.allEdges}
    {hbij : Function.Bijective
      (fun α ↦ (chooseUnk (C := fun _ ↦ fig1Network.excitedNodes) sa sb sc sd α,
        chooseUnk (C := fun _ ↦ fig1Network.measuredNodes) ea eb ec ed α))} :
    (mkFig1Coll sa sb sc sd ea eb ec ed (walk1 h1) (walk2 h2 h3) (walk2 h4 h5) (walk1 h6)
      (walk2 h7 h8) (walk2 h9 h10) (walk1 h11) (walk1 h12) hbij).monomial =
      (Finsupp.single ⟨(sa.1, .al), h1⟩ 1 +
        (Finsupp.single ⟨(.ar, .mr), h7⟩ 1 + Finsupp.single ⟨(.mr, ea.1), h8⟩ 1)) +
      ((Finsupp.single ⟨(sb.1, .ml), h2⟩ 1 + Finsupp.single ⟨(.ml, .bl), h3⟩ 1) +
        (Finsupp.single ⟨(.br, .mr), h9⟩ 1 + Finsupp.single ⟨(.mr, eb.1), h10⟩ 1)) +
      ((Finsupp.single ⟨(sc.1, .ml), h4⟩ 1 + Finsupp.single ⟨(.ml, .cl), h5⟩ 1) +
        Finsupp.single ⟨(.cr, ec.1), h11⟩ 1) +
      (Finsupp.single ⟨(sd.1, .dl), h6⟩ 1 + Finsupp.single ⟨(.dr, ed.1), h12⟩ 1) := by
  rw [(mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1,
    walkEdgeCount_walk1, walkEdgeCount_walk2, walkEdgeCount_walk2, walkEdgeCount_walk2,
    walkEdgeCount_walk2, walkEdgeCount_walk1, walkEdgeCount_walk1, walkEdgeCount_walk1]

private lemma fig1Coll₁_monomial : fig1Coll₁.monomial = fig1StarMonomial := by
  rw [fig1Coll₁, mkFig1Coll_walks_monomial, fig1StarMonomial_eq_insert_sum]
  dsimp only [fig1ExcN1, fig1ExcN2, fig1MeasN3, fig1MeasN4]
  abel

private lemma fig1Coll₂_monomial : fig1Coll₂.monomial = fig1StarMonomial := by
  rw [fig1Coll₂, mkFig1Coll_walks_monomial, fig1StarMonomial_eq_insert_sum]
  dsimp only [fig1ExcN1, fig1ExcN2, fig1MeasN3, fig1MeasN4]
  abel

private lemma fig1Coll₃_monomial : fig1Coll₃.monomial = fig1StarMonomial := by
  rw [fig1Coll₃, mkFig1Coll_walks_monomial, fig1StarMonomial_eq_insert_sum]
  dsimp only [fig1ExcN1, fig1ExcN2, fig1MeasN3, fig1MeasN4]
  abel

theorem fig1Coll₁_totalWalk_edgeCount :
    (∑ α : fig1Network.unknownEdges,
        fig1Network.walkEdgeCount (fig1Coll₁.totalWalk α)) =
      Finsupp.equivFunOnFinite.symm fun ed ↦ if ed.1 ∈ fig1TotalWalkEdges then 1 else 0 := by
  rw [fig1_sum_unknownEdges]
  simp only [DynamicalNetwork.BijectivePathCollection.walkEdgeCount_totalWalk]
  have hmon :
      (fig1Network.walkEdgeCount (fig1Coll₁.prefixWalk fig1UnkAl) +
        fig1Network.walkEdgeCount (fig1Coll₁.suffixWalk fig1UnkAl)) +
      (fig1Network.walkEdgeCount (fig1Coll₁.prefixWalk fig1UnkBl) +
        fig1Network.walkEdgeCount (fig1Coll₁.suffixWalk fig1UnkBl)) +
      (fig1Network.walkEdgeCount (fig1Coll₁.prefixWalk fig1UnkCl) +
        fig1Network.walkEdgeCount (fig1Coll₁.suffixWalk fig1UnkCl)) +
      (fig1Network.walkEdgeCount (fig1Coll₁.prefixWalk fig1UnkDl) +
        fig1Network.walkEdgeCount (fig1Coll₁.suffixWalk fig1UnkDl)) = fig1StarMonomial := by
    have hm := fig1Coll₁_monomial
    rw [DynamicalNetwork.BijectivePathCollection.monomial_def, fig1_sum_unknownEdges] at hm
    exact hm
  have heq : ∀ a b c d e f g h i j k l : fig1Network.allEdges →₀ ℕ,
      (a + b + c) + (d + e + f) + (g + h + i) + (j + k + l) =
        ((a + c) + (d + f) + (g + i) + (j + l)) + (b + e + h + k) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by abel
  rw [heq, hmon]
  ext ed
  simp only [Finsupp.coe_add, Pi.add_apply, fig1StarMonomial_apply, Finsupp.equivFunOnFinite,
    Equiv.coe_fn_symm_mk, Finsupp.single_apply, fig1TotalWalkEdges, Finset.mem_union]
  rcases ed with ⟨e, he⟩
  have hdisj : Disjoint fig1StarEdges fig1UnknownEdges := by decide
  change (if e ∈ fig1StarEdges then 1 else 0) +
      ((if (⟨(.al, .ar), fig1Network.mem_allEdges_iff.mpr (Or.inr fig1UnkAl.2)⟩ :
            fig1Network.allEdges) = ⟨e, he⟩ then 1 else 0) +
       (if (⟨(.bl, .br), fig1Network.mem_allEdges_iff.mpr (Or.inr fig1UnkBl.2)⟩ :
            fig1Network.allEdges) = ⟨e, he⟩ then 1 else 0) +
       (if (⟨(.cl, .cr), fig1Network.mem_allEdges_iff.mpr (Or.inr fig1UnkCl.2)⟩ :
            fig1Network.allEdges) = ⟨e, he⟩ then 1 else 0) +
       (if (⟨(.dl, .dr), fig1Network.mem_allEdges_iff.mpr (Or.inr fig1UnkDl.2)⟩ :
            fig1Network.allEdges) = ⟨e, he⟩ then 1 else 0)) =
    if e ∈ fig1StarEdges ∨ e ∈ fig1UnknownEdges then 1 else 0
  by_cases hs : e ∈ fig1StarEdges
  · have hnu : e ∉ fig1UnknownEdges := Finset.disjoint_left.mp hdisj hs
    have h1 : e ≠ (.al, .ar) := fun h ↦ hnu (by simp [h, fig1UnknownEdges])
    have h2 : e ≠ (.bl, .br) := fun h ↦ hnu (by simp [h, fig1UnknownEdges])
    have h3 : e ≠ (.cl, .cr) := fun h ↦ hnu (by simp [h, fig1UnknownEdges])
    have h4 : e ≠ (.dl, .dr) := fun h ↦ hnu (by simp [h, fig1UnknownEdges])
    simp [hs, Subtype.ext_iff, h1.symm, h2.symm, h3.symm, h4.symm]
  · simp only [hs, ↓reduceIte, false_or, zero_add]
    by_cases hu : e ∈ fig1UnknownEdges
    · simp only [hu, ↓reduceIte]
      simp only [fig1UnknownEdges, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;>
        simp [Subtype.ext_iff]
    · have h1 : e ≠ (.al, .ar) := fun h ↦ hu (by simp [h, fig1UnknownEdges])
      have h2 : e ≠ (.bl, .br) := fun h ↦ hu (by simp [h, fig1UnknownEdges])
      have h3 : e ≠ (.cl, .cr) := fun h ↦ hu (by simp [h, fig1UnknownEdges])
      have h4 : e ≠ (.dl, .dr) := fun h ↦ hu (by simp [h, fig1UnknownEdges])
      simp [hu, Subtype.ext_iff, h1.symm, h2.symm, h3.symm, h4.symm]

theorem fig1Coll₁_ne_fig1Coll₂ : fig1Coll₁ ≠ fig1Coll₂ := by
  intro h
  have hpt := congrArg (fun π : fig1Network.BijectivePathCollection ↦ π.endNode fig1UnkAl) h
  simp only [fig1Coll₁, fig1Coll₂, mkFig1Coll, chooseUnk_al] at hpt
  exact (by decide : fig1MeasN3 ≠ fig1MeasN4) hpt

theorem fig1Coll₁_ne_fig1Coll₃ : fig1Coll₁ ≠ fig1Coll₃ := by
  intro h
  have hpt := congrArg (fun π : fig1Network.BijectivePathCollection ↦ π.endNode fig1UnkAl) h
  simp only [fig1Coll₁, fig1Coll₃, mkFig1Coll, chooseUnk_al] at hpt
  exact (by decide : fig1MeasN3 ≠ fig1MeasN4) hpt

theorem fig1Coll₂_ne_fig1Coll₃ : fig1Coll₂ ≠ fig1Coll₃ := by
  intro h
  have hpt := congrArg (fun π : fig1Network.BijectivePathCollection ↦ π.startNode fig1UnkBl) h
  simp only [fig1Coll₂, fig1Coll₃, mkFig1Coll, chooseUnk_bl] at hpt
  exact (by decide : fig1ExcN1 ≠ fig1ExcN2) hpt

/-! ### 3. Exact Monomial Fiber and Repetition Computation -/

private def WalkInStar {u v : Fig1Node} (p : fig1Network.NetworkWalk u v) : Prop :=
  ∀ ed : fig1Network.allEdges, fig1Network.walkEdgeCount p ed ≠ 0 → ed.1 ∈ fig1StarEdges

private lemma walkInStar_of_cons {u w v : Fig1Node} (q : fig1Network.NetworkWalk u w)
    (e : fig1Network.toDigraph.AdjHom w v) (hp : WalkInStar (TauCeti.ArrowWalk.cons q e)) :
    (w, v) ∈ fig1StarEdges ∧ WalkInStar q := by
  refine ⟨?_, fun ed hed ↦ hp ed ?_⟩
  · apply hp ⟨(w, v), e.down⟩
    simp [DynamicalNetwork.walkEdgeCount_cons]
  · simp only [DynamicalNetwork.walkEdgeCount_cons, Finsupp.coe_add, Pi.add_apply, ne_eq,
      Nat.add_eq_zero_iff, not_and]
    intro h0
    exact (hed h0).elim

private lemma walkInStar_of_monomial_eq {π : fig1Network.BijectivePathCollection}
    (hπ : π.monomial = fig1StarMonomial) (α : fig1Network.unknownEdges) :
    WalkInStar (π.prefixWalk α) ∧ WalkInStar (π.suffixWalk α) := by
  have hle : ∀ ed : fig1Network.allEdges,
      fig1Network.walkEdgeCount (π.prefixWalk α) ed +
        fig1Network.walkEdgeCount (π.suffixWalk α) ed ≤ fig1StarMonomial ed := by
    intro ed
    rw [← hπ, DynamicalNetwork.BijectivePathCollection.monomial_apply]
    exact Finset.single_le_sum
      (f := fun α' : fig1Network.unknownEdges ↦
        fig1Network.walkEdgeCount (π.prefixWalk α') ed +
          fig1Network.walkEdgeCount (π.suffixWalk α') ed)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
  refine ⟨fun ed hed ↦ ?_, fun ed hed ↦ ?_⟩
  · have hpos : 0 < fig1StarMonomial ed :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hed) (Nat.le_trans (Nat.le_add_right _ _) (hle ed))
    by_contra hnot
    simp [fig1StarMonomial_apply, hnot] at hpos
  · have hpos : 0 < fig1StarMonomial ed :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hed) (Nat.le_trans (Nat.le_add_left _ _) (hle ed))
    by_contra hnot
    simp [fig1StarMonomial_apply, hnot] at hpos

private lemma star_in_al {w : Fig1Node} (h : (w, .al) ∈ fig1StarEdges) : w = .n1 := by
  simpa [fig1StarEdges] using h

private lemma star_in_dl {w : Fig1Node} (h : (w, .dl) ∈ fig1StarEdges) : w = .n2 := by
  simpa [fig1StarEdges] using h

private lemma star_in_bl {w : Fig1Node} (h : (w, .bl) ∈ fig1StarEdges) : w = .ml := by
  simpa [fig1StarEdges] using h

private lemma star_in_cl {w : Fig1Node} (h : (w, .cl) ∈ fig1StarEdges) : w = .ml := by
  simpa [fig1StarEdges] using h

private lemma star_in_ml {w : Fig1Node} (h : (w, .ml) ∈ fig1StarEdges) :
    w = .n1 ∨ w = .n2 := by
  simpa [fig1StarEdges] using h

private lemma star_in_n3 {w : Fig1Node} (h : (w, .n3) ∈ fig1StarEdges) :
    w = .mr ∨ w = .cr := by
  simpa [fig1StarEdges, or_comm] using h

private lemma star_in_n4 {w : Fig1Node} (h : (w, .n4) ∈ fig1StarEdges) :
    w = .mr ∨ w = .dr := by
  simpa [fig1StarEdges, or_comm] using h

private lemma star_in_mr {w : Fig1Node} (h : (w, .mr) ∈ fig1StarEdges) :
    w = .br ∨ w = .ar := by
  simpa [fig1StarEdges, or_comm] using h

private lemma walkInStar_no_in_n1 {u : Fig1Node} (p : fig1Network.NetworkWalk u .n1)
    (hp : WalkInStar p) : u = .n1 ∧ p.vertices = [.n1] := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | @cons w _ q e =>
    have h := (walkInStar_of_cons q e hp).1
    simp [fig1StarEdges] at h

private lemma walkInStar_no_in_n2 {u : Fig1Node} (p : fig1Network.NetworkWalk u .n2)
    (hp : WalkInStar p) : u = .n2 ∧ p.vertices = [.n2] := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | @cons w _ q e =>
    have h := (walkInStar_of_cons q e hp).1
    simp [fig1StarEdges] at h

private lemma walkInStar_no_in_ar {u : Fig1Node} (p : fig1Network.NetworkWalk u .ar)
    (hp : WalkInStar p) : u = .ar ∧ p.vertices = [.ar] := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | @cons w _ q e =>
    have h := (walkInStar_of_cons q e hp).1
    simp [fig1StarEdges] at h

private lemma walkInStar_no_in_br {u : Fig1Node} (p : fig1Network.NetworkWalk u .br)
    (hp : WalkInStar p) : u = .br ∧ p.vertices = [.br] := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | @cons w _ q e =>
    have h := (walkInStar_of_cons q e hp).1
    simp [fig1StarEdges] at h

private lemma walkInStar_no_in_cr {u : Fig1Node} (p : fig1Network.NetworkWalk u .cr)
    (hp : WalkInStar p) : u = .cr ∧ p.vertices = [.cr] := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | @cons w _ q e =>
    have h := (walkInStar_of_cons q e hp).1
    simp [fig1StarEdges] at h

private lemma walkInStar_no_in_dr {u : Fig1Node} (p : fig1Network.NetworkWalk u .dr)
    (hp : WalkInStar p) : u = .dr ∧ p.vertices = [.dr] := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | @cons w _ q e =>
    have h := (walkInStar_of_cons q e hp).1
    simp [fig1StarEdges] at h

private lemma walkInStar_to_al {u : Fig1Node} (hu : u = .n1 ∨ u = .n2)
    (p : fig1Network.NetworkWalk u .al) (hp : WalkInStar p) :
    u = .n1 ∧ p.vertices = [.n1, .al] := by
  cases p with
  | nil => rcases hu with h | h <;> cases h
  | @cons w _ q e =>
    obtain ⟨hw, hq⟩ := walkInStar_of_cons q e hp
    obtain rfl := star_in_al hw
    obtain ⟨rfl, hqv⟩ := walkInStar_no_in_n1 q hq
    refine ⟨rfl, ?_⟩
    rw [TauCeti.ArrowWalk.vertices_cons, hqv]
    rfl

private lemma walkInStar_to_dl {u : Fig1Node} (hu : u = .n1 ∨ u = .n2)
    (p : fig1Network.NetworkWalk u .dl) (hp : WalkInStar p) :
    u = .n2 ∧ p.vertices = [.n2, .dl] := by
  cases p with
  | nil => rcases hu with h | h <;> cases h
  | @cons w _ q e =>
    obtain ⟨hw, hq⟩ := walkInStar_of_cons q e hp
    obtain rfl := star_in_dl hw
    obtain ⟨rfl, hqv⟩ := walkInStar_no_in_n2 q hq
    refine ⟨rfl, ?_⟩
    rw [TauCeti.ArrowWalk.vertices_cons, hqv]
    rfl

private lemma walkInStar_to_ml {u : Fig1Node} (hu : u = .n1 ∨ u = .n2)
    (p : fig1Network.NetworkWalk u .ml) (hp : WalkInStar p) :
    (u = .n1 ∧ p.vertices = [.n1, .ml]) ∨ (u = .n2 ∧ p.vertices = [.n2, .ml]) := by
  cases p with
  | nil => rcases hu with h | h <;> cases h
  | @cons w _ q e =>
    obtain ⟨hw, hq⟩ := walkInStar_of_cons q e hp
    rcases star_in_ml hw with rfl | rfl
    · obtain ⟨rfl, hqv⟩ := walkInStar_no_in_n1 q hq
      left
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl
    · obtain ⟨rfl, hqv⟩ := walkInStar_no_in_n2 q hq
      right
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl

private lemma walkInStar_to_bl {u : Fig1Node} (hu : u = .n1 ∨ u = .n2)
    (p : fig1Network.NetworkWalk u .bl) (hp : WalkInStar p) :
    (u = .n1 ∧ p.vertices = [.n1, .ml, .bl]) ∨
      (u = .n2 ∧ p.vertices = [.n2, .ml, .bl]) := by
  cases p with
  | nil => rcases hu with h | h <;> cases h
  | @cons w _ q e =>
    obtain ⟨hw, hq⟩ := walkInStar_of_cons q e hp
    obtain rfl := star_in_bl hw
    rcases walkInStar_to_ml hu q hq with ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩
    · left
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl
    · right
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl

private lemma walkInStar_to_cl {u : Fig1Node} (hu : u = .n1 ∨ u = .n2)
    (p : fig1Network.NetworkWalk u .cl) (hp : WalkInStar p) :
    (u = .n1 ∧ p.vertices = [.n1, .ml, .cl]) ∨
      (u = .n2 ∧ p.vertices = [.n2, .ml, .cl]) := by
  cases p with
  | nil => rcases hu with h | h <;> cases h
  | @cons w _ q e =>
    obtain ⟨hw, hq⟩ := walkInStar_of_cons q e hp
    obtain rfl := star_in_cl hw
    rcases walkInStar_to_ml hu q hq with ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩
    · left
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl
    · right
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl

private lemma walkInStar_to_mr {u : Fig1Node} (hu : u = .ar ∨ u = .br ∨ u = .cr ∨ u = .dr)
    (p : fig1Network.NetworkWalk u .mr) (hp : WalkInStar p) :
    (u = .ar ∧ p.vertices = [.ar, .mr]) ∨ (u = .br ∧ p.vertices = [.br, .mr]) := by
  cases p with
  | nil => rcases hu with h | h | h | h <;> cases h
  | @cons w _ q e =>
    obtain ⟨hw, hq⟩ := walkInStar_of_cons q e hp
    rcases star_in_mr hw with rfl | rfl
    · obtain ⟨rfl, hqv⟩ := walkInStar_no_in_br q hq
      right
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl
    · obtain ⟨rfl, hqv⟩ := walkInStar_no_in_ar q hq
      left
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl

private lemma walkInStar_to_n3 {u : Fig1Node} (hu : u = .ar ∨ u = .br ∨ u = .cr ∨ u = .dr)
    (p : fig1Network.NetworkWalk u .n3) (hp : WalkInStar p) :
    (u = .ar ∧ p.vertices = [.ar, .mr, .n3]) ∨
      (u = .br ∧ p.vertices = [.br, .mr, .n3]) ∨
      (u = .cr ∧ p.vertices = [.cr, .n3]) := by
  cases p with
  | nil => rcases hu with h | h | h | h <;> cases h
  | @cons w _ q e =>
    obtain ⟨hw, hq⟩ := walkInStar_of_cons q e hp
    rcases star_in_n3 hw with rfl | rfl
    · rcases walkInStar_to_mr hu q hq with ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩
      · left
        refine ⟨rfl, ?_⟩
        rw [TauCeti.ArrowWalk.vertices_cons, hqv]
        rfl
      · right; left
        refine ⟨rfl, ?_⟩
        rw [TauCeti.ArrowWalk.vertices_cons, hqv]
        rfl
    · obtain ⟨rfl, hqv⟩ := walkInStar_no_in_cr q hq
      right; right
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl

private lemma walkInStar_to_n4 {u : Fig1Node} (hu : u = .ar ∨ u = .br ∨ u = .cr ∨ u = .dr)
    (p : fig1Network.NetworkWalk u .n4) (hp : WalkInStar p) :
    (u = .ar ∧ p.vertices = [.ar, .mr, .n4]) ∨
      (u = .br ∧ p.vertices = [.br, .mr, .n4]) ∨
      (u = .dr ∧ p.vertices = [.dr, .n4]) := by
  cases p with
  | nil => rcases hu with h | h | h | h <;> cases h
  | @cons w _ q e =>
    obtain ⟨hw, hq⟩ := walkInStar_of_cons q e hp
    rcases star_in_n4 hw with rfl | rfl
    · rcases walkInStar_to_mr hu q hq with ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩
      · left
        refine ⟨rfl, ?_⟩
        rw [TauCeti.ArrowWalk.vertices_cons, hqv]
        rfl
      · right; left
        refine ⟨rfl, ?_⟩
        rw [TauCeti.ArrowWalk.vertices_cons, hqv]
        rfl
    · obtain ⟨rfl, hqv⟩ := walkInStar_no_in_dr q hq
      right; right
      refine ⟨rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hqv]
      rfl

private lemma fig1Coll_ext {π₁ π₂ : fig1Network.BijectivePathCollection}
    (hs : ∀ α, π₁.startNode α = π₂.startNode α)
    (he : ∀ α, π₁.endNode α = π₂.endNode α)
    (hp : ∀ α, (π₁.prefixWalk α).vertices = (π₂.prefixWalk α).vertices)
    (hq : ∀ α, (π₁.suffixWalk α).vertices = (π₂.suffixWalk α).vertices) :
    π₁ = π₂ := by
  have hs' : π₁.startNode = π₂.startNode := funext hs
  have he' : π₁.endNode = π₂.endNode := funext he
  rcases π₁ with ⟨s1, e1, p1, q1, b1⟩
  rcases π₂ with ⟨s2, e2, p2, q2, b2⟩
  dsimp at hs' he' hp hq
  subst hs' he'
  congr 1
  · funext α
    exact TauCeti.ArrowWalk.vertices_injective (hp α)
  · funext α
    exact TauCeti.ArrowWalk.vertices_injective (hq α)

@[no_expose] instance : DecidableEq fig1Network.BijectivePathCollection := fun π₁ π₂ ↦
  decidable_of_iff
    (∀ α ∈ ({fig1UnkAl, fig1UnkBl, fig1UnkCl, fig1UnkDl} :
        Finset fig1Network.unknownEdges),
      π₁.startNode α = π₂.startNode α ∧
      π₁.endNode α = π₂.endNode α ∧
      (π₁.prefixWalk α).vertices = (π₂.prefixWalk α).vertices ∧
      (π₁.suffixWalk α).vertices = (π₂.suffixWalk α).vertices)
    ⟨fun h ↦ fig1Coll_ext
      (forall_unknownEdges (h _ (by decide)).1 (h _ (by decide)).1
        (h _ (by decide)).1 (h _ (by decide)).1)
      (forall_unknownEdges (h _ (by decide)).2.1 (h _ (by decide)).2.1
        (h _ (by decide)).2.1 (h _ (by decide)).2.1)
      (forall_unknownEdges (h _ (by decide)).2.2.1 (h _ (by decide)).2.2.1
        (h _ (by decide)).2.2.1 (h _ (by decide)).2.2.1)
      (forall_unknownEdges (h _ (by decide)).2.2.2 (h _ (by decide)).2.2.2
        (h _ (by decide)).2.2.2 (h _ (by decide)).2.2.2),
    fun h _ _ ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma excited_mem_cases (b : fig1Network.excitedNodes) :
    b.1 = .n1 ∨ b.1 = .n2 := by
  simpa [fig1Network] using b.2

private lemma measured_mem_cases (c : fig1Network.measuredNodes) :
    c.1 = .n3 ∨ c.1 = .n4 := by
  simpa [fig1Network] using c.2

private lemma vertices_walk1 {u v : Fig1Node} (h : (u, v) ∈ fig1Network.allEdges) :
    (walk1 h).vertices = [u, v] := rfl

private lemma vertices_walk2 {u w v : Fig1Node} (h1 : (u, w) ∈ fig1Network.allEdges)
    (h2 : (w, v) ∈ fig1Network.allEdges) :
    (walk2 h1 h2).vertices = [u, w, v] := rfl

private lemma suffix_walkInStar_of_endNode {π : fig1Network.BijectivePathCollection}
    {α : fig1Network.unknownEdges} {u c : Fig1Node}
    (hu : α.1.2 = u) (hc : (π.endNode α).1 = c) (hws : WalkInStar (π.suffixWalk α)) :
    ∃ p : fig1Network.NetworkWalk u c,
      WalkInStar p ∧ p.vertices = (π.suffixWalk α).vertices := by
  subst hu hc
  exact ⟨π.suffixWalk α, hws, rfl⟩

private lemma eq_fig1Coll_of_monomial_eq {π : fig1Network.BijectivePathCollection}
    (hπ : π.monomial = fig1StarMonomial) :
    π = fig1Coll₁ ∨ π = fig1Coll₂ ∨ π = fig1Coll₃ := by
  have hw := walkInStar_of_monomial_eq hπ
  have ha_pre := walkInStar_to_al (excited_mem_cases (π.startNode fig1UnkAl))
    (π.prefixWalk fig1UnkAl) (hw fig1UnkAl).1
  have hd_pre := walkInStar_to_dl (excited_mem_cases (π.startNode fig1UnkDl))
    (π.prefixWalk fig1UnkDl) (hw fig1UnkDl).1
  have hb_pre := walkInStar_to_bl (excited_mem_cases (π.startNode fig1UnkBl))
    (π.prefixWalk fig1UnkBl) (hw fig1UnkBl).1
  have hc_pre := walkInStar_to_cl (excited_mem_cases (π.startNode fig1UnkCl))
    (π.prefixWalk fig1UnkCl) (hw fig1UnkCl).1
  have h_suf_al :
      ((π.endNode fig1UnkAl).1 = .n3 ∧
        (π.suffixWalk fig1UnkAl).vertices = [.ar, .mr, .n3]) ∨
      ((π.endNode fig1UnkAl).1 = .n4 ∧
        (π.suffixWalk fig1UnkAl).vertices = [.ar, .mr, .n4]) := by
    rcases measured_mem_cases (π.endNode fig1UnkAl) with h | h
    · obtain ⟨p, hp, hpv⟩ := suffix_walkInStar_of_endNode (u := .ar) rfl h (hw fig1UnkAl).2
      rcases walkInStar_to_n3 (Or.inl rfl) p hp with ⟨_, hv⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
      · exact Or.inl ⟨h, hpv.symm.trans hv⟩
      · exact False.elim ((by decide : Fig1Node.ar ≠ .br) hne)
      · exact False.elim ((by decide : Fig1Node.ar ≠ .cr) hne)
    · obtain ⟨p, hp, hpv⟩ := suffix_walkInStar_of_endNode (u := .ar) rfl h (hw fig1UnkAl).2
      rcases walkInStar_to_n4 (Or.inl rfl) p hp with ⟨_, hv⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
      · exact Or.inr ⟨h, hpv.symm.trans hv⟩
      · exact False.elim ((by decide : Fig1Node.ar ≠ .br) hne)
      · exact False.elim ((by decide : Fig1Node.ar ≠ .dr) hne)
  have h_suf_bl :
      ((π.endNode fig1UnkBl).1 = .n3 ∧
        (π.suffixWalk fig1UnkBl).vertices = [.br, .mr, .n3]) ∨
      ((π.endNode fig1UnkBl).1 = .n4 ∧
        (π.suffixWalk fig1UnkBl).vertices = [.br, .mr, .n4]) := by
    rcases measured_mem_cases (π.endNode fig1UnkBl) with h | h
    · obtain ⟨p, hp, hpv⟩ := suffix_walkInStar_of_endNode (u := .br) rfl h (hw fig1UnkBl).2
      rcases walkInStar_to_n3 (Or.inr (Or.inl rfl)) p hp with ⟨hne, _⟩ | ⟨_, hv⟩ | ⟨hne, _⟩
      · exact False.elim ((by decide : Fig1Node.br ≠ .ar) hne)
      · exact Or.inl ⟨h, hpv.symm.trans hv⟩
      · exact False.elim ((by decide : Fig1Node.br ≠ .cr) hne)
    · obtain ⟨p, hp, hpv⟩ := suffix_walkInStar_of_endNode (u := .br) rfl h (hw fig1UnkBl).2
      rcases walkInStar_to_n4 (Or.inr (Or.inl rfl)) p hp with ⟨hne, _⟩ | ⟨_, hv⟩ | ⟨hne, _⟩
      · exact False.elim ((by decide : Fig1Node.br ≠ .ar) hne)
      · exact Or.inr ⟨h, hpv.symm.trans hv⟩
      · exact False.elim ((by decide : Fig1Node.br ≠ .dr) hne)
  have h_suf_cl :
      (π.endNode fig1UnkCl).1 = .n3 ∧
        (π.suffixWalk fig1UnkCl).vertices = [.cr, .n3] := by
    rcases measured_mem_cases (π.endNode fig1UnkCl) with h | h
    · obtain ⟨p, hp, hpv⟩ := suffix_walkInStar_of_endNode (u := .cr) rfl h (hw fig1UnkCl).2
      rcases walkInStar_to_n3 (Or.inr (Or.inr (Or.inl rfl))) p hp with
        ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨_, hv⟩
      · exact False.elim ((by decide : Fig1Node.cr ≠ .ar) hne)
      · exact False.elim ((by decide : Fig1Node.cr ≠ .br) hne)
      · exact ⟨h, hpv.symm.trans hv⟩
    · obtain ⟨p, hp, hpv⟩ := suffix_walkInStar_of_endNode (u := .cr) rfl h (hw fig1UnkCl).2
      rcases walkInStar_to_n4 (Or.inr (Or.inr (Or.inl rfl))) p hp with
        ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
      · exact False.elim ((by decide : Fig1Node.cr ≠ .ar) hne)
      · exact False.elim ((by decide : Fig1Node.cr ≠ .br) hne)
      · exact False.elim ((by decide : Fig1Node.cr ≠ .dr) hne)
  have h_suf_dl :
      (π.endNode fig1UnkDl).1 = .n4 ∧
        (π.suffixWalk fig1UnkDl).vertices = [.dr, .n4] := by
    rcases measured_mem_cases (π.endNode fig1UnkDl) with h | h
    · obtain ⟨p, hp, hpv⟩ := suffix_walkInStar_of_endNode (u := .dr) rfl h (hw fig1UnkDl).2
      rcases walkInStar_to_n3 (Or.inr (Or.inr (Or.inr rfl))) p hp with
        ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
      · exact False.elim ((by decide : Fig1Node.dr ≠ .ar) hne)
      · exact False.elim ((by decide : Fig1Node.dr ≠ .br) hne)
      · exact False.elim ((by decide : Fig1Node.dr ≠ .cr) hne)
    · obtain ⟨p, hp, hpv⟩ := suffix_walkInStar_of_endNode (u := .dr) rfl h (hw fig1UnkDl).2
      rcases walkInStar_to_n4 (Or.inr (Or.inr (Or.inr rfl))) p hp with
        ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨_, hv⟩
      · exact False.elim ((by decide : Fig1Node.dr ≠ .ar) hne)
      · exact False.elim ((by decide : Fig1Node.dr ≠ .br) hne)
      · exact ⟨h, hpv.symm.trans hv⟩
  have hinj := π.bijective.injective
  have hne : ∀ {α β : fig1Network.unknownEdges}, α ≠ β →
      (π.startNode α).1 = (π.startNode β).1 → (π.endNode α).1 = (π.endNode β).1 → False :=
    fun h h1 h2 ↦ h (hinj (Prod.ext (Subtype.ext h1) (Subtype.ext h2)))
  have hsa : π.startNode fig1UnkAl = fig1ExcN1 := Subtype.ext ha_pre.1
  have hsd : π.startNode fig1UnkDl = fig1ExcN2 := Subtype.ext hd_pre.1
  have hec : π.endNode fig1UnkCl = fig1MeasN3 := Subtype.ext h_suf_cl.1
  have hed : π.endNode fig1UnkDl = fig1MeasN4 := Subtype.ext h_suf_dl.1
  rcases hb_pre with ⟨hb1, hbv⟩ | ⟨hb2, hbv⟩ <;>
    rcases hc_pre with ⟨hc1, hcv⟩ | ⟨hc2, hcv⟩ <;>
    rcases h_suf_al with ⟨ha3, hav⟩ | ⟨ha4, hav⟩ <;>
    rcases h_suf_bl with ⟨hb3, hbv_s⟩ | ⟨hb4, hbv_s⟩
  · exact False.elim (hne (by decide : fig1UnkAl ≠ fig1UnkCl)
      (ha_pre.1.trans hc1.symm) (ha3.trans h_suf_cl.1.symm))
  · exact False.elim (hne (by decide : fig1UnkAl ≠ fig1UnkCl)
      (ha_pre.1.trans hc1.symm) (ha3.trans h_suf_cl.1.symm))
  · exact False.elim (hne (by decide : fig1UnkBl ≠ fig1UnkCl)
      (hb1.trans hc1.symm) (hb3.trans h_suf_cl.1.symm))
  · exact False.elim (hne (by decide : fig1UnkAl ≠ fig1UnkBl)
      (ha_pre.1.trans hb1.symm) (ha4.trans hb4.symm))
  · exact False.elim (hne (by decide : fig1UnkAl ≠ fig1UnkBl)
      (ha_pre.1.trans hb1.symm) (ha3.trans hb3.symm))
  · left
    refine fig1Coll_ext (forall_unknownEdges hsa (Subtype.ext hb1) (Subtype.ext hc2) hsd)
      (forall_unknownEdges (Subtype.ext ha3) (Subtype.ext hb4) hec hed) ?_ ?_
    · refine forall_unknownEdges ?_ ?_ ?_ ?_
      · rw [fig1Coll₁, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1,
          vertices_walk1]; exact ha_pre.2
      · rw [fig1Coll₁, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1,
          vertices_walk2]; exact hbv
      · rw [fig1Coll₁, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.1,
          vertices_walk2]; exact hcv
      · rw [fig1Coll₁, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.1,
          vertices_walk1]; exact hd_pre.2
    · refine forall_unknownEdges ?_ ?_ ?_ ?_
      · rw [fig1Coll₁, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.1,
          vertices_walk2]; exact hav
      · rw [fig1Coll₁, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1,
          vertices_walk2]; exact hbv_s
      · rw [fig1Coll₁, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1,
          vertices_walk1]; exact h_suf_cl.2
      · rw [fig1Coll₁, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2,
          vertices_walk1]; exact h_suf_dl.2
  · right; left
    refine fig1Coll_ext (forall_unknownEdges hsa (Subtype.ext hb1) (Subtype.ext hc2) hsd)
      (forall_unknownEdges (Subtype.ext ha4) (Subtype.ext hb3) hec hed) ?_ ?_
    · refine forall_unknownEdges ?_ ?_ ?_ ?_
      · rw [fig1Coll₂, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1,
          vertices_walk1]; exact ha_pre.2
      · rw [fig1Coll₂, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1,
          vertices_walk2]; exact hbv
      · rw [fig1Coll₂, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.1,
          vertices_walk2]; exact hcv
      · rw [fig1Coll₂, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.1,
          vertices_walk1]; exact hd_pre.2
    · refine forall_unknownEdges ?_ ?_ ?_ ?_
      · rw [fig1Coll₂, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.1,
          vertices_walk2]; exact hav
      · rw [fig1Coll₂, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1,
          vertices_walk2]; exact hbv_s
      · rw [fig1Coll₂, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1,
          vertices_walk1]; exact h_suf_cl.2
      · rw [fig1Coll₂, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2,
          vertices_walk1]; exact h_suf_dl.2
  · exact False.elim (hne (by decide : fig1UnkAl ≠ fig1UnkBl)
      (ha_pre.1.trans hb1.symm) (ha4.trans hb4.symm))
  · exact False.elim (hne (by decide : fig1UnkAl ≠ fig1UnkCl)
      (ha_pre.1.trans hc1.symm) (ha3.trans h_suf_cl.1.symm))
  · exact False.elim (hne (by decide : fig1UnkBl ≠ fig1UnkDl)
      (hb2.trans hd_pre.1.symm) (hb4.trans h_suf_dl.1.symm))
  · right; right
    refine fig1Coll_ext (forall_unknownEdges hsa (Subtype.ext hb2) (Subtype.ext hc1) hsd)
      (forall_unknownEdges (Subtype.ext ha4) (Subtype.ext hb3) hec hed) ?_ ?_
    · refine forall_unknownEdges ?_ ?_ ?_ ?_
      · rw [fig1Coll₃, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1,
          vertices_walk1]; exact ha_pre.2
      · rw [fig1Coll₃, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1,
          vertices_walk2]; exact hbv
      · rw [fig1Coll₃, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.1,
          vertices_walk2]; exact hcv
      · rw [fig1Coll₃, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.1,
          vertices_walk1]; exact hd_pre.2
    · refine forall_unknownEdges ?_ ?_ ?_ ?_
      · rw [fig1Coll₃, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.1,
          vertices_walk2]; exact hav
      · rw [fig1Coll₃, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1,
          vertices_walk2]; exact hbv_s
      · rw [fig1Coll₃, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1,
          vertices_walk1]; exact h_suf_cl.2
      · rw [fig1Coll₃, (mkFig1Coll_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2,
          vertices_walk1]; exact h_suf_dl.2
  · exact False.elim (hne (by decide : fig1UnkBl ≠ fig1UnkDl)
      (hb2.trans hd_pre.1.symm) (hb4.trans h_suf_dl.1.symm))
  · exact False.elim (hne (by decide : fig1UnkBl ≠ fig1UnkCl)
      (hb2.trans hc2.symm) (hb3.trans h_suf_cl.1.symm))
  · exact False.elim (hne (by decide : fig1UnkBl ≠ fig1UnkDl)
      (hb2.trans hd_pre.1.symm) (hb4.trans h_suf_dl.1.symm))
  · exact False.elim (hne (by decide : fig1UnkBl ≠ fig1UnkCl)
      (hb2.trans hc2.symm) (hb3.trans h_suf_cl.1.symm))
  · exact False.elim (hne (by decide : fig1UnkBl ≠ fig1UnkDl)
      (hb2.trans hd_pre.1.symm) (hb4.trans h_suf_dl.1.symm))

theorem fig1Network_finsetPathCollectionsWithMonomial_eq :
    fig1Network.finsetPathCollectionsWithMonomial fig1StarMonomial =
      {fig1Coll₁, fig1Coll₂, fig1Coll₃} := by
  ext π
  simp only [DynamicalNetwork.mem_finsetPathCollectionsWithMonomial_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · exact eq_fig1Coll_of_monomial_eq
  · rintro (rfl | rfl | rfl)
    · exact fig1Coll₁_monomial
    · exact fig1Coll₂_monomial
    · exact fig1Coll₃_monomial

theorem fig1Network_isRealizableMonomial_star :
    fig1Network.IsRealizableMonomial fig1StarMonomial :=
  (fig1Network.isRealizableMonomial_iff_exists fig1StarMonomial).mpr
    ⟨fig1Coll₁, fig1Coll₁_monomial⟩

private lemma fig1Coll₁_sign : fig1Coll₁.sign fig1RefAssignation = 1 := by
  rw [DynamicalNetwork.BijectivePathCollection.sign_def, fig1Coll₁_assignation, assignSign_self]

private lemma fig1Coll₂_sign : fig1Coll₂.sign fig1RefAssignation = -1 := by
  have hperm : fig1Coll₂.assignation.trans fig1RefAssignation.symm =
      Equiv.swap fig1UnkAl fig1UnkBl := by
    refine Equiv.ext fun α ↦ ?_
    rcases eq_unk_cases α with rfl | rfl | rfl | rfl
    · simp [fig1Coll₂, mkFig1Coll, chooseUnk_al, fig1RefAssignation_symm_n1_n4]
    · simp [fig1Coll₂, mkFig1Coll, chooseUnk_bl, fig1RefAssignation_symm_n1_n3]
    · simp [fig1Coll₂, mkFig1Coll, chooseUnk_cl, fig1RefAssignation_symm_n2_n3,
        Equiv.swap_apply_of_ne_of_ne (by decide : fig1UnkCl ≠ fig1UnkAl)
          (by decide : fig1UnkCl ≠ fig1UnkBl)]
    · simp [fig1Coll₂, mkFig1Coll, chooseUnk_dl, fig1RefAssignation_symm_n2_n4,
        Equiv.swap_apply_of_ne_of_ne (by decide : fig1UnkDl ≠ fig1UnkAl)
          (by decide : fig1UnkDl ≠ fig1UnkBl)]
  rw [DynamicalNetwork.BijectivePathCollection.sign_def, assignSign_def, hperm,
    Equiv.Perm.sign_swap (by decide : fig1UnkAl ≠ fig1UnkBl)]
  rfl

private lemma fig1Coll₃_sign : fig1Coll₃.sign fig1RefAssignation = 1 := by
  have hperm : fig1Coll₃.assignation.trans fig1RefAssignation.symm =
      Equiv.swap fig1UnkAl fig1UnkBl * Equiv.swap fig1UnkBl fig1UnkCl := by
    refine Equiv.ext fun α ↦ ?_
    rcases eq_unk_cases α with rfl | rfl | rfl | rfl
    · simp [fig1Coll₃, mkFig1Coll, chooseUnk_al, fig1RefAssignation_symm_n1_n4,
        Equiv.swap_apply_of_ne_of_ne (by decide : fig1UnkAl ≠ fig1UnkBl)
          (by decide : fig1UnkAl ≠ fig1UnkCl)]
    · simp [fig1Coll₃, mkFig1Coll, chooseUnk_bl, fig1RefAssignation_symm_n2_n3,
        Equiv.swap_apply_of_ne_of_ne (by decide : fig1UnkCl ≠ fig1UnkAl)
          (by decide : fig1UnkCl ≠ fig1UnkBl)]
    · simp [fig1Coll₃, mkFig1Coll, chooseUnk_cl, fig1RefAssignation_symm_n1_n3]
    · simp [fig1Coll₃, mkFig1Coll, chooseUnk_dl, fig1RefAssignation_symm_n2_n4,
        Equiv.swap_apply_of_ne_of_ne (by decide : fig1UnkDl ≠ fig1UnkBl)
          (by decide : fig1UnkDl ≠ fig1UnkCl),
        Equiv.swap_apply_of_ne_of_ne (by decide : fig1UnkDl ≠ fig1UnkAl)
          (by decide : fig1UnkDl ≠ fig1UnkBl)]
  rw [DynamicalNetwork.BijectivePathCollection.sign_def, assignSign_def, hperm, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : fig1UnkAl ≠ fig1UnkBl),
    Equiv.Perm.sign_swap (by decide : fig1UnkBl ≠ fig1UnkCl)]
  rfl

theorem fig1Network_repetition_star :
    fig1Network.repetition fig1RefAssignation fig1StarMonomial = 1 := by
  rw [DynamicalNetwork.repetition_def, fig1Network_finsetPathCollectionsWithMonomial_eq]
  have h1 : fig1Coll₁ ∉ ({fig1Coll₂, fig1Coll₃} :
      Finset fig1Network.BijectivePathCollection) := by
    simp [fig1Coll₁_ne_fig1Coll₂, fig1Coll₁_ne_fig1Coll₃]
  have h2 : fig1Coll₂ ∉ ({fig1Coll₃} : Finset fig1Network.BijectivePathCollection) := by
    simp [fig1Coll₂_ne_fig1Coll₃]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
    fig1Coll₁_sign, fig1Coll₂_sign, fig1Coll₃_sign]
  norm_num

theorem fig1Network_repetition_star_ne_zero (e : fig1Network.Assignation) :
    fig1Network.repetition e fig1StarMonomial ≠ 0 := by
  rw [fig1Network.repetition_change_base e fig1RefAssignation fig1StarMonomial,
    fig1Network_repetition_star, mul_one]
  exact assignSign_ne_zero e fig1RefAssignation

/-! ### 4. Generic Global, Local, and Decoupled Identifiability -/

theorem fig1Network_exists_det_ne_zero (e : fig1Network.Assignation) :
    ∃ G, fig1Network.IsSupported G ∧ IsStableMatrix G ∧
      (fig1Network.sensitivitySquareMatrix e G).det ≠ 0 := by
  obtain ⟨par, hpar, hdet⟩ :=
    (fig1Network.exists_stableParam_det_sensitivitySquareMatrix_ne_zero_iff e).mpr
      ⟨fig1StarMonomial, fig1Network_isRealizableMonomial_star,
        fig1Network_repetition_star_ne_zero e⟩
  exact ⟨fig1Network.matrixOfParam par, fig1Network.isSupported_matrixOfParam par,
    fig1Network.mem_stableParamSet_iff.mp hpar, hdet⟩

theorem fig1Network_isGenericallyGloballyIdentifiable :
    fig1Network.IsGenericallyGloballyIdentifiable :=
  (fig1Network_isSeparable.isGenericallyGloballyIdentifiable_iff_exists_det_ne_zero
    fig1RefAssignation).mpr (fig1Network_exists_det_ne_zero fig1RefAssignation)

theorem fig1Network_ae_det_ne_zero (e : fig1Network.Assignation) :
    fig1Network.HoldsForAlmostAll (fun G ↦ (fig1Network.sensitivitySquareMatrix e G).det ≠ 0) :=
  (fig1Network_isSeparable.isGenericallyGloballyIdentifiable_iff_ae_det_ne_zero e).mp
    fig1Network_isGenericallyGloballyIdentifiable

theorem fig1Network_isGenericallyLocallyIdentifiable :
    fig1Network.IsGenericallyLocallyIdentifiable :=
  fig1Network_isGenericallyGloballyIdentifiable.isGenericallyLocallyIdentifiable

theorem fig1Network_isGenericallyDecoupledIdentifiable :
    fig1Network.IsGenericallyDecoupledIdentifiable :=
  fig1Network_isGenericallyGloballyIdentifiable.isGenericallyDecoupledIdentifiable

end Papers.arxiv_2309_14892
