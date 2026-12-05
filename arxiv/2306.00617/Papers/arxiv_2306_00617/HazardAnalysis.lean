module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wieser, "Multiple-inheritance hazards
   in dependently-typed algebraic hierarchies", arXiv:2306.00617,
   https://arxiv.org/abs/2306.00617. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00617.CoercionCoherence

/-!
# Analysis of the Fig. 1 Algebraic Hierarchy, Listing 2b Hazard, and Figs. 2–3 Mitigations

Instantiates `RecordCalculus` and `CoercionCoherence` on the six-class miniature algebraic
hierarchy of Fig. 1 in Eric Wieser, *"Multiple-inheritance hazards in dependently-typed
algebraic hierarchies"* (`arXiv:2306.00617`, §§2–4).

## Main definitions

* `AlgNode`, `AlgField`, `algDAG`: The 6-node algebraic inheritance DAG of Fig. 1 (`AddMonoid`,
  `AddCommMonoid`, `Semiring`, `AddGroup`, `AddCommGroup`, `Ring`).
* `ringToACMViaSemiring`, `ringToACMViaAddCommGroup`: The two competing `Ring → AddCommMonoid`
  paths shown in Figs. 2b and 2c.
* `listing2bLayout`: The nested spanning-tree layout of Listing 2b (§2.2).
* `fig3bLayout`: The re-rooted spanning-tree layout of Fig. 3b (§4.3).
* `concreteRingTerm`: A concrete constructor-built `Ring` term modeling `instance int.ring : Ring ℤ`
  (§3.3).

## Main results

* `algFlat_ring_to_addCommMonoid_iotaEqv`: Under Listing 2a (flat), the `Ring → AddCommMonoid`
  diamond is $\iota$-convertible without structure $\eta$ (§§2.1, 3.2).
* `listing2b_ring_to_addCommMonoid_not_iotaEqv`: Under Listing 2b (nested), on a free variable
  `iR : Ring`, the two `Ring → AddCommMonoid` paths are **provably not $\iota$-convertible**
  without structure $\eta$-reduction (§§3.2–3.3).
* `listing2b_concrete_ring_iotaEqv`: On a concrete constructor instance (`concreteRingTerm`,
  modeling `Ring ℤ`), BOTH Listing 2b paths ARE $\iota$-convertible without $\eta$ (§3.3).
* `listing2b_ring_to_addCommMonoid_iotaEtaEqv`: Adding structure $\eta$-reduction restores
  $\iota\eta$-convertibility of Listing 2b on free variables (§4.1).
* `fig3a_flatHack_ring_to_addCommMonoid_iotaEqv`: Prepending `flat_hack` resolves the diamond
  without $\eta$ (§4.2, Fig. 3a).
* `fig3b_iotaCoherent`, `fig3b_ring_to_addCommMonoid_iotaEqv`: Choosing `AddCommGroup →
  AddCommMonoid` as preferred resolves all diamonds in Fig. 1 without $\eta$ (§4.3, Fig. 3b).
* `listing2b_ring_to_addMonoid_iotaEqv`: Even in Listing 2b, all paths targeting the root
  `AddMonoid` are $\iota$-convertible without $\eta$ (§4.4).
-/

public section

namespace Papers.arxiv_2306_00617

/-! ### The 6-node algebraic hierarchy of Fig. 1 -/

/-- The six algebraic typeclasses in Fig. 1 and Listing 1 (`paper.md:40-68`). -/
inductive AlgNode : Type
  /-- `add_monoid` -/
  | addMonoid
  /-- `add_comm_monoid` -/
  | addCommMonoid
  /-- `semiring` -/
  | semiring
  /-- `add_group` -/
  | addGroup
  /-- `add_comm_group` -/
  | addCommGroup
  /-- `ring` -/
  | ring
  deriving DecidableEq

/-- Primitive operator fields of the Fig. 1 hierarchy (`zero`, `add`, `one`, `mul`, `neg`). -/
inductive AlgField : Type
  /-- Additive identity `zero`. -/
  | zero
  /-- Addition `add`. -/
  | add
  /-- Multiplicative identity `one`. -/
  | one
  /-- Multiplication `mul`. -/
  | mul
  /-- Additive inverse `neg`. -/
  | neg
  deriving DecidableEq

/-- Topological rank of each `AlgNode`, certifying acyclicity of Fig. 1. -/
@[expose]
def AlgNode.rank : AlgNode → ℕ
  | .addMonoid => 0
  | .addCommMonoid => 1
  | .addGroup => 1
  | .semiring => 2
  | .addCommGroup => 2
  | .ring => 3

/-- Direct inheritance edges of Fig. 1 (`u` directly extends `v`). -/
@[expose]
def algEdge : AlgNode → AlgNode → Prop
  | .addCommMonoid, .addMonoid => True
  | .semiring, .addCommMonoid => True
  | .addGroup, .addMonoid => True
  | .addCommGroup, .addGroup => True
  | .addCommGroup, .addCommMonoid => True
  | .ring, .semiring => True
  | .ring, .addCommGroup => True
  | _, _ => False

/-- Every edge in Fig. 1 strictly decreases the topological rank. -/
theorem algEdge_rank_lt {u v : AlgNode} (h : algEdge u v) : v.rank < u.rank := by
  cases u <;> cases v <;> simp [algEdge, AlgNode.rank] at h ⊢

/-- Primitive fields of each class in Fig. 1 (`paper.md:46-68`). -/
@[expose]
def algFields : AlgNode → List AlgField
  | .addMonoid => [.zero, .add]
  | .addCommMonoid => [.zero, .add]
  | .semiring => [.zero, .add, .one, .mul]
  | .addGroup => [.zero, .add, .neg]
  | .addCommGroup => [.zero, .add, .neg]
  | .ring => [.zero, .add, .one, .mul, .neg]

/-- The six-node algebraic inheritance DAG of Fig. 1 (`paper.md:40-68`). -/
@[expose]
def algDAG : InheritanceDAG AlgNode AlgField where
  edge := algEdge
  acyclic := Subrelation.wf (r := InvImage (· < ·) AlgNode.rank)
    (fun h ↦ algEdge_rank_lt h) (InvImage.wf AlgNode.rank Nat.lt_wfRel.wf)
  fields := algFields
  fields_nodup u := by cases u <;> decide
  fields_mono := by
    intro u v h f hf
    cases u <;> cases v <;> cases h <;> cases f <;> simp [algFields] at hf ⊢

/-! ### Competing `Ring → AddCommMonoid` paths (Figs. 2b & 2c) -/

/-- Direct edge witness `Ring → Semiring` in Fig. 1. -/
theorem algEdge_ring_semiring : algDAG.edge .ring .semiring := trivial

/-- Direct edge witness `Semiring → AddCommMonoid` in Fig. 1. -/
theorem algEdge_semiring_acm : algDAG.edge .semiring .addCommMonoid := trivial

/-- Direct edge witness `Ring → AddCommGroup` in Fig. 1. -/
theorem algEdge_ring_acg : algDAG.edge .ring .addCommGroup := trivial

/-- Direct edge witness `AddCommGroup → AddCommMonoid` in Fig. 1. -/
theorem algEdge_acg_acm : algDAG.edge .addCommGroup .addCommMonoid := trivial

/-- Path `Ring → Semiring → AddCommMonoid` (Fig. 2b). -/
@[expose]
def ringToACMViaSemiring : DAGPath algDAG .ring .addCommMonoid :=
  DAGPath.cons (DAGPath.single algEdge_ring_semiring) algEdge_semiring_acm

/-- Path `Ring → AddCommGroup → AddCommMonoid` (Fig. 2c). -/
@[expose]
def ringToACMViaAddCommGroup : DAGPath algDAG .ring .addCommMonoid :=
  DAGPath.cons (DAGPath.single algEdge_ring_acg) algEdge_acg_acm

/-! ### Section 2.1 & 3.2: Flat inheritance (Listing 2a) -/

/-- **Listing 2a Coherence (§§2.1, 3.2)**: Under flat inheritance on Fig. 1, the two paths from
`Ring` to `AddCommMonoid` are $\iota$-convertible without structure $\eta$-reduction. -/
theorem algFlat_ring_to_addCommMonoid_iotaEqv (t : RecordTerm AlgNode AlgField Unit) :
    IotaEqv ((RecordLayout.flat algDAG).evalPath ringToACMViaSemiring t)
      ((RecordLayout.flat algDAG).evalPath ringToACMViaAddCommGroup t) :=
  RecordLayout.evalPath_flat_iotaEqv ringToACMViaSemiring ringToACMViaAddCommGroup t

/-! ### Section 2.2, 3.2 & 3.3: Nested inheritance (Listing 2b) -/

/-- The Listing 2b nested spanning tree (§2.2, Fig. 1):
- `Ring → Semiring → AddCommMonoid → AddMonoid` (preferred)
- `AddCommGroup → AddGroup → AddMonoid` (preferred)
- `Ring → AddCommGroup` and `AddCommGroup → AddCommMonoid` (non-preferred, dotted in Fig. 1). -/
@[expose]
def listing2bLayout : RecordLayout algDAG where
  prefParent
    | .addMonoid => none
    | .addCommMonoid => some .addMonoid
    | .semiring => some .addCommMonoid
    | .addGroup => some .addMonoid
    | .addCommGroup => some .addGroup
    | .ring => some .semiring
  prefParent_edge := by
    intro u p h
    cases u <;> cases h <;> trivial

/-- `listing2bLayout` is a spanning in-arborescence rooted at `AddMonoid`. -/
theorem listing2b_isSpanningTree : listing2bLayout.IsSpanningTree .addMonoid := by
  refine ⟨rfl, fun u ↦ ?_⟩
  cases u with
  | addMonoid => exact .refl
  | addCommMonoid => exact Relation.ReflTransGen.single rfl
  | semiring => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  | addGroup => exact Relation.ReflTransGen.single rfl
  | addCommGroup => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  | ring =>
    exact Relation.ReflTransGen.head rfl
      (Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl))

/-- `listing2bLayout` violates `SubtreeConvex` at `(Ring, AddCommGroup, AddCommMonoid)`. -/
theorem listing2b_not_subtreeConvex : ¬ listing2bLayout.SubtreeConvex := by
  intro hconv
  have h1 : algDAG.Reachable .ring .addCommGroup := algDAG.reachable_of_edge (by trivial)
  have h2 : algDAG.Reachable .addCommGroup .addCommMonoid := algDAG.reachable_of_edge (by trivial)
  have hpref : listing2bLayout.PrefReachable .ring .addCommMonoid :=
    Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  have hbad : listing2bLayout.PrefReachable .addCommGroup .addCommMonoid :=
    hconv .ring .addCommGroup .addCommMonoid h1 h2 hpref
  rcases listing2bLayout.prefReachable_of_ne hbad (by decide) with ⟨p, hp, hpv⟩
  cases Option.some.inj hp
  rcases listing2bLayout.prefReachable_of_ne hpv (by decide) with ⟨q, hq, hqv⟩
  cases Option.some.inj hq
  rcases listing2bLayout.prefReachable_of_ne hqv (by decide) with ⟨r, hr, _⟩
  cases hr

/-- `listing2bLayout` is not $\iota$-coherent without structure $\eta$-reduction (§§3.2–3.3). -/
theorem listing2b_not_iotaCoherent : ¬ listing2bLayout.IotaCoherent :=
  fun h ↦ listing2b_not_subtreeConvex (listing2bLayout.iotaCoherent_iff_subtreeConvex.mp h)

/-- Exact form of the Fig. 2b path `Ring → Semiring → AddCommMonoid` in Listing 2b:
a pure projection chain `iR.to_semiring.to_add_comm_monoid`. -/
theorem listing2b_eval_via_semiring (x : Unit) :
    listing2bLayout.evalPath ringToACMViaSemiring (.var x .ring) =
      .projParent .semiring (.projParent .ring (.var x .ring)) := by
  have h1 : listing2bLayout.PrefReachable .ring .semiring := Relation.ReflTransGen.single rfl
  have h2 : listing2bLayout.PrefReachable .semiring .addCommMonoid :=
    Relation.ReflTransGen.single rfl
  rw [ringToACMViaSemiring, listing2bLayout.evalPath_cons_coerce, listing2bLayout.evalPath_single,
    listing2bLayout.coerce_of_prefReachable _ h1,
    listing2bLayout.coerce_of_prefReachable _ h2,
    listing2bLayout.projAlongPref_step_left rfl listing2bLayout.prefReachable_rfl,
    listing2bLayout.projAlongPref_refl,
    listing2bLayout.projAlongPref_step_left rfl listing2bLayout.prefReachable_rfl,
    listing2bLayout.projAlongPref_refl]

private theorem listing2b_not_pref_ring_acg :
    ¬ listing2bLayout.PrefReachable .ring .addCommGroup := by
  intro h
  rcases listing2bLayout.prefReachable_of_ne h (by decide) with ⟨p1, hp1, h1⟩
  cases Option.some.inj hp1
  rcases listing2bLayout.prefReachable_of_ne h1 (by decide) with ⟨p2, hp2, h2⟩
  cases Option.some.inj hp2
  rcases listing2bLayout.prefReachable_of_ne h2 (by decide) with ⟨p3, hp3, h3⟩
  cases Option.some.inj hp3
  rcases listing2bLayout.prefReachable_of_ne h3 (by decide) with ⟨p4, hp4, _⟩
  cases hp4

private theorem listing2b_not_pref_acg_acm :
    ¬ listing2bLayout.PrefReachable .addCommGroup .addCommMonoid := by
  intro h
  rcases listing2bLayout.prefReachable_of_ne h (by decide) with ⟨p1, hp1, h1⟩
  cases Option.some.inj hp1
  rcases listing2bLayout.prefReachable_of_ne h1 (by decide) with ⟨p2, hp2, h2⟩
  cases Option.some.inj hp2
  rcases listing2bLayout.prefReachable_of_ne h2 (by decide) with ⟨p3, hp3, _⟩
  cases hp3

private theorem listing2b_not_pref_ring_ag :
    ¬ listing2bLayout.PrefReachable .ring .addGroup := by
  intro h
  rcases listing2bLayout.prefReachable_of_ne h (by decide) with ⟨p1, hp1, h1⟩
  cases Option.some.inj hp1
  rcases listing2bLayout.prefReachable_of_ne h1 (by decide) with ⟨p2, hp2, h2⟩
  cases Option.some.inj hp2
  rcases listing2bLayout.prefReachable_of_ne h2 (by decide) with ⟨p3, hp3, h3⟩
  cases Option.some.inj hp3
  rcases listing2bLayout.prefReachable_of_ne h3 (by decide) with ⟨p4, hp4, _⟩
  cases hp4

/-- Exact $\iota$-normal form of the Fig. 2c path `Ring → AddCommGroup → AddCommMonoid` in
Listing 2b: a constructor application
`{ to_add_monoid := iR.to_semiring.to_add_comm_monoid.to_add_monoid }`. -/
theorem listing2b_eval_via_addCommGroup_reduces (t : RecordTerm AlgNode AlgField Unit) :
    IotaRed (listing2bLayout.evalPath ringToACMViaAddCommGroup t)
      (.mk .addCommMonoid
        (some (.projParent .addCommMonoid (.projParent .semiring (.projParent .ring t)))) []) := by
  have hring_am : listing2bLayout.PrefReachable .ring .addMonoid :=
    listing2b_isSpanningTree.2 .ring
  have hacg_am : listing2bLayout.PrefReachable .addCommGroup .addMonoid :=
    listing2b_isSpanningTree.2 .addCommGroup
  rw [ringToACMViaAddCommGroup, listing2bLayout.evalPath_cons_coerce,
    listing2bLayout.evalPath_single,
    listing2bLayout.coerce_of_not_prefReachable_some _ listing2b_not_pref_acg_acm rfl,
    listing2bLayout.coerce_of_prefReachable _ hacg_am,
    listing2bLayout.coerce_of_not_prefReachable_some _ listing2b_not_pref_ring_acg rfl,
    listing2bLayout.coerce_of_not_prefReachable_some _ listing2b_not_pref_ring_ag rfl,
    listing2bLayout.coerce_of_prefReachable _ hring_am]
  have hproj_ring :
      listing2bLayout.projAlongPref .ring .addMonoid hring_am t =
        .projParent .addCommMonoid (.projParent .semiring (.projParent .ring t)) := by
    rw [listing2bLayout.projAlongPref_step_left (u := .ring) (p := .semiring) (v := .addMonoid)
        rfl (Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)),
      listing2bLayout.projAlongPref_step_left (u := .semiring) (p := .addCommMonoid)
        (v := .addMonoid) rfl (Relation.ReflTransGen.single rfl),
      listing2bLayout.projAlongPref_step_left (u := .addCommMonoid) (p := .addMonoid)
        (v := .addMonoid) rfl listing2bLayout.prefReachable_rfl,
      listing2bLayout.projAlongPref_refl]
  have hextra_acm : listing2bLayout.extraFields .addCommMonoid = [] := by decide
  rw [listing2bLayout.projAlongPref_step_left (u := .addCommGroup) (p := .addGroup)
      (v := .addMonoid) rfl (Relation.ReflTransGen.single rfl),
    listing2bLayout.projAlongPref_step_left (u := .addGroup) (p := .addMonoid)
      (v := .addMonoid) rfl listing2bLayout.prefReachable_rfl,
    listing2bLayout.projAlongPref_refl, hproj_ring]
  simp only [hextra_acm, List.pmap_nil]
  refine iotaRed_mkParent ?_
  exact (iotaRed_projParent (Relation.ReflTransGen.single .projParentMk)).trans
    (Relation.ReflTransGen.single .projParentMk)

/-- **Listing 2b Diamond Failure Without Structure $\eta$ (§§3.2–3.3)**:
On a free variable `iR : Ring`, the Fig. 2b path `Ring → Semiring → AddCommMonoid` and the
Fig. 2c path `Ring → AddCommGroup → AddCommMonoid` are **provably NOT $\iota$-convertible**
in any dependent type theory lacking structure $\eta$-reduction. -/
theorem listing2b_ring_to_addCommMonoid_not_iotaEqv (x : Unit) :
    ¬ IotaEqv
      (listing2bLayout.evalPath ringToACMViaSemiring (.var x .ring))
      (listing2bLayout.evalPath ringToACMViaAddCommGroup (.var x .ring)) := by
  have hpref : listing2bLayout.PrefReachable .ring .addCommMonoid :=
    Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  rcases listing2bLayout.normal_projAlongPref_var hpref x with ⟨hnorm, hnotmk⟩
  have heq : listing2bLayout.projAlongPref .ring .addCommMonoid hpref (.var x .ring) =
      listing2bLayout.evalPath ringToACMViaSemiring (.var x .ring) := by
    rw [listing2b_eval_via_semiring,
      listing2bLayout.projAlongPref_step_left (u := .ring) (p := .semiring) (v := .addCommMonoid)
        rfl (Relation.ReflTransGen.single rfl),
      listing2bLayout.projAlongPref_step_left (u := .semiring) (p := .addCommMonoid)
        (v := .addCommMonoid) rfl listing2bLayout.prefReachable_rfl,
      listing2bLayout.projAlongPref_refl]
  rw [heq] at hnorm hnotmk
  exact not_iotaEqv_of_normal_not_mk hnorm hnotmk
    (listing2b_eval_via_addCommGroup_reduces (.var x .ring))

/-! ### Section 3.3: Concrete Instance Recovery (`Ring ℤ`) Without Structure $\eta$ -/

/-- A concrete constructor-built `Ring` term in the Listing 2b layout (modeling a concrete
instance such as `instance int.ring : ring ℤ` from §3.3, `paper.md:254`), parameterized by
concrete operator terms `tZero, tAdd, tOne, tMul, tNeg`. -/
@[expose]
def concreteRingTerm (tZero tAdd tOne tMul tNeg : RecordTerm AlgNode AlgField Unit) :
    RecordTerm AlgNode AlgField Unit :=
  let am : RecordTerm AlgNode AlgField Unit :=
    .mk .addMonoid none [(.zero, tZero), (.add, tAdd)]
  let acm : RecordTerm AlgNode AlgField Unit :=
    .mk .addCommMonoid (some am) []
  let sr : RecordTerm AlgNode AlgField Unit :=
    .mk .semiring (some acm) [(.one, tOne), (.mul, tMul)]
  .mk .ring (some sr) [(.neg, tNeg)]

/-- **Concrete-Instance Coherence Without $\eta$ (§3.3, `paper.md:254`)**:
When `iR` is instantiated by a concrete `Ring` constructor (such as `Int.ring : Ring ℤ`), BOTH
Listing 2b paths from `Ring` to `AddCommMonoid` $\iota$-reduce to the exact same constructor
term, so they ARE $\iota$-convertible even without structure $\eta$-reduction! -/
theorem listing2b_concrete_ring_iotaEqv
    (tZero tAdd tOne tMul tNeg : RecordTerm AlgNode AlgField Unit) :
    IotaEqv
      (listing2bLayout.evalPath ringToACMViaSemiring
        (concreteRingTerm tZero tAdd tOne tMul tNeg))
      (listing2bLayout.evalPath ringToACMViaAddCommGroup
        (concreteRingTerm tZero tAdd tOne tMul tNeg)) := by
  let am : RecordTerm AlgNode AlgField Unit :=
    .mk .addMonoid none [(.zero, tZero), (.add, tAdd)]
  let acm : RecordTerm AlgNode AlgField Unit :=
    .mk .addCommMonoid (some am) []
  let c : RecordTerm AlgNode AlgField Unit := concreteRingTerm tZero tAdd tOne tMul tNeg
  have h1 : IotaRed (listing2bLayout.evalPath ringToACMViaSemiring c) acm := by
    have hp1 : listing2bLayout.PrefReachable .ring .semiring := Relation.ReflTransGen.single rfl
    have hp2 : listing2bLayout.PrefReachable .semiring .addCommMonoid :=
      Relation.ReflTransGen.single rfl
    rw [ringToACMViaSemiring, listing2bLayout.evalPath_cons_coerce,
      listing2bLayout.evalPath_single,
      listing2bLayout.coerce_of_prefReachable _ hp1,
      listing2bLayout.coerce_of_prefReachable _ hp2,
      listing2bLayout.projAlongPref_step_left rfl listing2bLayout.prefReachable_rfl,
      listing2bLayout.projAlongPref_refl,
      listing2bLayout.projAlongPref_step_left rfl listing2bLayout.prefReachable_rfl,
      listing2bLayout.projAlongPref_refl]
    exact (iotaRed_projParent (Relation.ReflTransGen.single .projParentMk)).trans
      (Relation.ReflTransGen.single .projParentMk)
  have h2 : IotaRed (listing2bLayout.evalPath ringToACMViaAddCommGroup c) acm := by
    refine (listing2b_eval_via_addCommGroup_reduces c).trans ?_
    refine iotaRed_mkParent ?_
    have hstep1 : IotaRed (.projParent .ring c)
        (.mk .semiring (some acm) [(.one, tOne), (.mul, tMul)]) :=
      Relation.ReflTransGen.single .projParentMk
    have hstep2 : IotaRed (.projParent .semiring (.projParent .ring c)) acm :=
      (iotaRed_projParent hstep1).trans (Relation.ReflTransGen.single .projParentMk)
    exact (iotaRed_projParent hstep2).trans (Relation.ReflTransGen.single .projParentMk)
  exact (iotaEqv_of_iotaRed h1).trans _ _ _ (iotaEqv_of_iotaRed h2).symm

/-! ### Section 4.1: Kernel Structure $\eta$-Reduction Resolves Listing 2b -/

/-- **Kernel $\eta$-Reduction Resolution (§4.1)**: With structure $\eta$-reduction enabled,
the two Listing 2b paths from `Ring` to `AddCommMonoid` become $\iota\eta$-convertible even on
a free instance variable `iR : Ring`. -/
theorem listing2b_ring_to_addCommMonoid_iotaEtaEqv (t : RecordTerm AlgNode AlgField Unit) :
    IotaEtaEqv listing2bLayout
      (listing2bLayout.evalPath ringToACMViaSemiring t)
      (listing2bLayout.evalPath ringToACMViaAddCommGroup t) :=
  listing2bLayout.evalPath_iotaEtaEqv ringToACMViaSemiring ringToACMViaAddCommGroup t

/-! ### Section 4.2 (Fig. 3a): `flat_hack` Resolves Fig. 1 Without $\eta$ -/

/-- Lift any path in `algDAG` into `flatHackDAG algDAG`. -/
@[expose]
def liftToFlatHack : {u v : AlgNode} → DAGPath algDAG u v →
    DAGPath (flatHackDAG algDAG) (some u) (some v)
  | _, _, .nil => .nil
  | _, _, .cons p e => .cons (liftToFlatHack p) e

/-- **Fig. 3a (`flat_hack`) Coherence Without $\eta$ (§4.2)**: Prepending an empty root class
resolves the `Ring → AddCommMonoid` diamond (and all other diamonds in Fig. 1) purely by
$\iota$-reduction without structure $\eta$. -/
theorem fig3a_flatHack_ring_to_addCommMonoid_iotaEqv
    (t : RecordTerm (Option AlgNode) AlgField Unit) :
    IotaEqv
      ((flatHackLayout algDAG).evalPath (liftToFlatHack ringToACMViaSemiring) t)
      ((flatHackLayout algDAG).evalPath (liftToFlatHack ringToACMViaAddCommGroup) t) :=
  (flatHackLayout algDAG).evalPath_iotaEqv_of_subtreeConvex (flatHack_subtreeConvex algDAG)
    (liftToFlatHack ringToACMViaSemiring) (liftToFlatHack ringToACMViaAddCommGroup) t

/-! ### Section 4.3 (Fig. 3b): Re-Rooting Preferred Paths Resolves Fig. 1 Without $\eta$ -/

/-- The Fig. 3b spanning tree on Fig. 1 (§4.3): identical to Listing 2b except `AddCommGroup`'s
preferred parent is changed from `AddGroup` to `AddCommMonoid`, so both incoming edges into
`AddCommMonoid` are preferred. -/
@[expose]
def fig3bLayout : RecordLayout algDAG where
  prefParent
    | .addMonoid => none
    | .addCommMonoid => some .addMonoid
    | .semiring => some .addCommMonoid
    | .addGroup => some .addMonoid
    | .addCommGroup => some .addCommMonoid
    | .ring => some .semiring
  prefParent_edge := by
    intro u p h
    cases u <;> cases h <;> trivial

/-- `fig3bLayout` is a spanning in-arborescence rooted at `AddMonoid`. -/
theorem fig3b_isSpanningTree : fig3bLayout.IsSpanningTree .addMonoid := by
  refine ⟨rfl, fun u ↦ ?_⟩
  cases u with
  | addMonoid => exact .refl
  | addCommMonoid => exact Relation.ReflTransGen.single rfl
  | semiring => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  | addGroup => exact Relation.ReflTransGen.single rfl
  | addCommGroup => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  | ring =>
    exact Relation.ReflTransGen.head rfl
      (Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl))

private theorem fig3b_prefReachable_addCommMonoid_of_reachable {w : AlgNode}
    (hw : algDAG.Reachable w .addCommMonoid) :
    fig3bLayout.PrefReachable w .addCommMonoid := by
  cases w with
  | addCommMonoid => exact .refl
  | semiring => exact Relation.ReflTransGen.single rfl
  | addCommGroup => exact Relation.ReflTransGen.single rfl
  | ring => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  | addMonoid =>
    exfalso
    rcases Relation.ReflTransGen.cases_head hw with h_eq | ⟨b, hb, _⟩
    · cases h_eq
    · cases b <;> cases hb
  | addGroup =>
    exfalso
    rcases Relation.ReflTransGen.cases_head hw with h_eq | ⟨b, hb, hba⟩
    · cases h_eq
    · cases b <;> cases hb
      rcases Relation.ReflTransGen.cases_head hba with h_eq2 | ⟨c, hc, _⟩
      · cases h_eq2
      · cases c <;> cases hc

private theorem fig3b_prefReachable_singleton {u z : AlgNode}
    (hno : ∀ v : AlgNode, fig3bLayout.prefParent v ≠ some z)
    (h : fig3bLayout.PrefReachable u z) : u = z := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, _, hbz⟩
  · rfl
  · exact (hno b hbz).elim

private theorem algDAG_rank_le_of_reachable {u v : AlgNode} (h : algDAG.Reachable u v) :
    v.rank ≤ u.rank := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih => exact le_trans (Nat.le_of_lt (algEdge_rank_lt hbc)) ih

/-- `fig3bLayout` satisfies `SubtreeConvex` on all of Fig. 1 (§4.3, Fig. 3b). -/
theorem fig3b_subtreeConvex : fig3bLayout.SubtreeConvex := by
  intro u w z huw hwz huz
  cases z with
  | addMonoid => exact fig3b_isSpanningTree.2 w
  | addCommMonoid => exact fig3b_prefReachable_addCommMonoid_of_reachable hwz
  | semiring =>
    cases w with
    | semiring => exact .refl
    | ring => exact Relation.ReflTransGen.single rfl
    | addMonoid | addCommMonoid | addGroup | addCommGroup =>
      exfalso
      rcases Relation.ReflTransGen.cases_tail hwz with h_eq | ⟨b, hwb, hbz⟩
      · cases h_eq
      · cases b <;> cases hbz
        have hr := algDAG_rank_le_of_reachable hwb
        simp [AlgNode.rank] at hr
  | addGroup =>
    have hu : u = .addGroup := fig3b_prefReachable_singleton (fun v ↦ by cases v <;> decide) huz
    subst hu
    have hw : w = .addGroup := algDAG.eq_of_reachable_of_reachable hwz huw
    subst hw; exact .refl
  | addCommGroup =>
    have hu : u = .addCommGroup :=
      fig3b_prefReachable_singleton (fun v ↦ by cases v <;> decide) huz
    subst hu
    have hw : w = .addCommGroup := algDAG.eq_of_reachable_of_reachable hwz huw
    subst hw; exact .refl
  | ring =>
    have hu : u = .ring := fig3b_prefReachable_singleton (fun v ↦ by cases v <;> decide) huz
    subst hu
    have hw : w = .ring := algDAG.eq_of_reachable_of_reachable hwz huw
    subst hw; exact .refl

/-- **Fig. 3b Complete $\iota$-Coherence (§4.3)**: Choosing `AddCommGroup → AddCommMonoid` as
preferred makes EVERY diamond in Fig. 1 $\iota$-coherent without structure $\eta$-reduction. -/
theorem fig3b_iotaCoherent : fig3bLayout.IotaCoherent :=
  fig3bLayout.iotaCoherent_iff_subtreeConvex.mpr fig3b_subtreeConvex

/-- Corollary (Fig. 3b): Both `Ring → AddCommMonoid` paths are $\iota$-convertible
without $\eta$. -/
theorem fig3b_ring_to_addCommMonoid_iotaEqv (t : RecordTerm AlgNode AlgField Unit) :
    IotaEqv (fig3bLayout.evalPath ringToACMViaSemiring t)
      (fig3bLayout.evalPath ringToACMViaAddCommGroup t) :=
  fig3bLayout.evalPath_iotaEqv_of_subtreeConvex fig3b_subtreeConvex
    ringToACMViaSemiring ringToACMViaAddCommGroup t

/-! ### Section 4.4: Root-Targeted Paths in Listing 2b Are Always $\iota$-Coherent -/

/-- Even under the broken Listing 2b layout, any two paths from `Ring` to the root `AddMonoid`
are $\iota$-convertible without structure $\eta$-reduction (§4.4). -/
theorem listing2b_ring_to_addMonoid_iotaEqv (p q : DAGPath algDAG .ring .addMonoid)
    (t : RecordTerm AlgNode AlgField Unit) :
    IotaEqv (listing2bLayout.evalPath p t) (listing2bLayout.evalPath q t) :=
  listing2bLayout.evalPath_root_iotaEqv listing2b_isSpanningTree p q t

end Papers.arxiv_2306_00617
