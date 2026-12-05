module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.Analysis.MetricGraph.Gluing
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tropical Semifields, Compactified Tropical Curves, and Subdivisions

Formalization of the algebraic and geometric preliminaries in Sections 2.1 and 2.2 of
JuAe Song, *$\boldsymbol{T}$-algebra homomorphisms between rational function semifields of
tropical curves* (`arXiv:2304.03508`):

1. **Tropical and Boolean semifields** (`TropicalSemifield`, `BooleanSemifield`):
   `MaxTropical (WithBot ℝ)` and `MaxTropical (WithBot (Fin 1))`, together with the canonical
   subsemifield inclusion `booleanToTropical : BooleanSemifield →+* TropicalSemifield` and the
   noninjective collapse homomorphism `tropicalToBoolean : TropicalSemifield →+* BooleanSemifield`
   (`ex1`).
2. **Tropical curves and compactification** (`TropicalCurve`, `TropicalCurve.ExtPoint`):
   A tropical curve $\Gamma$ is modeled by a finite, connected, nonempty metric multigraph
   `MetricGraph V BEdge Ray` whose bounded edges have positive finite lengths and whose rays
   compactify $[0, \infty)$ to $[0, \infty]$ via points at infinity
   $\Gamma_\infty \simeq \mathrm{Ray}$.
   We construct the canonical compact Hausdorff topology on `Γ.ExtPoint`, valence `Γ.valence`,
   and looplessness `Γ.IsLoopless`.
3. **Ray and edge subdivisions** (`TropicalCurve.subdivideRay`, `TropicalCurve.Subdivision`):
   Subdividing bounded edges (`MetricGraph.subdivideEdge`) and rays (`subdivideRay`) produces
   isometric/homeomorphic loopless models realizing any finite set of finite points as vertices.

## Main declarations

- `TropicalSemifield`, `BooleanUnit`, `BooleanSemifield`, `ofReal`, `booleanToTropical`,
  `tropicalToBoolean`, `not_injective_tropicalToBoolean`
- `TropicalCurve`, `TropicalCurve.ExtPoint`, `TropicalCurve.finitePoints`,
  `TropicalCurve.inftyPoints`, `TropicalCurve.valence`, `TropicalCurve.IsLoopless`
- `TropicalCurve.instTopologicalSpaceExtPoint`, `TropicalCurve.isOpen_finitePoints`,
  `TropicalCurve.isClosed_inftyPoints`, `TropicalCurve.tendsto_rayMap_inftyPoint`,
  `TropicalCurve.t2Space_extPoint`, `TropicalCurve.compactSpace_extPoint`
- `TropicalCurve.subdivideRay`, `TropicalCurve.subdivideRayIsometryEquiv`,
  `TropicalCurve.Subdivision`, `TropicalCurve.exists_loopless_subdivision_containing`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{subsection2.1}`: `TropicalSemifield`, `BooleanSemifield`, `booleanToTropical`.
  - `\label{ex1}`: `tropicalToBoolean`, `not_injective_tropicalToBoolean`.
  - `\label{subsection2.2}`: `TropicalCurve`, `TropicalCurve.ExtPoint`,
    `TropicalCurve.finitePoints`, `TropicalCurve.inftyPoints`, `TropicalCurve.valence`,
    `TropicalCurve.IsLoopless`, `TropicalCurve.Subdivision`,
    `TropicalCurve.exists_loopless_subdivision_containing`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

/-! ### 1. Tropical and Boolean Semifields (Section 2.1 & Example 3.2) -/

/-- The max-plus tropical semifield $\boldsymbol{T} = (\mathbb{R} \cup \{-\infty\}, \max, +)$. -/
abbrev TropicalSemifield : Type := MaxTropical (WithBot ℝ)

/-- Canonical one-element additive monoid `{0}` used as the finite carrier of the Boolean
semifield $\boldsymbol{B} = \{0, -\infty\}$. -/
structure BooleanUnit : Type where
  /-- The unique element `0` of `BooleanUnit`. -/
  mk ::
  deriving DecidableEq, Inhabited

instance : Subsingleton BooleanUnit where
  allEq _ _ := rfl

instance : AddCommMonoid BooleanUnit where
  add _ _ := ⟨⟩
  add_assoc _ _ _ := rfl
  zero := ⟨⟩
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  nsmul _ _ := ⟨⟩

instance : LinearOrder BooleanUnit where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm _ _ _ _ := rfl
  le_total _ _ := Or.inl trivial
  toDecidableLE _ _ := instDecidableTrue

instance : IsOrderedAddMonoid BooleanUnit where
  add_le_add_left _ _ _ _ := trivial

/-- The Boolean semifield $\boldsymbol{B} = (\{0, -\infty\}, \max, +)$. -/
abbrev BooleanSemifield : Type := MaxTropical (WithBot BooleanUnit)

/-- Embed a real number $r \in \mathbb{R}$ as a finite element of `TropicalSemifield`. -/
def ofReal (r : ℝ) : TropicalSemifield := trop (r : WithBot ℝ)

lemma ofReal_def (r : ℝ) : ofReal r = trop (r : WithBot ℝ) := rfl

@[simp, grind =] lemma untrop_ofReal (r : ℝ) : untrop (ofReal r) = (r : WithBot ℝ) := rfl

@[simp] lemma ofReal_zero : ofReal 0 = 1 := rfl

lemma ofReal_injective : Function.Injective ofReal := fun _ _ h ↦
  WithBot.coe_injective (trop_injective.eq_iff.mp h)

@[simp] lemma ofReal_inj {a b : ℝ} : ofReal a = ofReal b ↔ a = b := ofReal_injective.eq_iff

@[simp] lemma ofReal_ne_zero (r : ℝ) : ofReal r ≠ 0 := by
  intro h; exact WithBot.coe_ne_bot ((untrop_inj_iff _ _).mpr h)

@[simp] lemma ofReal_add (a b : ℝ) : ofReal (a + b) = ofReal a * ofReal b :=
  untrop_injective (by simp [ofReal, WithBot.coe_add])

@[simp] lemma ofReal_max (a b : ℝ) : ofReal (max a b) = ofReal a + ofReal b :=
  untrop_injective (by simp [ofReal])

@[simp] lemma ofReal_inv (a : ℝ) : (ofReal a)⁻¹ = ofReal (-a) := rfl

/-- Canonical subsemifield inclusion $\boldsymbol{B} \hookrightarrow \boldsymbol{T}$ sending
$-\infty \mapsto -\infty$ and $0 \mapsto 0$. -/
def booleanToTropical : BooleanSemifield →+* TropicalSemifield where
  toFun b := trop (WithBot.map (fun _ : BooleanUnit ↦ (0 : ℝ)) (untrop b))
  map_zero' := untrop_injective (by simp)
  map_one' := untrop_injective (by simp)
  map_add' a b := untrop_injective <| by
    cases ha : untrop a <;> cases hb : untrop b <;> simp [ha, hb]
  map_mul' a b := untrop_injective <| by
    cases ha : untrop a <;> cases hb : untrop b <;> simp [ha, hb, ← WithBot.coe_add]

lemma booleanToTropical_injective : Function.Injective booleanToTropical := by
  intro a b h
  have h' : WithBot.map (fun _ : BooleanUnit ↦ (0 : ℝ)) (untrop a) =
      WithBot.map (fun _ : BooleanUnit ↦ (0 : ℝ)) (untrop b) := congrArg untrop h
  apply untrop_injective
  rcases ha : untrop a with _ | ⟨⟩ <;> rcases hb : untrop b with _ | ⟨⟩
  · rfl
  · rw [ha, hb] at h'; cases h'
  · rw [ha, hb] at h'; cases h'
  · rfl

/-- Collapse semiring homomorphism $\boldsymbol{T} \to \boldsymbol{B}$ sending every finite
element $t \neq -\infty$ to $0 = 1_{\boldsymbol{B}}$ and $-\infty$ to $-\infty = 0_{\boldsymbol{B}}$
(`ex1`). -/
def tropicalToBoolean : TropicalSemifield →+* BooleanSemifield where
  toFun t := trop (WithBot.map (fun _ : ℝ ↦ (⟨⟩ : BooleanUnit)) (untrop t))
  map_zero' := untrop_injective (by simp)
  map_one' := untrop_injective (by simp)
  map_add' a b := untrop_injective <| by
    cases ha : untrop a <;> cases hb : untrop b <;> simp [ha, hb]
    rfl
  map_mul' a b := untrop_injective <| by
    cases ha : untrop a <;> cases hb : untrop b <;> simp [ha, hb, ← WithBot.coe_add]

@[simp] lemma tropicalToBoolean_zero : tropicalToBoolean 0 = 0 := map_zero _

@[simp] lemma tropicalToBoolean_ofReal (r : ℝ) : tropicalToBoolean (ofReal r) = 1 :=
  untrop_injective rfl

/-- Example 3.2 (`ex1`): `tropicalToBoolean : 𝐓 →+* 𝐁` is a noninjective semiring homomorphism
between semifields. -/
theorem not_injective_tropicalToBoolean : ¬ Function.Injective tropicalToBoolean := by
  intro hinj
  have h01 : ofReal 0 = ofReal 1 := hinj (by simp)
  exact zero_ne_one (ofReal_injective h01)

/-! ### 2. Tropical Curves and Compactified Point Space (Section 2.2) -/

universe u

/-- A tropical curve $\Gamma$ represented by a finite, connected, nonempty metric multigraph
whose bounded edges have positive finite lengths and whose rays compactify at infinity. -/
structure TropicalCurve : Type (u + 1) where
  /-- Vertex index type. -/
  V : Type u
  /-- Bounded-edge index type. -/
  BEdge : Type u
  /-- Unbounded-ray (infinite leaf-edge) index type. -/
  Ray : Type u
  /-- Finiteness of vertices. -/
  [fintypeV : Fintype V]
  /-- Finiteness of bounded edges. -/
  [fintypeBEdge : Fintype BEdge]
  /-- Finiteness of rays. -/
  [fintypeRay : Fintype Ray]
  /-- Nonemptiness of the vertex set. -/
  [nonemptyV : Nonempty V]
  /-- Underlying metric multigraph with bounded edges and rays. -/
  graph : MetricGraph V BEdge Ray
  /-- Connectivity of the underlying multigraph. -/
  connected : graph.IsConnected

namespace TropicalCurve

variable (Γ : TropicalCurve.{u})

instance instFintypeV : Fintype Γ.V := Γ.fintypeV

instance instFintypeBEdge : Fintype Γ.BEdge := Γ.fintypeBEdge

instance instFintypeRay : Fintype Γ.Ray := Γ.fintypeRay

instance instNonemptyV : Nonempty Γ.V := Γ.nonemptyV

instance instFactIsPreconnected : Fact Γ.graph.IsPreconnected := ⟨Γ.connected.isPreconnected⟩

instance instFactHasPosInfEdgeLen : Fact Γ.graph.HasPosInfEdgeLen :=
  ⟨Γ.graph.hasPosInfEdgeLen_of_finite⟩

instance instNonemptyPoint : Nonempty Γ.graph.Point := inferInstance

/-- Total point set $\Gamma = (\Gamma \setminus \Gamma_\infty) \sqcup \Gamma_\infty$ of a
tropical curve, adjoining one point at infinity `.infty r` for each ray $r$. -/
inductive ExtPoint : Type u
  /-- A finite point $x \in \Gamma \setminus \Gamma_\infty$. -/
  | finite (x : Γ.graph.Point) : ExtPoint
  /-- The point at infinity $\infty_r \in \Gamma_\infty$ compactifying ray $r$. -/
  | infty (r : Γ.Ray) : ExtPoint

/-- Equivalence between `Γ.ExtPoint` and `Γ.graph.Point ⊕ Γ.Ray`. -/
def extPointEquivSum : Γ.ExtPoint ≃ Γ.graph.Point ⊕ Γ.Ray where
  toFun | .finite x => .inl x | .infty r => .inr r
  invFun | .inl x => .finite x | .inr r => .infty r
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The subset $\Gamma \setminus \Gamma_\infty$ of finite points. -/
def finitePoints : Set Γ.ExtPoint := Set.range ExtPoint.finite

/-- The subset $\Gamma_\infty$ of points at infinity. -/
def inftyPoints : Set Γ.ExtPoint := Set.range ExtPoint.infty

@[simp] lemma finitePoints_union_inftyPoints :
    Γ.finitePoints ∪ Γ.inftyPoints = Set.univ := by
  ext x; cases x <;> simp [finitePoints, inftyPoints]

@[simp] lemma disjoint_finitePoints_inftyPoints :
    Disjoint Γ.finitePoints Γ.inftyPoints := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨r, h⟩
  cases h

lemma finitePoint_injective : Function.Injective (ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint) :=
  fun _ _ h ↦ ExtPoint.finite.inj h

lemma inftyPoint_injective : Function.Injective (ExtPoint.infty : Γ.Ray → Γ.ExtPoint) :=
  fun _ _ h ↦ ExtPoint.infty.inj h

/-- Valence $\mathrm{val}(x)$ of a point $x \in \Gamma$: `vertexDegree v` at vertices,
`2` at interior points of bounded edges and rays, and `1` at points at infinity. -/
noncomputable def valence : Γ.ExtPoint → ℕ
  | .finite (.vertex v) => Γ.graph.vertexDegree v
  | .finite (.edge _ _) => 2
  | .finite (.ray _ _) => 2
  | .infty _ => 1

@[simp] lemma valence_infty (r : Γ.Ray) : Γ.valence (.infty r) = 1 := rfl

@[simp] lemma valence_edge (e : Γ.BEdge) (t : Set.Ioo (0 : ℝ) (Γ.graph.edgeLen e)) :
    Γ.valence (.finite (.edge e t)) = 2 := rfl

@[simp] lemma valence_ray (r : Γ.Ray) (t : Set.Ioi (0 : ℝ)) :
    Γ.valence (.finite (.ray r t)) = 2 := rfl

/-- A tropical curve model is *loopless* if no bounded edge has `src e = tgt e`. -/
def IsLoopless : Prop := ∀ e : Γ.BEdge, Γ.graph.src e ≠ Γ.graph.tgt e

lemma isLoopless_def : Γ.IsLoopless = ∀ e : Γ.BEdge, Γ.graph.src e ≠ Γ.graph.tgt e := rfl

/-! ### 3. Compact Hausdorff Topology on `Γ.ExtPoint` -/

/-- Canonical topology on `Γ.ExtPoint`: a set $U$ is open iff its finite trace is open in the
metric graph `Γ.graph.Point` and for every `.infty r ∈ U`, `U` contains a ray tail
$\{\mathrm{finite}(\mathrm{rayMap}\ r\ t) \mid t > R\}$. -/
instance instTopologicalSpaceExtPoint : TopologicalSpace Γ.ExtPoint where
  IsOpen U :=
    IsOpen {x : Γ.graph.Point | ExtPoint.finite x ∈ U} ∧
      ∀ r : Γ.Ray, ExtPoint.infty r ∈ U →
        ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, R < t → ExtPoint.finite (Γ.graph.rayMap r t) ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ trivial⟩⟩
  isOpen_inter s t hs ht := ⟨hs.1.inter ht.1, fun r hr ↦ by
    obtain ⟨R₁, hR₁, h₁⟩ := hs.2 r hr.1
    obtain ⟨R₂, hR₂, h₂⟩ := ht.2 r hr.2
    exact ⟨max R₁ R₂, le_max_of_le_left hR₁, fun u hu ↦
      ⟨h₁ u ((le_max_left R₁ R₂).trans_lt hu), h₂ u ((le_max_right R₁ R₂).trans_lt hu)⟩⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun r ⟨U, hUS, hrU⟩ ↦ ?_⟩
    · have heq : {x : Γ.graph.Point | ExtPoint.finite x ∈ ⋃₀ S} =
          ⋃ U ∈ S, {x : Γ.graph.Point | ExtPoint.finite x ∈ U} := by ext x; simp
      rw [heq]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · obtain ⟨R, hR, htail⟩ := (hS U hUS).2 r hrU
      exact ⟨R, hR, fun t ht ↦ Set.mem_sUnion.mpr ⟨U, hUS, htail t ht⟩⟩

lemma isOpen_extPoint_iff {U : Set Γ.ExtPoint} :
    IsOpen U ↔ IsOpen {x : Γ.graph.Point | ExtPoint.finite x ∈ U} ∧
      ∀ r : Γ.Ray, ExtPoint.infty r ∈ U →
        ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, R < t → ExtPoint.finite (Γ.graph.rayMap r t) ∈ U :=
  Iff.rfl

/-- Inclusion of finite points `ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint` is continuous. -/
theorem continuous_finitePoint : Continuous (ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint) :=
  continuous_def.mpr fun _ hU ↦ hU.1

/-- Inclusion of finite points is an open map. -/
theorem isOpenMap_finitePoint : IsOpenMap (ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint) := by
  intro V hV
  refine ⟨?_, fun r ⟨x, _, hxr⟩ ↦ nomatch hxr⟩
  have heq : {x : Γ.graph.Point | ExtPoint.finite x ∈ ExtPoint.finite '' V} = V :=
    Set.preimage_image_eq V Γ.finitePoint_injective
  rw [heq]
  exact hV

/-- Inclusion of finite points is an open topological embedding. -/
theorem isOpenEmbedding_finitePoint :
    IsOpenEmbedding (ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap Γ.continuous_finitePoint
    Γ.finitePoint_injective Γ.isOpenMap_finitePoint

theorem isOpen_finitePoints : IsOpen Γ.finitePoints :=
  Γ.isOpenEmbedding_finitePoint.isOpen_range

theorem isClosed_inftyPoints : IsClosed Γ.inftyPoints := by
  have hcompl : Γ.inftyPointsᶜ = Γ.finitePoints := by
    ext x; cases x <;> simp [finitePoints, inftyPoints]
  rw [← isOpen_compl_iff, hcompl]
  exact Γ.isOpen_finitePoints

/-- Along ray $r$, `t ↦ .finite (Γ.graph.rayMap r t)` converges to `.infty r` as $t \to +\infty$. -/
theorem tendsto_rayMap_inftyPoint (r : Γ.Ray) :
    Tendsto (fun t : ℝ ↦ ExtPoint.finite (Γ.graph.rayMap r t)) atTop (𝓝 (.infty r)) := by
  rw [tendsto_nhds]
  intro U hU hrU
  obtain ⟨R, _, htail⟩ := hU.2 r hrU
  exact Filter.eventually_atTop.mpr ⟨R + 1, fun t ht ↦ htail t (by linarith)⟩

private lemma isOpen_rayTail_point (r : Γ.Ray) {R : ℝ} (hR : 0 ≤ R) :
    IsOpen (Γ.graph.rayMap r '' Set.Ioi R) := by
  have heq : Γ.graph.rayMap r '' Set.Ioi R =
      Γ.graph.openRaySet r \ (Γ.graph.rayMap r '' Set.Icc 0 R) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_sdiff, mem_openRaySet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht0 : 0 < t := hR.trans_lt ht
      rw [Γ.graph.rayMap_of_pos r ht0]
      refine ⟨⟨⟨t, ht0⟩, rfl⟩, ?_⟩
      rintro ⟨s, ⟨hs0, hsR⟩, hst⟩
      have hinj := Γ.graph.injOn_rayMap_Ici r hs0 ht0.le
        (hst.trans (Γ.graph.rayMap_of_pos r ht0).symm)
      linarith
    · rintro ⟨⟨⟨t, ht0⟩, rfl⟩, hnot⟩
      refine ⟨t, ?_, Γ.graph.rayMap_coe_Ioi r ⟨t, ht0⟩⟩
      by_contra hle
      exact hnot ⟨t, ⟨ht0.le, not_lt.mp hle⟩, Γ.graph.rayMap_coe_Ioi r ⟨t, ht0⟩⟩
  rw [heq]
  exact (Γ.graph.isOpen_openRaySet r).sdiff
    (isCompact_Icc.image (Γ.graph.continuous_rayMap r)).isClosed

private noncomputable def rayTailSet (r : Γ.Ray) (R : ℝ) : Set Γ.ExtPoint :=
  insert (.infty r) (ExtPoint.finite '' (Γ.graph.rayMap r '' Set.Ioi R))

private lemma isOpen_rayTailSet (r : Γ.Ray) {R : ℝ} (hR : 0 ≤ R) :
    IsOpen (Γ.rayTailSet r R) := by
  refine ⟨?_, fun r' hr' ↦ ?_⟩
  · have heq : {x : Γ.graph.Point | ExtPoint.finite x ∈ Γ.rayTailSet r R} =
        Γ.graph.rayMap r '' Set.Ioi R := by
      ext x
      simp only [rayTailSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro (h | ⟨y, hy, hxy⟩)
        · cases h
        · exact ExtPoint.finite.inj hxy ▸ hy
      · intro hx
        exact Or.inr ⟨x, hx, rfl⟩
    rw [heq]
    exact Γ.isOpen_rayTail_point r hR
  · simp only [rayTailSet, Set.mem_insert_iff, Set.mem_image] at hr'
    rcases hr' with h | ⟨_, _, h⟩
    · obtain rfl := (ExtPoint.infty.inj h).symm
      exact ⟨R, hR, fun t ht ↦ Or.inr ⟨Γ.graph.rayMap r t, ⟨t, ht, rfl⟩, rfl⟩⟩
    · cases h

/-- `Γ.ExtPoint` is Hausdorff (`T2Space`). -/
instance t2Space_extPoint : T2Space Γ.ExtPoint where
  t2 x y hxy := by
    cases x with
    | finite x =>
      cases y with
      | finite y =>
        have hne : x ≠ y := fun h ↦ hxy (congrArg ExtPoint.finite h)
        obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hne
        refine ⟨ExtPoint.finite '' U, ExtPoint.finite '' V,
          Γ.isOpenMap_finitePoint U hU, Γ.isOpenMap_finitePoint V hV,
          ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩, ?_⟩
        exact Set.disjoint_image_of_injective Γ.finitePoint_injective hdisj
      | infty r =>
        let R : ℝ := dist x (.vertex (Γ.graph.rayOrigin r)) + 2
        have hR : 0 ≤ R := by
          linarith [dist_nonneg (x := x) (y := .vertex (Γ.graph.rayOrigin r))]
        refine ⟨ExtPoint.finite '' Metric.ball x 1, Γ.rayTailSet r R,
          Γ.isOpenMap_finitePoint _ Metric.isOpen_ball, Γ.isOpen_rayTailSet r hR,
          ⟨x, Metric.mem_ball_self zero_lt_one, rfl⟩, Or.inl rfl, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ (h | ⟨w, ⟨t, ht, rfl⟩, hw⟩)
        · cases h
        · obtain rfl := ExtPoint.finite.inj hw
          rw [Metric.mem_ball, dist_comm] at hz
          have ht' : dist x (.vertex (Γ.graph.rayOrigin r)) + 2 < t := ht
          have hdist : dist (.vertex (Γ.graph.rayOrigin r)) (Γ.graph.rayMap r t) = t := by
            rw [← Γ.graph.rayMap_zero r,
              Γ.graph.dist_rayMap_eq_abs_sub (r := r) le_rfl (hR.trans ht.le),
              sub_zero, abs_of_pos (hR.trans_lt ht)]
          have htri := dist_triangle (.vertex (Γ.graph.rayOrigin r)) x (Γ.graph.rayMap r t)
          rw [dist_comm (.vertex (Γ.graph.rayOrigin r)) x] at htri
          linarith
    | infty r₁ =>
      cases y with
      | finite y =>
        let R : ℝ := dist y (.vertex (Γ.graph.rayOrigin r₁)) + 2
        have hR : 0 ≤ R := by
          linarith [dist_nonneg (x := y) (y := .vertex (Γ.graph.rayOrigin r₁))]
        refine ⟨Γ.rayTailSet r₁ R, ExtPoint.finite '' Metric.ball y 1,
          Γ.isOpen_rayTailSet r₁ hR, Γ.isOpenMap_finitePoint _ Metric.isOpen_ball,
          Or.inl rfl, ⟨y, Metric.mem_ball_self zero_lt_one, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ (h | ⟨w, ⟨t, ht, rfl⟩, hw⟩) ⟨z, hz, hzw⟩
        · rw [h] at hzw; cases hzw
        · rw [← hw] at hzw
          obtain rfl := ExtPoint.finite.inj hzw
          rw [Metric.mem_ball, dist_comm] at hz
          have ht' : dist y (.vertex (Γ.graph.rayOrigin r₁)) + 2 < t := ht
          have hdist : dist (.vertex (Γ.graph.rayOrigin r₁)) (Γ.graph.rayMap r₁ t) = t := by
            rw [← Γ.graph.rayMap_zero r₁,
              Γ.graph.dist_rayMap_eq_abs_sub (r := r₁) le_rfl (hR.trans ht.le),
              sub_zero, abs_of_pos (hR.trans_lt ht)]
          have htri := dist_triangle (.vertex (Γ.graph.rayOrigin r₁)) y (Γ.graph.rayMap r₁ t)
          rw [dist_comm (.vertex (Γ.graph.rayOrigin r₁)) y] at htri
          linarith
      | infty r₂ =>
        have hr : r₁ ≠ r₂ := fun h ↦ hxy (congrArg ExtPoint.infty h)
        refine ⟨Γ.rayTailSet r₁ 0, Γ.rayTailSet r₂ 0,
          Γ.isOpen_rayTailSet r₁ le_rfl, Γ.isOpen_rayTailSet r₂ le_rfl,
          Or.inl rfl, Or.inl rfl, ?_⟩
        rw [Set.disjoint_left]
        rintro _ (h₁ | ⟨_, ⟨t₁, ht₁, rfl⟩, h₁⟩) (h₂ | ⟨_, ⟨t₂, ht₂, rfl⟩, h₂⟩)
        · rw [h₁] at h₂; exact hr (ExtPoint.infty.inj h₂)
        · rw [h₁] at h₂; cases h₂
        · rw [← h₁] at h₂; cases h₂
        · rw [← h₁] at h₂
          obtain heq := ExtPoint.finite.inj h₂
          rw [Γ.graph.rayMap_of_pos r₁ ht₁, Γ.graph.rayMap_of_pos r₂ ht₂] at heq
          cases heq
          exact hr rfl

private lemma isCompact_closedRayCompact (r : Γ.Ray) :
    IsCompact (insert (.infty r) (ExtPoint.finite '' Γ.graph.closedRaySet r)) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have hmem : ExtPoint.infty r ∈ ⋃ i, U i := hcov (Set.mem_insert _ _)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨R, _, htail⟩ := (hU i₀).2 r hi₀
  have hcompIcc :
      IsCompact ((fun t : ℝ ↦ ExtPoint.finite (Γ.graph.rayMap r t)) '' Set.Icc 0 (R + 1)) :=
    isCompact_Icc.image (Γ.continuous_finitePoint.comp (Γ.graph.continuous_rayMap r))
  obtain ⟨s, hs⟩ := hcompIcc.elim_finite_subcover U hU fun z ⟨t, ht, htz⟩ ↦
    htz ▸ hcov (Set.mem_insert_of_mem _ ⟨Γ.graph.rayMap r t, ⟨t, ht.1, rfl⟩, rfl⟩)
  refine ⟨insert i₀ s, fun z hz ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hz with rfl | ⟨w, ⟨t, ht0, rfl⟩, rfl⟩
  · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  · by_cases htR : R < t
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, htail t htR⟩
    · have hmem' : ExtPoint.finite (Γ.graph.rayMap r t) ∈ ⋃ i ∈ s, U i :=
        hs ⟨t, ⟨ht0, by linarith⟩, rfl⟩
      obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hmem'
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hzi⟩

/-- `Γ.ExtPoint` is compact (`CompactSpace`). -/
instance compactSpace_extPoint : CompactSpace Γ.ExtPoint where
  isCompact_univ := by
    have huniv : (Set.univ : Set Γ.ExtPoint) =
        (ExtPoint.finite '' Γ.graph.vertexSet) ∪
          (⋃ e : Γ.BEdge, ExtPoint.finite '' Γ.graph.closedEdgeSet e) ∪
          (⋃ r : Γ.Ray, insert (.infty r) (ExtPoint.finite '' Γ.graph.closedRaySet r)) := by
      ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_image, Set.mem_iUnion, Set.mem_insert_iff,
        true_iff]
      cases z with
      | finite x =>
        cases x with
        | vertex v => exact Or.inl (Or.inl ⟨.vertex v, ⟨v, rfl⟩, rfl⟩)
        | edge e t =>
          exact Or.inl (Or.inr ⟨e, .edge e t,
            Γ.graph.openEdgeSet_subset_closedEdgeSet e ⟨t, rfl⟩, rfl⟩)
        | ray r t =>
          exact Or.inr ⟨r, Or.inr ⟨.ray r t,
            Γ.graph.openRaySet_subset_closedRaySet r ⟨t, rfl⟩, rfl⟩⟩
      | infty r => exact Or.inr ⟨r, Or.inl rfl⟩
    rw [huniv]
    refine (((Set.finite_range Point.vertex).image _).isCompact.union
      (isCompact_iUnion fun e ↦
        (Γ.graph.isCompact_closedEdgeSet e).image Γ.continuous_finitePoint)).union
      (isCompact_iUnion fun r ↦ Γ.isCompact_closedRayCompact r)

/-! ### 4. Ray Subdivision and Loopless Subdivision Models -/

/-- Subdivide ray `r₀` of `G` at coordinate `t₀ > 0`, inserting a new vertex `none` at
`G.rayMap r₀ t₀`, turning `[0, t₀]` into a bounded edge `none` of length `t₀`, and shifting
ray `r₀` to start at `none`. -/
noncomputable def subdivideRay {V BEdge Ray : Type u} (G : MetricGraph V BEdge Ray) (r₀ : Ray)
    (t₀ : ℝ) (ht₀ : 0 < t₀) : MetricGraph (Option V) (Option BEdge) Ray where
  src
    | some e => some (G.src e)
    | none => some (G.rayOrigin r₀)
  tgt
    | some e => some (G.tgt e)
    | none => none
  edgeLenPos
    | some e => G.edgeLenPos e
    | none => ⟨t₀, ht₀⟩
  rayOrigin r := by
    classical
    exact if r = r₀ then none else some (G.rayOrigin r)

/-- Point map from `(subdivideRay G r₀ t₀ ht₀).Point` to `G.Point`. -/
noncomputable def subdivideRayFun {V BEdge Ray : Type u} (G : MetricGraph V BEdge Ray)
    (r₀ : Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) : (subdivideRay G r₀ t₀ ht₀).Point → G.Point
  | .vertex (some v) => .vertex v
  | .vertex none => G.rayMap r₀ t₀
  | .edge (some e) t => .edge e t
  | .edge none t => G.rayMap r₀ t.1
  | .ray r t => by
    classical
    exact if r = r₀ then G.rayMap r₀ (t₀ + t.1) else .ray r t

lemma subdivideRay_isConnected {V BEdge Ray : Type u} (G : MetricGraph V BEdge Ray)
    (hG : G.IsConnected) (r₀ : Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    (subdivideRay G r₀ t₀ ht₀).IsConnected := by
  refine ⟨⟨none⟩, fun u v ↦ ?_⟩
  have hnone : ∀ w : V, Nonempty ((subdivideRay G r₀ t₀ ht₀).Walk none (some w)) := by
    intro w
    obtain ⟨p⟩ := hG.isPreconnected (G.rayOrigin r₀) w
    have hlift : ∀ {a b : V}, G.Walk a b →
        Nonempty ((subdivideRay G r₀ t₀ ht₀).Walk (some a) (some b)) := by
      intro a b q
      induction q with
      | nil a => exact ⟨.nil (some a)⟩
      | consFwd e hs ht _ ih =>
        obtain ⟨ih'⟩ := ih
        exact ⟨.consFwd (some e) (congrArg some hs) (congrArg some ht) ih'⟩
      | consBwd e ht hs _ ih =>
        obtain ⟨ih'⟩ := ih
        exact ⟨.consBwd (some e) (congrArg some ht) (congrArg some hs) ih'⟩
    obtain ⟨q'⟩ := hlift p
    exact ⟨.consBwd none rfl rfl q'⟩
  cases u with
  | none =>
    cases v with
    | none => exact ⟨.nil none⟩
    | some w => exact hnone w
  | some u =>
    obtain ⟨pu⟩ := hnone u
    cases v with
    | none => exact ⟨pu.reverse⟩
    | some w =>
      obtain ⟨pw⟩ := hnone w
      exact ⟨pu.reverse.append pw⟩

lemma subdivideRayFun_bijective {V BEdge Ray : Type u} (G : MetricGraph V BEdge Ray)
    (r₀ : Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Function.Bijective (subdivideRayFun G r₀ t₀ ht₀) := by
  classical
  refine ⟨?_, ?_⟩
  · intro a b hab
    cases a with
    | vertex va =>
      cases va with
      | some va =>
        cases b with
        | vertex vb =>
          cases vb with
          | some vb => dsimp only [subdivideRayFun] at hab; cases hab; rfl
          | none =>
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ht₀] at hab; cases hab
        | edge eb tb =>
          cases eb with
          | some eb => dsimp only [subdivideRayFun] at hab; cases hab
          | none =>
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ tb.2.1] at hab; cases hab
        | ray rb tb =>
          dsimp only [subdivideRayFun] at hab
          split_ifs at hab with hrb
          · rw [G.rayMap_of_pos r₀ (add_pos ht₀ tb.2)] at hab; nomatch hab
      | none =>
        cases b with
        | vertex vb =>
          cases vb with
          | some vb =>
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ht₀] at hab; nomatch hab
          | none => rfl
        | edge eb tb =>
          rcases eb with _ | eb
          · have htb2 : tb.1 < t₀ := tb.2.2
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ht₀, G.rayMap_of_pos r₀ tb.2.1] at hab
            injection hab with _ hval
            have hteq : t₀ = tb.1 := Subtype.mk.inj hval
            linarith
          · dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ht₀] at hab; cases hab
        | ray rb tb =>
          dsimp only [subdivideRayFun] at hab
          split_ifs at hab with hrb
          · have htb1 : 0 < tb.1 := tb.2
            rw [G.rayMap_of_pos r₀ ht₀, G.rayMap_of_pos r₀ (add_pos ht₀ tb.2)] at hab
            injection hab with _ hval
            have hteq : t₀ = t₀ + tb.1 := Subtype.mk.inj hval
            linarith
          · rw [G.rayMap_of_pos r₀ ht₀] at hab; cases hab; exact absurd rfl hrb
    | edge ea ta =>
      cases ea with
      | some ea =>
        cases b with
        | vertex vb =>
          cases vb with
          | some vb => dsimp only [subdivideRayFun] at hab; nomatch hab
          | none =>
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ht₀] at hab; nomatch hab
        | edge eb tb =>
          cases eb with
          | some eb => dsimp only [subdivideRayFun] at hab; cases hab; rfl
          | none =>
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ tb.2.1] at hab; nomatch hab
        | ray rb tb =>
          dsimp only [subdivideRayFun] at hab
          split_ifs at hab with hrb
          · rw [G.rayMap_of_pos r₀ (add_pos ht₀ tb.2)] at hab; nomatch hab
      | none =>
        cases b with
        | vertex vb =>
          cases vb with
          | some vb =>
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ta.2.1] at hab; nomatch hab
          | none =>
            have hta2 : ta.1 < t₀ := ta.2.2
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ta.2.1, G.rayMap_of_pos r₀ ht₀] at hab
            injection hab with _ hval
            have hteq : ta.1 = t₀ := Subtype.mk.inj hval
            linarith
        | edge eb tb =>
          cases eb with
          | some eb =>
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ta.2.1] at hab; nomatch hab
          | none =>
            dsimp only [subdivideRayFun] at hab
            rw [G.rayMap_of_pos r₀ ta.2.1, G.rayMap_of_pos r₀ tb.2.1] at hab
            injection hab with _ hval
            congr 1; exact Subtype.ext (Subtype.mk.inj hval)
        | ray rb tb =>
          dsimp only [subdivideRayFun] at hab
          split_ifs at hab with hrb
          · have hta2 : ta.1 < t₀ := ta.2.2
            have htb1 : 0 < tb.1 := tb.2
            rw [G.rayMap_of_pos r₀ ta.2.1, G.rayMap_of_pos r₀ (add_pos ht₀ tb.2)] at hab
            injection hab with _ hval
            have hteq : ta.1 = t₀ + tb.1 := Subtype.mk.inj hval
            linarith
          · rw [G.rayMap_of_pos r₀ ta.2.1] at hab; cases hab; exact absurd rfl hrb
    | ray ra ta =>
      cases b with
      | vertex vb =>
        cases vb with
        | some vb =>
          dsimp only [subdivideRayFun] at hab
          split_ifs at hab with hra
          · rw [G.rayMap_of_pos r₀ (add_pos ht₀ ta.2)] at hab; nomatch hab
        | none =>
          dsimp only [subdivideRayFun] at hab
          split_ifs at hab with hra
          · have hta1 : 0 < ta.1 := ta.2
            rw [G.rayMap_of_pos r₀ (add_pos ht₀ ta.2), G.rayMap_of_pos r₀ ht₀] at hab
            injection hab with _ hval
            have hteq : t₀ + ta.1 = t₀ := Subtype.mk.inj hval
            linarith
          · rw [G.rayMap_of_pos r₀ ht₀] at hab; cases hab; exact absurd rfl hra
      | edge eb tb =>
        cases eb with
        | some eb =>
          dsimp only [subdivideRayFun] at hab
          split_ifs at hab with hra
          · rw [G.rayMap_of_pos r₀ (add_pos ht₀ ta.2)] at hab; nomatch hab
        | none =>
          dsimp only [subdivideRayFun] at hab
          split_ifs at hab with hra
          · have htb2 : tb.1 < t₀ := tb.2.2
            have hta1 : 0 < ta.1 := ta.2
            rw [G.rayMap_of_pos r₀ (add_pos ht₀ ta.2), G.rayMap_of_pos r₀ tb.2.1] at hab
            injection hab with _ hval
            have hteq : t₀ + ta.1 = tb.1 := Subtype.mk.inj hval
            linarith
          · rw [G.rayMap_of_pos r₀ tb.2.1] at hab; cases hab; exact absurd rfl hra
      | ray rb tb =>
        dsimp only [subdivideRayFun] at hab
        split_ifs at hab with hra hrb hrb
        · rw [G.rayMap_of_pos r₀ (add_pos ht₀ ta.2), G.rayMap_of_pos r₀ (add_pos ht₀ tb.2)] at hab
          injection hab with _ hval
          have hteq : t₀ + ta.1 = t₀ + tb.1 := Subtype.mk.inj hval
          have hrab : ra = rb := hra.trans hrb.symm
          subst hrab
          congr 1; exact Subtype.ext (by linarith)
        · rw [G.rayMap_of_pos r₀ (add_pos ht₀ ta.2)] at hab; cases hab; exact absurd rfl hrb
        · rw [G.rayMap_of_pos r₀ (add_pos ht₀ tb.2)] at hab; cases hab; exact absurd rfl hra
        · cases hab; rfl
  · intro z
    cases z with
    | vertex v => exact ⟨.vertex (some v), rfl⟩
    | edge e t => exact ⟨.edge (some e) t, rfl⟩
    | ray r t =>
      by_cases hr : r = r₀
      · subst hr
        rcases lt_trichotomy t.1 t₀ with hlt | heq | hgt
        · refine ⟨.edge none ⟨t.1, t.2, hlt⟩, ?_⟩
          simp [subdivideRayFun, G.rayMap_of_pos r t.2]
        · refine ⟨.vertex none, ?_⟩
          simp only [subdivideRayFun, G.rayMap_of_pos r ht₀]
          congr 1; exact Subtype.ext heq.symm
        · have hsub : 0 < t.1 - t₀ := sub_pos.mpr hgt
          refine ⟨.ray r ⟨t.1 - t₀, hsub⟩, ?_⟩
          simp only [subdivideRayFun, ↓reduceIte,
            G.rayMap_of_pos r (by linarith : 0 < t₀ + (t.1 - t₀))]
          congr 1; exact Subtype.ext (by ring)
      · refine ⟨.ray r t, ?_⟩
        simp [subdivideRayFun, hr]

lemma subdivideRayFun_edgeMap {V BEdge Ray : Type u} (G : MetricGraph V BEdge Ray)
    (r₀ : Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) (e : Option BEdge) (s : ℝ) :
    subdivideRayFun G r₀ t₀ ht₀ ((subdivideRay G r₀ t₀ ht₀).edgeMap e s) =
      match e with
      | some e₁ => G.edgeMap e₁ s
      | none => G.rayMap r₀ (max 0 (min t₀ s)) := by
  let G' := subdivideRay G r₀ t₀ ht₀
  cases e with
  | some e₁ =>
    have hlen : G'.edgeLen (some e₁) = G.edgeLen e₁ := rfl
    by_cases hs0 : s ≤ 0
    · rw [G'.edgeMap_of_le_zero (some e₁) hs0]
      change subdivideRayFun G r₀ t₀ ht₀ (.vertex (some (G.src e₁))) = G.edgeMap e₁ s
      rw [G.edgeMap_of_le_zero e₁ hs0]; rfl
    · by_cases hsl : G.edgeLen e₁ ≤ s
      · rw [G'.edgeMap_of_ge_edgeLen (some e₁) (hlen ▸ hsl)]
        change subdivideRayFun G r₀ t₀ ht₀ (.vertex (some (G.tgt e₁))) = G.edgeMap e₁ s
        rw [G.edgeMap_of_ge_edgeLen e₁ hsl]; rfl
      · have hs : s ∈ Set.Ioo 0 (G.edgeLen e₁) := ⟨not_le.mp hs0, not_le.mp hsl⟩
        have hs' : s ∈ Set.Ioo 0 (G'.edgeLen (some e₁)) := hs
        rw [G'.edgeMap_of_mem_Ioo (some e₁) hs']
        change subdivideRayFun G r₀ t₀ ht₀ (.edge (some e₁) ⟨s, hs⟩) = G.edgeMap e₁ s
        rw [G.edgeMap_of_mem_Ioo e₁ hs]; rfl
  | none =>
    have hlen : G'.edgeLen none = t₀ := rfl
    by_cases hs0 : s ≤ 0
    · rw [G'.edgeMap_of_le_zero none hs0]
      have hmax : max 0 (min t₀ s) = 0 := by
        rw [min_eq_right (hs0.trans ht₀.le), max_eq_left hs0]
      change subdivideRayFun G r₀ t₀ ht₀ (.vertex (some (G.rayOrigin r₀))) =
        G.rayMap r₀ (max 0 (min t₀ s))
      rw [hmax, G.rayMap_zero]; rfl
    · by_cases hst : t₀ ≤ s
      · rw [G'.edgeMap_of_ge_edgeLen none (hlen ▸ hst)]
        have hmax : max 0 (min t₀ s) = t₀ := by
          rw [min_eq_left hst, max_eq_right ht₀.le]
        change subdivideRayFun G r₀ t₀ ht₀ (.vertex none) = G.rayMap r₀ (max 0 (min t₀ s))
        rw [hmax]; rfl
      · have hs : s ∈ Set.Ioo 0 t₀ := ⟨not_le.mp hs0, not_le.mp hst⟩
        have hs' : s ∈ Set.Ioo 0 (G'.edgeLen none) := hs
        rw [G'.edgeMap_of_mem_Ioo none hs']
        have hmax : max 0 (min t₀ s) = s := by
          rw [min_eq_right (le_of_not_ge hst), max_eq_right (le_of_not_ge hs0)]
        change subdivideRayFun G r₀ t₀ ht₀ (.edge none ⟨s, hs⟩) =
          G.rayMap r₀ (max 0 (min t₀ s))
        rw [hmax]; rfl

lemma subdivideRayFun_rayMap {V BEdge Ray : Type u} (G : MetricGraph V BEdge Ray)
    (r₀ : Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) (r : Ray) (s : ℝ) :
    subdivideRayFun G r₀ t₀ ht₀ ((subdivideRay G r₀ t₀ ht₀).rayMap r s) =
      by
        classical
        exact if r = r₀ then G.rayMap r₀ (t₀ + max 0 s) else G.rayMap r s := by
  classical
  let G' := subdivideRay G r₀ t₀ ht₀
  by_cases hs0 : s ≤ 0
  · rw [G'.rayMap_of_le_zero r hs0]
    split_ifs with hr
    · subst hr
      simp [G', subdivideRay, subdivideRayFun, max_eq_left hs0]
    · simp [G', subdivideRay, hr, subdivideRayFun, G.rayMap_of_le_zero r hs0]
  · have hs : 0 < s := not_le.mp hs0
    rw [G'.rayMap_of_pos r hs]
    split_ifs with hr
    · subst hr
      simp [subdivideRayFun, max_eq_right hs.le]
    · simp [subdivideRayFun, hr, G.rayMap_of_pos r hs]

/-- Subdivided tropical curve obtained by inserting a vertex at coordinate `t₀ > 0` along `r₀`. -/
noncomputable def subdivideRayCurve (H : TropicalCurve.{u}) (r₀ : H.Ray) (t₀ : ℝ)
    (ht₀ : 0 < t₀) : TropicalCurve.{u} where
  V := Option H.V
  BEdge := Option H.BEdge
  Ray := H.Ray
  graph := subdivideRay H.graph r₀ t₀ ht₀
  connected := subdivideRay_isConnected H.graph H.connected r₀ t₀ ht₀

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · simp [max_eq_right ha, max_eq_right hb]; linarith [neg_abs_le (a - b)]
    · simp [max_eq_right ha, max_eq_left (le_of_not_ge hb)]; linarith [abs_nonneg (a - b)]
    · simp [max_eq_left (le_of_not_ge ha), max_eq_right hb]; linarith [neg_abs_le (a - b)]
    · simp [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb)]
  · by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · simp [max_eq_right ha, max_eq_right hb]; linarith [le_abs_self (a - b)]
    · simp [max_eq_right ha, max_eq_left (le_of_not_ge hb)]; linarith [le_abs_self (a - b)]
    · simp [max_eq_left (le_of_not_ge ha), max_eq_right hb]; linarith [abs_nonneg (a - b)]
    · simp [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb)]

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h1 : min c a = -max 0 (c - a) + c := by
    by_cases h : c ≤ a
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right (le_of_not_ge h), max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]; ring
  have h2 : min c b = -max 0 (c - b) + c := by
    by_cases h : c ≤ b
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right (le_of_not_ge h), max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]; ring
  rw [h1, h2]
  have h3 : -max 0 (c - a) + c - (-max 0 (c - b) + c) = -(max 0 (c - a) - max 0 (c - b)) := by
    ring
  rw [h3, abs_neg]
  exact (abs_max_zero_sub_le (c - a) (c - b)).trans (by
    have h4 : c - a - (c - b) = -(a - b) := by ring
    rw [h4, abs_neg])

/-- Global surjective isometry identifying `(subdivideRayCurve H r₀ t₀ ht₀).graph.Point` with
`H.graph.Point`. -/
noncomputable def subdivideRayIsometryEquiv (H : TropicalCurve.{u})
    (r₀ : H.Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    (subdivideRayCurve H r₀ t₀ ht₀).graph.Point ≃ᵢ H.graph.Point where
  toEquiv := Equiv.ofBijective (subdivideRayFun H.graph r₀ t₀ ht₀)
    (subdivideRayFun_bijective H.graph r₀ t₀ ht₀)
  isometry_toFun := by
    classical
    let equiv' : (subdivideRayCurve H r₀ t₀ ht₀).graph.Point ≃ H.graph.Point :=
      Equiv.ofBijective (subdivideRayFun H.graph r₀ t₀ ht₀)
        (subdivideRayFun_bijective H.graph r₀ t₀ ht₀)
    have hequiv : ∀ z : (subdivideRayCurve H r₀ t₀ ht₀).graph.Point,
        equiv' z = subdivideRayFun H.graph r₀ t₀ ht₀ z := fun _ ↦ rfl
    have hadist : ∀ u v w : H.graph.Point, |dist u w - dist u v| ≤ dist v w := by
      intro u v w
      have h1 := dist_triangle u v w
      have h2 := dist_triangle u w v
      rw [dist_comm w v] at h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hadist' : ∀ u v w : (subdivideRayCurve H r₀ t₀ ht₀).graph.Point,
        |dist u w - dist u v| ≤ dist v w := by
      intro u v w
      have h1 := dist_triangle u v w
      have h2 := dist_triangle u w v
      rw [dist_comm w v] at h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hlip1 : ∀ a b : (subdivideRayCurve H r₀ t₀ ht₀).graph.Point,
        dist (equiv' a) (equiv' b) ≤ dist a b := by
      intro a b
      have h := (subdivideRayCurve H r₀ t₀ ht₀).graph.abs_sub_le_dist_of_edge_ray_lipschitz
        (f := fun z ↦ dist (equiv' a) (equiv' z))
        (fun e s _ t _ ↦ by
          refine (hadist _ _ _).trans ?_
          dsimp only [subdivideRayCurve] at e
          rw [hequiv, hequiv]
          change dist (subdivideRayFun H.graph r₀ t₀ ht₀
              ((subdivideRay H.graph r₀ t₀ ht₀).edgeMap e s))
            (subdivideRayFun H.graph r₀ t₀ ht₀
              ((subdivideRay H.graph r₀ t₀ ht₀).edgeMap e t)) ≤ |t - s|
          rw [subdivideRayFun_edgeMap, subdivideRayFun_edgeMap]
          cases e with
          | some e₁ => exact H.graph.dist_edgeMap_le e₁ s t
          | none =>
            exact (H.graph.dist_rayMap_le r₀ _ _).trans
              ((abs_max_zero_sub_le _ _).trans (abs_min_sub_min_le t₀ t s)))
        (fun r s _ t _ ↦ by
          refine (hadist _ _ _).trans ?_
          dsimp only [subdivideRayCurve] at r
          rw [hequiv, hequiv]
          change dist (subdivideRayFun H.graph r₀ t₀ ht₀
              ((subdivideRay H.graph r₀ t₀ ht₀).rayMap r s))
            (subdivideRayFun H.graph r₀ t₀ ht₀
              ((subdivideRay H.graph r₀ t₀ ht₀).rayMap r t)) ≤ |t - s|
          rw [subdivideRayFun_rayMap, subdivideRayFun_rayMap]
          split_ifs with hr
          · exact (H.graph.dist_rayMap_le r₀ _ _).trans <| by
              have h1 : (t₀ + max 0 t) - (t₀ + max 0 s) = max 0 t - max 0 s := by ring
              rw [h1]
              exact abs_max_zero_sub_le t s
          · exact H.graph.dist_rayMap_le r s t)
        a b
      simpa [dist_self] using (le_abs_self _).trans h
    have hinv_edge : ∀ e : H.BEdge, ∀ s : ℝ,
        equiv'.symm (H.graph.edgeMap e s) =
          (subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap (some e) s := by
      intro e s
      apply equiv'.injective
      rw [equiv'.apply_symm_apply]
      exact (subdivideRayFun_edgeMap H.graph r₀ t₀ ht₀ (some e) s).symm
    have hinv_ray : ∀ r : H.Ray, ∀ s : ℝ,
        equiv'.symm (H.graph.rayMap r s) =
          if r = r₀ then
            if s ≤ t₀ then (subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none s
            else (subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ (s - t₀)
          else (subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r s := by
      intro r s
      apply equiv'.injective
      rw [equiv'.apply_symm_apply]
      by_cases hr : r = r₀
      · subst hr
        by_cases hst : s ≤ t₀
        · simp only [↓reduceIte, hst]
          symm
          change subdivideRayFun H.graph r t₀ ht₀
            ((subdivideRay H.graph r t₀ ht₀).edgeMap none s) = H.graph.rayMap r s
          rw [subdivideRayFun_edgeMap H.graph r t₀ ht₀ none s]
          by_cases hs0 : s ≤ 0
          · rw [H.graph.rayMap_of_le_zero r hs0,
              min_eq_right (hs0.trans ht₀.le), max_eq_left hs0, H.graph.rayMap_zero]
          · rw [min_eq_right hst, max_eq_right (le_of_not_ge hs0)]
        · simp only [↓reduceIte, hst]
          symm
          change subdivideRayFun H.graph r t₀ ht₀
            ((subdivideRay H.graph r t₀ ht₀).rayMap r (s - t₀)) = H.graph.rayMap r s
          rw [subdivideRayFun_rayMap H.graph r t₀ ht₀ r (s - t₀),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            max_eq_right (sub_nonneg.mpr (not_le.mp hst).le), add_sub_cancel]
      · simp only [hr, ↓reduceIte]
        symm
        change subdivideRayFun H.graph r₀ t₀ ht₀
          ((subdivideRay H.graph r₀ t₀ ht₀).rayMap r s) = H.graph.rayMap r s
        rw [subdivideRayFun_rayMap H.graph r₀ t₀ ht₀ r s,
          ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    have h_edge_end : (subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none t₀ = .vertex none :=
      (subdivideRay H.graph r₀ t₀ ht₀).edgeMap_edgeLen none
    have h_ray_zero : (subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ 0 = .vertex none :=
      ((subdivideRay H.graph r₀ t₀ ht₀).rayMap_zero r₀).trans
        (congrArg Point.vertex (ite_eq_left_iff.mpr fun h ↦ absurd rfl h))
    have hlip2 : ∀ x y : H.graph.Point,
        dist (equiv'.symm x) (equiv'.symm y) ≤ dist x y := by
      intro x y
      have h := H.graph.abs_sub_le_dist_of_edge_ray_lipschitz
        (f := fun z ↦ dist (equiv'.symm x) (equiv'.symm z))
        (fun e s _ t _ ↦ by
          refine (hadist' _ _ _).trans ?_
          rw [hinv_edge, hinv_edge]
          exact (subdivideRayCurve H r₀ t₀ ht₀).graph.dist_edgeMap_le (some e) s t)
        (fun r s _ t _ ↦ by
          refine (hadist' _ _ _).trans ?_
          rw [hinv_ray, hinv_ray]
          split_ifs with hr hs ht ht
          · exact (subdivideRayCurve H r₀ t₀ ht₀).graph.dist_edgeMap_le none s t
          · have hle : s ≤ t := hs.trans (not_le.mp ht).le
            calc dist ((subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none s)
                  ((subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ (t - t₀))
                ≤ dist ((subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none s) (.vertex none) +
                    dist (.vertex none)
                      ((subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ (t - t₀)) :=
                  dist_triangle _ _ _
              _ = dist ((subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none s)
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none t₀) +
                  dist ((subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ 0)
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ (t - t₀)) := by
                  rw [h_edge_end, h_ray_zero]
              _ ≤ |t₀ - s| + |(t - t₀) - 0| :=
                  add_le_add
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.dist_edgeMap_le none s t₀)
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.dist_rayMap_le r₀ 0 (t - t₀))
              _ = |t - s| := by
                  rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr hs),
                    abs_of_nonneg (sub_nonneg.mpr (not_le.mp ht).le),
                    abs_of_nonneg (sub_nonneg.mpr hle)]
                  ring
          · have hle : t ≤ s := ht.trans (not_le.mp hs).le
            calc dist ((subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ (s - t₀))
                  ((subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none t)
                ≤ dist ((subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ (s - t₀))
                    (.vertex none) +
                  dist (.vertex none)
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none t) :=
                  dist_triangle _ _ _
              _ = dist ((subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ (s - t₀))
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.rayMap r₀ 0) +
                  dist ((subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none t₀)
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.edgeMap none t) := by
                  rw [h_edge_end, h_ray_zero]
              _ ≤ |0 - (s - t₀)| + |t - t₀| :=
                  add_le_add
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.dist_rayMap_le r₀ (s - t₀) 0)
                    ((subdivideRayCurve H r₀ t₀ ht₀).graph.dist_edgeMap_le none t₀ t)
              _ = |t - s| := by
                  rw [zero_sub, abs_neg,
                    abs_of_nonneg (sub_nonneg.mpr (not_le.mp hs).le),
                    abs_of_nonpos (sub_nonpos.mpr ht),
                    abs_of_nonpos (sub_nonpos.mpr hle)]
                  ring
          · exact ((subdivideRayCurve H r₀ t₀ ht₀).graph.dist_rayMap_le r₀ (s - t₀) (t - t₀)).trans
              (by
                have hdiff : (t - t₀) - (s - t₀) = t - s := by ring
                rw [hdiff])
          · exact (subdivideRayCurve H r₀ t₀ ht₀).graph.dist_rayMap_le r s t)
        x y
      have h0 : dist (equiv'.symm x) (equiv'.symm x) = 0 := dist_self _
      have h' := (le_abs_self (dist (equiv'.symm x) (equiv'.symm y) -
        dist (equiv'.symm x) (equiv'.symm x))).trans h
      linarith
    exact Isometry.of_dist_eq fun a b ↦ le_antisymm (hlip1 a b) <| by
      have hsymm := hlip2 (equiv' a) (equiv' b)
      rwa [equiv'.symm_apply_apply, equiv'.symm_apply_apply] at hsymm

@[simp] lemma subdivideRayIsometryEquiv_apply (H : TropicalCurve.{u})
    (r₀ : H.Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) (x : (subdivideRayCurve H r₀ t₀ ht₀).graph.Point) :
    subdivideRayIsometryEquiv H r₀ t₀ ht₀ x = subdivideRayFun H.graph r₀ t₀ ht₀ x := rfl

/-- Subdivided tropical curve obtained by inserting a vertex at coordinate `t₀ ∈ (0, ℓ_{e₀})`
along bounded edge `e₀`. -/
noncomputable def subdivideEdgeCurve (H : TropicalCurve.{u}) (e₀ : H.BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (H.graph.edgeLen e₀)) : TropicalCurve.{u} where
  V := Option H.V
  BEdge := SubdivideEdgeIdx e₀
  fintypeBEdge := by classical infer_instance
  Ray := H.Ray
  graph := H.graph.subdivideEdge e₀ t₀ ht₀
  connected := H.graph.isConnected_subdivideEdge e₀ t₀ ht₀ H.connected.isPreconnected

/-- Global surjective isometry identifying `(subdivideEdgeCurve H e₀ t₀ ht₀).graph.Point` with
`H.graph.Point`. -/
noncomputable def subdivideEdgeCurveIsometryEquiv (H : TropicalCurve.{u}) (e₀ : H.BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (H.graph.edgeLen e₀)) :
    (subdivideEdgeCurve H e₀ t₀ ht₀).graph.Point ≃ᵢ H.graph.Point :=
  H.graph.subdivideEdgeIsometryEquiv e₀ t₀ ht₀

@[simp] lemma subdivideEdgeCurveIsometryEquiv_apply (H : TropicalCurve.{u}) (e₀ : H.BEdge)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (H.graph.edgeLen e₀))
    (x : (subdivideEdgeCurve H e₀ t₀ ht₀).graph.Point) :
    subdivideEdgeCurveIsometryEquiv H e₀ t₀ ht₀ x = H.graph.subdivideEdgeFun e₀ t₀ ht₀ x := by
  exact H.graph.subdivideEdgeIsometryEquiv_def e₀ t₀ ht₀ x

/-- A subdivision model of a tropical curve `Γ` is a loopless tropical curve `H` equipped with a
global isometry `pointIso : H.graph.Point ≃ᵢ Γ.graph.Point` and ray bijection `rayEquiv`
intertwining ray tails. -/
structure Subdivision (Γ : TropicalCurve.{u}) : Type (u + 1) where
  /-- The subdividing tropical curve model. -/
  model : TropicalCurve.{u}
  /-- Looplessness of the subdividing model. -/
  loopless : model.IsLoopless
  /-- Global isometry between finite point spaces. -/
  pointIso : model.graph.Point ≃ᵢ Γ.graph.Point
  /-- Bijection between points at infinity. -/
  rayEquiv : model.Ray ≃ Γ.Ray
  /-- Compatibility of rays at infinity: for each ray `r` of `model`, `pointIso` maps a tail of
  `r` onto a tail of `rayEquiv r`. -/
  rayTail_compat : ∀ r : model.Ray, ∃ R₀ R₁ : ℝ, 0 ≤ R₀ ∧ 0 ≤ R₁ ∧
    ∀ t : ℝ, 0 ≤ t →
      pointIso (model.graph.rayMap r (R₀ + t)) = Γ.graph.rayMap (rayEquiv r) (R₁ + t)

/-- Every tropical curve `Γ` admits a loopless subdivision model whose vertex set contains any
prescribed finite set `S` of finite points (`subsection2.2`). -/
theorem exists_loopless_subdivision_containing (S : Finset Γ.graph.Point) :
    ∃ sub : Γ.Subdivision, ∀ x ∈ S, ∃ v : sub.model.V,
      sub.pointIso (.vertex v) = x := by
  classical
  let loopCount (H : TropicalCurve.{u}) : ℕ :=
    Nat.card {e : H.BEdge // H.graph.src e = H.graph.tgt e}
  let nonVertCount (H : TropicalCurve.{u}) (ι : H.graph.Point ≃ᵢ Γ.graph.Point) : ℕ :=
    Nat.card {x : S // ¬ ∃ v : H.V, ι (.vertex v) = x.1}
  have hind : ∀ (n : ℕ) (H : TropicalCurve.{u}) (ι : H.graph.Point ≃ᵢ Γ.graph.Point)
      (ρ : H.Ray ≃ Γ.Ray)
      (hray : ∀ r : H.Ray, ∃ R₀ R₁ : ℝ, 0 ≤ R₀ ∧ 0 ≤ R₁ ∧
        ∀ t : ℝ, 0 ≤ t → ι (H.graph.rayMap r (R₀ + t)) = Γ.graph.rayMap (ρ r) (R₁ + t)),
      loopCount H + nonVertCount H ι ≤ n →
      ∃ sub : Γ.Subdivision, ∀ x ∈ S, ∃ v : sub.model.V, sub.pointIso (.vertex v) = x := by
    intro n
    induction n with
    | zero =>
      intro H ι ρ hray h0
      have hb0 : loopCount H = 0 := by omega
      have hnv0 : nonVertCount H ι = 0 := by omega
      have hloopless : H.IsLoopless := by
        intro e he
        have : IsEmpty {e : H.BEdge // H.graph.src e = H.graph.tgt e} :=
          Finite.card_eq_zero_iff.mp hb0
        exact this.false ⟨e, he⟩
      refine ⟨⟨H, hloopless, ι, ρ, hray⟩, fun x hxS ↦ ?_⟩
      by_contra hnot
      have : IsEmpty {x : S // ¬ ∃ v : H.V, ι (.vertex v) = x.1} :=
        Finite.card_eq_zero_iff.mp hnv0
      exact this.false ⟨⟨x, hxS⟩, hnot⟩
    | succ n ih =>
      intro H ι ρ hray hn
      by_cases hloop : ∃ e₀ : H.BEdge, H.graph.src e₀ = H.graph.tgt e₀
      · obtain ⟨e₀, he₀⟩ := hloop
        let t₀ := H.graph.edgeLen e₀ / 2
        have hlen_pos := H.graph.edgeLen_pos e₀
        have ht₀ : t₀ ∈ Set.Ioo 0 (H.graph.edgeLen e₀) :=
          ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
        let iso' := subdivideEdgeCurveIsometryEquiv H e₀ t₀ ht₀
        have hbad : loopCount (subdivideEdgeCurve H e₀ t₀ ht₀) < loopCount H := by
          dsimp only [loopCount, subdivideEdgeCurve]
          let f : Option {e : SubdivideEdgeIdx e₀ //
              (H.graph.subdivideEdge e₀ t₀ ht₀).src e =
                (H.graph.subdivideEdge e₀ t₀ ht₀).tgt e} →
              {e : H.BEdge // H.graph.src e = H.graph.tgt e} := fun x ↦
            match x with
            | none => ⟨e₀, he₀⟩
            | some ⟨Sum.inl e₁, hb⟩ => ⟨e₁.1, Option.some.inj hb⟩
            | some ⟨Sum.inr false, hb⟩ => by cases hb
            | some ⟨Sum.inr true, hb⟩ => by cases hb
          have hinj : Function.Injective f := by
            intro a b h
            rcases a with _ | ⟨e₁ | b₁, hb₁⟩ <;> rcases b with _ | ⟨e₂ | b₂, hb₂⟩
            · rfl
            · dsimp only [f] at h
              exact absurd (congrArg Subtype.val h).symm e₂.2
            · cases b₂ <;> cases hb₂
            · dsimp only [f] at h
              exact absurd (congrArg Subtype.val h) e₁.2
            · dsimp only [f] at h
              congr 1; exact Subtype.ext (congrArg Sum.inl (Subtype.ext (Subtype.mk.inj h)))
            · cases b₂ <;> cases hb₂
            · cases b₁ <;> cases hb₁
            · cases b₁ <;> cases hb₁
            · cases b₁ <;> cases hb₁
          have hc := Nat.card_le_card_of_injective f hinj
          simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hc ⊢
          exact hc
        have hnv_le : nonVertCount (subdivideEdgeCurve H e₀ t₀ ht₀) (iso'.trans ι) ≤
            nonVertCount H ι := by
          dsimp only [nonVertCount, subdivideEdgeCurve]
          let g : {x : S // ¬ ∃ v : Option H.V,
              (iso'.trans ι) (.vertex v) = x.1} →
              {x : S // ¬ ∃ v : H.V, ι (.vertex v) = x.1} := fun x ↦
            ⟨x.1, fun ⟨v, hv⟩ ↦ x.2 ⟨some v, by
              change ι (iso' (.vertex (some v))) = x.1.1
              rw [subdivideEdgeCurveIsometryEquiv_apply]
              exact hv⟩⟩
          refine Nat.card_le_card_of_injective g fun a b h ↦ ?_
          dsimp only [g] at h
          exact Subtype.ext (Subtype.mk.inj h)
        refine ih (subdivideEdgeCurve H e₀ t₀ ht₀) (iso'.trans ι) ρ
          (fun (r : H.Ray) ↦ ?_) (by omega)
        obtain ⟨R₀, R₁, hR₀, hR₁, hr⟩ := hray r
        refine ⟨R₀, R₁, hR₀, hR₁, fun t ht ↦ ?_⟩
        change ι (iso' ((subdivideEdgeCurve H e₀ t₀ ht₀).graph.rayMap r (R₀ + t))) = _
        rw [subdivideEdgeCurveIsometryEquiv_apply]
        dsimp only [subdivideEdgeCurve]
        rw [H.graph.subdivideEdgeFun_rayMap]
        exact hr t ht
      · push Not at hloop
        by_cases hnv : 0 < nonVertCount H ι
        · obtain ⟨x⟩ := Finite.card_pos_iff.mp hnv
          cases hp : ι.symm x.1.1 with
          | vertex v =>
            exact absurd ⟨v, by rw [← hp, IsometryEquiv.apply_symm_apply]⟩ x.2
          | edge e₀ t₀ =>
            let iso' := subdivideEdgeCurveIsometryEquiv H e₀ t₀.1 t₀.2
            have hb0 : loopCount (subdivideEdgeCurve H e₀ t₀.1 t₀.2) = 0 := by
              dsimp only [loopCount, subdivideEdgeCurve]
              rw [Finite.card_eq_zero_iff]
              refine ⟨fun ⟨e, hb⟩ ↦ ?_⟩
              rcases e with e₁ | (false | true)
              · exact hloop e₁.1 (Option.some.inj hb)
              · cases hb
              · cases hb
            have hnv_lt : nonVertCount (subdivideEdgeCurve H e₀ t₀.1 t₀.2) (iso'.trans ι) <
                nonVertCount H ι := by
              dsimp only [nonVertCount, subdivideEdgeCurve]
              let g : Option {y : S // ¬ ∃ v : Option H.V,
                  (iso'.trans ι) (.vertex v) = y.1} →
                  {y : S // ¬ ∃ v : H.V, ι (.vertex v) = y.1} := fun z ↦
                match z with
                | none => ⟨x.1, x.2⟩
                | some y => ⟨y.1, fun ⟨v, hv⟩ ↦ y.2 ⟨some v, by
                    change ι (iso' (.vertex (some v))) = y.1.1
                    rw [subdivideEdgeCurveIsometryEquiv_apply]
                    exact hv⟩⟩
              have hinj : Function.Injective g := by
                intro a b h
                rcases a with _ | y₁ <;> rcases b with _ | y₂
                · rfl
                · have heq : x.1 = y₂.1 := congrArg Subtype.val h
                  exfalso
                  apply y₂.2
                  refine ⟨none, ?_⟩
                  change ι (iso' (.vertex (none : Option H.V))) = y₂.1.1
                  rw [← heq, subdivideEdgeCurveIsometryEquiv_apply]
                  dsimp only [subdivideEdgeCurve]
                  rw [H.graph.subdivideEdgeFun_vertex_none]
                  exact (congrArg ι hp.symm).trans (IsometryEquiv.apply_symm_apply ι x.1.1)
                · have heq : y₁.1 = x.1 := congrArg Subtype.val h
                  exfalso
                  apply y₁.2
                  refine ⟨none, ?_⟩
                  change ι (iso' (.vertex (none : Option H.V))) = y₁.1.1
                  rw [heq, subdivideEdgeCurveIsometryEquiv_apply]
                  dsimp only [subdivideEdgeCurve]
                  rw [H.graph.subdivideEdgeFun_vertex_none]
                  exact (congrArg ι hp.symm).trans (IsometryEquiv.apply_symm_apply ι x.1.1)
                · dsimp only [g] at h
                  congr 1; exact Subtype.ext (Subtype.mk.inj h)
              have hc := Nat.card_le_card_of_injective g hinj
              simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hc ⊢
              exact hc
            refine ih (subdivideEdgeCurve H e₀ t₀.1 t₀.2) (iso'.trans ι) ρ
              (fun (r : H.Ray) ↦ ?_) (by omega)
            obtain ⟨R₀, R₁, hR₀, hR₁, hr⟩ := hray r
            refine ⟨R₀, R₁, hR₀, hR₁, fun t ht ↦ ?_⟩
            change ι (iso' ((subdivideEdgeCurve H e₀ t₀.1 t₀.2).graph.rayMap r (R₀ + t))) = _
            rw [subdivideEdgeCurveIsometryEquiv_apply]
            dsimp only [subdivideEdgeCurve]
            rw [H.graph.subdivideEdgeFun_rayMap]
            exact hr t ht
          | ray r₀ t₀ =>
            have ht₀ : 0 < t₀.1 := t₀.2
            let iso' := subdivideRayIsometryEquiv H r₀ t₀.1 ht₀
            have hb0 : loopCount (subdivideRayCurve H r₀ t₀.1 ht₀) = 0 := by
              dsimp only [loopCount, subdivideRayCurve]
              rw [Finite.card_eq_zero_iff]
              refine ⟨fun ⟨e, hb⟩ ↦ ?_⟩
              cases e with
              | some e₁ => exact hloop e₁ (Option.some.inj hb)
              | none => cases hb
            have hnv_lt : nonVertCount (subdivideRayCurve H r₀ t₀.1 ht₀) (iso'.trans ι) <
                nonVertCount H ι := by
              dsimp only [nonVertCount, subdivideRayCurve]
              let g : Option {y : S // ¬ ∃ v : Option H.V,
                  (iso'.trans ι) (.vertex v) = y.1} →
                  {y : S // ¬ ∃ v : H.V, ι (.vertex v) = y.1} := fun z ↦
                match z with
                | none => ⟨x.1, x.2⟩
                | some y => ⟨y.1, fun ⟨v, hv⟩ ↦ y.2 ⟨some v, by
                    change ι (iso' (.vertex (some v))) = y.1.1
                    rw [subdivideRayIsometryEquiv_apply]
                    exact hv⟩⟩
              have hinj : Function.Injective g := by
                intro a b h
                rcases a with _ | y₁ <;> rcases b with _ | y₂
                · rfl
                · have heq : x.1 = y₂.1 := congrArg Subtype.val h
                  exfalso
                  apply y₂.2
                  refine ⟨none, ?_⟩
                  change ι (iso' (.vertex (none : Option H.V))) = y₂.1.1
                  have hray_eq : H.graph.rayMap r₀ t₀.1 = .ray r₀ t₀ :=
                    H.graph.rayMap_coe_Ioi r₀ t₀
                  rw [← heq, subdivideRayIsometryEquiv_apply]
                  change ι (H.graph.rayMap r₀ t₀.1) = x.1.1
                  rw [hray_eq, ← hp, IsometryEquiv.apply_symm_apply]
                · have heq : y₁.1 = x.1 := congrArg Subtype.val h
                  exfalso
                  apply y₁.2
                  refine ⟨none, ?_⟩
                  change ι (iso' (.vertex (none : Option H.V))) = y₁.1.1
                  have hray_eq : H.graph.rayMap r₀ t₀.1 = .ray r₀ t₀ :=
                    H.graph.rayMap_coe_Ioi r₀ t₀
                  rw [heq, subdivideRayIsometryEquiv_apply]
                  change ι (H.graph.rayMap r₀ t₀.1) = x.1.1
                  rw [hray_eq, ← hp, IsometryEquiv.apply_symm_apply]
                · dsimp only [g] at h
                  congr 1; exact Subtype.ext (Subtype.mk.inj h)
              have hc := Nat.card_le_card_of_injective g hinj
              simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hc ⊢
              exact hc
            refine ih (subdivideRayCurve H r₀ t₀.1 ht₀) (iso'.trans ι) ρ
              (fun (r : H.Ray) ↦ ?_) (by omega)
            obtain ⟨R₀, R₁, hR₀, hR₁, hr⟩ := hray r
            by_cases hrr₀ : r = r₀
            · refine ⟨R₀, R₁ + t₀.1, hR₀, by linarith, fun t ht ↦ ?_⟩
              change ι (iso' ((subdivideRayCurve H r₀ t₀.1 ht₀).graph.rayMap r (R₀ + t))) = _
              rw [subdivideRayIsometryEquiv_apply]
              dsimp only [subdivideRayCurve]
              rw [subdivideRayFun_rayMap]
              simp only [hrr₀, ↓reduceIte, max_eq_right (add_nonneg hR₀ ht)]
              rw [show t₀.1 + (R₀ + t) = R₀ + (t₀.1 + t) by ring, ← hrr₀,
                hr (t₀.1 + t) (add_nonneg ht₀.le ht), add_assoc]
              rfl
            · refine ⟨R₀, R₁, hR₀, hR₁, fun t ht ↦ ?_⟩
              change ι (iso' ((subdivideRayCurve H r₀ t₀.1 ht₀).graph.rayMap r (R₀ + t))) = _
              rw [subdivideRayIsometryEquiv_apply]
              dsimp only [subdivideRayCurve]
              rw [subdivideRayFun_rayMap, ite_eq_right_iff.mpr fun h ↦ absurd h hrr₀]
              exact hr t ht
        · have hnv0 : nonVertCount H ι = 0 := by omega
          refine ⟨⟨H, hloop, ι, ρ, hray⟩, fun x hxS ↦ ?_⟩
          by_contra hnot
          have : IsEmpty {x : S // ¬ ∃ v : H.V, ι (.vertex v) = x.1} :=
            Finite.card_eq_zero_iff.mp hnv0
          exact this.false ⟨⟨x, hxS⟩, hnot⟩
  exact hind (loopCount Γ + nonVertCount Γ (IsometryEquiv.refl _))
    Γ (IsometryEquiv.refl _) (Equiv.refl _)
    (fun r ↦ ⟨0, 0, le_rfl, le_rfl, fun _ _ ↦ rfl⟩) le_rfl

end TropicalCurve

end Papers.arxiv_2304_03508
