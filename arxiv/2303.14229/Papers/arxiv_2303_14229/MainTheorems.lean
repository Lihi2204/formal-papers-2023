module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Lyuben Lichev, Dieter
   Mitsche, Alexandra Wesolek, "Sharp threshold for embedding balanced spanning trees in random
   geometric graphs", arXiv:2303.14229, https://arxiv.org/abs/2303.14229, DOI:
   https://doi.org/10.1002/jgt.23106. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14229.Basic
public import Papers.arxiv_2303_14229.Tessellation
public import Papers.arxiv_2303_14229.Concentration
public import Papers.arxiv_2303_14229.DeterministicEmbedding

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Find

/-!
# Main Threshold Theorems and Section 4 Conjectures

Formalizes the simultaneous threshold theorem (`thm:tree`), sharp threshold theorems (`thm:treev2`
and `thm:treev1`), bounded-degree tree threshold corollary (Section 4.4 `Corollary`), Section 4
open conjectures (pre-balanced $s$-ary trees and bounded-degree spanning trees), and a concrete
non-vacuity witness for *Sharp threshold for embedding balanced spanning trees in random geometric
graphs* (`arXiv:2303.14229`), proved under standard Lean axioms.

## Main declarations

- `balancedTreeContainedEvent`, `noBalancedTreeContainedEvent`,
  `mem_balancedTreeContainedEvent_iff_forall_isBalancedMTree`,
  `mem_noBalancedTreeContainedEvent_iff_forall_isBalancedMTree`,
  `measurableSet_isContained_rggSeqGraph`, `measurableSet_balancedTreeContainedEvent`,
  `measurableSet_noBalancedTreeContainedEvent`: simultaneous containment events $\mathcal{E}_h$
  and $\mathcal{F}_h$, arbitrary-universe balanced-tree characterizations, Borel measurability.
- `thm_tree_lower`, `thm_tree_upper`, `thm_tree`: simultaneous threshold theorem (`thm:tree`).
- `thm_treev2`, `thm_treev1`, `tendsto_rStar_div_boundedDegreeThreshold`,
  `boundedDegreeTree_threshold_corollary`: sharp threshold theorems (`thm:treev2`, `thm:treev1`)
  and the bounded-degree tree threshold corollary (Section 4.4 `Corollary`).
- `IsPreBalancedSAryTree`, `preBalancedHeight`, `PreBalancedSAryTreeConjecture`,
  `BoundedDegreeSpanningTreeConjecture`, `exists_nondegenerate_balancedMTree_witness`: Section 4
  open conjectures and concrete non-degenerate witness.

## Source correspondence

- `main.tex`:
  - Lines 570–581 & 1037–1084: `Theorem ` (`\ref{thm:item1}`, `\ref{thm:item2}`).
  - Lines 497–501: `Theorem `.
  - Lines 483–488: `Theorem `.
  - Lines 1160–1171: Section 4.4 `Corollary` for bounded-degree trees $T_h^s$.
  - Lines 1123–1149 & 1176–1181: Section 4.3 pre-balanced $s$-ary tree `Conjecture` and
    Section 4.4 bounded-degree universality `Conjecture`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2303_14229

/-! ### 1. Simultaneous Events `E_h` and `F_h`, Universe Bridge, and Measurability -/

section SimultaneousEvents

/-- Event $\mathcal{E}_h$: every balanced $M(h)$-tree of height $h$ embeds as a subgraph of
$G_{|T|} = \mathrm{rggSeqGraph}\,|T|\,r\,\omega$. -/
def balancedTreeContainedEvent (d : ℕ) (M : ℕ → ℕ) (r : ℝ) (h : ℕ) : Set (ℕ → Fin d → ℝ) :=
  {ω | ∀ c : Fin h → ℕ+, isBalancedMTreeVec (M h) c →
    balancedTree h c ⊑ rggSeqGraph (balancedTreeOrder h c) r ω}

/-- Definitional unfolding of `balancedTreeContainedEvent`. -/
theorem balancedTreeContainedEvent_def (d : ℕ) (M : ℕ → ℕ) (r : ℝ) (h : ℕ) :
    balancedTreeContainedEvent d M r h =
      {ω | ∀ c : Fin h → ℕ+, isBalancedMTreeVec (M h) c →
        balancedTree h c ⊑ rggSeqGraph (balancedTreeOrder h c) r ω} := by rfl

/-- Membership characterization for `balancedTreeContainedEvent`. -/
theorem mem_balancedTreeContainedEvent_iff {d : ℕ} {M : ℕ → ℕ} {r : ℝ} {h : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    ω ∈ balancedTreeContainedEvent d M r h ↔
      ∀ c : Fin h → ℕ+, isBalancedMTreeVec (M h) c →
        balancedTree h c ⊑ rggSeqGraph (balancedTreeOrder h c) r ω := by
  rw [balancedTreeContainedEvent_def]; rfl

/-- Event $\mathcal{F}_h$: no balanced $M(h)$-tree of height $h$ embeds as a subgraph of
$G_{|T|} = \mathrm{rggSeqGraph}\,|T|\,r\,\omega$. -/
def noBalancedTreeContainedEvent (d : ℕ) (M : ℕ → ℕ) (r : ℝ) (h : ℕ) : Set (ℕ → Fin d → ℝ) :=
  {ω | ∀ c : Fin h → ℕ+, isBalancedMTreeVec (M h) c →
    ¬ (balancedTree h c ⊑ rggSeqGraph (balancedTreeOrder h c) r ω)}

/-- Definitional unfolding of `noBalancedTreeContainedEvent`. -/
theorem noBalancedTreeContainedEvent_def (d : ℕ) (M : ℕ → ℕ) (r : ℝ) (h : ℕ) :
    noBalancedTreeContainedEvent d M r h =
      {ω | ∀ c : Fin h → ℕ+, isBalancedMTreeVec (M h) c →
        ¬ (balancedTree h c ⊑ rggSeqGraph (balancedTreeOrder h c) r ω)} := by rfl

/-- Membership characterization for `noBalancedTreeContainedEvent`. -/
theorem mem_noBalancedTreeContainedEvent_iff {d : ℕ} {M : ℕ → ℕ} {r : ℝ} {h : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    ω ∈ noBalancedTreeContainedEvent d M r h ↔
      ∀ c : Fin h → ℕ+, isBalancedMTreeVec (M h) c →
        ¬ (balancedTree h c ⊑ rggSeqGraph (balancedTreeOrder h c) r ω) := by
  rw [noBalancedTreeContainedEvent_def]; rfl

private theorem isContained_congr_left {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H : SimpleGraph W} (e : G₁ ≃g G₂) :
    (G₁ ⊑ H) ↔ (G₂ ⊑ H) :=
  ⟨fun ⟨f⟩ ↦ ⟨f.comp e.symm.toCopy⟩, fun ⟨f⟩ ↦ ⟨f.comp e.toCopy⟩⟩

private theorem isContained_rggSeqGraph_iff_balancedTree {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} {o : V} {d h : ℕ} {r : ℝ} {ω : ℕ → Fin d → ℝ} {c : Fin h → ℕ+}
    (hbal : hT.IsBalancedTree o h c) :
    (T ⊑ rggSeqGraph (Nat.card V) r ω) ↔
      (balancedTree h c ⊑ rggSeqGraph (balancedTreeOrder h c) r ω) := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  have hcard : Nat.card V = balancedTreeOrder h c := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, balancedTreeOrder_def]
  rw [hcard]
  exact isContained_congr_left e

/-- Universe-polymorphic characterization of `balancedTreeContainedEvent` over all balanced
$M(h)$-trees `(T, hT, o)` on `V : Type u`. -/
theorem mem_balancedTreeContainedEvent_iff_forall_isBalancedMTree.{u} {d : ℕ} {M : ℕ → ℕ}
    {r : ℝ} {h : ℕ} (ω : ℕ → Fin d → ℝ) :
    ω ∈ balancedTreeContainedEvent d M r h ↔
      ∀ {V : Type u} (T : SimpleGraph V) (hT : T.IsTree) (o : V),
        IsBalancedMTree T hT o (M h) h → T ⊑ rggSeqGraph (Nat.card V) r ω := by
  rw [mem_balancedTreeContainedEvent_iff]
  constructor
  · intro hω V T hT o hM
    rcases (isBalancedMTree_iff T hT o (M h) h).mp hM with ⟨c, hc, hbal⟩
    exact (isContained_rggSeqGraph_iff_balancedTree hbal).mpr (hω c hc)
  · intro hforall c hc
    let T : SimpleGraph (ULift.{u} (BalancedTreeVertex h c)) :=
      { Adj := fun x y ↦ (balancedTree h c).Adj x.down y.down
        symm := ⟨fun _ _ hxy ↦ hxy.symm⟩
        loopless := ⟨fun x hxx ↦ (balancedTree h c).loopless.irrefl x.down hxx⟩ }
    let e : T ≃g balancedTree h c :=
      { toEquiv := Equiv.ulift
        map_rel_iff' := Iff.rfl }
    have hT : T.IsTree := e.isTree_iff.mpr (balancedTree_isTree h c)
    have hbal : hT.IsBalancedTree (ULift.up (balancedTreeRoot h c)) h c :=
      (e.isBalancedTree_iff hT (balancedTree_isTree h c)
        (ULift.up (balancedTreeRoot h c)) h c).mpr (IsTree.isBalancedTree_balancedTree h c)
    have hM : IsBalancedMTree T hT (ULift.up (balancedTreeRoot h c)) (M h) h :=
      (isBalancedMTree_iff T hT (ULift.up (balancedTreeRoot h c)) (M h) h).mpr ⟨c, hc, hbal⟩
    exact (isContained_rggSeqGraph_iff_balancedTree hbal).mp
      (hforall T hT (ULift.up (balancedTreeRoot h c)) hM)

/-- Universe-polymorphic characterization of `noBalancedTreeContainedEvent` over all balanced
$M(h)$-trees `(T, hT, o)` on `V : Type u`. -/
theorem mem_noBalancedTreeContainedEvent_iff_forall_isBalancedMTree.{u} {d : ℕ} {M : ℕ → ℕ}
    {r : ℝ} {h : ℕ} (ω : ℕ → Fin d → ℝ) :
    ω ∈ noBalancedTreeContainedEvent d M r h ↔
      ∀ {V : Type u} (T : SimpleGraph V) (hT : T.IsTree) (o : V),
        IsBalancedMTree T hT o (M h) h → ¬ (T ⊑ rggSeqGraph (Nat.card V) r ω) := by
  rw [mem_noBalancedTreeContainedEvent_iff]
  constructor
  · intro hω V T hT o hM
    rcases (isBalancedMTree_iff T hT o (M h) h).mp hM with ⟨c, hc, hbal⟩
    rw [isContained_rggSeqGraph_iff_balancedTree hbal]
    exact hω c hc
  · intro hforall c hc
    let T : SimpleGraph (ULift.{u} (BalancedTreeVertex h c)) :=
      { Adj := fun x y ↦ (balancedTree h c).Adj x.down y.down
        symm := ⟨fun _ _ hxy ↦ hxy.symm⟩
        loopless := ⟨fun x hxx ↦ (balancedTree h c).loopless.irrefl x.down hxx⟩ }
    let e : T ≃g balancedTree h c :=
      { toEquiv := Equiv.ulift
        map_rel_iff' := Iff.rfl }
    have hT : T.IsTree := e.isTree_iff.mpr (balancedTree_isTree h c)
    have hbal : hT.IsBalancedTree (ULift.up (balancedTreeRoot h c)) h c :=
      (e.isBalancedTree_iff hT (balancedTree_isTree h c)
        (ULift.up (balancedTreeRoot h c)) h c).mpr (IsTree.isBalancedTree_balancedTree h c)
    have hM : IsBalancedMTree T hT (ULift.up (balancedTreeRoot h c)) (M h) h :=
      (isBalancedMTree_iff T hT (ULift.up (balancedTreeRoot h c)) (M h) h).mpr ⟨c, hc, hbal⟩
    rw [← isContained_rggSeqGraph_iff_balancedTree hbal]
    exact hforall T hT (ULift.up (balancedTreeRoot h c)) hM

/-- Set-equality form of `mem_balancedTreeContainedEvent_iff_forall_isBalancedMTree`. -/
theorem balancedTreeContainedEvent_eq_forall_isBalancedMTree.{u} (d : ℕ) (M : ℕ → ℕ)
    (r : ℝ) (h : ℕ) :
    balancedTreeContainedEvent d M r h =
      {ω : ℕ → Fin d → ℝ | ∀ {V : Type u} (T : SimpleGraph V) (hT : T.IsTree) (o : V),
        IsBalancedMTree T hT o (M h) h → T ⊑ rggSeqGraph (Nat.card V) r ω} := by
  ext ω
  exact mem_balancedTreeContainedEvent_iff_forall_isBalancedMTree ω

/-- Set-equality form of `mem_noBalancedTreeContainedEvent_iff_forall_isBalancedMTree`. -/
theorem noBalancedTreeContainedEvent_eq_forall_isBalancedMTree.{u} (d : ℕ) (M : ℕ → ℕ)
    (r : ℝ) (h : ℕ) :
    noBalancedTreeContainedEvent d M r h =
      {ω : ℕ → Fin d → ℝ | ∀ {V : Type u} (T : SimpleGraph V) (hT : T.IsTree) (o : V),
        IsBalancedMTree T hT o (M h) h → ¬ (T ⊑ rggSeqGraph (Nat.card V) r ω)} := by
  ext ω
  exact mem_noBalancedTreeContainedEvent_iff_forall_isBalancedMTree ω

/-- For any finite graph `H`, the containment event `{ω | H ⊑ rggSeqGraph n r ω}` is Borel
measurable. -/
theorem measurableSet_isContained_rggSeqGraph {W : Type*} [Finite W] (H : SimpleGraph W)
    (d n : ℕ) (r : ℝ) :
    MeasurableSet {ω : ℕ → Fin d → ℝ | H ⊑ rggSeqGraph n r ω} := by
  have hpre : (fun (ω : ℕ → Fin d → ℝ) (k : Fin n) ↦ ω k.1) ⁻¹'
      {Ψ : Fin n → Fin d → ℝ | H ⊑ rggSampleGraph r Ψ} =
      {ω : ℕ → Fin d → ℝ | H ⊑ rggSeqGraph n r ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨f⟩ ↦ ⟨(rggSampleGraphIsoSeq n r ω).toCopy.comp f⟩,
      fun ⟨f⟩ ↦ ⟨(rggSampleGraphIsoSeq n r ω).symm.toCopy.comp f⟩⟩
  rw [← hpre]
  exact (measurableSet_isContained_rggSampleGraph H d n r).preimage
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1)

private theorem finite_subtype_isBalancedMTreeVec (M h : ℕ) :
    Finite {c : Fin h → ℕ+ // isBalancedMTreeVec M c} := by
  let f : {c : Fin h → ℕ+ // isBalancedMTreeVec M c} → (Fin h → Fin (M + 1)) := fun c i ↦
    ⟨(c.1 i : ℕ), Nat.lt_succ_of_le (((isBalancedMTreeVec_iff M c.1).mp c.2 i).2)⟩
  refine Finite.of_injective f fun c₁ c₂ hfc ↦ Subtype.ext (funext fun i ↦ ?_)
  exact Subtype.ext (congrArg Fin.val (congrFun hfc i))

/-- `balancedTreeContainedEvent d M r h` is Borel measurable. -/
theorem measurableSet_balancedTreeContainedEvent (d : ℕ) (M : ℕ → ℕ) (r : ℝ) (h : ℕ) :
    MeasurableSet (balancedTreeContainedEvent d M r h) := by
  have _ : Finite {c : Fin h → ℕ+ // isBalancedMTreeVec (M h) c} :=
    finite_subtype_isBalancedMTreeVec (M h) h
  have heq : balancedTreeContainedEvent d M r h =
      ⋂ c : {c : Fin h → ℕ+ // isBalancedMTreeVec (M h) c},
        {ω : ℕ → Fin d → ℝ | balancedTree h c.1 ⊑ rggSeqGraph (balancedTreeOrder h c.1) r ω} := by
    ext ω
    simp only [mem_balancedTreeContainedEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hω c ↦ hω c.1 c.2, fun hω c hc ↦ hω ⟨c, hc⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun c ↦ measurableSet_isContained_rggSeqGraph _ d _ r

/-- `noBalancedTreeContainedEvent d M r h` is Borel measurable. -/
theorem measurableSet_noBalancedTreeContainedEvent (d : ℕ) (M : ℕ → ℕ) (r : ℝ) (h : ℕ) :
    MeasurableSet (noBalancedTreeContainedEvent d M r h) := by
  have _ : Finite {c : Fin h → ℕ+ // isBalancedMTreeVec (M h) c} :=
    finite_subtype_isBalancedMTreeVec (M h) h
  have heq : noBalancedTreeContainedEvent d M r h =
      ⋂ c : {c : Fin h → ℕ+ // isBalancedMTreeVec (M h) c},
        ({ω : ℕ → Fin d → ℝ |
          balancedTree h c.1 ⊑ rggSeqGraph (balancedTreeOrder h c.1) r ω})ᶜ := by
    ext ω
    simp only [mem_noBalancedTreeContainedEvent_iff, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun hω c ↦ hω c.1 c.2, fun hω c hc ↦ hω ⟨c, hc⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun c ↦ (measurableSet_isContained_rggSeqGraph _ d _ r).compl

end SimultaneousEvents

/-! ### 2. Simultaneous Threshold Theorem (`thm:tree`) -/

section SimultaneousThreshold

/-- Lower threshold part (`thm:tree` item (i)): if `r h ≤ (1 - ε) * rStar d h` eventually, then
`noBalancedTreeContainedEvent d M (r h) h` holds asymptotically almost surely. -/
theorem thm_tree_lower {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (M : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ᶠ h in atTop, r h ≤ (1 - ε) * rStar d h) :
    Tendsto (fun h ↦ (uniformCubeSeqMeasure d).real (noBalancedTreeContainedEvent d M (r h) h))
      atTop (nhds 1) := by
  have h2_tend : Tendsto (fun h : ℕ ↦ (2 : ℝ) / (h : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2_lt : ∀ᶠ h : ℕ in atTop, (2 : ℝ) / (h : ℝ) < ε :=
    h2_tend.eventually (eventually_lt_nhds hε0)
  have hsub : ∀ᶠ h : ℕ in atTop,
      cornerHittingEvent d h ⊆ noBalancedTreeContainedEvent d M (r h) h := by
    filter_upwards [eventually_ge_atTop 1, h2_lt, hr] with h hh h2ε hr_h ω hω
    rw [mem_noBalancedTreeContainedEvent_iff]
    intro c hc ⟨f⟩
    rw [mem_cornerHittingEvent_iff] at hω
    rcases hω with ⟨⟨j₀, hj₀, hcz⟩, ⟨j₁, hj₁, hco⟩⟩
    have hc2 : ∀ i : Fin h, 2 ≤ (c i : ℕ) := fun i ↦
      ((isBalancedMTreeVec_iff (M h) c).mp hc i).1
    have hord : 2 ^ (h + 1) - 1 ≤ balancedTreeOrder h c :=
      balancedTreeOrder_ge_two_pow_sub_one hc2
    let u₀ : ↥(rggPointSet (balancedTreeOrder h c) ω : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨toEucl (ω j₀), by
        rw [Finset.mem_coe, rggPointSet_def]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (lt_of_lt_of_le hj₀ hord))⟩
    let v₀ : ↥(rggPointSet (balancedTreeOrder h c) ω : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨toEucl (ω j₁), by
        rw [Finset.mem_coe, rggPointSet_def]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (lt_of_lt_of_le hj₁ hord))⟩
    have hcard_le :
        Fintype.card ↥(rggPointSet (balancedTreeOrder h c) ω : Set (EuclideanSpace ℝ (Fin d))) ≤
          Fintype.card (BalancedTreeVertex h c) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        ← balancedTreeOrder_def, rggPointSet_def]
      exact Finset.card_image_le.trans (by simp)
    have hcard_ge :
        Fintype.card (BalancedTreeVertex h c) ≤
          Fintype.card
            ↥(rggPointSet (balancedTreeOrder h c) ω : Set (EuclideanSpace ℝ (Fin d))) :=
      Fintype.card_le_of_injective f f.injective
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨f.injective, le_antisymm hcard_ge hcard_le⟩
    obtain ⟨a, ha⟩ := hfbij.surjective u₀
    obtain ⟨b, hb⟩ := hfbij.surjective v₀
    obtain ⟨p₀, hp₀⟩ := (balancedTree_isTree h c).connected.exists_walk_length_eq_dist a b
    let homToGeom :
        rggSeqGraph (balancedTreeOrder h c) (r h) ω →g
          geometricGraph Subtype.val (r h) :=
      { toFun := id
        map_rel' := fun hadj ↦ by
          rw [rggSeqGraph_def, geomGraphOn_def] at hadj
          exact hadj }
    let p := (p₀.map f.toHom).map homToGeom
    have hlen : p.length ≤ 2 * h := by
      rw [Walk.length_map, Walk.length_map, hp₀]
      exact balancedTree_dist_le h c a b
    have hdist_upper : dist (f a).1 (f b).1 ≤ (p.length : ℝ) * r h := by
      change dist (Subtype.val (homToGeom (f a))) (Subtype.val (homToGeom (f b))) ≤
        (p.length : ℝ) * r h
      exact dist_le_walk_length_mul_of_geometricGraph Subtype.val p
    rw [ha, hb] at hdist_upper
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have h2_one : (2 : ℝ) / (h : ℝ) < 1 := h2ε.trans hε1
    have hh2 : 2 ≤ h := by
      have : (2 : ℝ) < (h : ℝ) := (div_lt_one hh_pos).mp h2_one
      exact_mod_cast this.le
    have hdist_lower : Real.sqrt (d : ℝ) * (1 - 2 / (h : ℝ)) ≤ dist u₀.1 v₀.1 :=
      dist_ge_of_mem_cornerCubes hh2 hcz hco
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    by_cases hr0 : r h ≤ 0
    · have hnonpos : (p.length : ℝ) * r h ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr0
      have hpos : 0 < Real.sqrt (d : ℝ) * (1 - 2 / (h : ℝ)) :=
        mul_pos hsqrt_pos (by linarith [h2_one])
      linarith
    · have hr_pos : 0 < r h := lt_of_not_ge hr0
      have hlen_real : (p.length : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hlen
      have hstep1 : (p.length : ℝ) * r h ≤ (2 * (h : ℝ)) * r h :=
        mul_le_mul_of_nonneg_right hlen_real hr_pos.le
      have hstep2 : (2 * (h : ℝ)) * r h ≤ (2 * (h : ℝ)) * ((1 - ε) * rStar d h) :=
        mul_le_mul_of_nonneg_left hr_h (by positivity)
      have heq : (2 * (h : ℝ)) * ((1 - ε) * rStar d h) = (1 - ε) * Real.sqrt (d : ℝ) := by
        rw [rStar_def]
        field_simp [hh_pos.ne']
      have hlt : (1 - ε) * Real.sqrt (d : ℝ) < Real.sqrt (d : ℝ) * (1 - 2 / (h : ℝ)) := by
        rw [mul_comm (Real.sqrt (d : ℝ))]
        exact mul_lt_mul_of_pos_right (by linarith [h2ε]) hsqrt_pos
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_cornerHittingEvent d)
    tendsto_const_nhds (hsub.mono fun _ hs ↦ measureReal_mono hs)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Upper threshold part (`thm:tree` item (ii)): if `2 ≤ M h = o(h / log h)` and
`(1 + ε) * rStar d h ≤ r h` eventually, then `balancedTreeContainedEvent d M (r h) h` holds
asymptotically almost surely. -/
theorem thm_tree_upper {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {M : ℕ → ℕ} (hM_ge : ∀ h, 0 < h → 2 ≤ M h) (hM : IsLittleOHDivLog M)
    (r : ℕ → ℝ) (hr : ∀ᶠ h in atTop, (1 + ε) * rStar d h ≤ r h) :
    Tendsto (fun h ↦ (uniformCubeSeqMeasure d).real (balancedTreeContainedEvent d M (r h) h))
      atTop (nhds 1) := by
  have hsub : ∀ᶠ h : ℕ in atTop,
      claimTree1Event d M ε h ⊆ balancedTreeContainedEvent d M (r h) h := by
    filter_upwards [deterministic_embedding_balancedTree hd hM_ge hM hε0 hε1,
      eventually_deterministic_thresholds hd hM_ge hM hε0 hε1, hr] with
      h hdet ⟨hh, _, _, hk_walk, _, _⟩ hr_h ω hω
    rw [mem_balancedTreeContainedEvent_iff]
    intro c hc
    rcases (mem_claimTree1Event_iff ω).mp hω with ⟨hcube, hinj, hbnd, hcount⟩
    have hc2 : ∀ i : Fin h, 2 ≤ (c i : ℕ) := fun i ↦
      ((isBalancedMTreeVec_iff (M h) c).mp hc i).1
    have hm'_le_h : mPrime d h M ε ≤ h := by
      have := (hk_walk 2 le_rfl).2.2
      omega
    obtain ⟨hs2, hsM, _⟩ := chosenBranch_spec hd hh hε0 hε1 (hM_ge h hh) hm'_le_h hc
    let s := chosenBranch d h M ε c
    let k := kParam h s ε
    let n := balancedTreeOrder h c
    let X := rggPointSet n ω
    have hX_diff : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆
        unitCubeEucl d \ tessellationBoundary d s k :=
      rggPointSet_subset_diff_tessellationBoundary hcube hbnd n s k hs2
    have hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCubeEucl d :=
      hX_diff.trans Set.sdiff_subset
    have hX_bd : (X : Set (EuclideanSpace ℝ (Fin d))) ∩ tessellationBoundary d s k = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxX, hxB⟩ ↦ (hX_diff hxX).2 hxB
    have hX_card : X.card = n := card_rggPointSet_eq_of_injective hinj n
    have hX_count : ∀ q : GridCube d s k,
        |((q.toFinset X).card : ℝ) - (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ)| ≤
          (X.card : ℝ) ^ ((2 : ℝ) / 3) := fun q ↦ by
      rw [hX_card]
      exact hcount s hs2 hsM q n (balancedTreeOrder_ge_two_pow hc2)
    obtain ⟨f⟩ := hdet c hc X hX_sub hX_bd hX_card hX_count
    have f' : (balancedTree h c).Copy (rggSeqGraph n ((1 + ε) * rStar d h) ω) := by
      rw [rggSeqGraph_def]
      exact f
    exact ⟨(Copy.ofLE _ _ (rggSeqGraph_mono n hr_h ω)).comp f'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_claimTree1Event hd hε0 hε1 hM)
    tendsto_const_nhds (hsub.mono fun _ hs ↦ measureReal_mono hs)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **Simultaneous Threshold Theorem (`thm:tree`)**: for fixed `d > 0`, `ε ∈ (0, 1)`, and
`2 ≤ M(h) = o(h / log h)`, the critical radius `rStar d h = √d / (2h)` simultaneously separates
non-containment (`\ref{thm:item1}`) and containment (`\ref{thm:item2}`) of all balanced
`M(h)`-trees of height `h` in `rggSeqGraph |T| (r h) ω`. -/
theorem thm_tree {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {M : ℕ → ℕ} (hM_ge : ∀ h, 0 < h → 2 ≤ M h) (hM : IsLittleOHDivLog M) (r : ℕ → ℝ) :
    ((∀ᶠ h in atTop, r h ≤ (1 - ε) * rStar d h) →
      Tendsto (fun h ↦ (uniformCubeSeqMeasure d).real (noBalancedTreeContainedEvent d M (r h) h))
        atTop (nhds 1)) ∧
    ((∀ᶠ h in atTop, (1 + ε) * rStar d h ≤ r h) →
      Tendsto (fun h ↦ (uniformCubeSeqMeasure d).real (balancedTreeContainedEvent d M (r h) h))
        atTop (nhds 1)) :=
  ⟨thm_tree_lower hd hε0 hε1 M r, thm_tree_upper hd hε0 hε1 hM_ge hM r⟩

end SimultaneousThreshold

/-! ### 3. Sharp Threshold Theorems (`thm:treev2`, `thm:treev1`, Section 4.4 `Corollary`) -/

section SharpThresholds

/-- **Theorem `thm:treev2`**: for any `d > 0`, `2 ≤ M(h) = o(h / log h)`, and any sequence
`(T h)` of balanced `M(h)`-trees of height `h`, `rStar d` is a sharp threshold for `T h` in
$\mathcal{G}(|T_h|, r, d)$. -/
theorem thm_treev2 {d : ℕ} (hd : 0 < d) {M : ℕ → ℕ} (hM_ge : ∀ h, 0 < h → 2 ≤ M h)
    (hM : IsLittleOHDivLog M) {V : ℕ → Type*} [∀ h, Fintype (V h)]
    {T : (h : ℕ) → SimpleGraph (V h)} (hT : ∀ h, (T h).IsTree) (o : ∀ h, V h)
    (hbal : ∀ h, 0 < h → IsBalancedMTree (T h) (hT h) (o h) (M h) h) :
    IsBalancedTreeThreshold d T (rStar d) := by
  rw [isBalancedTreeThreshold_def]
  intro ε hε r _
  simp_rw [measureReal_isContained_rggSample_eq_seq (T _) d (Fintype.card (V _)) (r _)]
  constructor
  · intro hle
    have hcomp_tend :
        Tendsto (fun h ↦ 1 -
          (uniformCubeSeqMeasure d).real (noBalancedTreeContainedEvent d M (r h) h))
          atTop (nhds 0) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub (thm_tree_lower hd hε.1 hε.2 M r hle)
    have hle_ub : ∀ᶠ h : ℕ in atTop,
        (uniformCubeSeqMeasure d).real {ω | T h ⊑ rggSeqGraph (Fintype.card (V h)) (r h) ω} ≤
          1 - (uniformCubeSeqMeasure d).real (noBalancedTreeContainedEvent d M (r h) h) := by
      filter_upwards [eventually_ge_atTop 1] with h hh
      rcases (isBalancedMTree_iff (T h) (hT h) (o h) (M h) h).mp (hbal h hh) with ⟨c, hc, hb⟩
      have hcard : Fintype.card (V h) = balancedTreeOrder h c :=
        card_eq_balancedTreeOrder_of_isBalancedTree hb
      have hsub : {ω : ℕ → Fin d → ℝ | T h ⊑ rggSeqGraph (Fintype.card (V h)) (r h) ω} ⊆
          (noBalancedTreeContainedEvent d M (r h) h)ᶜ := by
        intro ω hcont hno
        rw [mem_noBalancedTreeContainedEvent_iff] at hno
        obtain ⟨e⟩ := hb.nonempty_iso_balancedTree
        have hcont' : balancedTree h c ⊑ rggSeqGraph (balancedTreeOrder h c) (r h) ω := by
          rw [← hcard]
          exact (isContained_congr_left e).mp hcont
        exact hno c hc hcont'
      have hcompl :
          (uniformCubeSeqMeasure d).real (noBalancedTreeContainedEvent d M (r h) h)ᶜ =
            1 - (uniformCubeSeqMeasure d).real (noBalancedTreeContainedEvent d M (r h) h) := by
        rw [measureReal_compl (measurableSet_noBalancedTreeContainedEvent d M (r h) h)]
        simp [measureReal_def]
      exact (measureReal_mono hsub).trans_eq hcompl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_ub
  · intro hge
    have hle_lb : ∀ᶠ h : ℕ in atTop,
        (uniformCubeSeqMeasure d).real (balancedTreeContainedEvent d M (r h) h) ≤
          (uniformCubeSeqMeasure d).real
            {ω | T h ⊑ rggSeqGraph (Fintype.card (V h)) (r h) ω} := by
      filter_upwards [eventually_ge_atTop 1] with h hh
      rcases (isBalancedMTree_iff (T h) (hT h) (o h) (M h) h).mp (hbal h hh) with ⟨c, hc, hb⟩
      have hcard : Fintype.card (V h) = balancedTreeOrder h c :=
        card_eq_balancedTreeOrder_of_isBalancedTree hb
      have hsub : balancedTreeContainedEvent d M (r h) h ⊆
          {ω : ℕ → Fin d → ℝ | T h ⊑ rggSeqGraph (Fintype.card (V h)) (r h) ω} := by
        intro ω hyes
        rw [mem_balancedTreeContainedEvent_iff] at hyes
        obtain ⟨e⟩ := hb.nonempty_iso_balancedTree
        rw [hcard]
        exact (isContained_congr_left e).mpr (hyes c hc)
      exact measureReal_mono hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (thm_tree_upper hd hε.1 hε.2 hM_ge hM r hge)
      tendsto_const_nhds hle_lb (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **Theorem `thm:treev1`**: for any fixed `s ≥ 2` and `d > 0`, `rStar d` is the sharp threshold
for the balanced `s`-ary tree of height `h` in $\mathcal{G}(n, r, d)$. -/
theorem thm_treev1 {s d : ℕ} (hs : 2 ≤ s) (hd : 0 < d) :
    IsBalancedTreeThreshold d (fun h ↦ balancedTree h (constBranchVec h s (by omega)))
      (rStar d) := by
  refine thm_treev2 hd (fun _ _ ↦ hs) (isLittleOHDivLog_const s)
    (fun h ↦ balancedTree_isTree h _) (fun h ↦ balancedTreeRoot h _) (fun h _ ↦ ?_)
  exact (isBalancedMTree_iff _ _ _ s h).mpr
    ⟨constBranchVec h s (by omega), isBalancedMTreeVec_constBranchVec h s s hs le_rfl,
      IsTree.isBalancedTree_balancedTree h _⟩

private theorem sum_range_pow_le_pow {q : ℕ} (hq : 2 ≤ q) (h : ℕ) :
    ∑ k ∈ Finset.range h, q ^ k ≤ q ^ h := by
  induction h with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    calc
      ∑ k ∈ Finset.range m, q ^ k + q ^ m ≤ q ^ m + q ^ m := Nat.add_le_add_right ih _
      _ = 2 * q ^ m := by ring
      _ ≤ q * q ^ m := Nat.mul_le_mul_right _ hq

private theorem pow_le_boundedDegreeTree_order {s h : ℕ} (hs : 3 ≤ s) (hh : 1 ≤ h) :
    (s - 1) ^ h ≤ balancedTreeOrder h (degreeBoundedBranchVec h s (by omega)) := by
  rw [balancedTreeOrder_degreeBoundedBranchVec h (by omega)]
  have hmem : h - 1 ∈ Finset.range h := Finset.mem_range.mpr (by omega)
  have hterm : (s - 1) ^ (h - 1) ≤ ∑ k ∈ Finset.range h, (s - 1) ^ k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  calc
    (s - 1) ^ h = (s - 1) * (s - 1) ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh]
    _ ≤ s * (s - 1) ^ (h - 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ s * ∑ k ∈ Finset.range h, (s - 1) ^ k := Nat.mul_le_mul_left s hterm
    _ ≤ 1 + s * ∑ k ∈ Finset.range h, (s - 1) ^ k := Nat.le_add_left _ _

private theorem boundedDegreeTree_order_le_mul_pow {s : ℕ} (hs : 3 ≤ s) (h : ℕ) :
    balancedTreeOrder h (degreeBoundedBranchVec h s (by omega)) ≤ (1 + s) * (s - 1) ^ h := by
  rw [balancedTreeOrder_degreeBoundedBranchVec h (by omega)]
  have h1 : 1 ≤ (s - 1) ^ h := Nat.one_le_pow h (s - 1) (by omega)
  have hsum : ∑ k ∈ Finset.range h, (s - 1) ^ k ≤ (s - 1) ^ h :=
    sum_range_pow_le_pow (by omega : 2 ≤ s - 1) h
  calc
    1 + s * ∑ k ∈ Finset.range h, (s - 1) ^ k ≤ (s - 1) ^ h + s * (s - 1) ^ h :=
      Nat.add_le_add h1 (Nat.mul_le_mul_left s hsum)
    _ = (1 + s) * (s - 1) ^ h := by ring

/-- Asymptotic equivalence (`Section 4.4`):
`rStar d h / (√d log(s - 1) / (2 log |T_h^s|)) → 1` as `h → ∞` for `d > 0` and `s ≥ 3`. -/
theorem tendsto_rStar_div_boundedDegreeThreshold {d s : ℕ} (hd : 0 < d) (hs : 3 ≤ s) :
    Tendsto (fun h ↦ rStar d h / (Real.sqrt (d : ℝ) * Real.log ((s : ℝ) - 1) /
      (2 * Real.log (balancedTreeOrder h (degreeBoundedBranchVec h s (by omega)) : ℝ))))
      atTop (nhds 1) := by
  let n : ℕ → ℕ := fun h ↦ balancedTreeOrder h (degreeBoundedBranchVec h s (by omega))
  have hs1 : (1 : ℝ) < (s : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hlog_s_pos : 0 < Real.log ((s : ℝ) - 1) := Real.log_pos hs1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hcast_s : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbd : ∀ᶠ h : ℕ in atTop,
      (1 : ℝ) ≤ Real.log (n h : ℝ) / ((h : ℝ) * Real.log ((s : ℝ) - 1)) ∧
      Real.log (n h : ℝ) / ((h : ℝ) * Real.log ((s : ℝ) - 1)) ≤
        1 + Real.log (1 + (s : ℝ)) / ((h : ℝ) * Real.log ((s : ℝ) - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hden_pos : 0 < (h : ℝ) * Real.log ((s : ℝ) - 1) := mul_pos hh_pos hlog_s_pos
    have hpow_pos : (0 : ℝ) < ((s : ℝ) - 1) ^ h := pow_pos (by linarith) h
    have hn_lb : ((s : ℝ) - 1) ^ h ≤ (n h : ℝ) := by
      rw [← hcast_s]
      exact_mod_cast pow_le_boundedDegreeTree_order hs hh
    have hn_ub : (n h : ℝ) ≤ (1 + (s : ℝ)) * ((s : ℝ) - 1) ^ h := by
      rw [← hcast_s]
      exact_mod_cast boundedDegreeTree_order_le_mul_pow hs h
    have hlog_lb : (h : ℝ) * Real.log ((s : ℝ) - 1) ≤ Real.log (n h : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log hpow_pos hn_lb
    have hlog_ub : Real.log (n h : ℝ) ≤
        Real.log (1 + (s : ℝ)) + (h : ℝ) * Real.log ((s : ℝ) - 1) := by
      have hpos_n : (0 : ℝ) < (n h : ℝ) := lt_of_lt_of_le hpow_pos hn_lb
      have h1s_pos : (0 : ℝ) < 1 + (s : ℝ) := by positivity
      calc
        Real.log (n h : ℝ) ≤ Real.log ((1 + (s : ℝ)) * ((s : ℝ) - 1) ^ h) :=
          Real.log_le_log hpos_n hn_ub
        _ = Real.log (1 + (s : ℝ)) + (h : ℝ) * Real.log ((s : ℝ) - 1) := by
          rw [Real.log_mul h1s_pos.ne' hpow_pos.ne', Real.log_pow]
    refine ⟨(one_le_div hden_pos).mpr hlog_lb, ?_⟩
    rw [div_le_iff₀ hden_pos, add_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']
    linarith [hlog_ub]
  have hlog_tend :
      Tendsto (fun h : ℕ ↦ Real.log (n h : ℝ) / ((h : ℝ) * Real.log ((s : ℝ) - 1)))
        atTop (nhds 1) := by
    have htail :
        Tendsto (fun h : ℕ ↦ 1 + Real.log (1 + (s : ℝ)) / ((h : ℝ) * Real.log ((s : ℝ) - 1)))
          atTop (nhds 1) := by
      have hzero :
          Tendsto (fun h : ℕ ↦ Real.log (1 + (s : ℝ)) / ((h : ℝ) * Real.log ((s : ℝ) - 1)))
            atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_const hlog_s_pos)
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (hbd.mono fun _ hx ↦ hx.1) (hbd.mono fun _ hx ↦ hx.2)
  refine hlog_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  dsimp only [n]
  rw [rStar_def]
  field_simp [hh_pos.ne', hsqrt_pos.ne', hlog_s_pos.ne']

/-- **Section 4.4 `Corollary`**: for fixed `d > 0` and `s ≥ 3`,
`√d log(s - 1) / (2 log |T_h^s|)` is a sharp threshold for the bounded-degree tree `T_h^s` in
$\mathcal{G}(|T_h^s|, r, d)$. -/
theorem boundedDegreeTree_threshold_corollary {d s : ℕ} (hd : 0 < d) (hs : 3 ≤ s) :
    IsBalancedTreeThreshold d
      (fun h ↦ balancedTree h (degreeBoundedBranchVec h s (by omega)))
      (fun h ↦ Real.sqrt (d : ℝ) * Real.log ((s : ℝ) - 1) /
        (2 * Real.log (balancedTreeOrder h (degreeBoundedBranchVec h s (by omega)) : ℝ))) := by
  have htree : IsBalancedTreeThreshold d
      (fun h ↦ balancedTree h (degreeBoundedBranchVec h s (by omega))) (rStar d) := by
    refine thm_treev2 hd (fun _ _ ↦ by omega) (isLittleOHDivLog_const s)
      (fun h ↦ balancedTree_isTree h _) (fun h ↦ balancedTreeRoot h _) (fun h _ ↦ ?_)
    exact (isBalancedMTree_iff _ _ _ s h).mpr
      ⟨degreeBoundedBranchVec h s (by omega), isBalancedMTreeVec_degreeBoundedBranchVec h s hs,
        IsTree.isBalancedTree_balancedTree h _⟩
  have hpos : ∀ᶠ h : ℕ in atTop,
      0 < Real.sqrt (d : ℝ) * Real.log ((s : ℝ) - 1) /
        (2 * Real.log (balancedTreeOrder h (degreeBoundedBranchVec h s (by omega)) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have hs1 : (1 : ℝ) < (s : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hlog_s_pos : 0 < Real.log ((s : ℝ) - 1) := Real.log_pos hs1
    have hn_gt_one :
        (1 : ℝ) < (balancedTreeOrder h (degreeBoundedBranchVec h s (by omega)) : ℝ) := by
      have hpow_ge : (2 : ℕ) ≤ (s - 1) ^ h := by
        calc
          2 ≤ s - 1 := by omega
          _ = (s - 1) ^ 1 := (pow_one _).symm
          _ ≤ (s - 1) ^ h := Nat.pow_le_pow_right (by omega) hh
      have hnat : 1 < balancedTreeOrder h (degreeBoundedBranchVec h s (by omega)) :=
        lt_of_lt_of_le (by omega) (hpow_ge.trans (pow_le_boundedDegreeTree_order hs hh))
      exact_mod_cast hnat
    have hlog_n_pos :
        0 < Real.log (balancedTreeOrder h (degreeBoundedBranchVec h s (by omega)) : ℝ) :=
      Real.log_pos hn_gt_one
    positivity
  exact isBalancedTreeThreshold_of_tendsto_div htree hpos
    (tendsto_rStar_div_boundedDegreeThreshold hd hs)

end SharpThresholds

/-! ### 4. Section 4 Open Conjectures and Non-Vacuity Witness -/

section ConjecturesAndWitness

/-- A rooted tree `(T, hT, o)` is a **pre-balanced $s$-ary tree of height `h`** if every vertex
lies at depth `≤ h`, layer `h` is nonempty, every vertex at depth `≤ h - 2` has `s` children, and
every vertex at depth `h - 1` has at most `s` children. -/
def IsPreBalancedSAryTree {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (o : V)
    (s h : ℕ) : Prop :=
  (∀ v : V, T.vertexLength o v ≤ h) ∧
  (∃ v : V, T.vertexLength o v = h) ∧
  (∀ v : V, T.vertexLength o v + 1 < h →
    (hT.children o v).Finite ∧ (hT.children o v).ncard = s) ∧
  (∀ v : V, T.vertexLength o v + 1 = h →
    (hT.children o v).Finite ∧ (hT.children o v).ncard ≤ s)

/-- Definitional unfolding of `IsPreBalancedSAryTree`. -/
theorem isPreBalancedSAryTree_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (o : V)
    (s h : ℕ) :
    IsPreBalancedSAryTree T hT o s h =
      ((∀ v : V, T.vertexLength o v ≤ h) ∧
      (∃ v : V, T.vertexLength o v = h) ∧
      (∀ v : V, T.vertexLength o v + 1 < h →
        (hT.children o v).Finite ∧ (hT.children o v).ncard = s) ∧
      (∀ v : V, T.vertexLength o v + 1 = h →
        (hT.children o v).Finite ∧ (hT.children o v).ncard ≤ s)) := by rfl

private theorem sum_range_pow_ge_self {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    m ≤ ∑ i ∈ Finset.range m, s ^ i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact Nat.add_le_add ih (Nat.one_le_pow k s hs)

private theorem sum_range_pow_strictMono {s : ℕ} (hs : 1 ≤ s) :
    StrictMono (fun m : ℕ ↦ ∑ i ∈ Finset.range m, s ^ i) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [Finset.sum_range_succ]
  have hpos : 0 < s ^ m := Nat.pow_pos hs
  omega

/-- Existence of a height `k` with `n ≤ ∑_{i ≤ k} s^i` whenever `2 ≤ s`. -/
theorem exists_preBalancedHeight {s n : ℕ} (hs : 2 ≤ s) :
    ∃ k : ℕ, n ≤ ∑ i ∈ Finset.range (k + 1), s ^ i :=
  ⟨n, Nat.le_trans (Nat.le_succ n) (sum_range_pow_ge_self (by omega) (n + 1))⟩

/-- Unique height `h(n)` such that `∑_{i < h} s^i < n ≤ ∑_{i ≤ h} s^i` for `s ≥ 2`, `n ≥ 1`
(`0` outside this domain). -/
noncomputable def preBalancedHeight (s n : ℕ) : ℕ :=
  @dite ℕ (2 ≤ s ∧ 1 ≤ n) (Classical.propDecidable _)
    (fun H ↦ @Nat.find (fun k ↦ n ≤ ∑ i ∈ Finset.range (k + 1), s ^ i)
      (Classical.decPred _) (exists_preBalancedHeight H.1))
    (fun _ ↦ 0)

/-- Definitional unfolding of `preBalancedHeight`. -/
theorem preBalancedHeight_def (s n : ℕ) :
    preBalancedHeight s n =
      @dite ℕ (2 ≤ s ∧ 1 ≤ n) (Classical.propDecidable _)
        (fun H ↦ @Nat.find (fun k ↦ n ≤ ∑ i ∈ Finset.range (k + 1), s ^ i)
          (Classical.decPred _) (exists_preBalancedHeight H.1))
        (fun _ ↦ 0) := by rfl

/-- Defining interval property `∑_{i < h} s^i < n ≤ ∑_{i ≤ h} s^i` and uniqueness for
`preBalancedHeight s n` when `2 ≤ s` and `1 ≤ n`. -/
theorem preBalancedHeight_spec {s n : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (preBalancedHeight s n), s ^ i < n ∧
      n ≤ ∑ i ∈ Finset.range (preBalancedHeight s n + 1), s ^ i) ∧
    ∀ h' : ℕ, (∑ i ∈ Finset.range h', s ^ i < n ∧
      n ≤ ∑ i ∈ Finset.range (h' + 1), s ^ i) → h' = preBalancedHeight s n := by
  classical
  have H : 2 ≤ s ∧ 1 ≤ n := ⟨hs, hn⟩
  have hdef : preBalancedHeight s n =
      @Nat.find (fun k ↦ n ≤ ∑ i ∈ Finset.range (k + 1), s ^ i)
        (Classical.decPred _) (exists_preBalancedHeight H.1) := by
    rw [preBalancedHeight_def]
    exact dite_eq_left H
  have hle : n ≤ ∑ i ∈ Finset.range (preBalancedHeight s n + 1), s ^ i := by
    rw [hdef]
    exact @Nat.find_spec (fun k ↦ n ≤ ∑ i ∈ Finset.range (k + 1), s ^ i)
      (Classical.decPred _) (exists_preBalancedHeight H.1)
  have hlt : ∑ i ∈ Finset.range (preBalancedHeight s n), s ^ i < n := by
    rcases Nat.eq_zero_or_pos (preBalancedHeight s n) with hz | hpos
    · rw [hz, Finset.range_zero, Finset.sum_empty]; exact hn
    · rw [hdef] at hpos ⊢
      let k := @Nat.find (fun k ↦ n ≤ ∑ i ∈ Finset.range (k + 1), s ^ i)
        (Classical.decPred _) (exists_preBalancedHeight H.1)
      have hmin := @Nat.find_min (fun k ↦ n ≤ ∑ i ∈ Finset.range (k + 1), s ^ i)
        (Classical.decPred _) (exists_preBalancedHeight H.1) (k - 1)
        (Nat.sub_lt hpos one_pos)
      rw [show k - 1 + 1 = k by omega] at hmin
      exact lt_of_not_ge hmin
  refine ⟨⟨hlt, hle⟩, fun h' ⟨hlt', hle'⟩ ↦ ?_⟩
  rcases lt_trichotomy h' (preBalancedHeight s n) with h1 | rfl | h2
  · have hmono :
        ∑ i ∈ Finset.range (h' + 1), s ^ i ≤
          ∑ i ∈ Finset.range (preBalancedHeight s n), s ^ i :=
      (sum_range_pow_strictMono (by omega : 1 ≤ s)).monotone
        (by omega : h' + 1 ≤ preBalancedHeight s n)
    omega
  · rfl
  · have hmono :
        ∑ i ∈ Finset.range (preBalancedHeight s n + 1), s ^ i ≤
          ∑ i ∈ Finset.range h', s ^ i :=
      (sum_range_pow_strictMono (by omega : 1 ≤ s)).monotone
        (by omega : preBalancedHeight s n + 1 ≤ h')
    omega

/-- **Section 4.3 `Conjecture`** (pre-balanced $s$-ary trees of all orders): for fixed `s ≥ 2` and
`d ≥ 1`, `rStar d (preBalancedHeight s n)` is the sharp threshold for $\mathcal{G}(n, r, d)$ to
contain every pre-balanced $s$-ary tree of height `preBalancedHeight s n` on `n` vertices. -/
def PreBalancedSAryTreeConjecture (s d : ℕ) : Prop :=
  2 ≤ s → 0 < d →
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ → ℝ, (∀ n, 0 < r n) →
      ((∀ᶠ n in atTop, r n ≤ (1 - ε) * rStar d (preBalancedHeight s n)) →
        Tendsto (fun n ↦
          (uniformSampleMeasure (Fin n) (uniformCubeMeasure d)).real
            {Ψ : Fin n → Fin d → ℝ |
              ∀ (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
                IsPreBalancedSAryTree T hT o s (preBalancedHeight s n) →
                  T ⊑ rggSampleGraph (r n) Ψ}) atTop (nhds 0)) ∧
      ((∀ᶠ n in atTop, (1 + ε) * rStar d (preBalancedHeight s n) ≤ r n) →
        Tendsto (fun n ↦
          (uniformSampleMeasure (Fin n) (uniformCubeMeasure d)).real
            {Ψ : Fin n → Fin d → ℝ |
              ∀ (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
                IsPreBalancedSAryTree T hT o s (preBalancedHeight s n) →
                  T ⊑ rggSampleGraph (r n) Ψ}) atTop (nhds 1))

/-- Definitional unfolding of `PreBalancedSAryTreeConjecture`. -/
theorem preBalancedSAryTreeConjecture_def (s d : ℕ) :
    PreBalancedSAryTreeConjecture s d =
      (2 ≤ s → 0 < d →
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ → ℝ, (∀ n, 0 < r n) →
          ((∀ᶠ n in atTop, r n ≤ (1 - ε) * rStar d (preBalancedHeight s n)) →
            Tendsto (fun n ↦
              (uniformSampleMeasure (Fin n) (uniformCubeMeasure d)).real
                {Ψ : Fin n → Fin d → ℝ |
                  ∀ (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
                    IsPreBalancedSAryTree T hT o s (preBalancedHeight s n) →
                      T ⊑ rggSampleGraph (r n) Ψ}) atTop (nhds 0)) ∧
          ((∀ᶠ n in atTop, (1 + ε) * rStar d (preBalancedHeight s n) ≤ r n) →
            Tendsto (fun n ↦
              (uniformSampleMeasure (Fin n) (uniformCubeMeasure d)).real
                {Ψ : Fin n → Fin d → ℝ |
                  ∀ (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
                    IsPreBalancedSAryTree T hT o s (preBalancedHeight s n) →
                      T ⊑ rggSampleGraph (r n) Ψ}) atTop (nhds 1))) := by rfl

/-- **Section 4.4 `Conjecture`** (bounded-degree spanning tree universality): for fixed `d ≥ 1`,
`s ≥ 3`, and `ε > 0`, if `r n ≥ (1 + ε) * √d log(s - 1) / (2 log n)` eventually, then a.a.s.
$\mathcal{G}(n, r, d)$ contains every spanning tree on `n` vertices of maximum degree `≤ s`. -/
def BoundedDegreeSpanningTreeConjecture (d s : ℕ) : Prop :=
  0 < d → 3 ≤ s →
    ∀ ε : ℝ, 0 < ε → ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop,
        (1 + ε) * (Real.sqrt (d : ℝ) * Real.log ((s : ℝ) - 1) / (2 * Real.log (n : ℝ))) ≤
          r n) →
      Tendsto (fun n : ℕ ↦
        (uniformSampleMeasure (Fin n) (uniformCubeMeasure d)).real
          {Ψ : Fin n → Fin d → ℝ |
            ∀ T : SimpleGraph (Fin n), T.IsTree →
              (∀ v : Fin n, (T.neighborSet v).ncard ≤ s) →
              T ⊑ rggSampleGraph (r n) Ψ}) atTop (nhds 1)

/-- Definitional unfolding of `BoundedDegreeSpanningTreeConjecture`. -/
theorem boundedDegreeSpanningTreeConjecture_def (d s : ℕ) :
    BoundedDegreeSpanningTreeConjecture d s =
      (0 < d → 3 ≤ s →
        ∀ ε : ℝ, 0 < ε → ∀ r : ℕ → ℝ,
          (∀ᶠ n : ℕ in atTop,
            (1 + ε) * (Real.sqrt (d : ℝ) * Real.log ((s : ℝ) - 1) /
              (2 * Real.log (n : ℝ))) ≤ r n) →
          Tendsto (fun n : ℕ ↦
            (uniformSampleMeasure (Fin n) (uniformCubeMeasure d)).real
              {Ψ : Fin n → Fin d → ℝ |
                ∀ T : SimpleGraph (Fin n), T.IsTree →
                  (∀ v : Fin n, (T.neighborSet v).ncard ≤ s) →
                  T ⊑ rggSampleGraph (r n) Ψ}) atTop (nhds 1)) := by rfl

/-- Concrete non-vacuity witness (`d = 2`, `s = 3`, `h = 2`): the balanced ternary tree of height
`2` has `13` nonempty vertices, satisfies `isBalancedMTreeVec 3` and `IsBalancedMTree`, and has
strictly positive threshold radius `rStar 2 2 > 0`. -/
theorem exists_nondegenerate_balancedMTree_witness :
    let c := constBranchVec 2 3 (by omega)
    Nonempty (BalancedTreeVertex 2 c) ∧
    balancedTreeOrder 2 c = 13 ∧
    isBalancedMTreeVec 3 c ∧
    IsBalancedMTree (balancedTree 2 c) (balancedTree_isTree 2 c) (balancedTreeRoot 2 c) 3 2 ∧
    0 < rStar 2 2 := by
  let c := constBranchVec 2 3 (by omega)
  refine ⟨inferInstance, ?_, isBalancedMTreeVec_constBranchVec 2 3 3 (by omega) le_rfl, ?_,
    rStar_pos (by omega) (by omega)⟩
  · rw [balancedTreeOrder_constBranchVec 2 3 (by omega), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  · exact (isBalancedMTree_iff _ _ _ 3 2).mpr
      ⟨c, isBalancedMTreeVec_constBranchVec 2 3 3 (by omega) le_rfl,
        IsTree.isBalancedTree_balancedTree 2 c⟩

end ConjecturesAndWitness

end Papers.arxiv_2303_14229
