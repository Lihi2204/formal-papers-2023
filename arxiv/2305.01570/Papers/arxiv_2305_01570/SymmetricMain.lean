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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.MainTheorem
public import Papers.arxiv_2305_01570.NACColorings
public import Papers.arxiv_2305_01570.PFrameworks
public import Papers.arxiv_2305_01570.SymmetricFlex
public import Papers.arxiv_2305_01570.TPFrameworks

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2305_01570.FlexImpliesAP

/-!
# Symmetric NAC-Colorings and Main Flexibility Characterizations

This file completes the main flexibility characterizations for TP-frameworks, braced P-frameworks,
and rotationally $\mathcal{C}_n$-symmetric walk-independent frameworks from Grasegger and
Legerský's *Flexibility and rigidity of frameworks consisting of triangles and parallelograms*
(`arXiv:2305.01570v2`), proved under standard Lean axioms:

* Full 4-way TFAE and Cartesian-product embedding for TP-frameworks (`thm_TPframeworks`,
  `thm_TPframeworks_infFlex_tfae`, `thm_TPframeworks_boxProd`).
* Full 4-way TFAE for braced P-frameworks including Cartesian NAC-colorings
  (`cor_Pframeworks_cartNAC_iff`, `cor_Pframeworks_tfae`, `cor_Pframeworks_infFlex_tfae`).
* $\mathcal{C}_n$-symmetric NAC-colorings and Cartesian $\mathcal{C}_n$-symmetric NAC-colorings
  (`IsCnSymmetricNACColoring`, `IsCartesianCnSymmetricNACColoring`).
* Characterization of Cartesian $\mathcal{C}_n$-symmetric NAC-colorings by monochromatic
  $\mathcal{C}_n$-AP-classes (`lem_CnMonochromaticAPclassIffCartesian`).
* Main symmetric flexibility theorem for $\mathcal{C}_n$-symmetric walk-independent frameworks
  and its specializations to P-frameworks and TP-frameworks (`thm_CnTPframeworks`,
  `thm_CnTPframeworks_with_triangles`, `thm_CnTPframeworks_infFlex_tfae`, `thm_CnPframeworks`,
  `thm_CnTPframeworks_of_isTPFramework`).
-/

public section

namespace Papers.arxiv_2305_01570

universe u

/-! ### Main Characterization for TP-Frameworks -/

section TPFrameworkMain

variable {V : Type u}

/-- For a finite connected TP-framework $(G, \rho)$, continuous flexibility, infinitesimal
flexibility, having at least two angle-preserving classes, and admitting a Cartesian NAC-coloring
are all equivalent. -/
theorem thm_TPframeworks [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hTP : IsTPFramework G ρ) :
    List.TFAE [
      IsFlexible G ρ,
      IsInfinitesimallyFlexible G ρ,
      Nontrivial (APClass G),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ
    ] := by
  have hwi : IsWalkIndependent G ρ := lem_zeroSumAPclass hTP
  have htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w :=
    (isTPFramework_def G ρ ▸ hTP).2.1
  tfae_have 1 ↔ 3 := thm_main_flex_iff hconn hwi
  tfae_have 2 ↔ 3 := thm_main_infFlex_iff hconn hwi htri
  tfae_have 4 ↔ 3 := exists_cartesianNAC_iff_nontrivial_APClass hconn hwi
  tfae_finish

/-- For an arbitrary (finite or infinite) connected TP-framework $(G, \rho)$, infinitesimal
flexibility, having at least two angle-preserving classes, and admitting a Cartesian NAC-coloring
are all equivalent. -/
theorem thm_TPframeworks_infFlex_tfae {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hTP : IsTPFramework G ρ) :
    List.TFAE [
      IsInfinitesimallyFlexible G ρ,
      Nontrivial (APClass G),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ
    ] := by
  have hwi : IsWalkIndependent G ρ := lem_zeroSumAPclass hTP
  have htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w :=
    (isTPFramework_def G ρ ▸ hTP).2.1
  tfae_have 1 ↔ 2 := thm_main_infFlex_iff hconn hwi htri
  tfae_have 3 ↔ 2 := exists_cartesianNAC_iff_nontrivial_APClass hconn hwi
  tfae_finish

/-- For an arbitrary (finite or infinite) connected TP-framework $(G, \rho)$, infinitesimal
flexibility implies continuous flexibility. -/
theorem thm_TPframeworks_infFlex_implies_flex {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hTP : IsTPFramework G ρ)
    (hinf : IsInfinitesimallyFlexible G ρ) :
    IsFlexible G ρ := by
  have hwi : IsWalkIndependent G ρ := lem_zeroSumAPclass hTP
  have htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w :=
    (isTPFramework_def G ρ ▸ hTP).2.1
  exact prop_twoAPclassesImplyFlex hconn hwi ((thm_main_infFlex_iff hconn hwi htri).mp hinf)

/-- Every connected TP-framework with finitely many angle-preserving classes embeds as a
non-trivial subgraph of the Cartesian product of `Nat.card (APClass G)` graphs (in particular,
whenever `2 ≤ Nat.card (APClass G)`). -/
theorem thm_TPframeworks_boxProd {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hTP : IsTPFramework G ρ) [Finite (APClass G)] :
    IsNontrivialSubgraphOfBoxProd G (Nat.card (APClass G)) :=
  isNontrivialSubgraphOfBoxProd_of_walkIndependent hconn (lem_zeroSumAPclass hTP)

end TPFrameworkMain

/-! ### Full Four-Way Equivalence for Braced P-Frameworks -/

section BracedPFrameworkTFAE

variable {V : Type*}

private theorem not_count_eq_one_of_isNAC' {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    (hnac : IsNACColoring G δ) {u : V} {C : G.Walk u u} (hC : C.IsCycle)
    {c : EdgeColor} (h1 : (walkEdgeColors G δ C).count c = 1)
    (h2 : c.flip ∈ walkEdgeColors G δ C) : False := by
  rw [isNACColoring_def] at hnac
  rcases hnac.2 u C hC with hmono | ⟨hr, hb⟩
  · rw [isMonochromaticWalk_def] at hmono
    rcases hmono with ⟨c₀, hc₀⟩
    have hmem : c ∈ walkEdgeColors G δ C := List.count_pos_iff.mp (by omega)
    exact EdgeColor.flip_ne c ((hc₀ _ h2).trans (hc₀ _ hmem).symm)
  · cases c <;> omega

private theorem triRel_eq_color_of_isNAC' {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    (hnac : IsNACColoring G δ) {e₁ e₂ : G.edgeSet} (htri : TriRel G e₁ e₂) :
    δ e₁ = δ e₂ := by
  rw [triRel_def] at htri
  rcases htri with ⟨u, v, w, h3, h1, h2⟩
  rw [isThreeCycle_def] at h3
  let C : G.Walk u u := .cons h3.1 (.cons h3.2.1 (.cons h3.2.2 .nil))
  have hC : C.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨⟨SimpleGraph.Walk.IsPath.nil, by simp [G.ne_of_adj h3.2.2]⟩,
        by simp [G.ne_of_adj h3.2.1, (G.ne_of_adj h3.1).symm]⟩
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact G.ne_of_adj h3.1 ha
        · exact G.ne_of_adj h3.2.2 ha.symm
      · rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact G.ne_of_adj h3.2.2 ha.symm
        · exact G.ne_of_adj h3.2.1 hb
  have hmono : IsMonochromaticWalk G δ C := by
    rw [isNACColoring_def] at hnac
    rcases hnac.2 u C hC with h | ⟨hr, hb⟩
    · exact h
    · have hsum : ∀ L : List EdgeColor, L.count .red + L.count .blue = L.length := fun L ↦ by
        induction L with
        | nil => rfl
        | cons a _ ih =>
          cases a <;> simp only [List.count_cons, List.length_cons, beq_self_eq_true, beq_iff_eq,
            reduceCtorEq, ↓reduceIte] <;> omega
      have hlen := hsum (walkEdgeColors G δ C)
      have hlenC : C.length = 3 := rfl
      rw [walkEdgeColors_length, hlenC] at hlen; omega
  rw [isMonochromaticWalk_def] at hmono
  rcases hmono with ⟨c, hc⟩
  have he : ∀ e : G.edgeSet, (e.1 = s(u, v) ∨ e.1 = s(v, w) ∨ e.1 = s(w, u)) → δ e = c := by
    intro e h; rcases h with h | h | h
    · rw [show e = ⟨s(u, v), G.mem_edgeSet.mpr h3.1⟩ from Subtype.ext h]; exact hc _ (by simp [C])
    · rw [show e = ⟨s(v, w), G.mem_edgeSet.mpr h3.2.1⟩ from Subtype.ext h]
      exact hc _ (by simp [C])
    · rw [show e = ⟨s(w, u), G.mem_edgeSet.mpr h3.2.2⟩ from Subtype.ext h]
      exact hc _ (by simp [C])
  exact (he e₁ h1).trans (he e₂ h2).symm

private theorem parRel_eq_color_of_isCartesianNAC' {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    (hcart : IsCartesianNACColoring G δ) {e₁ e₂ : G.edgeSet} (hpar : ParRel G e₁ e₂) :
    δ e₁ = δ e₂ := by
  rw [isCartesianNACColoring_def] at hcart
  rw [parRel_def] at hpar
  rcases hpar with ⟨u, v, w, z, h4, he₁, he₂⟩
  rw [isFourCycle_def] at h4
  rcases h4 with ⟨huw, hvz, huv, hvw, hwz, hzu⟩
  let C : G.Walk u u := .cons huv (.cons hvw (.cons hwz (.cons hzu .nil)))
  have hC : C.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff,
        SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨⟨⟨SimpleGraph.Walk.IsPath.nil, by simp [G.ne_of_adj hzu]⟩,
        by simp [G.ne_of_adj hwz, huw.symm]⟩,
        by simp [G.ne_of_adj hvw, hvz, (G.ne_of_adj huv).symm]⟩
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact G.ne_of_adj huv h1
        · exact huw h1
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huw h1
        · exact G.ne_of_adj hvw h2
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact G.ne_of_adj huv h2.symm
        · exact hvz h2
  let c₁ := δ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  let c₂ := δ ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩
  let c₃ := δ ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩
  let c₄ := δ ⟨s(z, u), G.mem_edgeSet.mpr hzu⟩
  have h13 : c₁ = c₃ := by
    by_contra hne
    have hcols : walkEdgeColors G δ C = [c₁, c₂, c₃, c₄] := by simp [C, c₁, c₂, c₃, c₄]
    have hadj : ∀ {a b : V} (hab : G.Adj a b) (c : EdgeColor),
        δ ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ = c → (colorSubgraph G δ c).Adj a b :=
      fun hab _ hc ↦ (colorSubgraph_adj G δ _).mpr ⟨hab, hc⟩
    cases hc₁ : c₁ <;> cases hc₂ : c₂ <;> cases hc₃ : c₃ <;> cases hc₄ : c₄
    all_goals try exact hne (hc₁.trans hc₃.symm)
    · exact not_count_eq_one_of_isNAC' hcart.1 hC (c := .blue)
        (by rw [hcols, hc₁, hc₂, hc₃, hc₄]; rfl) (by rw [hcols, hc₁]; simp)
    · exact hcart.2 u w huw
        ⟨(hadj huv .red hc₁).reachable.trans (hadj hvw .red hc₂).reachable,
         (hadj hzu .blue hc₄).symm.reachable.trans (hadj hwz .blue hc₃).symm.reachable⟩
    · exact hcart.2 v z hvz
        ⟨(hadj huv .red hc₁).symm.reachable.trans (hadj hzu .red hc₄).symm.reachable,
         (hadj hvw .blue hc₂).reachable.trans (hadj hwz .blue hc₃).reachable⟩
    · exact not_count_eq_one_of_isNAC' hcart.1 hC (c := .red)
        (by rw [hcols, hc₁, hc₂, hc₃, hc₄]; rfl) (by rw [hcols, hc₃]; simp)
    · exact not_count_eq_one_of_isNAC' hcart.1 hC (c := .blue)
        (by rw [hcols, hc₁, hc₂, hc₃, hc₄]; rfl) (by rw [hcols, hc₃]; simp)
    · exact hcart.2 v z hvz
        ⟨(hadj hvw .red hc₂).reachable.trans (hadj hwz .red hc₃).reachable,
         (hadj huv .blue hc₁).symm.reachable.trans (hadj hzu .blue hc₄).symm.reachable⟩
    · exact hcart.2 u w huw
        ⟨(hadj hzu .red hc₄).symm.reachable.trans (hadj hwz .red hc₃).symm.reachable,
         (hadj huv .blue hc₁).reachable.trans (hadj hvw .blue hc₂).reachable⟩
    · exact not_count_eq_one_of_isNAC' hcart.1 hC (c := .red)
        (by rw [hcols, hc₁, hc₂, hc₃, hc₄]; rfl) (by rw [hcols, hc₁]; simp)
  exact (congrArg δ (Subtype.ext he₁)).trans (h13.trans (congrArg δ (Subtype.ext he₂)).symm)

private theorem apRel_eq_color_of_isCartesianNAC {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    (hcart : IsCartesianNACColoring G δ) {e₁ e₂ : G.edgeSet} (hap : APRel G e₁ e₂) :
    δ e₁ = δ e₂ :=
  APRel.le_of_equiv (R := fun a b : G.edgeSet ↦ δ a = δ b)
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
    (fun _ _ ht ↦ triRel_eq_color_of_isNAC' (isCartesianNACColoring_def G δ ▸ hcart).1 ht)
    (fun _ _ hp ↦ parRel_eq_color_of_isCartesianNAC' hcart hp) hap

private theorem walkClassSum_map_deleteEdges_zero {G : SimpleGraph V}
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G) {u v : V}
    (W : (G.deleteEdges (apClassEdges G r)).Walk u v) :
    walkClassSum G ρ r (W.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le (apClassEdges G r)))) =
      0 := by
  induction W with
  | nil => simp
  | @cons a b c hab _ ih =>
    have hab' := SimpleGraph.deleteEdges_adj.mp hab
    have hne : apClassOfAdj G hab'.1 ≠ r := fun heq ↦
      hab'.2 (mem_apClassEdges_iff.mpr ⟨hab'.1, heq⟩)
    rw [SimpleGraph.Walk.map_cons, walkClassSum_cons_of_ne G ρ hab'.1 hne, ih]

private theorem apClass_separates_vertices_of_zeroSum {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective ρ)
    (hzero : HasZeroAPWalkSum G ρ) {u v : V} (huv : u ≠ v) :
    ∃ r : APClass G, ¬(G.deleteEdges (apClassEdges G r)).Reachable u v := by
  obtain ⟨W⟩ := hconn u v
  have hsum : ∑ r ∈ walkAPClasses G W, walkClassSum G ρ r W = ρ v - ρ u :=
    sum_walkClassSum_eq_sub G ρ W (Finset.Subset.refl _)
  have hne_diff : ρ v - ρ u ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (hinj h).symm)
  have hex : ∃ r ∈ walkAPClasses G W, walkClassSum G ρ r W ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_diff (hsum.symm.trans (Finset.sum_eq_zero hall))
  rcases hex with ⟨r, _, hr_ne⟩
  refine ⟨r, fun hreach ↦ ?_⟩
  obtain ⟨Wdel⟩ := hreach.symm
  have hclosed := (hasZeroAPWalkSum_def G ρ ▸ hzero) r u
    (W.append (Wdel.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le (apClassEdges G r)))))
  rw [walkClassSum_append, walkClassSum_map_deleteEdges_zero ρ r Wdel, add_zero] at hclosed
  exact hr_ne hclosed

private theorem apClass_separates_endpoints_of_zeroSum {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective ρ)
    (hzero : HasZeroAPWalkSum G ρ) {u v : V} (huv : G.Adj u v) :
    ¬(G.deleteEdges (apClassEdges G (apClassOfAdj G huv))).Reachable u v := by
  intro hreach
  obtain ⟨Wdel⟩ := hreach.symm
  let r := apClassOfAdj G huv
  have hclosed := (hasZeroAPWalkSum_def G ρ ▸ hzero) r u
    (.cons huv (Wdel.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le (apClassEdges G r)))))
  rw [walkClassSum_cons_of_eq G ρ huv rfl, walkClassSum_map_deleteEdges_zero ρ r Wdel,
    add_zero] at hclosed
  exact G.ne_of_adj huv (hinj (sub_eq_zero.mp hclosed).symm)

private theorem exists_split_of_mem_walkEdgeColors {G : SimpleGraph V}
    {δ : G.edgeSet → EdgeColor} {x y : V} (W : G.Walk x y) {c : EdgeColor}
    (hc : c ∈ walkEdgeColors G δ W) :
    ∃ (a b : V) (hab : G.Adj a b) (P : G.Walk x a) (Q : G.Walk b y),
      δ ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ = c ∧
      walkEdgeColors G δ W = walkEdgeColors G δ P ++ [c] ++ walkEdgeColors G δ Q := by
  induction W with
  | nil => simp at hc
  | @cons u v w huv W' ih =>
    rw [walkEdgeColors_cons, List.mem_cons] at hc
    rcases hc with hEq | hmem
    · exact ⟨u, v, huv, .nil, W', hEq.symm, by simp [hEq]⟩
    · rcases ih hmem with ⟨a, b, hab, P, Q, hcol, heq⟩
      exact ⟨a, b, hab, .cons huv P, Q, hcol, by simp [heq]⟩

private theorem mem_walkEdgeColors_of_not_reachable_deleteEdges {G : SimpleGraph V}
    {δ : G.edgeSet → EdgeColor} {r : APClass G} {c : EdgeColor}
    (hcol : ∀ e : G.edgeSet, apClassOf G e = r → δ e = c) {x y : V} (W : G.Walk x y)
    (hnot : ¬(G.deleteEdges (apClassEdges G r)).Reachable x y) :
    c ∈ walkEdgeColors G δ W := by
  induction W with
  | nil => exact (hnot (.refl _)).elim
  | @cons a b d hab _ ih =>
    by_cases hr : apClassOfAdj G hab = r
    · rw [walkEdgeColors_cons, List.mem_cons]
      exact Or.inl (hcol ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ (apClassOfAdj_def G hab ▸ hr)).symm
    · have hadj : (G.deleteEdges (apClassEdges G r)).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hab, fun hmem ↦ ?_⟩
        rcases mem_apClassEdges_iff.mp hmem with ⟨_, hr'⟩
        exact hr hr'
      rw [walkEdgeColors_cons, List.mem_cons]
      exact Or.inr (ih fun hreach ↦ hnot (hadj.reachable.trans hreach))

private theorem isCartesianNAC_of_zeroSum_of_mono {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective ρ)
    (hzero : HasZeroAPWalkSum G ρ) {δ : G.edgeSet → EdgeColor} (hsurj : Function.Surjective δ)
    (hmono : ∀ e₁ e₂ : G.edgeSet, APRel G e₁ e₂ → δ e₁ = δ e₂) :
    IsCartesianNACColoring G δ := by
  rw [isCartesianNACColoring_def, isNACColoring_def]
  refine ⟨⟨hsurj, fun u C _ ↦ ?_⟩, fun u v huv ⟨hred, hblue⟩ ↦ ?_⟩
  · have hcount_ge2 : ∀ c : EdgeColor, c ∈ walkEdgeColors G δ C →
        2 ≤ (walkEdgeColors G δ C).count c := by
      intro c hc
      rcases exists_split_of_mem_walkEdgeColors C hc with ⟨a, b, hab, P, Q, hcol, hsplit⟩
      have hcol_r : ∀ e : G.edgeSet, apClassOf G e = apClassOfAdj G hab → δ e = c := by
        intro e he
        exact (hmono e ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
          (apClassOf_eq_iff.mp (he.trans (apClassOfAdj_def G hab)))).trans hcol
      have hnot : ¬(G.deleteEdges (apClassEdges G (apClassOfAdj G hab))).Reachable b a :=
        fun hreach ↦ apClass_separates_endpoints_of_zeroSum hinj hzero hab hreach.symm
      have hcQP : c ∈ walkEdgeColors G δ (Q.append P) :=
        mem_walkEdgeColors_of_not_reachable_deleteEdges hcol_r (Q.append P) hnot
      have hpos : 0 < (walkEdgeColors G δ (Q.append P)).count c := List.count_pos_iff.mpr hcQP
      rw [walkEdgeColors_append, List.count_append] at hpos
      rw [hsplit, List.count_append, List.count_append, List.count_singleton_self]
      omega
    by_cases hr : .red ∈ walkEdgeColors G δ C
    · by_cases hb : .blue ∈ walkEdgeColors G δ C
      · exact Or.inr ⟨hcount_ge2 .red hr, hcount_ge2 .blue hb⟩
      · exact Or.inl (isMonochromaticWalk_def G δ C ▸
          ⟨.red, fun x hx ↦ (EdgeColor.eq_or_eq x).resolve_right fun h ↦ hb (h ▸ hx)⟩)
    · exact Or.inl (isMonochromaticWalk_def G δ C ▸
        ⟨.blue, fun x hx ↦ (EdgeColor.eq_or_eq x).resolve_left fun h ↦ hr (h ▸ hx)⟩)
  · rcases apClass_separates_vertices_of_zeroSum hconn hinj hzero huv with ⟨r, hnotreach⟩
    obtain ⟨e₀, he₀⟩ := apClassOf_surjective G r
    have hle_flip : colorSubgraph G δ (δ e₀).flip ≤ G.deleteEdges (apClassEdges G r) := by
      intro x y hxy
      rcases (colorSubgraph_adj G δ _).mp hxy with ⟨hGxy, hcolxy⟩
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hGxy, fun hmem ↦ ?_⟩
      rcases mem_apClassEdges_iff.mp hmem with ⟨hG, hcls⟩
      have heq := hmono _ _ (apClassOf_eq_iff.mp ((apClassOfAdj_def G hG ▸ hcls).trans he₀.symm))
      exact EdgeColor.flip_ne (δ e₀) (hcolxy.symm.trans heq)
    have hreach_flip : (colorSubgraph G δ (δ e₀).flip).Reachable u v := by
      cases h : δ e₀
      · simpa [EdgeColor.flip_red] using hblue
      · simpa [EdgeColor.flip_blue] using hred
    exact hnotreach (hreach_flip.mono hle_flip)

/-- Every braced P-framework (finite or infinite) admits a Cartesian NAC-coloring if and only if
$G$ has at least two angle-preserving classes. -/
theorem cor_Pframeworks_cartNAC_iff {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hbp : IsBracedPFramework G G' ρ) :
    (∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ) ↔ Nontrivial (APClass G) := by
  constructor
  · rintro ⟨δ, hcart⟩
    have hsurj : Function.Surjective δ :=
      (isNACColoring_def G δ ▸ (isCartesianNACColoring_def G δ ▸ hcart).1).1
    obtain ⟨e₁, he₁⟩ := hsurj .red
    obtain ⟨e₂, he₂⟩ := hsurj .blue
    refine ⟨⟨apClassOf G e₁, apClassOf G e₂, fun heq ↦ ?_⟩⟩
    have h12 := apRel_eq_color_of_isCartesianNAC hcart (apClassOf_eq_iff.mp heq)
    rw [he₁, he₂] at h12
    exact EdgeColor.noConfusion h12
  · rintro ⟨⟨r₀, r₁, hrne⟩⟩
    let δ : G.edgeSet → EdgeColor :=
      fun e ↦ @ite _ (apClassOf G e = r₀) (Classical.propDecidable _) .red .blue
    have hsurj : Function.Surjective δ := by
      intro c; cases c
      · obtain ⟨e₀, he₀⟩ := apClassOf_surjective G r₀
        exact ⟨e₀, by simp [δ, he₀]⟩
      · obtain ⟨e₁, he₁⟩ := apClassOf_surjective G r₁
        exact ⟨e₁, by simp [δ, he₁, hrne.symm]⟩
    refine ⟨δ, isCartesianNAC_of_zeroSum_of_mono hbp.connected hbp.injective
      (lem_zeroSumPframework_zeroSum hbp) hsurj fun e₁ e₂ hap ↦ ?_⟩
    have heq : apClassOf G e₁ = apClassOf G e₂ := apClassOf_eq_iff.mpr hap
    dsimp only [δ]
    by_cases h : apClassOf G e₁ = r₀ <;> simp [h, ← heq]

/-- Full four-way equivalence for a finite braced P-framework $(G, G', \rho)$: continuous
flexibility, infinitesimal flexibility, having at least two angle-preserving classes, and
admitting a Cartesian NAC-coloring are all equivalent. -/
theorem cor_Pframeworks_tfae [Finite V] {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hbp : IsBracedPFramework G G' ρ) :
    List.TFAE [
      IsFlexible G ρ,
      IsInfinitesimallyFlexible G ρ,
      Nontrivial (APClass G),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ
    ] := by
  tfae_have 1 ↔ 3 := cor_Pframeworks_flex_iff hbp
  tfae_have 2 ↔ 3 := cor_Pframeworks_infFlex_iff hbp
  tfae_have 4 ↔ 3 := cor_Pframeworks_cartNAC_iff hbp
  tfae_finish

/-- Three-way equivalence for an arbitrary (finite or infinite) braced P-framework
$(G, G', \rho)$: infinitesimal flexibility, having at least two angle-preserving classes, and
admitting a Cartesian NAC-coloring are all equivalent. -/
theorem cor_Pframeworks_infFlex_tfae {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hbp : IsBracedPFramework G G' ρ) :
    List.TFAE [
      IsInfinitesimallyFlexible G ρ,
      Nontrivial (APClass G),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ
    ] := by
  tfae_have 1 ↔ 2 := cor_Pframeworks_infFlex_iff hbp
  tfae_have 3 ↔ 2 := cor_Pframeworks_cartNAC_iff hbp
  tfae_finish

end BracedPFrameworkTFAE

/-! ### $\mathcal{C}_n$-Symmetric NAC-Colorings -/

section CnSymmetricNACDefs

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- A NAC-coloring $\delta$ of a $\mathcal{C}_n$-symmetric graph $G$ is $\mathcal{C}_n$-symmetric
if $\delta(\omega e) = \delta(e)$ for every edge $e \in E_G$ and no edge of $G$ connects two
distinct partially invariant connected components of $G_{\mathrm{red}}^\delta$ or of
$G_{\mathrm{blue}}^\delta$. -/
@[nolint defsWithUnderscore]
def IsCnSymmetricNACColoring (sym : CnSymmetry G n) (δ : G.edgeSet → EdgeColor) : Prop :=
  IsNACColoring G δ ∧
    (∀ e : G.edgeSet, δ (sym.actEdge e) = δ e) ∧
    ∀ c : EdgeColor, ∀ C₁ C₂ : (colorSubgraph G δ c).ConnectedComponent,
      C₁ ≠ C₂ → IsPartiallyInvariantSet sym C₁.supp → IsPartiallyInvariantSet sym C₂.supp →
      ∀ v₁ ∈ C₁.supp, ∀ v₂ ∈ C₂.supp, ¬G.Adj v₁ v₂

theorem isCnSymmetricNACColoring_def (sym : CnSymmetry G n) (δ : G.edgeSet → EdgeColor) :
    IsCnSymmetricNACColoring sym δ =
      (IsNACColoring G δ ∧
        (∀ e : G.edgeSet, δ (sym.actEdge e) = δ e) ∧
        ∀ c : EdgeColor, ∀ C₁ C₂ : (colorSubgraph G δ c).ConnectedComponent,
          C₁ ≠ C₂ → IsPartiallyInvariantSet sym C₁.supp → IsPartiallyInvariantSet sym C₂.supp →
          ∀ v₁ ∈ C₁.supp, ∀ v₂ ∈ C₂.supp, ¬G.Adj v₁ v₂) := by rfl

/-- A $\mathcal{C}_n$-symmetric NAC-coloring that is simultaneously a Cartesian NAC-coloring. -/
@[nolint defsWithUnderscore]
def IsCartesianCnSymmetricNACColoring (sym : CnSymmetry G n) (δ : G.edgeSet → EdgeColor) : Prop :=
  IsCartesianNACColoring G δ ∧ IsCnSymmetricNACColoring sym δ

theorem isCartesianCnSymmetricNACColoring_def (sym : CnSymmetry G n) (δ : G.edgeSet → EdgeColor) :
    IsCartesianCnSymmetricNACColoring sym δ =
      (IsCartesianNACColoring G δ ∧ IsCnSymmetricNACColoring sym δ) := by rfl

end CnSymmetricNACDefs

/-! ### Monochromatic $\mathcal{C}_n$-AP-Classes Characterize Cartesian Symmetric NAC-Colorings -/

section CnMonochromaticAPClasses

private theorem cos_ne_one_of_pos_of_lt_two_pi {θ : ℝ} (hpos : 0 < θ) (hlt : θ < 2 * Real.pi) :
    Real.cos θ ≠ 1 := by
  by_cases hle : θ ≤ Real.pi
  · have hlt_cos : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos.le, hle⟩ hpos
    rw [Real.cos_zero] at hlt_cos
    exact hlt_cos.ne
  · push Not at hle
    have hpos' : 0 < 2 * Real.pi - θ := by linarith
    have hle' : 2 * Real.pi - θ ≤ Real.pi := by linarith
    have hlt_cos : Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos'.le, hle'⟩ hpos'
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt_cos
    exact hlt_cos.ne

private noncomputable def colorFlexParam {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (sym : CnSymmetry G n) (δ : G.edgeSet → EdgeColor) (c : EdgeColor) (t : ℝ) :
    CnAPClass sym → ℝ :=
  fun cls ↦ if δ (cnAPClassOf_surjective sym cls).choose = c then t else 0

private theorem cnCenteredMultiParamFlex_color_walk_sub {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (sym : CnSymmetry G n) (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hwi : IsWalkIndependent G ρ) (u₀ : V) {δ : G.edgeSet → EdgeColor}
    (hmono : ∀ e₁ e₂ : G.edgeSet, CnAPRel sym e₁ e₂ → δ e₁ = δ e₂)
    (c : EdgeColor) (t : ℝ) {x y : V} (W : (colorSubgraph G δ c).Walk x y) :
    cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) y -
        cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) x =
      rot2D t (ρ y - ρ x) := by
  have hcc : ∀ e : G.edgeSet,
      δ (cnAPClassOf_surjective sym (cnAPClassOf sym e)).choose = δ e := fun e ↦
    hmono _ e (cnAPClassOf_eq_iff.mp (cnAPClassOf_surjective sym (cnAPClassOf sym e)).choose_spec)
  induction W with
  | nil => simp
  | @cons a b d hab W' ih =>
    rcases (colorSubgraph_adj G δ c).mp hab with ⟨hGab, hcol⟩
    have hstep : cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) b -
        cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) a =
        rot2D t (ρ b - ρ a) := by
      rw [cnCenteredMultiParamFlex_sub_of_adj sym hconn hwi u₀ (colorFlexParam sym δ c t) hGab]
      have hc_eq : δ (cnAPClassOf_surjective sym (cnAPClassOfAdj sym hGab)).choose = c := by
        rw [cnAPClassOfAdj_def, hcc, hcol]
      simp [colorFlexParam, hc_eq]
    have hdecomp : cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) d -
        cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) a =
        (cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) d -
          cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) b) +
        (cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) b -
          cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) a) := by abel
    rw [hdecomp, ih, hstep, ← map_add, show (ρ d - ρ b) + (ρ b - ρ a) = ρ d - ρ a by abel]

private theorem cnCenteredMultiParamFlex_eq_rot2D_of_partiallyInvariant {V : Type*}
    {G : SimpleGraph V} {n : ℕ} (sym : CnSymmetry G n) (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hρ_sym : IsCnSymmetricFramework sym ρ)
    (hwi : IsWalkIndependent G ρ) (u₀ : V) {δ : G.edgeSet → EdgeColor}
    (hmono : ∀ e₁ e₂ : G.edgeSet, CnAPRel sym e₁ e₂ → δ e₁ = δ e₂)
    (c : EdgeColor) (t : ℝ) {C : (colorSubgraph G δ c).ConnectedComponent}
    (hpi : IsPartiallyInvariantSet sym C.supp) {v : V} (hv : v ∈ C.supp) :
    cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) v = rot2D t (ρ v) := by
  rcases (isPartiallyInvariantSet_def sym C.supp ▸ hpi) with ⟨k, hk_pos, hk_lt, himg⟩
  have hvk_mem : (sym.ω : V → V)^[k] v ∈ C.supp := by
    rw [← himg]
    exact ⟨v, hv, rfl⟩
  have hreach : (colorSubgraph G δ c).Reachable v ((sym.ω : V → V)^[k] v) := by
    have hC1 : (colorSubgraph G δ c).connectedComponentMk v = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv
    have hC2 : (colorSubgraph G δ c).connectedComponentMk ((sym.ω : V → V)^[k] v) = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hvk_mem
    exact SimpleGraph.ConnectedComponent.eq.mp (hC1.trans hC2.symm)
  obtain ⟨W⟩ := hreach
  have hwalk := cnCenteredMultiParamFlex_color_walk_sub sym hconn hwi u₀ hmono c t W
  have hsym_tilde : IsCnSymmetricFramework sym
      (cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t)) :=
    cnCenteredMultiParamFlex_isCnSymmetric sym hconn hρ_sym hwi u₀ (colorFlexParam sym δ c t)
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hwalk' : rot2D θ (cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) v) -
      cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) v =
      rot2D θ (rot2D t (ρ v)) - rot2D t (ρ v) := by
    rw [hsym_tilde.iter k v, hρ_sym.iter k v] at hwalk
    calc rot2D θ (cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) v) -
          cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c t) v
        = rot2D t (rot2D θ (ρ v) - ρ v) := hwalk
      _ = rot2D t (rot2D θ (ρ v)) - rot2D t (ρ v) := map_sub (rot2D t) _ _
      _ = rot2D θ (rot2D t (ρ v)) - rot2D t (ρ v) := by rw [rot2D_comm t θ (ρ v)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sym.n_pos
  have hθ_pos : 0 < θ := by
    have hk_pos' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    exact div_pos (mul_pos h2pi hk_pos') hn_pos
  have hθ_lt : θ < 2 * Real.pi := by
    have hk_lt' : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_lt
    have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    rw [show θ = 2 * Real.pi * (k : ℝ) / (n : ℝ) from rfl, div_lt_iff₀ hn_pos]
    exact mul_lt_mul_of_pos_left hk_lt' h2pi
  exact rot2D_sub_id_injective (cos_ne_one_of_pos_of_lt_two_pi hθ_pos hθ_lt) hwalk'

/-- For a $\mathcal{C}_n$-symmetric walk-independent connected framework $(G, \rho)$ (finite or
infinite), an edge coloring $\delta : E_G \to \{\mathrm{red}, \mathrm{blue}\}$ is a Cartesian
$\mathcal{C}_n$-symmetric NAC-coloring if and only if $\delta$ is surjective and every
$\mathcal{C}_n$-AP-class of $G$ is monochromatic under $\delta$. -/
theorem lem_CnMonochromaticAPclassIffCartesian {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (sym : CnSymmetry G n) (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hρ_sym : IsCnSymmetricFramework sym ρ) (hwi : IsWalkIndependent G ρ)
    (δ : G.edgeSet → EdgeColor) :
    IsCartesianCnSymmetricNACColoring sym δ ↔
      Function.Surjective δ ∧ ∀ e₁ e₂ : G.edgeSet, CnAPRel sym e₁ e₂ → δ e₁ = δ e₂ := by
  constructor
  · intro h
    rw [isCartesianCnSymmetricNACColoring_def, isCnSymmetricNACColoring_def] at h
    rcases h with ⟨hcart, hnac, hinv, _⟩
    have hsurj : Function.Surjective δ := (isNACColoring_def G δ ▸ hnac).1
    have hap : ∀ e₁ e₂ : G.edgeSet, APRel G e₁ e₂ → δ e₁ = δ e₂ :=
      (lem_monochromaticAPclassIffCartesian hconn hwi hsurj).mp hcart
    refine ⟨hsurj, fun e₁ e₂ hrel ↦ ?_⟩
    exact CnAPRel.le_of_equiv (R := fun a b : G.edgeSet ↦ δ a = δ b)
      ⟨fun _ ↦ rfl, fun h' ↦ h'.symm, fun h1 h2 ↦ h1.trans h2⟩
      (fun _ _ ht ↦ hap _ _ (APRel.of_tri ht))
      (fun _ _ hp ↦ hap _ _ (APRel.of_par hp))
      (fun e ↦ (hinv e).symm) hrel
  · rintro ⟨hsurj, hmono⟩
    have hcart : IsCartesianNACColoring G δ :=
      (lem_monochromaticAPclassIffCartesian hconn hwi hsurj).mpr
        (fun _ _ hap ↦ hmono _ _ (CnAPRel.of_ap hap))
    rw [isCartesianCnSymmetricNACColoring_def, isCnSymmetricNACColoring_def]
    refine ⟨hcart, (isCartesianNACColoring_def G δ ▸ hcart).1, ?_, ?_⟩
    · intro e
      have h1 : sym.actEdgeIter 1 e = sym.actEdge e := by
        rw [sym.actEdgeIter_succ 0 e, sym.actEdgeIter_zero]
      exact hmono (sym.actEdge e) e (h1 ▸ CnAPRel.of_actEdgeIter 1 e)
    · intro c C₁ C₂ hCne hpi₁ hpi₂ v₁ hv₁ v₂ hv₂ hadj
      obtain ⟨u₀⟩ := hconn.nonempty
      have hv1_eq := cnCenteredMultiParamFlex_eq_rot2D_of_partiallyInvariant
        sym hconn hρ_sym hwi u₀ hmono c Real.pi hpi₁ hv₁
      have hv2_eq := cnCenteredMultiParamFlex_eq_rot2D_of_partiallyInvariant
        sym hconn hρ_sym hwi u₀ hmono c Real.pi hpi₂ hv₂
      have hdiff_rot : cnCenteredMultiParamFlex sym ρ hconn u₀
            (colorFlexParam sym δ c Real.pi) v₂ -
          cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c Real.pi) v₁ =
          rot2D Real.pi (ρ v₂ - ρ v₁) := by
        rw [hv2_eq, hv1_eq, ← map_sub]
      have hcol_ne : δ ⟨s(v₁, v₂), G.mem_edgeSet.mpr hadj⟩ ≠ c := by
        intro hcol_eq
        have hadj_c : (colorSubgraph G δ c).Adj v₁ v₂ :=
          (colorSubgraph_adj G δ c).mpr ⟨hadj, hcol_eq⟩
        have hC1 : (colorSubgraph G δ c).connectedComponentMk v₁ = C₁ :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv₁
        have hC2 : (colorSubgraph G δ c).connectedComponentMk v₂ = C₂ :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv₂
        exact hCne (hC1.symm.trans
          ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj_c).trans hC2))
      have hcc : δ (cnAPClassOf_surjective sym (cnAPClassOfAdj sym hadj)).choose =
          δ ⟨s(v₁, v₂), G.mem_edgeSet.mpr hadj⟩ := by
        rw [cnAPClassOfAdj_def]
        exact hmono _ _
          (cnAPClassOf_eq_iff.mp (cnAPClassOf_surjective sym _).choose_spec)
      have hdiff_const : cnCenteredMultiParamFlex sym ρ hconn u₀
            (colorFlexParam sym δ c Real.pi) v₂ -
          cnCenteredMultiParamFlex sym ρ hconn u₀ (colorFlexParam sym δ c Real.pi) v₁ =
          ρ v₂ - ρ v₁ := by
        rw [cnCenteredMultiParamFlex_sub_of_adj sym hconn hwi u₀ _ hadj]
        simp [colorFlexParam, hcc, hcol_ne]
      have hfix : rot2D Real.pi (ρ v₂ - ρ v₁) - (ρ v₂ - ρ v₁) = rot2D Real.pi 0 - 0 := by
        rw [← hdiff_rot, hdiff_const, sub_self, map_zero, sub_self]
      have hcos_ne : Real.cos Real.pi ≠ 1 := by
        rw [Real.cos_pi]; norm_num
      have hρ_eq : ρ v₂ = ρ v₁ := sub_eq_zero.mp (rot2D_sub_id_injective hcos_ne hfix)
      have hinj : Function.Injective ρ :=
        (isParallelogramPlacement_def G ρ ▸ (isWalkIndependent_def G ρ ▸ hwi).1).1
      exact G.ne_of_adj hadj (hinj hρ_eq).symm

/-- A $\mathcal{C}_n$-symmetric walk-independent connected framework admits a Cartesian
$\mathcal{C}_n$-symmetric NAC-coloring if and only if $G$ has at least two
$\mathcal{C}_n$-AP-classes. -/
theorem exists_cartesianCnSymmetricNAC_iff_nontrivial_CnAPClass {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (sym : CnSymmetry G n) (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hρ_sym : IsCnSymmetricFramework sym ρ) (hwi : IsWalkIndependent G ρ) :
    (∃ δ : G.edgeSet → EdgeColor, IsCartesianCnSymmetricNACColoring sym δ) ↔
      Nontrivial (CnAPClass sym) := by
  constructor
  · rintro ⟨δ, hcart⟩
    rcases (lem_CnMonochromaticAPclassIffCartesian sym hconn hρ_sym hwi δ).mp hcart with
      ⟨hsurj, hmono⟩
    obtain ⟨e₁, he₁⟩ := hsurj .red
    obtain ⟨e₂, he₂⟩ := hsurj .blue
    refine ⟨⟨cnAPClassOf sym e₁, cnAPClassOf sym e₂, fun heq ↦ ?_⟩⟩
    have h12 := hmono e₁ e₂ (cnAPClassOf_eq_iff.mp heq)
    rw [he₁, he₂] at h12
    exact EdgeColor.noConfusion h12
  · rintro ⟨⟨c₀, c₁, hcne⟩⟩
    let δ : G.edgeSet → EdgeColor :=
      fun e ↦ @ite _ (cnAPClassOf sym e = c₀) (Classical.propDecidable _) .red .blue
    have hsurj : Function.Surjective δ := by
      intro c; cases c
      · obtain ⟨e₀, he₀⟩ := cnAPClassOf_surjective sym c₀
        exact ⟨e₀, by simp [δ, he₀]⟩
      · obtain ⟨e₁, he₁⟩ := cnAPClassOf_surjective sym c₁
        exact ⟨e₁, by simp [δ, he₁, hcne.symm]⟩
    refine ⟨δ, (lem_CnMonochromaticAPclassIffCartesian sym hconn hρ_sym hwi δ).mpr
      ⟨hsurj, fun e₁ e₂ hrel ↦ ?_⟩⟩
    have heq : cnAPClassOf sym e₁ = cnAPClassOf sym e₂ := cnAPClassOf_eq_iff.mpr hrel
    dsimp only [δ]
    by_cases h : cnAPClassOf sym e₁ = c₀ <;> simp [h, ← heq]

end CnMonochromaticAPClasses

/-! ### Main Characterization for $\mathcal{C}_n$-Symmetric Frameworks -/

section CnTPFrameworkMain

variable {V : Type*}

/-- For a finite $\mathcal{C}_n$-symmetric walk-independent connected framework $(G, \rho)$,
$\mathcal{C}_n$-symmetric continuous flexibility, having at least two $\mathcal{C}_n$-AP-classes,
and admitting a Cartesian $\mathcal{C}_n$-symmetric NAC-coloring are all equivalent. -/
theorem thm_CnTPframeworks [Finite V] {G : SimpleGraph V} {n : ℕ} (sym : CnSymmetry G n)
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hρ_sym : IsCnSymmetricFramework sym ρ) (hwi : IsWalkIndependent G ρ) :
    List.TFAE [
      IsCnSymmetricFlexible sym ρ,
      Nontrivial (CnAPClass sym),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianCnSymmetricNACColoring sym δ
    ] := by
  have hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z →
      IsNonDegenerateParallelogram ρ u v w z :=
    (isParallelogramPlacement_def G ρ ▸ (isWalkIndependent_def G ρ ▸ hwi).1).2
  tfae_have 1 ↔ 2 :=
    ⟨fun hflex ↦ prop_CnFlexImpliesTwoCnAPclasses sym hconn hflex hpar,
     fun hnt ↦ prop_twoCnAPclassesImplyCnFlex sym hconn hρ_sym hwi hnt⟩
  tfae_have 3 ↔ 2 := exists_cartesianCnSymmetricNAC_iff_nontrivial_CnAPClass sym hconn hρ_sym hwi
  tfae_finish

/-- For a finite $\mathcal{C}_n$-symmetric walk-independent connected framework $(G, \rho)$ whose
3-cycles form non-degenerate triangles, $\mathcal{C}_n$-symmetric continuous flexibility,
$\mathcal{C}_n$-symmetric infinitesimal flexibility, having at least two
$\mathcal{C}_n$-AP-classes, and admitting a Cartesian $\mathcal{C}_n$-symmetric NAC-coloring are
all equivalent. -/
theorem thm_CnTPframeworks_with_triangles [Finite V] {G : SimpleGraph V} {n : ℕ}
    (sym : CnSymmetry G n) (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hρ_sym : IsCnSymmetricFramework sym ρ) (hwi : IsWalkIndependent G ρ)
    (htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) :
    List.TFAE [
      IsCnSymmetricFlexible sym ρ,
      IsCnSymmetricInfFlexible sym ρ,
      Nontrivial (CnAPClass sym),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianCnSymmetricNACColoring sym δ
    ] := by
  have hpp : IsParallelogramPlacement G ρ := (isWalkIndependent_def G ρ ▸ hwi).1
  have hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z →
      IsNonDegenerateParallelogram ρ u v w z := (isParallelogramPlacement_def G ρ ▸ hpp).2
  tfae_have 1 ↔ 3 :=
    ⟨fun hflex ↦ prop_CnFlexImpliesTwoCnAPclasses sym hconn hflex hpar,
     fun hnt ↦ prop_twoCnAPclassesImplyCnFlex sym hconn hρ_sym hwi hnt⟩
  tfae_have 2 ↔ 3 :=
    ⟨fun hinf ↦
        prop_CnInfFlexImpliesTwoCnAPclasses sym hconn hpp.isPlacement hρ_sym hinf hpar htri,
     fun hnt ↦ prop_twoCnAPclassesImplyCnInfFlex sym hconn hρ_sym hwi hnt⟩
  tfae_have 4 ↔ 3 := exists_cartesianCnSymmetricNAC_iff_nontrivial_CnAPClass sym hconn hρ_sym hwi
  tfae_finish

/-- For an arbitrary (finite or infinite) $\mathcal{C}_n$-symmetric walk-independent connected
framework $(G, \rho)$ whose 3-cycles form non-degenerate triangles, $\mathcal{C}_n$-symmetric
infinitesimal flexibility, having at least two $\mathcal{C}_n$-AP-classes, and admitting a
Cartesian $\mathcal{C}_n$-symmetric NAC-coloring are all equivalent. -/
theorem thm_CnTPframeworks_infFlex_tfae {G : SimpleGraph V} {n : ℕ} (sym : CnSymmetry G n)
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hρ_sym : IsCnSymmetricFramework sym ρ) (hwi : IsWalkIndependent G ρ)
    (htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) :
    List.TFAE [
      IsCnSymmetricInfFlexible sym ρ,
      Nontrivial (CnAPClass sym),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianCnSymmetricNACColoring sym δ
    ] := by
  have hpp : IsParallelogramPlacement G ρ := (isWalkIndependent_def G ρ ▸ hwi).1
  have hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z →
      IsNonDegenerateParallelogram ρ u v w z := (isParallelogramPlacement_def G ρ ▸ hpp).2
  tfae_have 1 ↔ 2 :=
    ⟨fun hinf ↦
        prop_CnInfFlexImpliesTwoCnAPclasses sym hconn hpp.isPlacement hρ_sym hinf hpar htri,
     fun hnt ↦ prop_twoCnAPclassesImplyCnInfFlex sym hconn hρ_sym hwi hnt⟩
  tfae_have 3 ↔ 2 := exists_cartesianCnSymmetricNAC_iff_nontrivial_CnAPClass sym hconn hρ_sym hwi
  tfae_finish

/-- For an arbitrary (finite or infinite) $\mathcal{C}_n$-symmetric walk-independent connected
framework $(G, \rho)$ whose 3-cycles form non-degenerate triangles, $\mathcal{C}_n$-symmetric
infinitesimal flexibility implies $\mathcal{C}_n$-symmetric continuous flexibility. -/
theorem thm_CnTPframeworks_infFlex_implies_flex {G : SimpleGraph V} {n : ℕ} (sym : CnSymmetry G n)
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hρ_sym : IsCnSymmetricFramework sym ρ) (hwi : IsWalkIndependent G ρ)
    (htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w)
    (hinf : IsCnSymmetricInfFlexible sym ρ) :
    IsCnSymmetricFlexible sym ρ := by
  have hpp : IsParallelogramPlacement G ρ := (isWalkIndependent_def G ρ ▸ hwi).1
  have hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z →
      IsNonDegenerateParallelogram ρ u v w z := (isParallelogramPlacement_def G ρ ▸ hpp).2
  exact prop_twoCnAPclassesImplyCnFlex sym hconn hρ_sym hwi
    (prop_CnInfFlexImpliesTwoCnAPclasses sym hconn hpp.isPlacement hρ_sym hinf hpar htri)

/-- Specialization to arbitrary (finite or infinite) $\mathcal{C}_n$-symmetric P-frameworks:
the full 4-way equivalence holds unconditionally without assuming finiteness of `V`. -/
theorem thm_CnPframeworks {G : SimpleGraph V} {n : ℕ} (sym : CnSymmetry G n)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hρ_sym : IsCnSymmetricFramework sym ρ)
    (hp : IsPFramework G ρ) :
    List.TFAE [
      IsCnSymmetricFlexible sym ρ,
      IsCnSymmetricInfFlexible sym ρ,
      Nontrivial (CnAPClass sym),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianCnSymmetricNACColoring sym δ
    ] := by
  have hconn : G.Connected := (isPFramework_def G ρ ▸ hp).1
  have hwi : IsWalkIndependent G ρ := isPFramework_isWalkIndependent hp
  have hpp : IsParallelogramPlacement G ρ := (isPFramework_def G ρ ▸ hp).2.1
  have hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z →
      IsNonDegenerateParallelogram ρ u v w z := (isParallelogramPlacement_def G ρ ▸ hpp).2
  have htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w :=
    fun _ _ _ h3 ↦ (isPFramework_no_threeCycle hp h3).elim
  tfae_have 1 → 3 := fun hflex ↦ by
    by_contra hnot
    have : Subsingleton (CnAPClass sym) := not_nontrivial_iff_subsingleton.mp hnot
    have : Finite (CnAPClass sym) := Finite.of_subsingleton
    have : Finite (APClass G) := finite_apClass_of_finite_cnAPClass sym
    have : Finite V := isPFramework_finite_of_finite_apClass hp
    exact hnot (prop_CnFlexImpliesTwoCnAPclasses sym hconn hflex hpar)
  tfae_have 3 → 1 := prop_twoCnAPclassesImplyCnFlex sym hconn hρ_sym hwi
  tfae_have 2 → 3 := fun hinf ↦
    prop_CnInfFlexImpliesTwoCnAPclasses sym hconn hpp.isPlacement hρ_sym hinf hpar htri
  tfae_have 3 → 2 := prop_twoCnAPclassesImplyCnInfFlex sym hconn hρ_sym hwi
  tfae_have 4 ↔ 3 := exists_cartesianCnSymmetricNAC_iff_nontrivial_CnAPClass sym hconn hρ_sym hwi
  tfae_finish

/-- Specialization to arbitrary (finite or infinite) $\mathcal{C}_n$-symmetric P-frameworks
(infinitesimal flexibility, $\mathcal{C}_n$-AP-classes, and Cartesian $\mathcal{C}_n$-symmetric
NAC-colorings). -/
theorem thm_CnPframeworks_infFlex_tfae {G : SimpleGraph V} {n : ℕ} (sym : CnSymmetry G n)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hρ_sym : IsCnSymmetricFramework sym ρ)
    (hp : IsPFramework G ρ) :
    List.TFAE [
      IsCnSymmetricInfFlexible sym ρ,
      Nontrivial (CnAPClass sym),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianCnSymmetricNACColoring sym δ
    ] :=
  thm_CnTPframeworks_infFlex_tfae sym (isPFramework_def G ρ ▸ hp).1 hρ_sym
    (isPFramework_isWalkIndependent hp) (fun _ _ _ h3 ↦ (isPFramework_no_threeCycle hp h3).elim)

/-- Specialization to finite $\mathcal{C}_n$-symmetric connected TP-frameworks. -/
theorem thm_CnTPframeworks_of_isTPFramework [Finite V] {G : SimpleGraph V} {n : ℕ}
    (sym : CnSymmetry G n) (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hρ_sym : IsCnSymmetricFramework sym ρ) (hTP : IsTPFramework G ρ) :
    List.TFAE [
      IsCnSymmetricFlexible sym ρ,
      IsCnSymmetricInfFlexible sym ρ,
      Nontrivial (CnAPClass sym),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianCnSymmetricNACColoring sym δ
    ] :=
  thm_CnTPframeworks_with_triangles sym hconn hρ_sym (lem_zeroSumAPclass hTP)
    (isTPFramework_def G ρ ▸ hTP).2.1

/-- Specialization to arbitrary (finite or infinite) $\mathcal{C}_n$-symmetric connected
TP-frameworks (infinitesimal flexibility, $\mathcal{C}_n$-AP-classes, and Cartesian
$\mathcal{C}_n$-symmetric NAC-colorings). -/
theorem thm_CnTPframeworks_of_isTPFramework_infFlex_tfae {G : SimpleGraph V} {n : ℕ}
    (sym : CnSymmetry G n) (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hρ_sym : IsCnSymmetricFramework sym ρ) (hTP : IsTPFramework G ρ) :
    List.TFAE [
      IsCnSymmetricInfFlexible sym ρ,
      Nontrivial (CnAPClass sym),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianCnSymmetricNACColoring sym δ
    ] :=
  thm_CnTPframeworks_infFlex_tfae sym hconn hρ_sym (lem_zeroSumAPclass hTP)
    (isTPFramework_def G ρ ▸ hTP).2.1

end CnTPFrameworkMain

end Papers.arxiv_2305_01570
