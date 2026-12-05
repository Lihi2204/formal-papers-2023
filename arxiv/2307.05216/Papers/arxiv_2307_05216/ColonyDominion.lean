module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.SetCover
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Colonies, Dominions, and $\mathrm{NP}$/$\mathrm{coNP}$-Completeness for the Kernel Network

Formalizes colonies, dominions, non-dominions, and strong dominions of simple graphs together with
their decision problems and polynomial-time Karp reductions from Set Cover to Colony and from
Colony to Dominion, establishing unconditional $\mathrm{NP}$-completeness of `colonyLanguage` and
`dominionLanguage` and $\mathrm{coNP}$-completeness of `nonDominionLanguage` under standard Lean
axioms.

## Main declarations

- **Colonies, dominions, and strong dominions**:
  `Papers.arxiv_2307_05216.IsColony`,
  `Papers.arxiv_2307_05216.isColony_iff`,
  `Papers.arxiv_2307_05216.isColony_empty`,
  `Papers.arxiv_2307_05216.IsColony.mono`,
  `Papers.arxiv_2307_05216.disjoint_of_isIndepSet_of_subset_setNeighborSet`,
  `Papers.arxiv_2307_05216.isColony_iff_exists_isIndepDominatingSet_subset_compl`,
  `Papers.arxiv_2307_05216.IsDominion`,
  `Papers.arxiv_2307_05216.IsNonDominion`,
  `Papers.arxiv_2307_05216.isDominion_iff`,
  `Papers.arxiv_2307_05216.IsStrongDominion`,
  `Papers.arxiv_2307_05216.IsStrongNonDominion`,
  `Papers.arxiv_2307_05216.IsStrongDominion.isDominion`,
  `Papers.arxiv_2307_05216.isStrongDominion_iff_isDominion_of_isVertexCover`,
  `Papers.arxiv_2307_05216.dominionGadgetGraph`,
  `Papers.arxiv_2307_05216.dominionGadgetSet`,
  `Papers.arxiv_2307_05216.isDominion_dominionGadget_iff`.
- **$\mathrm{coNP}$-hardness and $\mathrm{coNP}$-completeness API**:
  `Papers.arxiv_2307_05216.IsCoNPHard`,
  `Papers.arxiv_2307_05216.IsCoNPComplete`,
  `Papers.arxiv_2307_05216.isCoNPHard_iff_compl_isNPHard`,
  `Papers.arxiv_2307_05216.isCoNPComplete_iff_compl_isNPComplete`,
  `Papers.arxiv_2307_05216.IsCoNPHard.of_reducible`,
  `Papers.arxiv_2307_05216.IsCoNPComplete.of_reducible`.
- **Graph-subset decision encodings and languages**:
  `Papers.arxiv_2307_05216.GraphSubsetInstance`,
  `Papers.arxiv_2307_05216.subsetBits`,
  `Papers.arxiv_2307_05216.encodeGraphSubset`,
  `Papers.arxiv_2307_05216.encodeGraphSubset_injective`,
  `Papers.arxiv_2307_05216.colonyLanguage`,
  `Papers.arxiv_2307_05216.dominionLanguage`,
  `Papers.arxiv_2307_05216.nonDominionLanguage`.
- **Reductions and $\mathrm{NP}$/$\mathrm{coNP}$-completeness**:
  `Papers.arxiv_2307_05216.colonyLanguage_inNP`,
  `Papers.arxiv_2307_05216.setCoverToColony`,
  `Papers.arxiv_2307_05216.setCoverToColony_mem_iff`,
  `Papers.arxiv_2307_05216.computableInPolyTime_setCoverToColony`,
  `Papers.arxiv_2307_05216.polyTimeManyOneReducible_setCover_colony`,
  `Papers.arxiv_2307_05216.theorem_complexity_colony`,
  `Papers.arxiv_2307_05216.dominionLanguage_inNP`,
  `Papers.arxiv_2307_05216.colonyToDominion`,
  `Papers.arxiv_2307_05216.colonyToDominion_mem_iff`,
  `Papers.arxiv_2307_05216.computableInPolyTime_colonyToDominion`,
  `Papers.arxiv_2307_05216.polyTimeManyOneReducible_colony_dominion`,
  `Papers.arxiv_2307_05216.theorem_complexity_dominion`,
  `Papers.arxiv_2307_05216.nonDominionLanguage_isCoNPComplete`.

## Source correspondence

- Maximilien Gadouleau and David C. Kutner, *"Words fixing the kernel network and maximum
  independent sets in graphs"*, `arXiv:2307.05216v1`:
  - Section 3.2 (p. 7): definitions of colony, dominion, and non-dominion, maximal independent set
    characterization of colonies, and complexity overview.
  - Appendix A:
    $\mathrm{NP}$-completeness of Colony via reduction from Set Cover, and
    $\mathrm{NP}$-completeness of Dominion ($\mathrm{coNP}$-completeness of Non-Dominion) via
    reduction from Colony.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_05216

open SimpleGraph Computability

/-! ### Section 1: Colonies, Dominions, and Strong Dominions -/

section ColonyDominion

variable {V : Type*}

/-- A subset `S` of vertices of a simple graph `G` is a **colony** if there exists an independent
set `I` of `G` such that `S ⊆ G.setNeighborSet I`. -/
def IsColony (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ I : Set V, G.IsIndepSet I ∧ S ⊆ G.setNeighborSet I

lemma isColony_def (G : SimpleGraph V) (S : Set V) :
    IsColony G S = (∃ I : Set V, G.IsIndepSet I ∧ S ⊆ G.setNeighborSet I) := rfl

@[simp, grind =]
lemma isColony_iff {G : SimpleGraph V} {S : Set V} :
    IsColony G S ↔ ∃ I : Set V, G.IsIndepSet I ∧ S ⊆ G.setNeighborSet I := Iff.rfl

/-- The empty vertex set is always a colony (colonized by `∅`). -/
theorem isColony_empty (G : SimpleGraph V) : IsColony G ∅ :=
  ⟨∅, Set.pairwise_empty _, Set.empty_subset _⟩

/-- Any subset of a colony is a colony. -/
theorem IsColony.mono {G : SimpleGraph V} {S T : Set V} (h : IsColony G T) (hST : S ⊆ T) :
    IsColony G S :=
  let ⟨I, hI, hT⟩ := h; ⟨I, hI, hST.trans hT⟩

/-- If `I` is an independent set of `G` and `S ⊆ G.setNeighborSet I`, then `I` and `S` are
disjoint. -/
theorem disjoint_of_isIndepSet_of_subset_setNeighborSet {G : SimpleGraph V} {I S : Set V}
    (hI : G.IsIndepSet I) (hS : S ⊆ G.setNeighborSet I) : Disjoint I S := by
  rw [Set.disjoint_left]
  intro v hvI hvS
  obtain ⟨u, huI, hadj⟩ := (G.mem_setNeighborSet I v).mp (hS hvS)
  exact hI huI hvI (G.ne_of_adj hadj) hadj

/-- On a finite graph `G`, a vertex subset `S` is a colony if and only if its complement `Sᶜ`
contains an independent dominating set (maximal independent set) `K` of `G`. -/
theorem isColony_iff_exists_isIndepDominatingSet_subset_compl [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    IsColony G S ↔ ∃ K : Set V, G.IsIndepDominatingSet K ∧ K ⊆ Sᶜ := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro ⟨I, hI, hS⟩
    let ℱ : Finset (Finset V) :=
      Finset.univ.filter fun K : Finset V ↦ I ⊆ (K : Set V) ∧ G.IsIndepSet (K : Set V)
    have hI_mem : I.toFinset ∈ ℱ := by
      simp only [ℱ, Finset.mem_filter, Finset.mem_univ, Set.coe_toFinset, true_and]
      exact ⟨Set.Subset.rfl, hI⟩
    obtain ⟨K, hKℱ, hKmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨I.toFinset, hI_mem⟩
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hKℱ
    rcases hKℱ with ⟨hIK, hKind⟩
    have hKdom : G.IsIndepDominatingSet (K : Set V) := by
      rw [G.isIndepDominatingSet_iff_maximal_isIndepSet]
      refine ⟨hKind, fun T hT hKT u huT ↦ ?_⟩
      by_contra huK
      have hins_ind : G.IsIndepSet (insert u (K : Set V)) :=
        hT.mono (Set.insert_subset huT hKT)
      have hins_mem : insert u K ∈ ℱ := by
        simp only [ℱ, Finset.mem_filter, Finset.mem_univ, Finset.coe_insert, true_and]
        exact ⟨hIK.trans (Set.subset_insert u (K : Set V)), hins_ind⟩
      have hle := hKmax (insert u K) hins_mem
      rw [Finset.card_insert_of_notMem (by simpa using huK)] at hle
      omega
    have hKS : S ⊆ G.setNeighborSet (K : Set V) :=
      hS.trans fun v hv ↦ by
        obtain ⟨u, huI, hadj⟩ := (G.mem_setNeighborSet I v).mp hv
        exact (G.mem_setNeighborSet (K : Set V) v).mpr ⟨u, hIK huI, hadj⟩
    have hdisj := disjoint_of_isIndepSet_of_subset_setNeighborSet hKind hKS
    exact ⟨(K : Set V), hKdom, Disjoint.subset_compl_right hdisj⟩
  · rintro ⟨K, hK, hKS⟩
    refine ⟨K, hK.isIndepSet, fun v hvS ↦ ?_⟩
    have hvK : v ∉ K := fun hvK ↦ hKS hvK hvS
    obtain ⟨u, huK, hadj⟩ := (G.isDominatingSet_iff K).mp hK.isDominatingSet v hvK
    exact (G.mem_setNeighborSet K v).mpr ⟨u, huK, hadj.symm⟩

/-- A subset `W` of vertices of `G` is a **dominion** if there exists a vertex `v ∉ W` such that
`W ∩ N_G(v)` is a colony of the vertex-deleted graph `G - v`. -/
def IsDominion (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ v ∉ W, IsColony (G.deleteVertex v) {u : {x : V // x ≠ v} | u.1 ∈ W ∧ G.Adj v u.1}

lemma isDominion_def (G : SimpleGraph V) (W : Set V) :
    IsDominion G W =
      (∃ v ∉ W, IsColony (G.deleteVertex v) {u : {x : V // x ≠ v} | u.1 ∈ W ∧ G.Adj v u.1}) := rfl

/-- A subset `W` of vertices of `G` is a **non-dominion** if it is not a dominion of `G`. -/
def IsNonDominion (G : SimpleGraph V) (W : Set V) : Prop :=
  ¬ IsDominion G W

lemma isNonDominion_def (G : SimpleGraph V) (W : Set V) :
    IsNonDominion G W = ¬ IsDominion G W := rfl

@[simp, grind =]
lemma isNonDominion_iff {G : SimpleGraph V} {W : Set V} :
    IsNonDominion G W ↔ ¬ IsDominion G W := Iff.rfl

/-- Subtype-free characterization of `IsDominion`: `W` is a dominion of `G` if and only if there
exist a vertex `v ∉ W` and an independent set `I` of `G` with `v ∉ I` such that
`W ∩ G.neighborSet v ⊆ G.setNeighborSet I`. -/
theorem isDominion_iff (G : SimpleGraph V) (W : Set V) :
    IsDominion G W ↔
      ∃ v ∉ W, ∃ I : Set V, v ∉ I ∧ G.IsIndepSet I ∧ W ∩ G.neighborSet v ⊆ G.setNeighborSet I := by
  constructor
  · rintro ⟨v, hvW, I₀, hI₀ind, hI₀sub⟩
    refine ⟨v, hvW, Subtype.val '' I₀, ?_, ?_, ?_⟩
    · rintro ⟨⟨x, hxv⟩, _, h⟩
      exact hxv h
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
      exact hI₀ind hx hy (fun hxy ↦ hne (congrArg Subtype.val hxy)) hadj
    · rintro w ⟨hwW, hadj⟩
      have hwv : w ≠ v := (G.ne_of_adj hadj).symm
      have hmem := hI₀sub (show (⟨w, hwv⟩ : {x : V // x ≠ v}) ∈
        {u : {x : V // x ≠ v} | u.1 ∈ W ∧ G.Adj v u.1} from ⟨hwW, hadj⟩)
      obtain ⟨z, hzI₀, hzad⟩ :=
        ((G.deleteVertex v).mem_setNeighborSet I₀ ⟨w, hwv⟩).mp hmem
      exact (G.mem_setNeighborSet (Subtype.val '' I₀) w).mpr
        ⟨z.1, ⟨z, hzI₀, rfl⟩, hzad⟩
  · rintro ⟨v, hvW, I, hvI, hIind, hIsub⟩
    refine ⟨v, hvW, Subtype.val ⁻¹' I, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      exact hIind hx hy (Subtype.ext_iff.not.mp hxy) hadj
    · rintro ⟨w, hwv⟩ ⟨hwW, hadj⟩
      obtain ⟨z, hzI, hzad⟩ := (G.mem_setNeighborSet I w).mp (hIsub ⟨hwW, hadj⟩)
      have hzv : z ≠ v := fun h ↦ hvI (h ▸ hzI)
      exact ((G.deleteVertex v).mem_setNeighborSet (Subtype.val ⁻¹' I) ⟨w, hwv⟩).mpr
        ⟨⟨z, hzv⟩, hzI, hzad⟩

/-- A subset `W` of vertices of `G` is a **strong dominion** if there exist `v ∉ W` and an
independent set `I` of `G` disjoint from the entire closed neighborhood `G.closedNeighborSet v`
such that `W ∩ G.neighborSet v ⊆ G.setNeighborSet I`. -/
def IsStrongDominion (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ v ∉ W, ∃ I : Set V,
    Disjoint I (G.closedNeighborSet v) ∧ G.IsIndepSet I ∧ W ∩ G.neighborSet v ⊆ G.setNeighborSet I

lemma isStrongDominion_def (G : SimpleGraph V) (W : Set V) :
    IsStrongDominion G W =
      (∃ v ∉ W, ∃ I : Set V,
        Disjoint I (G.closedNeighborSet v) ∧ G.IsIndepSet I ∧
          W ∩ G.neighborSet v ⊆ G.setNeighborSet I) := rfl

@[simp, grind =]
lemma isStrongDominion_iff {G : SimpleGraph V} {W : Set V} :
    IsStrongDominion G W ↔
      ∃ v ∉ W, ∃ I : Set V,
        Disjoint I (G.closedNeighborSet v) ∧ G.IsIndepSet I ∧
          W ∩ G.neighborSet v ⊆ G.setNeighborSet I := Iff.rfl

/-- A subset `W` of vertices of `G` is a **strong non-dominion** if it is not a strong dominion. -/
def IsStrongNonDominion (G : SimpleGraph V) (W : Set V) : Prop :=
  ¬ IsStrongDominion G W

lemma isStrongNonDominion_def (G : SimpleGraph V) (W : Set V) :
    IsStrongNonDominion G W = ¬ IsStrongDominion G W := rfl

@[simp, grind =]
lemma isStrongNonDominion_iff {G : SimpleGraph V} {W : Set V} :
    IsStrongNonDominion G W ↔ ¬ IsStrongDominion G W := Iff.rfl

/-- Every strong dominion is a dominion. -/
theorem IsStrongDominion.isDominion {G : SimpleGraph V} {W : Set V}
    (h : IsStrongDominion G W) : IsDominion G W := by
  rcases h with ⟨v, hvW, I, hdisj, hIind, hIsub⟩
  rw [isDominion_iff]
  refine ⟨v, hvW, I, fun hvI ↦ ?_, hIind, hIsub⟩
  exact Set.disjoint_left.mp hdisj hvI (G.self_mem_closedNeighborSet v)

/-- When `W` is a vertex cover of `G`, `W` is a strong dominion if and only if `W` is a dominion
(because for `v ∉ W`, every neighbor of `v` belongs to `W`, so `G.neighborSet v ⊆ W`). -/
theorem isStrongDominion_iff_isDominion_of_isVertexCover {G : SimpleGraph V} {W : Set V}
    (hvc : G.IsVertexCover W) : IsStrongDominion G W ↔ IsDominion G W := by
  refine ⟨IsStrongDominion.isDominion, fun h ↦ ?_⟩
  rcases (isDominion_iff G W).mp h with ⟨v, hvW, I, hvI, hIind, hIsub⟩
  refine ⟨v, hvW, I, Set.disjoint_left.mpr fun u huI huv ↦ ?_, hIind, hIsub⟩
  rcases (G.mem_closedNeighborSet v u).mp huv with rfl | hadj
  · exact hvI huI
  · have huW : u ∈ W := (hvc hadj).resolve_left hvW
    have hdisj := disjoint_of_isIndepSet_of_subset_setNeighborSet hIind hIsub
    exact Set.disjoint_left.mp hdisj huI ⟨huW, hadj⟩

/-! #### The Appendix A Colony-to-Dominion Gadget on General Simple Graphs -/

/-- The vertex carrier $\hat{V} = V \cup T' \cup \{\hat{v}\}$ of the Appendix A Colony-to-Dominion
reduction for a graph `G` and target set `S : Set V`, where $T = V \setminus S$ and $T'$ is a
disjoint copy of $T$. -/
abbrev DominionGadgetVertex (V : Type*) (S : Set V) : Type _ :=
  V ⊕ {t : V // t ∉ S} ⊕ Unit

/-- The graph $\hat{G} = (\hat{V}, \hat{E})$ from the proof of Theorem 6 (Appendix A, line 849):
retains `G` on `V`, adds a pendant edge $\{t, t'\}$ for each $t \in T = V \setminus S$, and adds
an edge $\{s, \hat{v}\}$ for each $s \in S$. -/
def dominionGadgetGraph (G : SimpleGraph V) (S : Set V) :
    SimpleGraph (DominionGadgetVertex V S) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (.inl t) => u = t.1
    | .inr (.inl t), .inl u => u = t.1
    | .inl u, .inr (.inr ()) => u ∈ S
    | .inr (.inr ()), .inl u => u ∈ S
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with u | (t | ⟨⟩) <;> rcases y with v | (t' | ⟨⟩) <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | (t | ⟨⟩)
    · exact G.loopless.irrefl u h
    · exact h
    · exact h⟩

/-- The target subset $\hat{S} = S \cup T'$ in the Appendix A Colony-to-Dominion gadget. -/
def dominionGadgetSet (S : Set V) : Set (DominionGadgetVertex V S) :=
  {x | match x with
    | .inl u => u ∈ S
    | .inr (.inl _) => True
    | .inr (.inr ()) => False}

/-- Exact correctness of the Appendix A gadget:
$\hat{S} = S \cup T'$ is a dominion of $\hat{G}$ if and only if $S$ is a colony of $G$. -/
theorem isDominion_dominionGadget_iff (G : SimpleGraph V) (S : Set V) :
    IsDominion (dominionGadgetGraph G S) (dominionGadgetSet S) ↔ IsColony G S := by
  rw [isDominion_iff, isColony_iff]
  constructor
  · rintro ⟨u, huS, Ihat, huI, hIind, hIsub⟩
    rcases u with t | (t' | ⟨⟩)
    · have ht_not_S : t ∉ S := huS
      let t_copy : DominionGadgetVertex V S := .inr (.inl ⟨t, ht_not_S⟩)
      have htc_mem :
          t_copy ∈ dominionGadgetSet S ∩ (dominionGadgetGraph G S).neighborSet (.inl t) :=
        ⟨trivial, rfl⟩
      obtain ⟨w, hwI, hwadj⟩ :=
        ((dominionGadgetGraph G S).mem_setNeighborSet Ihat t_copy).mp (hIsub htc_mem)
      rcases w with w₀ | (w' | ⟨⟩)
      · change w₀ = t at hwadj
        subst hwadj
        exact (huI hwI).elim
      · exact False.elim hwadj
      · exact False.elim hwadj
    · exact (huS trivial).elim
    · refine ⟨{x : V | (.inl x : DominionGadgetVertex V S) ∈ Ihat}, ?_, ?_⟩
      · intro a ha b hb hab hadj
        exact hIind ha hb (fun h ↦ hab (Sum.inl.inj h)) hadj
      · intro s hs
        have hs_mem :
            (.inl s : DominionGadgetVertex V S) ∈
              dominionGadgetSet S ∩ (dominionGadgetGraph G S).neighborSet (.inr (.inr ())) :=
          ⟨hs, hs⟩
        obtain ⟨w, hwI, hwadj⟩ :=
          ((dominionGadgetGraph G S).mem_setNeighborSet Ihat (.inl s)).mp (hIsub hs_mem)
        rcases w with w₀ | (t' | ⟨⟩)
        · exact (G.mem_setNeighborSet _ s).mpr ⟨w₀, hwI, hwadj⟩
        · change s = t'.1 at hwadj
          exact (t'.2 (hwadj ▸ hs)).elim
        · exact (huI hwI).elim
  · rintro ⟨I, hIind, hIsub⟩
    refine ⟨.inr (.inr ()), fun h ↦ h, Sum.inl '' I, ?_, ?_, ?_⟩
    · rintro ⟨x, _, h⟩; cases h
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
      exact hIind ha hb (fun h ↦ hab (congrArg Sum.inl h)) hadj
    · rintro x ⟨hxS, hxadj⟩
      rcases x with s | (t' | ⟨⟩)
      · obtain ⟨u, huI, huadj⟩ := (G.mem_setNeighborSet I s).mp (hIsub hxS)
        exact ((dominionGadgetGraph G S).mem_setNeighborSet (Sum.inl '' I) (.inl s)).mpr
          ⟨.inl u, ⟨u, huI, rfl⟩, huadj⟩
      · exact False.elim hxadj
      · exact False.elim hxS

end ColonyDominion

/-! ### Section 2: `IsCoNPHard` and `IsCoNPComplete` API -/

section CoNPCompleteness

variable {α β αΓ βΓ : Type}

/-- Complement conservation for polynomial-time many-one (Karp) reducibility:
if `L₁` reduces to `L₂`, then `L₁ᶜ` reduces to `L₂ᶜ`. -/
theorem polyTimeManyOneReducible_compl {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂) :
    PolyTimeManyOneReducible ea eb L₁ᶜ L₂ᶜ := by
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hf, hfL⟩
  exact polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun x ↦ not_congr (hfL x)⟩

/-- Exact complement invariance of polynomial-time many-one reducibility. -/
theorem polyTimeManyOneReducible_compl_iff {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} :
    PolyTimeManyOneReducible ea eb L₁ᶜ L₂ᶜ ↔ PolyTimeManyOneReducible ea eb L₁ L₂ :=
  ⟨fun h ↦ by simpa only [compl_compl] using polyTimeManyOneReducible_compl h,
   polyTimeManyOneReducible_compl⟩

/-- $\mathrm{coNP}$-hardness on an encoding `ea : α → List αΓ`: every language `L' : Set α` in
`InCoNP ea` polynomial-time many-one reduces to `L`. -/
def IsCoNPHard (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L

lemma isCoNPHard_def (ea : α → List αΓ) (L : Set α) :
    IsCoNPHard ea L = (∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L) := rfl

@[simp, grind =]
lemma isCoNPHard_iff {ea : α → List αΓ} {L : Set α} :
    IsCoNPHard ea L ↔ ∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{coNP}$-completeness on an encoding `ea : α → List αΓ`: membership in `InCoNP ea`
together with `IsCoNPHard ea`. -/
def IsCoNPComplete (ea : α → List αΓ) (L : Set α) : Prop :=
  InCoNP ea L ∧ IsCoNPHard ea L

lemma isCoNPComplete_def (ea : α → List αΓ) (L : Set α) :
    IsCoNPComplete ea L = (InCoNP ea L ∧ IsCoNPHard ea L) := rfl

@[simp, grind =]
lemma isCoNPComplete_iff {ea : α → List αΓ} {L : Set α} :
    IsCoNPComplete ea L ↔ InCoNP ea L ∧ IsCoNPHard ea L := Iff.rfl

/-- A language `L` is $\mathrm{coNP}$-hard if and only if its complement `Lᶜ` is
$\mathrm{NP}$-hard. -/
theorem isCoNPHard_iff_compl_isNPHard {ea : α → List αΓ} {L : Set α} :
    IsCoNPHard ea L ↔ IsNPHard ea Lᶜ := by
  rw [isCoNPHard_iff, isNPHard_iff]
  constructor
  · intro h L' hL'
    have hco : InCoNP ea L'ᶜ := inCoNP_iff_compl_inNP.mpr (by simpa only [compl_compl] using hL')
    simpa only [compl_compl] using polyTimeManyOneReducible_compl (h L'ᶜ hco)
  · intro h L' hL'
    have hnp : InNP ea L'ᶜ := inCoNP_iff_compl_inNP.mp hL'
    simpa only [compl_compl] using polyTimeManyOneReducible_compl (h L'ᶜ hnp)

/-- A language `L` is $\mathrm{coNP}$-complete if and only if its complement `Lᶜ` is
$\mathrm{NP}$-complete. -/
theorem isCoNPComplete_iff_compl_isNPComplete {ea : α → List αΓ} {L : Set α} :
    IsCoNPComplete ea L ↔ IsNPComplete ea Lᶜ := by
  rw [isCoNPComplete_iff, isNPComplete_iff, inCoNP_iff_compl_inNP, isCoNPHard_iff_compl_isNPHard]

/-- Upward transfer of `IsCoNPHard` along polynomial-time many-one reductions. -/
theorem IsCoNPHard.of_reducible {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsCoNPHard ea L₁) (hred : PolyTimeManyOneReducible ea ea L₁ L₂) :
    IsCoNPHard ea L₂ :=
  fun L' hL' ↦ (h₁ L' hL').trans hred

/-- Upward transfer of `IsCoNPComplete` along polynomial-time many-one reductions inside
`InCoNP`. -/
theorem IsCoNPComplete.of_reducible {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsCoNPComplete ea L₁) (h₂ : InCoNP ea L₂)
    (hred : PolyTimeManyOneReducible ea ea L₁ L₂) :
    IsCoNPComplete ea L₂ :=
  ⟨h₂, h₁.2.of_reducible hred⟩

/-- Cross-encoding $\mathrm{coNP}$-hardness transfer: if `L₁` has `IsNPHard ea L₁ᶜ` and
`PolyTimeManyOneReducible ea eb L₁ L₂` over a finite alphabet `βΓ`, then `IsCoNPHard eb L₂`. -/
theorem IsCoNPHard.of_compl_threeSAT_reducible [Finite βΓ] {eb : β → List βΓ} {L : Set β}
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage Lᶜ) :
    IsCoNPHard eb L :=
  isCoNPHard_iff_compl_isNPHard.mpr (IsNPHard.of_threeSAT_reducible hred)

end CoNPCompleteness

/-! ### Section 3: Canonical Encoding of Graph-Subset Decision Problems -/

section GraphSubsetEncoding

/-- Canonical decision instance pairing a finite simple graph `graph : SimpleGraph.FinGraph` with a
distinguished vertex subset `subset : Finset (Fin graph.1)`. -/
@[ext]
structure GraphSubsetInstance where
  /-- Underlying finite simple graph `⟨n, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Distinguished subset of vertices `S ⊆ Fin graph.1`. -/
  subset : Finset (Fin graph.1)

/-- Characteristic bit-list of `I.subset` of length `I.graph.1`. -/
def subsetBits (I : GraphSubsetInstance) : List Bool :=
  (List.finRange I.graph.1).map fun v ↦ decide (v ∈ I.subset)

lemma subsetBits_def (I : GraphSubsetInstance) :
    subsetBits I = (List.finRange I.graph.1).map fun v ↦ decide (v ∈ I.subset) := rfl

@[simp, grind =]
lemma length_subsetBits (I : GraphSubsetInstance) :
    (subsetBits I).length = I.graph.1 := by
  simp [subsetBits_def]

/-- Indexed bit lookup in `subsetBits I`: entry `v.1` equals `decide (v ∈ I.subset)`. -/
theorem subsetBits_getD_entry (I : GraphSubsetInstance) (v : Fin I.graph.1) :
    (subsetBits I).getD v.1 false = decide (v ∈ I.subset) := by
  rw [List.getD_eq_getElem?_getD, subsetBits_def]
  simp [v.2]

/-- Canonical finite-alphabet list encoding of `I : GraphSubsetInstance`, pairing the row-major
adjacency bit-list `SimpleGraph.encodeFinGraph I.graph` with `subsetBits I`. -/
noncomputable def encodeGraphSubset (I : GraphSubsetInstance) : List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool) (I.graph, subsetBits I)

lemma encodeGraphSubset_def (I : GraphSubsetInstance) :
    encodeGraphSubset I =
      encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
        (I.graph, subsetBits I) := rfl

@[simp, grind =]
lemma length_encodeGraphSubset (I : GraphSubsetInstance) :
    (encodeGraphSubset I).length = I.graph.1 * I.graph.1 + I.graph.1 := by
  simp [encodeGraphSubset_def]

/-- `encodeGraphSubset` is injective on `GraphSubsetInstance`. -/
theorem encodeGraphSubset_injective : Function.Injective encodeGraphSubset := by
  rintro ⟨⟨n₁, G₁⟩, S₁⟩ ⟨⟨n₂, G₂⟩, S₂⟩ h
  have hG : SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ = SimpleGraph.encodeFinGraph ⟨n₂, G₂⟩ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeGraphSubset_def, encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hS : subsetBits ⟨⟨n₁, G₁⟩, S₁⟩ = subsetBits ⟨⟨n₂, G₂⟩, S₂⟩ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeGraphSubset_def, encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hGeq := SimpleGraph.encodeFinGraph_injective hG
  injection hGeq with hn hG'
  subst hn
  have hG'' : G₁ = G₂ := heq_iff_eq.mp hG'
  subst hG''
  congr
  ext v
  have hent₁ := subsetBits_getD_entry ⟨⟨n₁, G₁⟩, S₁⟩ v
  have hent₂ := subsetBits_getD_entry ⟨⟨n₁, G₁⟩, S₂⟩ v
  rw [hS] at hent₁
  exact decide_eq_decide.mp (hent₁.symm.trans hent₂)

/-- The **Colony** decision language: pairs `(G, S)` where `S` is a colony of `G`. -/
def colonyLanguage : Set GraphSubsetInstance :=
  {I | IsColony I.graph.2 (I.subset : Set (Fin I.graph.1))}

lemma colonyLanguage_def :
    colonyLanguage =
      {I : GraphSubsetInstance | IsColony I.graph.2 (I.subset : Set (Fin I.graph.1))} := rfl

@[simp, grind =]
lemma mem_colonyLanguage_iff {I : GraphSubsetInstance} :
    I ∈ colonyLanguage ↔ IsColony I.graph.2 (I.subset : Set (Fin I.graph.1)) := Iff.rfl

/-- The **Dominion** decision language: pairs `(G, W)` where `W` is a dominion of `G`. -/
def dominionLanguage : Set GraphSubsetInstance :=
  {I | IsDominion I.graph.2 (I.subset : Set (Fin I.graph.1))}

lemma dominionLanguage_def :
    dominionLanguage =
      {I : GraphSubsetInstance | IsDominion I.graph.2 (I.subset : Set (Fin I.graph.1))} := rfl

@[simp, grind =]
lemma mem_dominionLanguage_iff {I : GraphSubsetInstance} :
    I ∈ dominionLanguage ↔ IsDominion I.graph.2 (I.subset : Set (Fin I.graph.1)) := Iff.rfl

/-- The **Non-Dominion** decision language: pairs `(G, W)` where `W` is a non-dominion of `G`. -/
def nonDominionLanguage : Set GraphSubsetInstance :=
  {I | IsNonDominion I.graph.2 (I.subset : Set (Fin I.graph.1))}

lemma nonDominionLanguage_def :
    nonDominionLanguage =
      {I : GraphSubsetInstance | IsNonDominion I.graph.2 (I.subset : Set (Fin I.graph.1))} := rfl

@[simp, grind =]
lemma mem_nonDominionLanguage_iff {I : GraphSubsetInstance} :
    I ∈ nonDominionLanguage ↔ IsNonDominion I.graph.2 (I.subset : Set (Fin I.graph.1)) := Iff.rfl

/-- `nonDominionLanguage` is the set-theoretic complement of `dominionLanguage`. -/
theorem nonDominionLanguage_eq_compl_dominionLanguage :
    nonDominionLanguage = dominionLanguageᶜ := rfl

private lemma rawPair_graphSubset :
    ComputableInPolyTime encodeGraphSubset
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (fun I : GraphSubsetInstance ↦ (I.graph, subsetBits I)) :=
  (computableInPolyTime_id (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))).reencode fun _ ↦ rfl

/-- Extracting `I.graph : SimpleGraph.FinGraph` from `encodeGraphSubset I` is computable in
polynomial time. -/
theorem computableInPolyTime_graph_graphSubset :
    ComputableInPolyTime encodeGraphSubset SimpleGraph.encodeFinGraph GraphSubsetInstance.graph :=
  rawPair_graphSubset.comp
    (computableInPolyTime_fst SimpleGraph.encodeFinGraph (id : List Bool → List Bool))

/-- Extracting the adjacency bit-list `SimpleGraph.encodeFinGraph I.graph` from
`encodeGraphSubset I` is computable in polynomial time. -/
theorem computableInPolyTime_graphBits_graphSubset :
    ComputableInPolyTime encodeGraphSubset (id : List Bool → List Bool)
      (fun I : GraphSubsetInstance ↦ SimpleGraph.encodeFinGraph I.graph) :=
  computableInPolyTime_graph_graphSubset.comp
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)

/-- Extracting the subset indicator bit-list `subsetBits I` from `encodeGraphSubset I` is
computable in polynomial time. -/
theorem computableInPolyTime_subsetBits_graphSubset :
    ComputableInPolyTime encodeGraphSubset (id : List Bool → List Bool) subsetBits :=
  rawPair_graphSubset.comp
    (computableInPolyTime_snd SimpleGraph.encodeFinGraph (id : List Bool → List Bool))

/-- Extracting the vertex count `I.graph.1` in unary from `encodeGraphSubset I` is computable in
polynomial time. -/
theorem computableInPolyTime_numVertices_graphSubset :
    ComputableInPolyTime encodeGraphSubset unaryUnit (fun I : GraphSubsetInstance ↦ I.graph.1) :=
  (computableInPolyTime_subsetBits_graphSubset.comp
    (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    exact length_subsetBits I

end GraphSubsetEncoding

/-! ### Section 4: Theorem 5 (`colonyLanguage` is $\mathrm{NP}$-Complete) -/

section ColonyComplexity

private lemma getElem?_flatMap_const_cd {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_cd hf as k j hj

private lemma encodeFinGraph_getD_entry_cd (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const_cd (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range_cd {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range_cd {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- `colonyLanguage` belongs to `InNP encodeGraphSubset`. -/
theorem colonyLanguage_inNP : InNP encodeGraphSubset colonyLanguage := by
  let enc := encodeProdList encodeGraphSubset (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI : ComputableInPolyTime enc encodeGraphSubset Prod.fst :=
    computableInPolyTime_fst encodeGraphSubset (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd encodeGraphSubset (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.graph.1) :=
    hI.comp computableInPolyTime_numVertices_graphSubset
  have hgbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.graph) :=
    hI.comp computableInPolyTime_graphBits_graphSubset
  have hsbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ subsetBits p.1) :=
    hI.comp computableInPolyTime_subsetBits_graphSubset
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.graph.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hn
  have hsbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ subsetBits p.1.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hsbits
  have hu1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (GraphSubsetInstance × List Bool) × ℕ ↦ p.2) :=
    computableInPolyTime_snd enc unaryUnit
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.graph.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hn1
  have hgbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.graph) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hgbits
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hw
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((GraphSubsetInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_snd enc unaryUnit)
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((GraphSubsetInstance × List Bool) × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hidx_uv := (((hu2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hv2).comp
    computableInPolyTime_add_unary
  have hadj_uv := (hgbits2.prodMk hidx_uv).comp computableInPolyTime_list_getD
  have hwu := (hw2.prodMk hu2).comp computableInPolyTime_list_getD
  have hwv := (hw2.prodMk hv2).comp computableInPolyTime_list_getD
  have hind_pair := ((hadj_uv.and hwu).and hwv).not
  have hchkInd := hn.forall_lt (hn1.forall_lt hind_pair)
  have hidx_vu := (((hv2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hu2).comp
    computableInPolyTime_add_unary
  have hadj_vu := (hgbits2.prodMk hidx_vu).comp computableInPolyTime_list_getD
  have hex_nbr := hn1.exists_lt (hwv.and hadj_vu)
  have hsu1 := (hsbits1.prodMk hu1).comp computableInPolyTime_list_getD
  have hchkCol := hn.forall_lt (hsu1.not.or hex_nbr)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hchkInd.and hchkCol, fun I ↦ ?_⟩
  classical
  simp only [mem_colonyLanguage_iff, isColony_iff, Polynomial.eval_X, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_true, List.any_eq_true,
    List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨K, hKind, hKsub⟩
    let w : List Bool := (List.finRange I.graph.1).map fun u ↦ decide (u ∈ K)
    have hw_len : w.length ≤ (encodeGraphSubset I).length := by
      rw [length_encodeGraphSubset]
      simp only [w, List.length_map, List.length_finRange]; omega
    refine ⟨w, hw_len, fun u hu v hv ↦ ?_, fun s hs ↦ ?_⟩
    · by_cases hadj : (SimpleGraph.encodeFinGraph I.graph).getD (u * I.graph.1 + v) false = true
      · rw [encodeFinGraph_getD_entry_cd I.graph ⟨u, hu⟩ ⟨v, hv⟩] at hadj
        have hadjG : I.graph.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := of_decide_eq_true hadj
        by_cases hwu_b : w.getD u false = true
        · right
          by_contra hwv_b
          have hwv_t : w.getD v false = true := by cases h : w.getD v false <;> simp_all
          have huK : (⟨u, hu⟩ : Fin I.graph.1) ∈ K := by
            simpa [w, List.getD_eq_getElem?_getD, hu] using hwu_b
          have hvK : (⟨v, hv⟩ : Fin I.graph.1) ∈ K := by
            simpa [w, List.getD_eq_getElem?_getD, hv] using hwv_t
          exact hKind huK hvK (I.graph.2.ne_of_adj hadjG) hadjG
        · left; right; exact Bool.eq_false_iff.mpr hwu_b
      · left; left; exact Bool.eq_false_iff.mpr hadj
    · by_cases hs_mem : (⟨s, hs⟩ : Fin I.graph.1) ∈ I.subset
      · right
        obtain ⟨u, huK, hadj⟩ :=
          (I.graph.2.mem_setNeighborSet K ⟨s, hs⟩).mp (hKsub hs_mem)
        refine ⟨u.1, u.2, ?_, ?_⟩
        · simp [w, List.getD_eq_getElem?_getD, u.2, huK]
        · have hbit := encodeFinGraph_getD_entry_cd I.graph u ⟨s, hs⟩
          change (SimpleGraph.encodeFinGraph I.graph).getD (u.1 * I.graph.1 + s) false = _ at hbit
          rw [hbit]
          exact decide_eq_true hadj
      · left
        have hbit := subsetBits_getD_entry I ⟨s, hs⟩
        change (subsetBits I).getD s false = _ at hbit
        rw [hbit]
        exact decide_eq_false hs_mem
  · rintro ⟨w, _, hKind, hKcol⟩
    let K : Set (Fin I.graph.1) := {u | w.getD u.1 false = true}
    refine ⟨K, fun u hu v hv _ hadjG ↦ ?_, fun s hs ↦ ?_⟩
    · have hbit := encodeFinGraph_getD_entry_cd I.graph u v
      have hadj_bit :
          (SimpleGraph.encodeFinGraph I.graph).getD (u.1 * I.graph.1 + v.1) false = true := by
        rw [hbit]; exact decide_eq_true hadjG
      rcases hKind u.1 u.2 v.1 v.2 with (h | h) | h
      · exact Bool.noConfusion (h.symm.trans hadj_bit)
      · exact Bool.noConfusion (h.symm.trans hu)
      · exact Bool.noConfusion (h.symm.trans hv)
    · have hs_bit : (subsetBits I).getD s.1 false = true := by
        rw [subsetBits_getD_entry I s]; exact decide_eq_true hs
      rcases hKcol s.1 s.2 with hnot | ⟨u, hu, hwu, hadj_bit⟩
      · exact Bool.noConfusion (hnot.symm.trans hs_bit)
      · have hbit := encodeFinGraph_getD_entry_cd I.graph ⟨u, hu⟩ s
        change (SimpleGraph.encodeFinGraph I.graph).getD (u * I.graph.1 + s.1) false = _ at hbit
        rw [hbit] at hadj_bit
        exact (I.graph.2.mem_setNeighborSet K s).mpr
          ⟨⟨u, hu⟩, hwu, of_decide_eq_true hadj_bit⟩

/-- The Appendix A Karp reduction from Set Cover (`SetCoverDecisionInstance`) to Colony
(`GraphSubsetInstance`), constructing a graph on `n + m * k` vertices where the first `n` vertices
form the target set `T` and the remaining `m * k` vertices form `k` clique layers of size `m`. -/
def setCoverToColony (I : SetCoverDecisionInstance) : GraphSubsetInstance where
  graph :=
    ⟨I.1.numElems + I.1.numSets * I.2,
      { Adj := fun u v ↦
          (I.1.numElems ≤ u.1 ∧ I.1.numElems ≤ v.1 ∧
            (u.1 - I.1.numElems) / I.1.numSets = (v.1 - I.1.numElems) / I.1.numSets ∧
            u.1 ≠ v.1) ∨
          (∃ hu : u.1 < I.1.numElems, I.1.numElems ≤ v.1 ∧
            ∃ hm : 0 < I.1.numSets,
              ⟨u.1, hu⟩ ∈ I.1.sets ⟨(v.1 - I.1.numElems) % I.1.numSets, Nat.mod_lt _ hm⟩) ∨
          (∃ hv : v.1 < I.1.numElems, I.1.numElems ≤ u.1 ∧
            ∃ hm : 0 < I.1.numSets,
              ⟨v.1, hv⟩ ∈ I.1.sets ⟨(u.1 - I.1.numElems) % I.1.numSets, Nat.mod_lt _ hm⟩)
        symm := ⟨fun u v h ↦ by
          rcases h with ⟨hu, hv, hlay, hne⟩ | h1 | h2
          · exact Or.inl ⟨hv, hu, hlay.symm, hne.symm⟩
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl h2)⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨_, _, _, hne⟩ | ⟨hu, hnu, _⟩ | ⟨hu, hnu, _⟩
          · exact hne rfl
          · omega
          · omega⟩ }⟩
  subset := Finset.univ.filter fun u : Fin (I.1.numElems + I.1.numSets * I.2) ↦ u.1 < I.1.numElems

/-- Exact soundness and completeness of the Set Cover to Colony reduction:
`setCoverToColony I ∈ colonyLanguage ↔ I ∈ setCoverLanguage`. -/
theorem setCoverToColony_mem_iff (I : SetCoverDecisionInstance) :
    setCoverToColony I ∈ colonyLanguage ↔ I ∈ setCoverLanguage := by
  rcases I with ⟨⟨n, m, sets⟩, k⟩
  rw [mem_colonyLanguage_iff, isColony_iff, mem_setCoverLanguage_iff]
  dsimp only [setCoverToColony]
  constructor
  · rintro ⟨K, hKind, hKsub⟩
    let instK : DecidablePred fun u : Fin (n + m * k) ↦ u ∈ K ∧ n ≤ u.1 := Classical.decPred _
    let K_fin : Finset (Fin (n + m * k)) :=
      @Finset.filter _ (fun u : Fin (n + m * k) ↦ u ∈ K ∧ n ≤ u.1) instK Finset.univ
    have hK_layer : ∀ u ∈ K_fin, 0 < m ∧ (u.1 - n) / m < k := fun u hu ↦ by
      have hnu : n ≤ u.1 := (@Finset.mem_filter _ _ instK Finset.univ u).mp hu |>.2.2
      have hlt : u.1 - n < m * k := by have := u.2; omega
      have hm_pos : 0 < m := by
        by_contra hm0; simp [Nat.eq_zero_of_not_pos hm0] at hlt
      exact ⟨hm_pos, Nat.div_lt_of_lt_mul hlt⟩
    have hK_card : K_fin.card ≤ k := by
      have hmaps : Set.MapsTo (fun u : Fin (n + m * k) ↦ (u.1 - n) / m)
          (K_fin : Set (Fin (n + m * k))) (Finset.range k : Set ℕ) :=
        fun u hu ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hK_layer u hu).2)
      have hinj : Set.InjOn (fun u : Fin (n + m * k) ↦ (u.1 - n) / m)
          (K_fin : Set (Fin (n + m * k))) := by
        intro u hu v hv hlay
        by_contra huv
        have hu' := (@Finset.mem_filter _ _ instK Finset.univ u).mp hu
        have hv' := (@Finset.mem_filter _ _ instK Finset.univ v).mp hv
        exact hKind hu'.2.1 hv'.2.1 huv
          (Or.inl ⟨hu'.2.2, hv'.2.2, hlay, fun h ↦ huv (Fin.ext h)⟩)
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range k)
    let C : Finset (Fin m) :=
      Finset.univ.filter fun j : Fin m ↦ ∃ u ∈ K_fin, (u.1 - n) % m = j.1
    have hC_card : C.card ≤ k := by
      by_cases hm0 : m = 0
      · have hC_emp : C = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ by
          have hj2 := j.2; omega
        rw [hC_emp, Finset.card_empty]; exact Nat.zero_le k
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hsub :
            C ⊆ K_fin.image (fun u : Fin (n + m * k) ↦ ⟨(u.1 - n) % m, Nat.mod_lt _ hm_pos⟩) := by
          intro j hj
          obtain ⟨u, huK, hu_mod⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_image.mpr ⟨u, huK, Fin.ext hu_mod⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hK_card)
    refine ⟨C, fun v ↦ ?_, hC_card⟩
    have hv_lt : v.1 < n := v.2
    let v' : Fin (n + m * k) := ⟨v.1, by omega⟩
    have hv'_mem : v' ∈ (Finset.univ.filter fun u : Fin (n + m * k) ↦ u.1 < n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv_lt⟩
    obtain ⟨u, huK, hadj⟩ :=
      ((setCoverToColony (⟨n, m, sets⟩, k)).graph.2.mem_setNeighborSet K v').mp (hKsub hv'_mem)
    rcases hadj with ⟨_, hnv, _⟩ | ⟨hu_lt, hnv, _⟩ | ⟨_, hnu, hm_pos, hmem⟩
    · exact absurd hnv (not_le_of_gt hv_lt)
    · exact absurd hnv (not_le_of_gt hv_lt)
    · let j : Fin m := ⟨(u.1 - n) % m, Nat.mod_lt _ hm_pos⟩
      have hu_fin : u ∈ K_fin :=
        (@Finset.mem_filter _ _ instK Finset.univ u).mpr ⟨Finset.mem_univ u, huK, hnu⟩
      have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ j, u, hu_fin, rfl⟩
      exact ⟨j, hjC, hmem⟩
  · rintro ⟨C, hCcov, hCcard⟩
    have hcard_le : Fintype.card C ≤ Fintype.card (Fin k) := by
      simpa using hCcard
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    let vertexOf : C → Fin (n + m * k) := fun j ↦
      ⟨n + (f j).1 * m + j.1.1, by
        have hfj : (f j).1 + 1 ≤ k := (f j).2
        have hj : j.1.1 < m := j.1.2
        have h1 : (f j).1 * m + j.1.1 < (f j).1 * m + m := Nat.add_lt_add_left hj _
        have h2 : (f j).1 * m + m = ((f j).1 + 1) * m := by ring
        have h3 : ((f j).1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hfj
        have h4 : k * m = m * k := Nat.mul_comm k m
        omega⟩
    let K : Set (Fin (n + m * k)) := Set.range vertexOf
    refine ⟨K, ?_, ?_⟩
    · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne hadj
      have hn1 : ¬ (vertexOf j₁).1 < n := by dsimp [vertexOf]; omega
      have hn2 : ¬ (vertexOf j₂).1 < n := by dsimp [vertexOf]; omega
      rcases hadj with ⟨_, _, hlay, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j₁.1.2
        have hdiv1 : ((vertexOf j₁).1 - n) / m = (f j₁).1 := by
          dsimp [vertexOf]
          rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm (f j₁).1 m,
            Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j₁.1.2, add_zero]
        have hdiv2 : ((vertexOf j₂).1 - n) / m = (f j₂).1 := by
          dsimp [vertexOf]
          rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm (f j₂).1 m,
            Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j₂.1.2, add_zero]
        rw [hdiv1, hdiv2] at hlay
        have hj_eq : j₁ = j₂ := f.injective (Fin.ext hlay)
        exact hne (congrArg vertexOf hj_eq)
      · exact hn1 h1
      · exact hn2 h2
    · intro v hv
      have hv_lt : v.1 < n := (Finset.mem_filter.mp hv).2
      obtain ⟨j, hjC, hvj⟩ := hCcov ⟨v.1, hv_lt⟩
      let jc : C := ⟨j, hjC⟩
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.2
      have hmod : ((vertexOf jc).1 - n) % m = j.1 := by
        dsimp [vertexOf, jc]
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm (f ⟨j, hjC⟩).1 m,
          Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      refine ((setCoverToColony (⟨n, m, sets⟩, k)).graph.2.mem_setNeighborSet K v).mpr
        ⟨vertexOf jc, ⟨jc, rfl⟩, Or.inr (Or.inr ⟨hv_lt, by dsimp [vertexOf]; omega, hm_pos, ?_⟩)⟩
      have hj_eq : (⟨((vertexOf jc).1 - n) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = j :=
        Fin.ext hmod
      rwa [hj_eq]

/-- `setCoverToColony` is computable in polynomial time from `encodeSetCoverDecision` to
`encodeGraphSubset`. -/
theorem computableInPolyTime_setCoverToColony :
    ComputableInPolyTime encodeSetCoverDecision encodeGraphSubset setCoverToColony := by
  let enc1 := encodeProdList encodeSetCoverDecision unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hH0 : ComputableInPolyTime encodeSetCoverDecision encodeSetCover Prod.fst :=
    computableInPolyTime_fst encodeSetCover unaryUnit
  have hk0 : ComputableInPolyTime encodeSetCoverDecision unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeSetCover unaryUnit
  have hn0 : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numElems) :=
    hH0.comp computableInPolyTime_numElems_setCover
  have hm0 : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numSets) :=
    hH0.comp computableInPolyTime_numSets_setCover
  have hN0 : ComputableInPolyTime encodeSetCoverDecision unaryUnit
      (fun I ↦ I.1.numElems + I.1.numSets * I.2) :=
    (hn0.prodMk ((hm0.prodMk hk0).comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_add_unary
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.numElems) :=
    (computableInPolyTime_fst encodeSetCoverDecision unaryUnit).comp hn0
  have hN1 : ComputableInPolyTime enc1 unaryUnit
      (fun p ↦ p.1.1.numElems + p.1.1.numSets * p.1.2) :=
    (computableInPolyTime_fst encodeSetCoverDecision unaryUnit).comp hN0
  have hu1 : ComputableInPolyTime enc1 unaryUnit (fun p : SetCoverDecisionInstance × ℕ ↦ p.2) :=
    computableInPolyTime_snd encodeSetCoverDecision unaryUnit
  have hsbits : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (I.1.numElems + I.1.numSets * I.2)).map
        fun u ↦ decide (u < I.1.numElems)) :=
    hN0.build_bool_list ((hu1.prodMk hn1).comp computableInPolyTime_lt_unary)
  have hH2 : ComputableInPolyTime enc2 encodeSetCover (fun q ↦ q.1.1.1) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeSetCoverDecision unaryUnit)).comp hH0
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.numElems) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hn1
  have hm2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.numSets) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeSetCoverDecision unaryUnit)).comp hm0
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd encodeSetCoverDecision unaryUnit)
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hnu := (hn2.prodMk hu2).comp computableInPolyTime_le_unary
  have hnv := (hn2.prodMk hv2).comp computableInPolyTime_le_unary
  have hult := (hu2.prodMk hn2).comp computableInPolyTime_lt_unary
  have hvlt := (hv2.prodMk hn2).comp computableInPolyTime_lt_unary
  have husub := (hu2.prodMk hn2).comp computableInPolyTime_sub_unary
  have hvsub := (hv2.prodMk hn2).comp computableInPolyTime_sub_unary
  have hudiv := (husub.prodMk hm2).comp computableInPolyTime_div_unary
  have hvdiv := (hvsub.prodMk hm2).comp computableInPolyTime_div_unary
  have humod := (husub.prodMk hm2).comp computableInPolyTime_mod_unary
  have hvmod := (hvsub.prodMk hm2).comp computableInPolyTime_mod_unary
  have hlay_eq := (hudiv.prodMk hvdiv).comp computableInPolyTime_eq_unary
  have huv_ne := ((hu2.prodMk hv2).comp computableInPolyTime_eq_unary).not
  have hclique := ((hnu.and hnv).and hlay_eq).and huv_ne
  have hmem_uv := ((hH2.prodMk hvmod).prodMk hu2).comp computableInPolyTime_mem_setCover
  have hmem_vu := ((hH2.prodMk humod).prodMk hv2).comp computableInPolyTime_mem_setCover
  have hedge1 := (hult.and hnv).and hmem_uv
  have hedge2 := (hvlt.and hnu).and hmem_vu
  have hadj := (hclique.or hedge1).or hedge2
  have hgbits := hN0.build_flatMap_bool (hN1.build_bool_list hadj)
  let rawEnc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hraw : ComputableInPolyTime encodeSetCoverDecision rawEnc _ := hgbits.prodMk hsbits
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have heq : encodeGraphSubset (setCoverToColony I) =
      rawEnc
        ((List.range (I.1.numElems + I.1.numSets * I.2)).flatMap (fun u ↦
          (List.range (I.1.numElems + I.1.numSets * I.2)).map (fun v ↦
            ((((decide (I.1.numElems ≤ u) && decide (I.1.numElems ≤ v)) &&
              decide ((u - I.1.numElems) / I.1.numSets = (v - I.1.numElems) / I.1.numSets)) &&
              !decide (u = v)) ||
            ((decide (u < I.1.numElems) && decide (I.1.numElems ≤ v)) &&
              (decide ((v - I.1.numElems) % I.1.numSets < I.1.numSets) &&
                (decide (u < I.1.numElems) &&
                  (setCoverBits I.1).getD
                    (((v - I.1.numElems) % I.1.numSets) * I.1.numElems + u) false)))) ||
            ((decide (v < I.1.numElems) && decide (I.1.numElems ≤ u)) &&
              (decide ((u - I.1.numElems) % I.1.numSets < I.1.numSets) &&
                (decide (v < I.1.numElems) &&
                  (setCoverBits I.1).getD
                    (((u - I.1.numElems) % I.1.numSets) * I.1.numElems + v) false))))),
         (List.range (I.1.numElems + I.1.numSets * I.2)).map
           fun u ↦ decide (u < I.1.numElems)) := by
    rw [encodeGraphSubset_def]
    dsimp only [rawEnc]
    rw [encodeProdList_apply, encodeProdList_apply]
    congr 1
    · congr 1
      rw [SimpleGraph.encodeFinGraph_def]
      refine flatMap_finRange_eq_range_cd (I.1.numElems + I.1.numSets * I.2) _ _ fun u ↦ ?_
      refine map_finRange_eq_range_cd (I.1.numElems + I.1.numSets * I.2) _ _ fun v ↦ ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, and_assoc]
      dsimp only [setCoverToColony]
      rw [or_assoc]
      refine or_congr Iff.rfl (or_congr ?_ ?_)
      · constructor
        · rintro ⟨hu, hnv, hm, hmem⟩
          have hj_lt : (v.1 - I.1.numElems) % I.1.numSets < I.1.numSets := Nat.mod_lt _ hm
          refine ⟨hu, hnv, hj_lt, hu, ?_⟩
          rw [setCoverBits_getD_entry I.1 ⟨(v.1 - I.1.numElems) % I.1.numSets, hj_lt⟩ ⟨u.1, hu⟩]
          exact decide_eq_true hmem
        · rintro ⟨hu, hnv, hj_lt, _, hbit⟩
          have hm : 0 < I.1.numSets := lt_of_le_of_lt (Nat.zero_le _) hj_lt
          rw [setCoverBits_getD_entry I.1 ⟨(v.1 - I.1.numElems) % I.1.numSets, hj_lt⟩ ⟨u.1, hu⟩]
            at hbit
          exact ⟨hu, hnv, hm, of_decide_eq_true hbit⟩
      · constructor
        · rintro ⟨hv, hnu, hm, hmem⟩
          have hj_lt : (u.1 - I.1.numElems) % I.1.numSets < I.1.numSets := Nat.mod_lt _ hm
          refine ⟨hv, hnu, hj_lt, hv, ?_⟩
          rw [setCoverBits_getD_entry I.1 ⟨(u.1 - I.1.numElems) % I.1.numSets, hj_lt⟩ ⟨v.1, hv⟩]
          exact decide_eq_true hmem
        · rintro ⟨hv, hnu, hj_lt, _, hbit⟩
          have hm : 0 < I.1.numSets := lt_of_le_of_lt (Nat.zero_le _) hj_lt
          rw [setCoverBits_getD_entry I.1 ⟨(u.1 - I.1.numElems) % I.1.numSets, hj_lt⟩ ⟨v.1, hv⟩]
            at hbit
          exact ⟨hv, hnu, hm, of_decide_eq_true hbit⟩
    · congr 1
      simp only [subsetBits_def, setCoverToColony]
      refine map_finRange_eq_range_cd (I.1.numElems + I.1.numSets * I.2) _ _ fun u ↦ ?_
      rw [decide_eq_decide, Finset.mem_filter]
      simp
  simpa [heq] using hout

/-- Polynomial-time many-one reduction from `setCoverLanguage` to `colonyLanguage`. -/
theorem polyTimeManyOneReducible_setCover_colony :
    PolyTimeManyOneReducible encodeSetCoverDecision encodeGraphSubset
      setCoverLanguage colonyLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToColony, computableInPolyTime_setCoverToColony,
     fun I ↦ (setCoverToColony_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `colonyLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_colony :
    PolyTimeManyOneReducible encodeThreeSAT encodeGraphSubset
      threeSATLanguage colonyLanguage :=
  polyTimeManyOneReducible_threeSAT_setCover.trans polyTimeManyOneReducible_setCover_colony

/-- `colonyLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeGraphSubset`. -/
theorem colonyLanguage_isNPHard : IsNPHard encodeGraphSubset colonyLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_colony

/-- **Theorem 5**: the Colony decision problem is
$\mathrm{NP}$-complete. -/
theorem theorem_complexity_colony : IsNPComplete encodeGraphSubset colonyLanguage :=
  IsNPComplete.of_threeSAT_reducible colonyLanguage_inNP polyTimeManyOneReducible_threeSAT_colony

end ColonyComplexity

/-! ### Section 5: Theorem 6 ($\mathrm{NP}$-Completeness of Dominion) -/

section DominionComplexity

/-- `dominionLanguage` belongs to `InNP encodeGraphSubset`. -/
theorem dominionLanguage_inNP : InNP encodeGraphSubset dominionLanguage := by
  let enc := encodeProdList encodeGraphSubset (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hI : ComputableInPolyTime enc encodeGraphSubset Prod.fst :=
    computableInPolyTime_fst encodeGraphSubset (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd encodeGraphSubset (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.graph.1) :=
    hI.comp computableInPolyTime_numVertices_graphSubset
  have hgbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.graph) :=
    hI.comp computableInPolyTime_graphBits_graphSubset
  have hsbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ subsetBits p.1) :=
    hI.comp computableInPolyTime_subsetBits_graphSubset
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.graph.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hn
  have hsbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ subsetBits p.1.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hsbits
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
    (computableInPolyTime_fst enc unaryUnit).comp hw
  have hv1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (GraphSubsetInstance × List Bool) × ℕ ↦ p.2) :=
    computableInPolyTime_snd enc unaryUnit
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.graph.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hn1
  have hgbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.graph) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hgbits
  have hsbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ subsetBits q.1.1.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hsbits1
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hw1
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((GraphSubsetInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_snd enc unaryUnit)
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((GraphSubsetInstance × List Bool) × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hidx_vu2 := (((hv2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hu2).comp
    computableInPolyTime_add_unary
  have hadj_vu2 := (hgbits2.prodMk hidx_vu2).comp computableInPolyTime_list_getD
  have hwv2 := (hw2.prodMk hv2).comp computableInPolyTime_list_getD
  have hwu2 := (hw2.prodMk hu2).comp computableInPolyTime_list_getD
  have hind_pair := ((hadj_vu2.and hwv2).and hwu2).not
  have hchkInd := hn.forall_lt (hn1.forall_lt hind_pair)
  have hn3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.1.1.1.graph.1) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hn2
  have hgbits3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun r ↦ SimpleGraph.encodeFinGraph r.1.1.1.1.graph) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hgbits2
  have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun r ↦ r.1.1.1.2) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hw2
  have hu3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((GraphSubsetInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.2) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp (computableInPolyTime_snd enc1 unaryUnit)
  have hz3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((GraphSubsetInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ r.2) :=
    computableInPolyTime_snd enc2 unaryUnit
  have hidx_zu3 := (((hz3.prodMk hn3).comp computableInPolyTime_mul_unary).prodMk hu3).comp
    computableInPolyTime_add_unary
  have hadj_zu3 := (hgbits3.prodMk hidx_zu3).comp computableInPolyTime_list_getD
  have hwz3 := (hw3.prodMk hz3).comp computableInPolyTime_list_getD
  have hex_z := hn2.exists_lt (hwz3.and hadj_zu3)
  have hsu2 := (hsbits2.prodMk hu2).comp computableInPolyTime_list_getD
  have hfor_u := hn1.forall_lt ((hsu2.and hadj_vu2).not.or hex_z)
  have hsv1 := (hsbits1.prodMk hv1).comp computableInPolyTime_list_getD
  have hwv1 := (hw1.prodMk hv1).comp computableInPolyTime_list_getD
  have hchkDom := hn.exists_lt ((hsv1.not.and hwv1.not).and hfor_u)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hchkInd.and hchkDom, fun I ↦ ?_⟩
  classical
  simp only [mem_dominionLanguage_iff, isDominion_iff, Polynomial.eval_X, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_true, List.any_eq_true,
    List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨v, hvW, K, hvK, hKind, hKsub⟩
    let w : List Bool := (List.finRange I.graph.1).map fun u ↦ decide (u ∈ K)
    have hw_len : w.length ≤ (encodeGraphSubset I).length := by
      rw [length_encodeGraphSubset]
      simp only [w, List.length_map, List.length_finRange]; omega
    refine ⟨w, hw_len, fun a ha b hb ↦ ?_, ⟨v.1, v.2, ⟨?_, ?_⟩, fun u hu ↦ ?_⟩⟩
    · by_cases hadj : (SimpleGraph.encodeFinGraph I.graph).getD (a * I.graph.1 + b) false = true
      · rw [encodeFinGraph_getD_entry_cd I.graph ⟨a, ha⟩ ⟨b, hb⟩] at hadj
        have hadjG : I.graph.2.Adj ⟨a, ha⟩ ⟨b, hb⟩ := of_decide_eq_true hadj
        by_cases hwa_b : w.getD a false = true
        · right
          by_contra hwb_b
          have hwb_t : w.getD b false = true := by cases h : w.getD b false <;> simp_all
          have haK : (⟨a, ha⟩ : Fin I.graph.1) ∈ K := by
            simpa [w, List.getD_eq_getElem?_getD, ha] using hwa_b
          have hbK : (⟨b, hb⟩ : Fin I.graph.1) ∈ K := by
            simpa [w, List.getD_eq_getElem?_getD, hb] using hwb_t
          exact hKind haK hbK (I.graph.2.ne_of_adj hadjG) hadjG
        · left; right; exact Bool.eq_false_iff.mpr hwa_b
      · left; left; exact Bool.eq_false_iff.mpr hadj
    · rw [subsetBits_getD_entry I v]
      exact decide_eq_false hvW
    · simp [w, List.getD_eq_getElem?_getD, v.2, hvK]
    · by_cases hu_mem : (⟨u, hu⟩ : Fin I.graph.1) ∈ I.subset
      · by_cases hadj :
            (SimpleGraph.encodeFinGraph I.graph).getD (v.1 * I.graph.1 + u) false = true
        · right
          rw [encodeFinGraph_getD_entry_cd I.graph v ⟨u, hu⟩] at hadj
          have hadjG : I.graph.2.Adj v ⟨u, hu⟩ := of_decide_eq_true hadj
          obtain ⟨z, hzK, hzad⟩ :=
            (I.graph.2.mem_setNeighborSet K ⟨u, hu⟩).mp (hKsub ⟨hu_mem, hadjG⟩)
          refine ⟨z.1, z.2, ?_, ?_⟩
          · simp [w, List.getD_eq_getElem?_getD, z.2, hzK]
          · have hbit := encodeFinGraph_getD_entry_cd I.graph z ⟨u, hu⟩
            change (SimpleGraph.encodeFinGraph I.graph).getD (z.1 * I.graph.1 + u) false = _ at hbit
            rw [hbit]
            exact decide_eq_true hzad
        · left; right; exact Bool.eq_false_iff.mpr hadj
      · left; left
        have hbit := subsetBits_getD_entry I ⟨u, hu⟩
        change (subsetBits I).getD u false = _ at hbit
        rw [hbit]
        exact decide_eq_false hu_mem
  · rintro ⟨w, _, hKind, v, hv, ⟨hvW_bit, hvK_bit⟩, hKcol⟩
    let K : Set (Fin I.graph.1) := {u | w.getD u.1 false = true}
    have hvW : (⟨v, hv⟩ : Fin I.graph.1) ∉ (I.subset : Set (Fin I.graph.1)) := by
      have hbit := subsetBits_getD_entry I ⟨v, hv⟩
      change (subsetBits I).getD v false = _ at hbit
      rw [hbit] at hvW_bit
      exact of_decide_eq_false hvW_bit
    have hvK : (⟨v, hv⟩ : Fin I.graph.1) ∉ K := fun h ↦
      Bool.noConfusion (hvK_bit.symm.trans h)
    refine ⟨⟨v, hv⟩, hvW, K, hvK, fun a ha b hb _ hadjG ↦ ?_, fun u ⟨huW, hadjG⟩ ↦ ?_⟩
    · have hbit := encodeFinGraph_getD_entry_cd I.graph a b
      have hadj_bit :
          (SimpleGraph.encodeFinGraph I.graph).getD (a.1 * I.graph.1 + b.1) false = true := by
        rw [hbit]; exact decide_eq_true hadjG
      rcases hKind a.1 a.2 b.1 b.2 with (h | h) | h
      · exact Bool.noConfusion (h.symm.trans hadj_bit)
      · exact Bool.noConfusion (h.symm.trans ha)
      · exact Bool.noConfusion (h.symm.trans hb)
    · have hu_bit : (subsetBits I).getD u.1 false = true := by
        rw [subsetBits_getD_entry I u]; exact decide_eq_true huW
      have hadj_vu :
          (SimpleGraph.encodeFinGraph I.graph).getD (v * I.graph.1 + u.1) false = true := by
        have hbit := encodeFinGraph_getD_entry_cd I.graph ⟨v, hv⟩ u
        change (SimpleGraph.encodeFinGraph I.graph).getD (v * I.graph.1 + u.1) false = _ at hbit
        rw [hbit]; exact decide_eq_true hadjG
      rcases hKcol u.1 u.2 with (h | h) | ⟨z, hz, hwz, hadj_zu⟩
      · exact Bool.noConfusion (h.symm.trans hu_bit)
      · exact Bool.noConfusion (h.symm.trans hadj_vu)
      · have hbit := encodeFinGraph_getD_entry_cd I.graph ⟨z, hz⟩ u
        change (SimpleGraph.encodeFinGraph I.graph).getD (z * I.graph.1 + u.1) false = _ at hbit
        rw [hbit] at hadj_zu
        exact (I.graph.2.mem_setNeighborSet K u).mpr
          ⟨⟨z, hz⟩, hwz, of_decide_eq_true hadj_zu⟩

/-- Encoding-level Karp reduction from Colony (`colonyLanguage`) to Dominion (`dominionLanguage`):
given `(⟨n, G⟩, S)` on `Fin n`, forms `(⟨n + 1, G'⟩, W)` on `Fin (n + 1)` by retaining `G` on
`0 .. n - 1`, adding vertex `n` adjacent exclusively to `s ∈ S`, and taking
`W = {u : Fin (n + 1) | u.1 < n}` so that `n` is the unique vertex outside `W` and
`W ∩ N_{G'}(n) = S`. -/
def colonyToDominion (I : GraphSubsetInstance) : GraphSubsetInstance where
  graph :=
    ⟨I.graph.1 + 1,
      { Adj := fun u v ↦
          (∃ hu : u.1 < I.graph.1, ∃ hv : v.1 < I.graph.1, I.graph.2.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
          (u.1 = I.graph.1 ∧ ∃ hv : v.1 < I.graph.1, ⟨v.1, hv⟩ ∈ I.subset) ∨
          (v.1 = I.graph.1 ∧ ∃ hu : u.1 < I.graph.1, ⟨u.1, hu⟩ ∈ I.subset)
        symm := ⟨fun u v h ↦ by
          rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv, hS⟩ | ⟨hv, hu, hS⟩
          · exact Or.inl ⟨hv, hu, hadj.symm⟩
          · exact Or.inr (Or.inr ⟨hu, hv, hS⟩)
          · exact Or.inr (Or.inl ⟨hv, hu, hS⟩)⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨hu, _, hadj⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
          · exact I.graph.2.loopless.irrefl ⟨u.1, hu⟩ hadj
          · omega
          · omega⟩ }⟩
  subset := Finset.univ.filter fun u : Fin (I.graph.1 + 1) ↦ u.1 < I.graph.1

@[simp, grind =]
lemma colonyToDominion_graph_fst (I : GraphSubsetInstance) :
    (colonyToDominion I).graph.1 = I.graph.1 + 1 := rfl

lemma colonyToDominion_subset (I : GraphSubsetInstance) :
    (colonyToDominion I).subset =
      Finset.univ.filter fun u : Fin (I.graph.1 + 1) ↦ u.1 < I.graph.1 := rfl

@[simp, grind =]
lemma mem_colonyToDominion_subset_iff {I : GraphSubsetInstance}
    {u : Fin (colonyToDominion I).graph.1} :
    u ∈ (colonyToDominion I).subset ↔ u.1 < I.graph.1 :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2,
   fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩

lemma colonyToDominion_adj {I : GraphSubsetInstance}
    {u v : Fin (colonyToDominion I).graph.1} :
    (colonyToDominion I).graph.2.Adj u v ↔
      (∃ hu : u.1 < I.graph.1, ∃ hv : v.1 < I.graph.1, I.graph.2.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
      (u.1 = I.graph.1 ∧ ∃ hv : v.1 < I.graph.1, ⟨v.1, hv⟩ ∈ I.subset) ∨
      (v.1 = I.graph.1 ∧ ∃ hu : u.1 < I.graph.1, ⟨u.1, hu⟩ ∈ I.subset) := Iff.rfl

/-- Exact soundness and completeness of `colonyToDominion`:
`colonyToDominion I ∈ dominionLanguage ↔ I ∈ colonyLanguage`. -/
theorem colonyToDominion_mem_iff (I : GraphSubsetInstance) :
    colonyToDominion I ∈ dominionLanguage ↔ I ∈ colonyLanguage := by
  rcases I with ⟨⟨n, G⟩, S⟩
  rw [mem_dominionLanguage_iff, isDominion_iff, mem_colonyLanguage_iff, isColony_iff]
  dsimp only [colonyToDominion]
  constructor
  · rintro ⟨v, hvW, K', hvK', hK'ind, hK'sub⟩
    have hvn : v.1 = n := by
      have hv_not_lt : ¬ v.1 < n := fun h ↦
        hvW (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      have hv2 := v.2
      omega
    let K : Set (Fin n) := {u : Fin n | (⟨u.1, Nat.lt_succ_of_lt u.2⟩ : Fin (n + 1)) ∈ K'}
    refine ⟨K, fun a ha b hb hab hadj ↦ ?_, fun s hs ↦ ?_⟩
    · exact hK'ind ha hb (fun h ↦ hab (Fin.ext (by injection h)))
        (Or.inl ⟨a.2, b.2, hadj⟩)
    · let s' : Fin (n + 1) := ⟨s.1, Nat.lt_succ_of_lt s.2⟩
      have hs'W : s' ∈ (Finset.univ.filter fun u : Fin (n + 1) ↦ u.1 < n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s', s.2⟩
      have hadj_vs : (colonyToDominion ⟨⟨n, G⟩, S⟩).graph.2.Adj v s' :=
        Or.inr (Or.inl ⟨hvn, s.2, hs⟩)
      obtain ⟨z, hzK', hzad⟩ :=
        ((colonyToDominion ⟨⟨n, G⟩, S⟩).graph.2.mem_setNeighborSet K' s').mp
          (hK'sub ⟨hs'W, hadj_vs⟩)
      rcases hzad with ⟨hz_lt, _, hadj⟩ | ⟨hzn, _⟩ | ⟨hsn, _⟩
      · exact (G.mem_setNeighborSet K s).mpr ⟨⟨z.1, hz_lt⟩, hzK', hadj⟩
      · have hzv : z = v := Fin.ext (hzn.trans hvn.symm)
        exact (hvK' (hzv ▸ hzK')).elim
      · exact absurd hsn (ne_of_lt s.2)
  · rintro ⟨K, hKind, hKsub⟩
    let v : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let K' : Set (Fin (n + 1)) := {u : Fin (n + 1) | ∃ hu : u.1 < n, ⟨u.1, hu⟩ ∈ K}
    have hvW : v ∉ (Finset.univ.filter fun u : Fin (n + 1) ↦ u.1 < n : Set (Fin (n + 1))) := by
      simp [v]
    have hvK' : v ∉ K' := by rintro ⟨h, _⟩; exact Nat.lt_irrefl n h
    refine ⟨v, hvW, K', hvK', ?_, ?_⟩
    · rintro a ⟨ha_lt, haK⟩ b ⟨hb_lt, hbK⟩ hab hadj
      rcases hadj with ⟨_, _, hadjG⟩ | ⟨han, _⟩ | ⟨hbn, _⟩
      · exact hKind haK hbK (fun h ↦ hab (Fin.ext (by injection h))) hadjG
      · omega
      · omega
    · rintro u ⟨huW, hadj_vu⟩
      rcases hadj_vu with ⟨hv_lt, _⟩ | ⟨_, hu_lt, huS⟩ | ⟨hun, _⟩
      · exact absurd hv_lt (Nat.lt_irrefl n)
      · obtain ⟨z, hzK, hzad⟩ := (G.mem_setNeighborSet K ⟨u.1, hu_lt⟩).mp (hKsub huS)
        exact ((colonyToDominion ⟨⟨n, G⟩, S⟩).graph.2.mem_setNeighborSet K' u).mpr
          ⟨⟨z.1, Nat.lt_succ_of_lt z.2⟩, ⟨z.2, hzK⟩, Or.inl ⟨z.2, hu_lt, hzad⟩⟩
      · have hu_lt : u.1 < n := (Finset.mem_filter.mp huW).2
        omega

/-- `colonyToDominion` is computable in polynomial time from `encodeGraphSubset` to
`encodeGraphSubset`. -/
theorem computableInPolyTime_colonyToDominion :
    ComputableInPolyTime encodeGraphSubset encodeGraphSubset colonyToDominion := by
  let enc1 := encodeProdList encodeGraphSubset unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 := computableInPolyTime_numVertices_graphSubset
  have hgbits0 := computableInPolyTime_graphBits_graphSubset
  have hsbits0 := computableInPolyTime_subsetBits_graphSubset
  have hn1_0 : ComputableInPolyTime encodeGraphSubset unaryUnit (fun I ↦ I.graph.1 + 1) :=
    hn0.comp computableInPolyTime_succ_unary
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hn0
  have hn1_1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1 + 1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hn1_0
  have hu1 : ComputableInPolyTime enc1 unaryUnit (fun p : GraphSubsetInstance × ℕ ↦ p.2) :=
    computableInPolyTime_snd encodeGraphSubset unaryUnit
  have hsbits_out : ComputableInPolyTime encodeGraphSubset (id : List Bool → List Bool)
      (fun I ↦ (List.range (I.graph.1 + 1)).map fun u ↦ decide (u < I.graph.1)) :=
    hn1_0.build_bool_list ((hu1.prodMk hn1).comp computableInPolyTime_lt_unary)
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.graph.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hn1
  have hgbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.graph) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeGraphSubset unaryUnit)).comp hgbits0
  have hsbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ subsetBits q.1.1) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeGraphSubset unaryUnit)).comp hsbits0
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphSubsetInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd encodeGraphSubset unaryUnit)
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphSubsetInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hult := (hu2.prodMk hn2).comp computableInPolyTime_lt_unary
  have hvlt := (hv2.prodMk hn2).comp computableInPolyTime_lt_unary
  have hueq := (hu2.prodMk hn2).comp computableInPolyTime_eq_unary
  have hveq := (hv2.prodMk hn2).comp computableInPolyTime_eq_unary
  have hidx_uv := (((hu2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hv2).comp
    computableInPolyTime_add_unary
  have hadjG := (hgbits2.prodMk hidx_uv).comp computableInPolyTime_list_getD
  have hsu := (hsbits2.prodMk hu2).comp computableInPolyTime_list_getD
  have hsv := (hsbits2.prodMk hv2).comp computableInPolyTime_list_getD
  have hadj := (((hult.and hvlt).and hadjG).or ((hueq.and hvlt).and hsv)).or
    ((hveq.and hult).and hsu)
  have hgbits_out := hn1_0.build_flatMap_bool (hn1_1.build_bool_list hadj)
  let rawEnc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hraw : ComputableInPolyTime encodeGraphSubset rawEnc _ := hgbits_out.prodMk hsbits_out
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have heq : encodeGraphSubset (colonyToDominion I) =
      rawEnc
        ((List.range (I.graph.1 + 1)).flatMap (fun u ↦
          (List.range (I.graph.1 + 1)).map (fun v ↦
            (((decide (u < I.graph.1) && decide (v < I.graph.1)) &&
              (SimpleGraph.encodeFinGraph I.graph).getD (u * I.graph.1 + v) false) ||
            ((decide (u = I.graph.1) && decide (v < I.graph.1)) &&
              (subsetBits I).getD v false)) ||
            ((decide (v = I.graph.1) && decide (u < I.graph.1)) &&
              (subsetBits I).getD u false))),
         (List.range (I.graph.1 + 1)).map fun u ↦ decide (u < I.graph.1)) := by
    rw [encodeGraphSubset_def]
    dsimp only [rawEnc]
    rw [encodeProdList_apply, encodeProdList_apply]
    congr 1
    · congr 1
      rw [SimpleGraph.encodeFinGraph_def]
      refine flatMap_finRange_eq_range_cd (I.graph.1 + 1) _ _ fun u ↦ ?_
      refine map_finRange_eq_range_cd (I.graph.1 + 1) _ _ fun v ↦ ?_
      classical
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      dsimp only [colonyToDominion]
      rw [or_assoc]
      refine or_congr ?_ (or_congr ?_ ?_)
      · constructor
        · rintro ⟨hu, hv, hadj⟩
          refine ⟨hu, hv, ?_⟩
          rw [encodeFinGraph_getD_entry_cd I.graph ⟨u.1, hu⟩ ⟨v.1, hv⟩]
          exact decide_eq_true hadj
        · rintro ⟨hu, hv, hbit⟩
          rw [encodeFinGraph_getD_entry_cd I.graph ⟨u.1, hu⟩ ⟨v.1, hv⟩] at hbit
          exact ⟨hu, hv, of_decide_eq_true hbit⟩
      · constructor
        · rintro ⟨hu, hv, hS⟩
          refine ⟨hu, hv, ?_⟩
          rw [subsetBits_getD_entry I ⟨v.1, hv⟩]
          exact decide_eq_true hS
        · rintro ⟨hu, hv, hbit⟩
          rw [subsetBits_getD_entry I ⟨v.1, hv⟩] at hbit
          exact ⟨hu, hv, of_decide_eq_true hbit⟩
      · constructor
        · rintro ⟨hv, hu, hS⟩
          refine ⟨hv, hu, ?_⟩
          rw [subsetBits_getD_entry I ⟨u.1, hu⟩]
          exact decide_eq_true hS
        · rintro ⟨hv, hu, hbit⟩
          rw [subsetBits_getD_entry I ⟨u.1, hu⟩] at hbit
          exact ⟨hv, hu, of_decide_eq_true hbit⟩
    · congr 1
      simp only [subsetBits_def, colonyToDominion]
      refine map_finRange_eq_range_cd (I.graph.1 + 1) _ _ fun u ↦ ?_
      rw [decide_eq_decide, Finset.mem_filter]
      simp
  simpa [heq] using hout

/-- Polynomial-time many-one reduction from `colonyLanguage` to `dominionLanguage`. -/
theorem polyTimeManyOneReducible_colony_dominion :
    PolyTimeManyOneReducible encodeGraphSubset encodeGraphSubset
      colonyLanguage dominionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨colonyToDominion, computableInPolyTime_colonyToDominion,
     fun I ↦ (colonyToDominion_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `dominionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_dominion :
    PolyTimeManyOneReducible encodeThreeSAT encodeGraphSubset
      threeSATLanguage dominionLanguage :=
  polyTimeManyOneReducible_threeSAT_colony.trans polyTimeManyOneReducible_colony_dominion

/-- `dominionLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeGraphSubset`. -/
theorem dominionLanguage_isNPHard : IsNPHard encodeGraphSubset dominionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_dominion

/-- **Theorem 6**: the Dominion decision problem is
$\mathrm{NP}$-complete. -/
theorem theorem_complexity_dominion : IsNPComplete encodeGraphSubset dominionLanguage :=
  IsNPComplete.of_manyOneReducible theorem_complexity_colony dominionLanguage_inNP
    polyTimeManyOneReducible_colony_dominion

/-- `nonDominionLanguage` belongs to `InCoNP encodeGraphSubset`. -/
theorem nonDominionLanguage_inCoNP : InCoNP encodeGraphSubset nonDominionLanguage := by
  rw [nonDominionLanguage_eq_compl_dominionLanguage, inCoNP_iff_compl_inNP, compl_compl]
  exact dominionLanguage_inNP

/-- `nonDominionLanguage` is unconditionally $\mathrm{coNP}$-hard under `encodeGraphSubset`. -/
theorem nonDominionLanguage_isCoNPHard : IsCoNPHard encodeGraphSubset nonDominionLanguage := by
  rw [nonDominionLanguage_eq_compl_dominionLanguage, isCoNPHard_iff_compl_isNPHard, compl_compl]
  exact dominionLanguage_isNPHard

/-- **Theorem 6 (Complement Form)**: the Non-Dominion decision problem is
$\mathrm{coNP}$-complete. -/
theorem nonDominionLanguage_isCoNPComplete :
    IsCoNPComplete encodeGraphSubset nonDominionLanguage := by
  rw [nonDominionLanguage_eq_compl_dominionLanguage, isCoNPComplete_iff_compl_isNPComplete,
    compl_compl]
  exact theorem_complexity_dominion

end DominionComplexity

end Papers.arxiv_2307_05216
