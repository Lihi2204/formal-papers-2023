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

public import PaperLib.Computability.Complexity.SharpP
public import Papers.arxiv_2307_05216.FixingWords

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Fixing Sets and the Appendix B Reduction (`Theorem 3`)

Formalization of fixing sets, $\mathrm{coNP}$ membership of `fixingSetLanguage`, the Appendix B
Non-Dominion-to-Fixing-Set gadget, and Theorem 3 (both unconditional $\mathrm{coNP}$-completeness
under Karp reductions and unconditional polynomial-time Turing $\mathrm{NP}$-hardness) of
Maximilien Gadouleau and David C. Kutner, *"Words fixing the kernel network and maximum independent
sets in graphs"* (`arXiv:2307.05216v1`).

## Main declarations

- **Fixing Set language and $\mathrm{coNP}$ membership**:
  `Papers.arxiv_2307_05216.IsFixingSet`,
  `Papers.arxiv_2307_05216.isFixingSet_iff_exists_fixes`,
  `Papers.arxiv_2307_05216.vertexCoverLanguage_inP`,
  `Papers.arxiv_2307_05216.fixingSetLanguage`,
  `Papers.arxiv_2307_05216.fixingSetLanguage_inCoNP`.
- **Appendix B Non-Dominion to Fixing Set gadget and Theorem 3**:
  `Papers.arxiv_2307_05216.FixingSetGadgetVertex`,
  `Papers.arxiv_2307_05216.fixingSetGadgetGraph`,
  `Papers.arxiv_2307_05216.fixingSetGadgetSet`,
  `Papers.arxiv_2307_05216.isVertexCover_fixingSetGadgetSet`,
  `Papers.arxiv_2307_05216.isFixingSet_fixingSetGadget_iff`,
  `Papers.arxiv_2307_05216.nonDominionToFixingSet`,
  `Papers.arxiv_2307_05216.nonDominionToFixingSet_mem_iff`,
  `Papers.arxiv_2307_05216.computableInPolyTime_nonDominionToFixingSet`,
  `Papers.arxiv_2307_05216.polyTimeManyOneReducible_nonDominion_fixingSet`,
  `Papers.arxiv_2307_05216.fixingSetLanguage_isCoNPComplete`,
  `Papers.arxiv_2307_05216.isNPHard_fixingSetLanguage_iff_inNP_subset_inCoNP`,
  `Papers.arxiv_2307_05216.langIndicator`,
  `Papers.arxiv_2307_05216.PolyTimeTuringReducibleLang`,
  `Papers.arxiv_2307_05216.IsTuringNPHard`,
  `Papers.arxiv_2307_05216.polyTimeTuringReducibleLang_compl`,
  `Papers.arxiv_2307_05216.theorem_complexity_fixing_set_turing`.

## Source correspondence

- Section 3 / Appendix B (`\label{theorem:complexity_fixing_set}`, lines 408, 869):
  `IsFixingSet`, `fixingSetLanguage`, `fixingSetGadgetGraph`, `isFixingSet_fixingSetGadget_iff`,
  `nonDominionToFixingSet`, `fixingSetLanguage_isCoNPComplete`,
  `isNPHard_fixingSetLanguage_iff_inNP_subset_inCoNP`, `theorem_complexity_fixing_set_turing`.

## Formalization Notes

None. (In Theorem 3, the authors call `Fixing Set` "NP-hard" because their polynomial-time
many-one reduction from `Non-Dominion` establishes intractability; under standard Karp reductions,
`Fixing Set` is unconditionally `coNP`-complete (`fixingSetLanguage_isCoNPComplete`) and many-one
`NP`-hard iff `NP ⊆ coNP`, while under polynomial-time Turing/Cook reductions it is unconditionally
Turing-`NP`-hard (`theorem_complexity_fixing_set_turing`).)
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph Computability
/-! ### 1. Fixing Sets and `InCoNP` Membership -/

section FixingSetDefs

variable {V : Type*}

/-- A subset `S : Set V` is a **fixing set** of `G` if `S` is both a vertex cover and a
non-dominion of `G` (equivalently on finite `S`, `S = [w]` for some word `w` fixing
$\mathrm{K}(G)$). -/
@[expose] def IsFixingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsVertexCover S ∧ IsNonDominion G S

lemma isFixingSet_def (G : SimpleGraph V) (S : Set V) :
    IsFixingSet G S = (G.IsVertexCover S ∧ IsNonDominion G S) := rfl

@[simp, grind =]
lemma isFixingSet_iff {G : SimpleGraph V} {S : Set V} :
    IsFixingSet G S ↔ G.IsVertexCover S ∧ IsNonDominion G S := Iff.rfl

/-- By Proposition 4, on any finite graph `G`, `IsFixingSet G S` holds if and only if there exists
a word `w` with `visited w = S` that fixes $\mathrm{K}(G)$. -/
theorem isFixingSet_iff_exists_fixes [Finite V] {G : SimpleGraph V} {S : Set V} :
    IsFixingSet G S ↔ ∃ w : List V, visited w = S ∧ Fixes (kernelNet G) w :=
  (proposition_fixing_sets G S).out 3 1

/-- The decision language **Fixing Set**: pairs `(G, S)` where `S` is a vertex cover and a
non-dominion of `G`. -/
@[expose] def fixingSetLanguage : Set GraphSubsetInstance :=
  {I | IsFixingSet I.graph.2 (I.subset : Set (Fin I.graph.1))}

lemma fixingSetLanguage_def :
    fixingSetLanguage =
      {I : GraphSubsetInstance | IsFixingSet I.graph.2 (I.subset : Set (Fin I.graph.1))} := rfl

@[simp, grind =]
lemma mem_fixingSetLanguage_iff {I : GraphSubsetInstance} :
    I ∈ fixingSetLanguage ↔ IsFixingSet I.graph.2 (I.subset : Set (Fin I.graph.1)) := Iff.rfl

private lemma getElem?_flatMap_const_fc {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_fc hf as k j hj

private lemma encodeFinGraph_getD_entry_fc (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const_fc (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range_fc {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range_fc {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private noncomputable def vcCheck (I : GraphSubsetInstance) : Bool :=
  (List.range I.graph.1).all fun u ↦
    (List.range I.graph.1).all fun v ↦
      !((SimpleGraph.encodeFinGraph I.graph).getD (u * I.graph.1 + v) false) ||
        ((subsetBits I).getD u false || (subsetBits I).getD v false)

/-- Vertex Cover on `GraphSubsetInstance` belongs to `InP encodeGraphSubset`. -/
theorem vertexCoverLanguage_inP :
    InP encodeGraphSubset
      {I : GraphSubsetInstance | I.graph.2.IsVertexCover (I.subset : Set (Fin I.graph.1))} := by
  let enc1 := encodeProdList encodeGraphSubset unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 := computableInPolyTime_numVertices_graphSubset
  have hgbits0 := computableInPolyTime_graphBits_graphSubset
  have hsbits0 := computableInPolyTime_subsetBits_graphSubset
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hn0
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
  have hidx_uv := (((hu2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hv2).comp
    computableInPolyTime_add_unary
  have hadj := (hgbits2.prodMk hidx_uv).comp computableInPolyTime_list_getD
  have hsu := (hsbits2.prodMk hu2).comp computableInPolyTime_list_getD
  have hsv := (hsbits2.prodMk hv2).comp computableInPolyTime_list_getD
  have hdec : ComputableInPolyTime encodeGraphSubset encodeBool vcCheck :=
    (hn0.forall_lt (hn1.forall_lt (hadj.not.or (hsu.or hsv)))).of_eq fun I ↦ by
      dsimp only [vcCheck, Function.comp_apply, id_eq]
  refine inP_iff.mpr ⟨vcCheck, fun I ↦ ?_, hdec⟩
  classical
  change I.graph.2.IsVertexCover (I.subset : Set (Fin I.graph.1)) ↔ _
  simp only [vcCheck, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range]
  constructor
  · intro hvc u hu v hv
    by_cases hadj_bit :
        (SimpleGraph.encodeFinGraph I.graph).getD (u * I.graph.1 + v) false = true
    · rw [encodeFinGraph_getD_entry_fc I.graph ⟨u, hu⟩ ⟨v, hv⟩, decide_eq_true_eq] at hadj_bit
      rcases hvc hadj_bit with huS | hvS
      · right; left; rw [subsetBits_getD_entry I ⟨u, hu⟩]; exact decide_eq_true huS
      · right; right; rw [subsetBits_getD_entry I ⟨v, hv⟩]; exact decide_eq_true hvS
    · left; exact Bool.eq_false_iff.mpr hadj_bit
  · intro hchk u v hadjG
    rcases hchk u.1 u.2 v.1 v.2 with hnot | hcov
    · have hbit := encodeFinGraph_getD_entry_fc I.graph u v
      change (SimpleGraph.encodeFinGraph I.graph).getD (u.1 * I.graph.1 + v.1) false = _ at hbit
      rw [hbit, decide_eq_true hadjG] at hnot
      exact Bool.noConfusion hnot
    · rcases hcov with hu_bit | hv_bit
      · rw [subsetBits_getD_entry I u, decide_eq_true_eq] at hu_bit
        exact Or.inl hu_bit
      · rw [subsetBits_getD_entry I v, decide_eq_true_eq] at hv_bit
        exact Or.inr hv_bit

/-- `fixingSetLanguage` belongs to `InCoNP encodeGraphSubset` (as the intersection of a language in
`InP` with `nonDominionLanguage ∈ InCoNP`). -/
theorem fixingSetLanguage_inCoNP : InCoNP encodeGraphSubset fixingSetLanguage := by
  rw [inCoNP_iff_compl_inNP]
  have hcompl :
      fixingSetLanguageᶜ =
        {I : GraphSubsetInstance | I.graph.2.IsVertexCover (I.subset : Set (Fin I.graph.1))}ᶜ ∪
          dominionLanguage := by
    ext I
    simp only [Set.mem_compl_iff, Set.mem_union, mem_fixingSetLanguage_iff, isFixingSet_iff,
      isNonDominion_iff, mem_dominionLanguage_iff]
    change ¬ (_ ∧ _) ↔ (¬ I.graph.2.IsVertexCover (I.subset : Set (Fin I.graph.1))) ∨ _
    tauto
  rw [hcompl]
  rcases inP_iff.mp vertexCoverLanguage_inP.compl with ⟨d, hdL, hdP⟩
  rcases inNP_iff.mp dominionLanguage_inNP with ⟨q, V, hVP, hVL⟩
  let enc := encodeProdList encodeGraphSubset (id : List Bool → List Bool)
  have hd_enc : ComputableInPolyTime enc encodeBool (fun p ↦ d p.1) :=
    (computableInPolyTime_fst encodeGraphSubset (id : List Bool → List Bool)).comp hdP
  refine inNP_iff.mpr ⟨q, fun p ↦ d p.1 || V p, hd_enc.or hVP, fun I ↦ ?_⟩
  simp only [Set.mem_union, hdL I, hVL I, Bool.or_eq_true]
  constructor
  · rintro (hd | ⟨w, hw, hV⟩)
    · exact ⟨[], Nat.zero_le _, Or.inl hd⟩
    · exact ⟨w, hw, Or.inr hV⟩
  · rintro ⟨w, hw, hd | hV⟩
    · exact Or.inl hd
    · exact Or.inr ⟨w, hw, hV⟩

end FixingSetDefs

/-! ### 2. Appendix B Gadget and Theorem 3 (`Fixing Set`) -/

section FixingSetGadget

variable {V : Type*}

/-- Abstract vertex carrier $\hat{V} = (V \setminus S) \times V$ of the Appendix B
Non-Dominion-to-Fixing-Set gadget:
for each $t \in T = V \setminus S$, the fiber $\{t\} \times V$ forms the component $G_t$ with
$\hat{t} = (t, t)$ and $V_t = \{(t, u) : u \neq t\}$. -/
abbrev FixingSetGadgetVertex (V : Type*) (S : Set V) : Type _ :=
  {t : V // t ∉ S} × V

/-- The Appendix B disjoint-union gadget graph $\hat{G} = \bigsqcup_{t \in V \setminus S} G_t$:
within component $t$, vertices $(t, a)$ and $(t, b)$ with $a, b \neq t$ inherit the edges of $G$,
while $\hat{t} = (t, t)$ is adjacent exclusively to $(t, s)$ for $s \in S \cap N_G(t)$. -/
def fixingSetGadgetGraph (G : SimpleGraph V) (S : Set V) :
    SimpleGraph (FixingSetGadgetVertex V S) where
  Adj x y :=
    x.1 = y.1 ∧
      ((x.2 ≠ x.1.1 ∧ y.2 ≠ x.1.1 ∧ G.Adj x.2 y.2) ∨
       (x.2 = x.1.1 ∧ y.2 ∈ S ∧ G.Adj x.1.1 y.2) ∨
       (y.2 = x.1.1 ∧ x.2 ∈ S ∧ G.Adj x.2 x.1.1))
  symm := ⟨fun x y ⟨ht, h⟩ ↦ by
    refine ⟨ht.symm, ?_⟩
    rw [← ht]
    rcases h with ⟨ha, hb, hadj⟩ | ⟨hx, hyS, hadj⟩ | ⟨hy, hxS, hadj⟩
    · exact Or.inl ⟨hb, ha, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hx, hyS, hadj.symm⟩)
    · exact Or.inr (Or.inl ⟨hy, hxS, hadj.symm⟩)⟩
  loopless := ⟨fun x ⟨_, h⟩ ↦ by
    rcases h with ⟨_, _, hadj⟩ | ⟨hx, _, hadj⟩ | ⟨hx, _, hadj⟩
    · exact G.loopless.irrefl x.2 hadj
    · exact G.loopless.irrefl x.1.1 (hx ▸ hadj)
    · exact G.loopless.irrefl x.1.1 (hx ▸ hadj)⟩

/-- The target subset $\hat{S} = \bigsqcup_{t \in V \setminus S} V_t = \{(t, u) : u \neq t\}$ in
the Appendix B gadget. -/
def fixingSetGadgetSet (S : Set V) : Set (FixingSetGadgetVertex V S) :=
  {x | x.2 ≠ x.1.1}

/-- $\hat{S}$ is always a vertex cover of `fixingSetGadgetGraph G S` because $\hat{V} \setminus
\hat{S} = \{(t, t) : t \notin S\}$ is edgeless. -/
theorem isVertexCover_fixingSetGadgetSet (G : SimpleGraph V) (S : Set V) :
    (fixingSetGadgetGraph G S).IsVertexCover (fixingSetGadgetSet S) := by
  rintro x y ⟨ht, h⟩
  change x.2 ≠ x.1.1 ∨ y.2 ≠ y.1.1
  rw [← ht]
  rcases h with ⟨hx, _, _⟩ | ⟨_, hyS, _⟩ | ⟨_, hxS, _⟩
  · exact Or.inl hx
  · exact Or.inr fun hy ↦ x.1.2 (hy ▸ hyS)
  · exact Or.inl fun hx ↦ x.1.2 (hx ▸ hxS)

/-- Exact correctness of the Appendix B gadget: $\hat{S}$ is a fixing set of $\hat{G}$ if and only
if $S$ is a non-dominion of $G$. -/
theorem isFixingSet_fixingSetGadget_iff (G : SimpleGraph V) (S : Set V) :
    IsFixingSet (fixingSetGadgetGraph G S) (fixingSetGadgetSet S) ↔ IsNonDominion G S := by
  rw [isFixingSet_iff, and_iff_right (isVertexCover_fixingSetGadgetSet G S),
    isNonDominion_iff, isNonDominion_iff, not_iff_not, isDominion_iff, isDominion_iff]
  constructor
  · rintro ⟨x, hxS, Ihat, hxI, hIind, hIsub⟩
    have hxt : x.2 = x.1.1 := Classical.not_not.mp hxS
    let t := x.1
    let I : Set V := {u : V | u ≠ t.1 ∧ (t, u) ∈ Ihat}
    refine ⟨t.1, t.2, I, fun ⟨hne, _⟩ ↦ hne rfl, ?_, ?_⟩
    · intro a ⟨hat, haI⟩ b ⟨hbt, hbI⟩ hab hadj
      exact hIind haI hbI (fun h ↦ hab (congrArg Prod.snd h))
        ⟨rfl, Or.inl ⟨hat, hbt, hadj⟩⟩
    · rintro s ⟨hsS, hadj_ts⟩
      have hst : s ≠ t.1 := fun h ↦ t.2 (h ▸ hsS)
      have hs_mem :
          (t, s) ∈ fixingSetGadgetSet S ∩ (fixingSetGadgetGraph G S).neighborSet x := by
        refine ⟨hst, rfl, Or.inr (Or.inl ⟨hxt, hsS, hadj_ts⟩)⟩
      obtain ⟨z, hzI, ⟨hzt, hzad⟩⟩ :=
        ((fixingSetGadgetGraph G S).mem_setNeighborSet Ihat (t, s)).mp (hIsub hs_mem)
      have hz1 : z.1 = t := hzt
      rcases z with ⟨tz, uz⟩
      dsimp only at hz1
      subst hz1
      rcases hzad with ⟨huz, _, hadj_uz⟩ | ⟨huz, _, _⟩ | ⟨hsz, _, _⟩
      · exact (G.mem_setNeighborSet I s).mpr ⟨uz, ⟨huz, hzI⟩, hadj_uz⟩
      · have hzx : (t, uz) = x := Prod.ext rfl (huz.trans hxt.symm)
        exact False.elim (hxI (hzx ▸ hzI))
      · exact False.elim (hst hsz)
  · rintro ⟨t, htS, I, htI, hIind, hIsub⟩
    let tSub : {v : V // v ∉ S} := ⟨t, htS⟩
    let x : FixingSetGadgetVertex V S := (tSub, t)
    let Ihat : Set (FixingSetGadgetVertex V S) := {z | z.1 = tSub ∧ z.2 ∈ I}
    have hxS : x ∉ fixingSetGadgetSet S := fun h ↦ h rfl
    have hxI : x ∉ Ihat := fun ⟨_, h⟩ ↦ htI h
    refine ⟨x, hxS, Ihat, hxI, ?_, ?_⟩
    · rintro a ⟨hat, haI⟩ b ⟨hbt, hbI⟩ hab ⟨_, hadj⟩
      have ha_ne : a.2 ≠ t := fun h ↦ htI (h ▸ haI)
      have hb_ne : b.2 ≠ t := fun h ↦ htI (h ▸ hbI)
      rw [hat] at hadj
      rcases hadj with ⟨_, _, hadjG⟩ | ⟨ha_eq, _, _⟩ | ⟨hb_eq, _, _⟩
      · exact hIind haI hbI (fun h ↦ hab (Prod.ext (hat.trans hbt.symm) h)) hadjG
      · exact False.elim (ha_ne ha_eq)
      · exact False.elim (hb_ne hb_eq)
    · rintro y ⟨hyS, hxy, hadj_xy⟩
      rcases y with ⟨ty, uy⟩
      dsimp only [x] at hxy
      subst hxy
      rcases hadj_xy with ⟨hx_ne, _, _⟩ | ⟨_, huyS, hadj_tu⟩ | ⟨huy_eq, _, _⟩
      · exact False.elim (hx_ne rfl)
      · obtain ⟨w, hwI, hadj_wu⟩ := (G.mem_setNeighborSet I uy).mp (hIsub ⟨huyS, hadj_tu⟩)
        have hwt : w ≠ t := fun h ↦ htI (h ▸ hwI)
        exact ((fixingSetGadgetGraph G S).mem_setNeighborSet Ihat (tSub, uy)).mpr
          ⟨(tSub, w), ⟨rfl, hwI⟩, rfl, Or.inl ⟨hwt, hyS, hadj_wu⟩⟩
      · exact False.elim (hyS huy_eq)

/-- Encoding-level Appendix B Karp reduction from `nonDominionLanguage` to `fixingSetLanguage` on
`Fin (n * n)`: for each `t : Fin n`, block `{t * n + u | u : Fin n}` is an isolated edgeless block
inside `Ŝ` when `t ∈ S` (handling `T = ∅` uniformly), and realizes component `G_t` with
`\hat{t} = t * n + t ∉ Ŝ` and `V_t = {t * n + u | u ≠ t} ⊆ Ŝ` when `t ∉ S`. -/
def nonDominionToFixingSet (I : GraphSubsetInstance) : GraphSubsetInstance where
  graph :=
    ⟨I.graph.1 * I.graph.1,
      { Adj := fun p q ↦
          ∃ hn : 0 < I.graph.1,
            let tp : Fin I.graph.1 := ⟨p.1 / I.graph.1, Nat.div_lt_of_lt_mul p.2⟩
            let up : Fin I.graph.1 := ⟨p.1 % I.graph.1, Nat.mod_lt _ hn⟩
            let tq : Fin I.graph.1 := ⟨q.1 / I.graph.1, Nat.div_lt_of_lt_mul q.2⟩
            let uq : Fin I.graph.1 := ⟨q.1 % I.graph.1, Nat.mod_lt _ hn⟩
            tp = tq ∧ tp ∉ I.subset ∧
              ((up ≠ tp ∧ uq ≠ tp ∧ I.graph.2.Adj up uq) ∨
               (up = tp ∧ uq ∈ I.subset ∧ I.graph.2.Adj tp uq) ∨
               (uq = tp ∧ up ∈ I.subset ∧ I.graph.2.Adj up tp))
        symm := ⟨fun p q ⟨hn, htp, htS, h⟩ ↦ by
          refine ⟨hn, htp.symm, htp ▸ htS, ?_⟩
          rcases h with ⟨hup, huq, hadj⟩ | ⟨hup, huqS, hadj⟩ | ⟨huq, hupS, hadj⟩
          · exact Or.inl ⟨htp ▸ huq, htp ▸ hup, hadj.symm⟩
          · exact Or.inr (Or.inr ⟨htp ▸ hup, huqS, htp ▸ hadj.symm⟩)
          · exact Or.inr (Or.inl ⟨htp ▸ huq, hupS, htp ▸ hadj.symm⟩)⟩
        loopless := ⟨fun p ⟨hn, _, _, h⟩ ↦ by
          rcases h with ⟨_, _, hadj⟩ | ⟨hup, _, hadj⟩ | ⟨hup, _, hadj⟩
          · exact I.graph.2.loopless.irrefl _ hadj
          · exact I.graph.2.loopless.irrefl _ (hup ▸ hadj)
          · exact I.graph.2.loopless.irrefl _ (hup ▸ hadj)⟩ }⟩
  subset :=
    Finset.univ.filter fun p : Fin (I.graph.1 * I.graph.1) ↦
      p.1 / I.graph.1 ≠ p.1 % I.graph.1 ∨
        ∃ _ : 0 < I.graph.1,
          (⟨p.1 / I.graph.1, Nat.div_lt_of_lt_mul p.2⟩ : Fin I.graph.1) ∈ I.subset

private lemma pair_div_mod {n : ℕ} (hn : 0 < n) (t u : Fin n) :
    (t.1 * n + u.1) / n = t.1 ∧ (t.1 * n + u.1) % n = u.1 ∧ t.1 * n + u.1 < n * n := by
  refine ⟨?_, ?_, by nlinarith [t.2, u.2]⟩
  · rw [Nat.mul_comm t.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt u.2, add_zero]
  · rw [Nat.mul_comm t.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]

private lemma mem_nonDominionToFixingSet_subset_iff (I : GraphSubsetInstance)
    (p : Fin (nonDominionToFixingSet I).graph.1) :
    p ∈ (nonDominionToFixingSet I).subset ↔
      p.1 / I.graph.1 ≠ p.1 % I.graph.1 ∨
        ∃ _ : 0 < I.graph.1,
          (⟨p.1 / I.graph.1, Nat.div_lt_of_lt_mul p.2⟩ : Fin I.graph.1) ∈ I.subset :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- Exact soundness and completeness of `nonDominionToFixingSet`:
`nonDominionToFixingSet I ∈ fixingSetLanguage ↔ I ∈ nonDominionLanguage`. -/
theorem nonDominionToFixingSet_mem_iff (I : GraphSubsetInstance) :
    nonDominionToFixingSet I ∈ fixingSetLanguage ↔ I ∈ nonDominionLanguage := by
  rcases I with ⟨⟨n, G⟩, S⟩
  have hvc :
      (nonDominionToFixingSet ⟨⟨n, G⟩, S⟩).graph.2.IsVertexCover
        ((nonDominionToFixingSet ⟨⟨n, G⟩, S⟩).subset :
          Set (Fin (nonDominionToFixingSet ⟨⟨n, G⟩, S⟩).graph.1)) := by
    rintro p q ⟨hn, htp, htS, h⟩
    have hmem : ∀ r : Fin (n * n),
        r.1 / n ≠ r.1 % n → r ∈ (nonDominionToFixingSet ⟨⟨n, G⟩, S⟩).subset := fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl hr⟩
    rcases h with ⟨hup, _, _⟩ | ⟨_, huqS, _⟩ | ⟨_, hupS, _⟩
    · exact Or.inl (hmem p fun heq ↦ hup (Fin.ext heq.symm))
    · refine Or.inr (hmem q fun heq ↦ htS ?_)
      have hq_eq : (⟨q.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩ :=
        Fin.ext (heq.symm.trans (congrArg Fin.val htp.symm))
      exact hq_eq ▸ huqS
    · exact Or.inl (hmem p fun heq ↦
        have hp_eq : (⟨p.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩ :=
          Fin.ext heq.symm
        htS (hp_eq ▸ hupS))
  rw [mem_fixingSetLanguage_iff, isFixingSet_iff, and_iff_right hvc,
    mem_nonDominionLanguage_iff, isNonDominion_iff, isNonDominion_iff, not_iff_not,
    isDominion_iff, isDominion_iff]
  dsimp only [nonDominionToFixingSet]
  constructor
  · rintro ⟨p, hpS, Ihat, hpI, hIind, hIsub⟩
    have hn : 0 < n := by
      by_contra hn0
      have hp2 := p.2
      simp [Nat.eq_zero_of_not_pos hn0] at hp2
    have hp_not :
        ¬ (p.1 / n ≠ p.1 % n ∨
            ∃ hn' : 0 < n,
              (⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩ : Fin n) ∈ S) :=
      fun h ↦ hpS (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
    push Not at hp_not
    rcases hp_not with ⟨hp_diag, hp_notS⟩
    let t : Fin n := ⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩
    have htS : t ∉ S := hp_notS hn
    have hpt : p = ⟨t.1 * n + t.1, (pair_div_mod hn t t).2.2⟩ := by
      ext
      dsimp only [t]
      have hdiv := Nat.div_add_mod p.1 n
      rw [← hp_diag, Nat.mul_comm] at hdiv
      exact hdiv.symm
    let K : Set (Fin n) :=
      {u : Fin n | u ≠ t ∧ (⟨t.1 * n + u.1, (pair_div_mod hn t u).2.2⟩ : Fin (n * n)) ∈ Ihat}
    refine ⟨t, htS, K, fun ⟨hne, _⟩ ↦ hne rfl, ?_, ?_⟩
    · intro a ⟨hat, haI⟩ b ⟨hbt, hbI⟩ hab hadjG
      refine hIind haI hbI (fun h ↦ hab ?_) ⟨hn, ?_⟩
      · have hval : t.1 * n + a.1 = t.1 * n + b.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · have hpa := pair_div_mod hn t a
        have hpb := pair_div_mod hn t b
        have hta : (⟨(t.1 * n + a.1) / n, Nat.div_lt_of_lt_mul hpa.2.2⟩ : Fin n) = t :=
          Fin.ext hpa.1
        have htb : (⟨(t.1 * n + b.1) / n, Nat.div_lt_of_lt_mul hpb.2.2⟩ : Fin n) = t :=
          Fin.ext hpb.1
        have hua : (⟨(t.1 * n + a.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = a := Fin.ext hpa.2.1
        have hub : (⟨(t.1 * n + b.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = b := Fin.ext hpb.2.1
        rw [hta, htb, hua, hub]
        exact ⟨rfl, htS, Or.inl ⟨hat, hbt, hadjG⟩⟩
    · rintro s ⟨hsS, hadj_ts⟩
      have hst : s ≠ t := fun h ↦ htS (h ▸ hsS)
      let ps : Fin (n * n) := ⟨t.1 * n + s.1, (pair_div_mod hn t s).2.2⟩
      have hps_dm := pair_div_mod hn t s
      have hps_S : ps ∈ (Finset.univ.filter fun r : Fin (n * n) ↦
          r.1 / n ≠ r.1 % n ∨
            ∃ hn' : 0 < n, (⟨r.1 / n, Nat.div_lt_of_lt_mul r.2⟩ : Fin n) ∈ S) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ ps, Or.inl ?_⟩
        dsimp only [ps]
        rw [hps_dm.1, hps_dm.2.1]
        exact fun h ↦ hst (Fin.ext h.symm)
      have hadj_pps : (nonDominionToFixingSet ⟨⟨n, G⟩, S⟩).graph.2.Adj p ps := by
        refine ⟨hn, ?_⟩
        have htp : (⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩ : Fin n) = t := rfl
        have hup : (⟨p.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = t := Fin.ext hp_diag.symm
        have htps : (⟨ps.1 / n, Nat.div_lt_of_lt_mul ps.2⟩ : Fin n) = t := Fin.ext hps_dm.1
        have hups : (⟨ps.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = s := Fin.ext hps_dm.2.1
        rw [htp, hup, htps, hups]
        exact ⟨rfl, htS, Or.inr (Or.inl ⟨rfl, hsS, hadj_ts⟩)⟩
      obtain ⟨z, hzI, ⟨_, htz, _, hzad⟩⟩ :=
        ((nonDominionToFixingSet ⟨⟨n, G⟩, S⟩).graph.2.mem_setNeighborSet Ihat ps).mp
          (hIsub ⟨hps_S, hadj_pps⟩)
      have htz' : (⟨z.1 / n, Nat.div_lt_of_lt_mul z.2⟩ : Fin n) =
          t := htz.trans (Fin.ext hps_dm.1)
      let uz : Fin n := ⟨z.1 % n, Nat.mod_lt _ hn⟩
      have hz_eq : z = ⟨t.1 * n + uz.1, (pair_div_mod hn t uz).2.2⟩ := by
        ext
        have hdiv := Nat.div_add_mod z.1 n
        have hzd : z.1 / n = t.1 := congrArg Fin.val htz'
        dsimp only [uz]
        rw [hzd, Nat.mul_comm] at hdiv
        exact hdiv.symm
      have hups : (⟨ps.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = s := Fin.ext hps_dm.2.1
      rw [htz', hups] at hzad
      rcases hzad with ⟨huz_ne, _, hadj_uz⟩ | ⟨huz_eq, _, _⟩ | ⟨hs_eq, _, _⟩
      · exact (G.mem_setNeighborSet K s).mpr ⟨uz, ⟨huz_ne, hz_eq ▸ hzI⟩, hadj_uz⟩
      · have hzp : z = p := Fin.ext (by
          have h1 := congrArg Fin.val hz_eq
          have h2 := congrArg Fin.val hpt
          have h3 : uz.1 = t.1 := congrArg Fin.val huz_eq
          dsimp at h1 h2
          rw [h1, h2, h3])
        exact False.elim (hpI (hzp ▸ hzI))
      · exact False.elim (hst hs_eq)
  · rintro ⟨t, htS, K, htK, hKind, hKsub⟩
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) t.2
    let p : Fin (n * n) := ⟨t.1 * n + t.1, (pair_div_mod hn t t).2.2⟩
    have hp_dm := pair_div_mod hn t t
    have hpS : p ∉ (Finset.univ.filter fun r : Fin (n * n) ↦
        r.1 / n ≠ r.1 % n ∨
          ∃ hn' : 0 < n, (⟨r.1 / n, Nat.div_lt_of_lt_mul r.2⟩ : Fin n) ∈ S :
          Set (Fin (n * n))) := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with hne | ⟨_, hmemS⟩
      · dsimp only [p] at hne
        rw [hp_dm.1, hp_dm.2.1] at hne
        exact hne rfl
      · have htp : (⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩ : Fin n) = t := Fin.ext hp_dm.1
        exact htS (htp ▸ hmemS)
    let Ihat : Set (Fin (n * n)) :=
      {z : Fin (n * n) | z.1 / n = t.1 ∧ ⟨z.1 % n, Nat.mod_lt _ hn⟩ ∈ K}
    have hpI : p ∉ Ihat := by
      rintro ⟨_, hmod⟩
      have hup : (⟨p.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = t := Fin.ext hp_dm.2.1
      exact htK (hup ▸ hmod)
    refine ⟨p, hpS, Ihat, hpI, ?_, ?_⟩
    · rintro a ⟨hat, haK⟩ b ⟨hbt, hbK⟩ hab ⟨_, _, _, hadj⟩
      have hta : (⟨a.1 / n, Nat.div_lt_of_lt_mul a.2⟩ : Fin n) = t := Fin.ext hat
      have htb : (⟨b.1 / n, Nat.div_lt_of_lt_mul b.2⟩ : Fin n) = t := Fin.ext hbt
      let ua : Fin n := ⟨a.1 % n, Nat.mod_lt _ hn⟩
      let ub : Fin n := ⟨b.1 % n, Nat.mod_lt _ hn⟩
      have hua_ne : ua ≠ t := fun h ↦ htK (h ▸ haK)
      have hub_ne : ub ≠ t := fun h ↦ htK (h ▸ hbK)
      have huab : ua ≠ ub := fun h ↦ hab (by
        ext
        have ha_div := Nat.div_add_mod a.1 n
        have hb_div := Nat.div_add_mod b.1 n
        have hmod : a.1 % n = b.1 % n := congrArg Fin.val h
        rw [hat.trans hbt.symm, hmod] at ha_div
        exact ha_div.symm.trans hb_div)
      rw [hta] at hadj
      rcases hadj with ⟨_, _, hadjG⟩ | ⟨hua_eq, _, _⟩ | ⟨hub_eq, _, _⟩
      · exact hKind haK hbK huab hadjG
      · exact False.elim (hua_ne hua_eq)
      · exact False.elim (hub_ne hub_eq)
    · rintro q ⟨hqS, _, htq, _, hadj⟩
      have htp : (⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩ : Fin n) = t := Fin.ext hp_dm.1
      have hup : (⟨p.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = t := Fin.ext hp_dm.2.1
      let uq : Fin n := ⟨q.1 % n, Nat.mod_lt _ hn⟩
      have htq' : q.1 / n = t.1 := congrArg Fin.val (htq.symm.trans htp)
      have huq_ne : uq ≠ t := by
        rcases (Finset.mem_filter.mp hqS).2 with hne | ⟨_, hmemS⟩
        · exact fun h ↦ hne (htq'.trans (congrArg Fin.val h).symm)
        · have htq_fin : (⟨q.1 / n, Nat.div_lt_of_lt_mul q.2⟩ : Fin n) = t := Fin.ext htq'
          exact False.elim (htS (htq_fin ▸ hmemS))
      rw [htp, hup] at hadj
      rcases hadj with ⟨ht_ne, _, _⟩ | ⟨_, huqS, hadj_tu⟩ | ⟨huq_eq, _, _⟩
      · exact False.elim (ht_ne rfl)
      · obtain ⟨w, hwK, hadj_wu⟩ := (G.mem_setNeighborSet K uq).mp (hKsub ⟨huqS, hadj_tu⟩)
        have hwt : w ≠ t := fun h ↦ htK (h ▸ hwK)
        let pw : Fin (n * n) := ⟨t.1 * n + w.1, (pair_div_mod hn t w).2.2⟩
        have hpw_dm := pair_div_mod hn t w
        have hpw_I : pw ∈ Ihat := by
          refine ⟨hpw_dm.1, ?_⟩
          have huw : (⟨pw.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = w := Fin.ext hpw_dm.2.1
          exact huw ▸ hwK
        refine ((nonDominionToFixingSet ⟨⟨n, G⟩, S⟩).graph.2.mem_setNeighborSet Ihat q).mpr
          ⟨pw, hpw_I, hn, ?_⟩
        have htpw : (⟨pw.1 / n, Nat.div_lt_of_lt_mul pw.2⟩ : Fin n) = t := Fin.ext hpw_dm.1
        have hupw : (⟨pw.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = w := Fin.ext hpw_dm.2.1
        have htq_fin : (⟨q.1 / n, Nat.div_lt_of_lt_mul q.2⟩ : Fin n) = t := Fin.ext htq'
        rw [htpw, hupw, htq_fin]
        exact ⟨rfl, htS, Or.inl ⟨hwt, huq_ne, hadj_wu⟩⟩
      · exact False.elim (huq_ne huq_eq)

/-- `nonDominionToFixingSet` is computable in polynomial time from `encodeGraphSubset` to
`encodeGraphSubset`. -/
theorem computableInPolyTime_nonDominionToFixingSet :
    ComputableInPolyTime encodeGraphSubset encodeGraphSubset nonDominionToFixingSet := by
  let enc1 := encodeProdList encodeGraphSubset unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 := computableInPolyTime_numVertices_graphSubset
  have hgbits0 := computableInPolyTime_graphBits_graphSubset
  have hsbits0 := computableInPolyTime_subsetBits_graphSubset
  have hN0 : ComputableInPolyTime encodeGraphSubset unaryUnit (fun I ↦ I.graph.1 * I.graph.1) :=
    (hn0.prodMk hn0).comp computableInPolyTime_mul_unary
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hn0
  have hN1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1 * p.1.graph.1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hN0
  have hsbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ subsetBits p.1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hsbits0
  have hp1 : ComputableInPolyTime enc1 unaryUnit (fun p : GraphSubsetInstance × ℕ ↦ p.2) :=
    computableInPolyTime_snd encodeGraphSubset unaryUnit
  have hp1_div := (hp1.prodMk hn1).comp computableInPolyTime_div_unary
  have hp1_mod := (hp1.prodMk hn1).comp computableInPolyTime_mod_unary
  have hp1_neq := ((hp1_div.prodMk hp1_mod).comp computableInPolyTime_eq_unary).not
  have hn1_pos := ((computableInPolyTime_const enc1 unaryUnit 0).prodMk hn1).comp
    computableInPolyTime_lt_unary
  have htp1_inS := (hsbits1.prodMk hp1_div).comp computableInPolyTime_list_getD
  have hsbits_out := hN0.build_bool_list (hp1_neq.or (hn1_pos.and htp1_inS))
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.graph.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hn1
  have hgbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.graph) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeGraphSubset unaryUnit)).comp hgbits0
  have hsbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ subsetBits q.1.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hsbits1
  have hp2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphSubsetInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd encodeGraphSubset unaryUnit)
  have hq2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphSubsetInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hn2_pos := ((computableInPolyTime_const enc2 unaryUnit 0).prodMk hn2).comp
    computableInPolyTime_lt_unary
  have htp := (hp2.prodMk hn2).comp computableInPolyTime_div_unary
  have hup := (hp2.prodMk hn2).comp computableInPolyTime_mod_unary
  have htq := (hq2.prodMk hn2).comp computableInPolyTime_div_unary
  have huq := (hq2.prodMk hn2).comp computableInPolyTime_mod_unary
  have htp_eq_tq := (htp.prodMk htq).comp computableInPolyTime_eq_unary
  have htp_notS := ((hsbits2.prodMk htp).comp computableInPolyTime_list_getD).not
  have hup_eq_tp := (hup.prodMk htp).comp computableInPolyTime_eq_unary
  have huq_eq_tp := (huq.prodMk htp).comp computableInPolyTime_eq_unary
  have hup_inS := (hsbits2.prodMk hup).comp computableInPolyTime_list_getD
  have huq_inS := (hsbits2.prodMk huq).comp computableInPolyTime_list_getD
  have hidx_upuq := (((hup.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk huq).comp
    computableInPolyTime_add_unary
  have hidx_tpuq := (((htp.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk huq).comp
    computableInPolyTime_add_unary
  have hidx_uptp := (((hup.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk htp).comp
    computableInPolyTime_add_unary
  have hadj_upuq := (hgbits2.prodMk hidx_upuq).comp computableInPolyTime_list_getD
  have hadj_tpuq := (hgbits2.prodMk hidx_tpuq).comp computableInPolyTime_list_getD
  have hadj_uptp := (hgbits2.prodMk hidx_uptp).comp computableInPolyTime_list_getD
  have hc1 := (hup_eq_tp.not.and huq_eq_tp.not).and hadj_upuq
  have hc2 := (hup_eq_tp.and huq_inS).and hadj_tpuq
  have hc3 := (huq_eq_tp.and hup_inS).and hadj_uptp
  have hadj_out := ((hn2_pos.and htp_eq_tq).and htp_notS).and ((hc1.or hc2).or hc3)
  have hgbits_out := hN0.build_flatMap_bool (hN1.build_bool_list hadj_out)
  let rawEnc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hraw : ComputableInPolyTime encodeGraphSubset rawEnc _ := hgbits_out.prodMk hsbits_out
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have heq : encodeGraphSubset (nonDominionToFixingSet I) =
      rawEnc
        ((List.range (I.graph.1 * I.graph.1)).flatMap (fun p ↦
          (List.range (I.graph.1 * I.graph.1)).map (fun q ↦
            (((decide (0 < I.graph.1) && decide (p / I.graph.1 = q / I.graph.1)) &&
              !((subsetBits I).getD (p / I.graph.1) false)) &&
              ((((!decide (p % I.graph.1 = p / I.graph.1) &&
                  !decide (q % I.graph.1 = p / I.graph.1)) &&
                  (SimpleGraph.encodeFinGraph I.graph).getD
                    ((p % I.graph.1) * I.graph.1 + q % I.graph.1) false) ||
                ((decide (p % I.graph.1 = p / I.graph.1) &&
                  (subsetBits I).getD (q % I.graph.1) false) &&
                  (SimpleGraph.encodeFinGraph I.graph).getD
                    ((p / I.graph.1) * I.graph.1 + q % I.graph.1) false)) ||
               ((decide (q % I.graph.1 = p / I.graph.1) &&
                 (subsetBits I).getD (p % I.graph.1) false) &&
                 (SimpleGraph.encodeFinGraph I.graph).getD
                   ((p % I.graph.1) * I.graph.1 + p / I.graph.1) false))))),
         (List.range (I.graph.1 * I.graph.1)).map fun p ↦
           !decide (p / I.graph.1 = p % I.graph.1) ||
             (decide (0 < I.graph.1) && (subsetBits I).getD (p / I.graph.1) false)) := by
    rw [encodeGraphSubset_def]
    dsimp only [rawEnc]
    rw [encodeProdList_apply, encodeProdList_apply]
    congr 1
    · congr 1
      rw [SimpleGraph.encodeFinGraph_def]
      refine flatMap_finRange_eq_range_fc (I.graph.1 * I.graph.1) _ _ fun p ↦ ?_
      refine map_finRange_eq_range_fc (I.graph.1 * I.graph.1) _ _ fun q ↦ ?_
      classical
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, and_assoc]
      dsimp only [nonDominionToFixingSet]
      constructor
      · rintro ⟨hn, htp, htS, hcases⟩
        let tp : Fin I.graph.1 := ⟨p.1 / I.graph.1, Nat.div_lt_of_lt_mul p.2⟩
        let up : Fin I.graph.1 := ⟨p.1 % I.graph.1, Nat.mod_lt _ hn⟩
        let uq : Fin I.graph.1 := ⟨q.1 % I.graph.1, Nat.mod_lt _ hn⟩
        refine ⟨hn, congrArg Fin.val htp, ?_, ?_⟩
        · rw [subsetBits_getD_entry I tp]; exact decide_eq_false htS
        · rw [or_assoc]
          rcases hcases with ⟨h1, h2, hadj⟩ | ⟨h1, h2, hadj⟩ | ⟨h1, h2, hadj⟩
          · left
            refine ⟨fun h ↦ h1 (Fin.ext h), fun h ↦ h2 (Fin.ext h), ?_⟩
            rw [encodeFinGraph_getD_entry_fc I.graph up uq]; exact decide_eq_true hadj
          · right; left
            refine ⟨congrArg Fin.val h1, ?_, ?_⟩
            · rw [subsetBits_getD_entry I uq]; exact decide_eq_true h2
            · rw [encodeFinGraph_getD_entry_fc I.graph tp uq]; exact decide_eq_true hadj
          · right; right
            refine ⟨congrArg Fin.val h1, ?_, ?_⟩
            · rw [subsetBits_getD_entry I up]; exact decide_eq_true h2
            · rw [encodeFinGraph_getD_entry_fc I.graph up tp]; exact decide_eq_true hadj
      · rintro ⟨hn, htp, htS, hcases⟩
        let tp : Fin I.graph.1 := ⟨p.1 / I.graph.1, Nat.div_lt_of_lt_mul p.2⟩
        let up : Fin I.graph.1 := ⟨p.1 % I.graph.1, Nat.mod_lt _ hn⟩
        let uq : Fin I.graph.1 := ⟨q.1 % I.graph.1, Nat.mod_lt _ hn⟩
        rw [subsetBits_getD_entry I tp, decide_eq_false_iff_not] at htS
        refine ⟨hn, Fin.ext htp, htS, ?_⟩
        rcases hcases with (⟨h1, h2, hadj⟩ | ⟨h1, h2, hadj⟩) | ⟨h1, h2, hadj⟩
        · rw [encodeFinGraph_getD_entry_fc I.graph up uq, decide_eq_true_eq] at hadj
          exact Or.inl ⟨fun h ↦ h1 (congrArg Fin.val h), fun h ↦ h2 (congrArg Fin.val h), hadj⟩
        · rw [subsetBits_getD_entry I uq, decide_eq_true_eq] at h2
          rw [encodeFinGraph_getD_entry_fc I.graph tp uq, decide_eq_true_eq] at hadj
          exact Or.inr (Or.inl ⟨Fin.ext h1, h2, hadj⟩)
        · rw [subsetBits_getD_entry I up, decide_eq_true_eq] at h2
          rw [encodeFinGraph_getD_entry_fc I.graph up tp, decide_eq_true_eq] at hadj
          exact Or.inr (Or.inr ⟨Fin.ext h1, h2, hadj⟩)
    · congr 1
      dsimp only [id_eq]
      refine List.ext_getElem (by simp [nonDominionToFixingSet]) fun i hi₁ hi₂ ↦ ?_
      have hi : i < I.graph.1 * I.graph.1 := by simpa using hi₂
      have hi1' : i < (nonDominionToFixingSet I).graph.1 := by simpa using hi₁
      have h1 : (subsetBits (nonDominionToFixingSet I))[i] =
          (subsetBits (nonDominionToFixingSet I)).getD i false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]
        rfl
      have hent := subsetBits_getD_entry (nonDominionToFixingSet I) ⟨i, hi1'⟩
      change (subsetBits (nonDominionToFixingSet I)).getD i false = _ at hent
      rw [h1, hent]
      apply Bool.eq_iff_iff.mpr
      simp only [List.getElem_map, List.getElem_range, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq]
      rw [mem_nonDominionToFixingSet_subset_iff]
      by_cases hn : 0 < I.graph.1
      · rw [subsetBits_getD_entry I ⟨i / I.graph.1, Nat.div_lt_of_lt_mul hi⟩,
          decide_eq_true_eq]
        simp [hn]
      · simp [hn]
  simpa [heq] using hout

/-- Polynomial-time many-one reduction from `nonDominionLanguage` to `fixingSetLanguage`. -/
theorem polyTimeManyOneReducible_nonDominion_fixingSet :
    PolyTimeManyOneReducible encodeGraphSubset encodeGraphSubset
      nonDominionLanguage fixingSetLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨nonDominionToFixingSet, computableInPolyTime_nonDominionToFixingSet,
     fun I ↦ (nonDominionToFixingSet_mem_iff I).symm⟩

/-- **Theorem 3 ($\mathrm{coNP}$-completeness under Karp reductions)**: `fixingSetLanguage` is
unconditionally $\mathrm{coNP}$-complete. -/
theorem fixingSetLanguage_isCoNPComplete :
    IsCoNPComplete encodeGraphSubset fixingSetLanguage :=
  nonDominionLanguage_isCoNPComplete.of_reducible fixingSetLanguage_inCoNP
    polyTimeManyOneReducible_nonDominion_fixingSet

/-- Because `fixingSetLanguage` is $\mathrm{coNP}$-complete, it is many-one (Karp)
$\mathrm{NP}$-hard if and only if $\mathrm{NP} \subseteq \mathrm{coNP}$ on `GraphSubsetInstance`. -/
theorem isNPHard_fixingSetLanguage_iff_inNP_subset_inCoNP :
    IsNPHard encodeGraphSubset fixingSetLanguage ↔
      ∀ L : Set GraphSubsetInstance,
        InNP encodeGraphSubset L → InCoNP encodeGraphSubset L := by
  constructor
  · intro hhard L hL
    exact InCoNP.of_manyOneReducible (isNPHard_iff.mp hhard L hL) fixingSetLanguage_inCoNP
  · intro hsub
    rw [isNPHard_iff]
    intro L hL
    exact isCoNPHard_iff.mp fixingSetLanguage_isCoNPComplete.2 L (hsub L hL)

/-! #### Polynomial-Time Turing (Cook) $\mathrm{NP}$-Hardness of `Fixing Set` -/

/-- Indicator counting function `1_L : α → ℕ` of a decision language `L : Set α`. -/
noncomputable def langIndicator {α : Type*} (L : Set α) (x : α) : ℕ :=
  by classical exact if x ∈ L then 1 else 0

/-- Polynomial-time Turing (Cook) reducibility between decision languages (`L₁ ≤_T^p L₂`):
the indicator function of `L₁` is polynomial-time Turing reducible to the indicator function of
`L₂` via `OracleFinTM2`. -/
def PolyTimeTuringReducibleLang {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : Prop :=
  PolyTimeTuringReducibleFun ea eb (langIndicator L₁) (langIndicator L₂)

/-- Polynomial-time Turing $\mathrm{NP}$-hardness: every language `L'` in `InNP ea` is
polynomial-time Turing reducible to `L`. -/
def IsTuringNPHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InNP ea L' → PolyTimeTuringReducibleLang ea ea L' L

private lemma encodeBinaryNat_langIndicator {α : Type*} (L : Set α) (x : α) :
    encodeBinaryNat (langIndicator L x) =
      by classical exact if x ∈ L then [true] else [] := by
  classical
  dsimp only [langIndicator]
  by_cases hx : x ∈ L <;> simp [hx, encodeBinaryNat_def]

private lemma oracleFinTM2_initList_stk_self (tm : Turing.OracleFinTM2)
    (s : List (tm.Γ tm.k₀)) : (tm.initList s).stk tm.k₀ = s := by
  change (@dite (List (tm.Γ tm.k₀)) (tm.k₀ = tm.k₀) (tm.kDecidableEq tm.k₀ tm.k₀)
    (fun h ↦ by rw [h]; exact s) fun _ ↦ []) = s
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private lemma oracleFinTM2_initList_stk_ne (tm : Turing.OracleFinTM2)
    (s : List (tm.Γ tm.k₀)) {k : tm.K} (hk : k ≠ tm.k₀) :
    (tm.initList s).stk k = [] := by
  change (@dite (List (tm.Γ k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀)
    (fun h ↦ by rw [h]; exact s) fun _ ↦ []) = []
  split_ifs with h
  · exact (hk h).elim
  · rfl

private lemma oracleFinTM2_haltList_stk_self (tm : Turing.OracleFinTM2)
    (s : List (tm.Γ tm.k₁)) : (tm.haltList s).stk tm.k₁ = s := by
  change (@dite (List (tm.Γ tm.k₁)) (tm.k₁ = tm.k₁) (tm.kDecidableEq tm.k₁ tm.k₁)
    (fun h ↦ by rw [h]; exact s) fun _ ↦ []) = s
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private lemma oracleFinTM2_haltList_stk_ne (tm : Turing.OracleFinTM2)
    (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (tm.haltList s).stk k = [] := by
  change (@dite (List (tm.Γ k)) (k = tm.k₁) (tm.kDecidableEq k tm.k₁)
    (fun h ↦ by rw [h]; exact s) fun _ ↦ []) = []
  split_ifs with h
  · exact (hk h).elim
  · rfl

/-- Complement reduction under polynomial-time Turing reductions: for any language `L` over a
finite alphabet `αΓ` with injective encoding `ea`, `Lᶜ` is polynomial-time Turing reducible to `L`
(one oracle query followed by negating emptiness of the answer). -/
theorem polyTimeTuringReducibleLang_compl {α αΓ : Type} [Finite αΓ] [Nonempty αΓ]
    (ea : α → List αΓ) (hea : Function.Injective ea) (L : Set α) :
    PolyTimeTuringReducibleLang ea ea Lᶜ L := by
  classical
  let _ := Fintype.ofFinite αΓ
  let a₀ : αΓ := Classical.arbitrary αΓ
  let Γ' : Fin 4 → Type := fun | 0 => αΓ | 1 => αΓ | 2 => Bool | 3 => αΓ
  let move03 : Turing.TM2.Stmt Γ' (Fin 4) (Option αΓ × Option Bool) :=
    .pop 0 (fun _ o ↦ (o, none))
      (.branch (fun s ↦ s.1.isSome)
        (.push 3 (fun s ↦ s.1.getD a₀) (.load (fun _ ↦ (none, none)) (.goto fun _ ↦ 0)))
        (.load (fun _ ↦ (none, none)) (.goto fun _ ↦ 1)))
  let move31 : Turing.TM2.Stmt Γ' (Fin 4) (Option αΓ × Option Bool) :=
    .pop 3 (fun _ o ↦ (o, none))
      (.branch (fun s ↦ s.1.isSome)
        (.push 1 (fun s ↦ s.1.getD a₀) (.load (fun _ ↦ (none, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (none, none)) (.goto fun _ ↦ 2)))
  let flipAns : Turing.TM2.Stmt Γ' (Fin 4) (Option αΓ × Option Bool) :=
    .pop 2 (fun _ o ↦ (none, o))
      (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (none, none)) .halt)
        (.push 2 (fun _ ↦ true) (.load (fun _ ↦ (none, none)) .halt)))
  let m' : Fin 4 → Turing.TM2.Stmt Γ' (Fin 4) (Option αΓ × Option Bool) ⊕ Fin 4 := fun
    | 0 => .inl move03
    | 1 => .inl move31
    | 2 => .inr 3
    | 3 => .inl flipAns
  let tm' : Turing.OracleFinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 2, kQuery := 1, kAns := 2, Γ := Γ', Λ := Fin 4, main := 0
      σ := Option αΓ × Option Bool, initialState := (none, none), m := m' }
  refine polyTimeTuringReducibleFun_iff.mpr
    ⟨⟨tm', Equiv.refl αΓ, Equiv.refl Bool, Equiv.refl αΓ, Equiv.refl Bool,
      Polynomial.C 2 * Polynomial.X + Polynomial.C 6, fun x ↦ ?_⟩⟩
  let w := ea x
  let orc : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) :=
    fun q ↦ oracleOf ea (langIndicator L) q
  have hstep_run : ∀ {c c' : tm'.Cfg} {cost : ℕ},
      tm'.step orc c = some (c', cost) →
      (flip bind (tm'.stepCfg orc))^[1] (some c) = some c' ∧
        tm'.runCost orc 1 c = cost := fun h ↦ by
    refine ⟨?_, by simp [Turing.OracleFinTM2.runCost_succ, h]⟩
    rw [Function.iterate_one]
    change Option.bind (some _) (tm'.stepCfg orc) = _
    rw [Option.bind_some, Turing.OracleFinTM2.stepCfg_def, h, Option.map_some]
  have htrans : ∀ {c₁ c₂ c₃ : tm'.Cfg} {s₁ s₂ : ℕ},
      (flip bind (tm'.stepCfg orc))^[s₁] (some c₁) = some c₂ →
      (flip bind (tm'.stepCfg orc))^[s₂] (some c₂) = some c₃ →
      (flip bind (tm'.stepCfg orc))^[s₂ + s₁] (some c₁) = some c₃ ∧
        tm'.runCost orc (s₂ + s₁) c₁ = tm'.runCost orc s₁ c₁ + tm'.runCost orc s₂ c₂ := by
    intro c₁ c₂ c₃ s₁ s₂ h₁ h₂
    refine ⟨by rw [Function.iterate_add_apply, h₁, h₂], ?_⟩
    induction s₁ generalizing c₁ with
    | zero => obtain rfl := Option.some.inj h₁; simp
    | succ s₁ ih =>
      rcases hs : tm'.step orc c₁ with _ | ⟨c₁', cost⟩
      · rw [Function.iterate_succ_apply] at h₁
        change (flip bind (tm'.stepCfg orc))^[s₁] (tm'.stepCfg orc c₁) = some c₂ at h₁
        have hnone : tm'.stepCfg orc c₁ = none := by simp [Turing.OracleFinTM2.stepCfg_def, hs]
        rw [hnone] at h₁
        have hit : ∀ t, (flip bind (tm'.stepCfg orc))^[t] none = none := fun t ↦ by
          induction t with | zero => rfl | succ _ iht => rw [Function.iterate_succ_apply]; exact iht
        rw [hit] at h₁; cases h₁
      · rw [Function.iterate_succ_apply] at h₁
        change (flip bind (tm'.stepCfg orc))^[s₁] (tm'.stepCfg orc c₁) = some c₂ at h₁
        rw [show tm'.stepCfg orc c₁ = some c₁' by simp [Turing.OracleFinTM2.stepCfg_def, hs]] at h₁
        have ih' := ih h₁
        rw [show s₂ + (s₁ + 1) = (s₂ + s₁) + 1 by omega,
          Turing.OracleFinTM2.runCost_step_some _ _ _ hs,
          Turing.OracleFinTM2.runCost_step_some _ _ _ hs, ih']; omega
  let cfgMk (l : Option (Fin 4)) (s0 s1 : List αΓ) (s2 : List Bool) (s3 : List αΓ) : tm'.Cfg :=
    ⟨l, (none, none), fun | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3⟩
  have hcfg_ext : ∀ {c₁ c₂ : tm'.Cfg}, c₁.l = c₂.l → c₁.var = c₂.var →
      (∀ k, c₁.stk k = c₂.stk k) → c₁ = c₂ := by
    rintro ⟨l₁, v₁, s₁⟩ ⟨l₂, v₂, s₂⟩ hl hv hs
    dsimp only at hl hv
    subst hl hv
    exact congrArg (Turing.TM2.Cfg.mk l₁ v₁) (funext hs)
  have hm03 : ∀ (u acc : List αΓ),
      (flip bind (tm'.stepCfg orc))^[u.length + 1] (some (cfgMk (some 0) u [] [] acc)) =
        some (cfgMk (some 1) [] [] [] (u.reverse ++ acc)) ∧
      tm'.runCost orc (u.length + 1) (cfgMk (some 0) u [] [] acc) ≤ u.length + 1 := fun u ↦ by
    induction u with
    | nil =>
      intro acc
      have hst : tm'.step orc (cfgMk (some 0) [] [] [] acc) =
          some (cfgMk (some 1) [] [] [] acc, 1) := by
        rw [Turing.OracleFinTM2.step_def]
        exact congrArg (fun c ↦ some (c, 1))
          (hcfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
      obtain ⟨hr, hc⟩ := hstep_run hst
      exact ⟨by simpa using hr, hc.le⟩
    | cons a us ih =>
      intro acc
      have hst : tm'.step orc (cfgMk (some 0) (a :: us) [] [] acc) =
          some (cfgMk (some 0) us [] [] (a :: acc), 1) := by
        rw [Turing.OracleFinTM2.step_def]
        exact congrArg (fun c ↦ some (c, 1))
          (hcfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
      obtain ⟨r1, c1⟩ := hstep_run hst
      obtain ⟨r2, c2⟩ := ih (a :: acc)
      obtain ⟨rt, ct⟩ := htrans r1 r2
      refine ⟨?_, ?_⟩
      · simpa [List.length_cons, Nat.add_assoc, List.reverse_cons, List.append_assoc] using rt
      · simp only [List.length_cons] at c2 ⊢
        rw [ct, c1]
        omega
  have hm31 : ∀ (u acc : List αΓ),
      (flip bind (tm'.stepCfg orc))^[u.length + 1] (some (cfgMk (some 1) [] acc [] u)) =
        some (cfgMk (some 2) [] (u.reverse ++ acc) [] []) ∧
      tm'.runCost orc (u.length + 1) (cfgMk (some 1) [] acc [] u) ≤ u.length + 1 := fun u ↦ by
    induction u with
    | nil =>
      intro acc
      have hst : tm'.step orc (cfgMk (some 1) [] acc [] []) =
          some (cfgMk (some 2) [] acc [] [], 1) := by
        rw [Turing.OracleFinTM2.step_def]
        exact congrArg (fun c ↦ some (c, 1))
          (hcfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
      obtain ⟨hr, hc⟩ := hstep_run hst
      exact ⟨by simpa using hr, hc.le⟩
    | cons a us ih =>
      intro acc
      have hst : tm'.step orc (cfgMk (some 1) [] acc [] (a :: us)) =
          some (cfgMk (some 1) [] (a :: acc) [] us, 1) := by
        rw [Turing.OracleFinTM2.step_def]
        exact congrArg (fun c ↦ some (c, 1))
          (hcfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
      obtain ⟨r1, c1⟩ := hstep_run hst
      obtain ⟨r2, c2⟩ := ih (a :: acc)
      obtain ⟨rt, ct⟩ := htrans r1 r2
      refine ⟨?_, ?_⟩
      · simpa [List.length_cons, Nat.add_assoc, List.reverse_cons, List.append_assoc] using rt
      · simp only [List.length_cons] at c2 ⊢
        rw [ct, c1]
        omega
  obtain ⟨r₁, c₁⟩ := hm03 w []
  rw [List.append_nil] at r₁
  obtain ⟨r₂, c₂⟩ := hm31 w.reverse []
  rw [List.reverse_reverse, List.append_nil] at r₂
  rw [List.length_reverse] at r₂ c₂
  have horc : orc w = encodeBinaryNat (langIndicator L x) :=
    oracleOf_apply_of_injective hea (langIndicator L) x
  have hst_q : tm'.step orc (cfgMk (some 2) [] w [] []) =
      some (cfgMk (some 3) [] [] (orc w) [], 1 + (orc w).length) := by
    rw [Turing.OracleFinTM2.step_def]
    exact congrArg (fun c ↦ some (c, 1 + (orc w).length))
      (hcfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
  obtain ⟨rq, cq⟩ := hstep_run hst_q
  have hflip :
      tm'.step orc (cfgMk (some 3) [] [] (orc w) []) =
        some (cfgMk none [] [] (encodeBinaryNat (langIndicator Lᶜ x)) [], 1) ∧
      (orc w).length ≤ 1 := by
    rw [horc, encodeBinaryNat_langIndicator L x, encodeBinaryNat_langIndicator Lᶜ x]
    by_cases hx : x ∈ L
    · simp only [hx, Set.mem_compl_iff, not_true_eq_false, ite_true, ite_false,
        List.length_singleton, le_rfl, and_true]
      rw [Turing.OracleFinTM2.step_def]
      exact congrArg (fun c ↦ some (c, 1))
        (hcfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
    · simp only [hx, Set.mem_compl_iff, not_false_eq_true, ite_false, ite_true, List.length_nil,
        Nat.zero_le, and_true]
      rw [Turing.OracleFinTM2.step_def]
      exact congrArg (fun c ↦ some (c, 1))
        (hcfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
  obtain ⟨rf, cf⟩ := hstep_run hflip.1
  obtain ⟨r12, c12⟩ := htrans r₁ r₂
  obtain ⟨r123, c123⟩ := htrans r12 rq
  obtain ⟨r1234, c1234⟩ := htrans r123 rf
  have hinit_eq : tm'.initList (w.map (Equiv.refl αΓ).invFun) = cfgMk (some 0) w [] [] [] :=
    hcfg_ext rfl rfl fun k ↦ match k with
      | 0 => (oracleFinTM2_initList_stk_self tm' _).trans (by simp; rfl)
      | 1 => oracleFinTM2_initList_stk_ne tm' _ (fun h ↦ by cases Fin.ext_iff.mp h)
      | 2 => oracleFinTM2_initList_stk_ne tm' _ (fun h ↦ by cases Fin.ext_iff.mp h)
      | 3 => oracleFinTM2_initList_stk_ne tm' _ (fun h ↦ by cases Fin.ext_iff.mp h)
  have hhalt_eq :
      tm'.haltList ((encodeBinaryNat (langIndicator Lᶜ x)).map (Equiv.refl Bool).invFun) =
        cfgMk none [] [] (encodeBinaryNat (langIndicator Lᶜ x)) [] :=
    hcfg_ext rfl rfl fun k ↦ match k with
      | 0 => oracleFinTM2_haltList_stk_ne tm' _ (fun h ↦ by cases Fin.ext_iff.mp h)
      | 1 => oracleFinTM2_haltList_stk_ne tm' _ (fun h ↦ by cases Fin.ext_iff.mp h)
      | 2 => (oracleFinTM2_haltList_stk_self tm' _).trans (by simp; rfl)
      | 3 => oracleFinTM2_haltList_stk_ne tm' _ (fun h ↦ by cases Fin.ext_iff.mp h)
  have hq :
      (fun q ↦ (oracleOf ea (langIndicator L) (q.map (Equiv.refl αΓ))).map
        (Equiv.refl Bool).invFun) = orc := by
    funext q; simp [orc]
  refine ⟨1 + (1 + (w.length + 1 + (w.length + 1))), ?_, ?_⟩
  · rw [hq, hinit_eq, Option.map_some, hhalt_eq]
    exact r1234
  · rw [hq, hinit_eq, c1234, c123, c12, cq, cf]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hlen_orc := hflip.2
    have hw_len : w.length = (ea x).length := rfl
    omega

private abbrev liftTM2Gamma {K : Type} (Γ : K → Type) (αΓ : Type) : K ⊕ Fin 3 → Type
  | .inl k => Γ k
  | .inr 0 => αΓ
  | .inr 1 => Bool
  | .inr 2 => αΓ

private def liftTM2Stmt {K Λ σ : Type} {Γ : K → Type} (αΓ : Type) (init : σ) :
    Turing.TM2.Stmt Γ Λ σ →
    Turing.TM2.Stmt (liftTM2Gamma Γ αΓ) (Λ ⊕ Fin 4) (σ × Option αΓ × Option Bool)
  | .push k g q => .push (.inl k) (fun s ↦ g s.1) (liftTM2Stmt αΓ init q)
  | .peek k g q => .peek (.inl k) (fun s o ↦ (g s.1 o, s.2)) (liftTM2Stmt αΓ init q)
  | .pop k g q => .pop (.inl k) (fun s o ↦ (g s.1 o, s.2)) (liftTM2Stmt αΓ init q)
  | .load g q => .load (fun s ↦ (g s.1, s.2)) (liftTM2Stmt αΓ init q)
  | .branch c q₁ q₂ =>
      .branch (fun s ↦ c s.1) (liftTM2Stmt αΓ init q₁) (liftTM2Stmt αΓ init q₂)
  | .goto g => .goto (fun s ↦ .inl (g s.1))
  | .halt => .load (fun _ ↦ (init, none, none)) (.goto fun _ ↦ .inr 0)

/-- Pre-composing a polynomial-time Turing reduction with a polynomial-time computable many-one
reduction `f : α → β` preserves `PolyTimeTuringReducibleLang`. -/
private lemma polyTimeTuringReducibleLang_of_manyOne_compl {α αΓ : Type} [Finite αΓ] [Nonempty αΓ]
    {ea : α → List αΓ} (hea : Function.Injective ea) {L₁ L₂ : Set α}
    (hred : PolyTimeManyOneReducible ea ea L₁ L₂ᶜ) :
    PolyTimeTuringReducibleLang ea ea L₁ L₂ := by
  classical
  let _ := Fintype.ofFinite αΓ
  let a₀ : αΓ := Classical.arbitrary αΓ
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hf, hfL⟩
  rcases computableInPolyTime_iff.mp hf with ⟨Mf⟩
  let _ := Mf.tm.kDecidableEq; let _ := Mf.tm.kFin; let _ := Mf.tm.ΛFin
  let _ := Mf.tm.σFin; let _ := Mf.tm.Γk₀Fin
  let moveOut : Turing.TM2.Stmt (liftTM2Gamma Mf.tm.Γ αΓ) (Mf.tm.Λ ⊕ Fin 4)
      (Mf.tm.σ × Option αΓ × Option Bool) :=
    .pop (.inl Mf.tm.k₁) (fun s o ↦ (s.1, o.map Mf.outputAlphabet, none))
      (.branch (fun s ↦ s.2.1.isSome)
        (.push (.inr 2) (fun s ↦ s.2.1.getD a₀)
          (.load (fun s ↦ (s.1, none, none)) (.goto fun _ ↦ .inr 0)))
        (.load (fun s ↦ (s.1, none, none)) (.goto fun _ ↦ .inr 1)))
  let moveRev : Turing.TM2.Stmt (liftTM2Gamma Mf.tm.Γ αΓ) (Mf.tm.Λ ⊕ Fin 4)
      (Mf.tm.σ × Option αΓ × Option Bool) :=
    .pop (.inr 2) (fun s o ↦ (s.1, o, none))
      (.branch (fun s ↦ s.2.1.isSome)
        (.push (.inr 0) (fun s ↦ s.2.1.getD a₀)
          (.load (fun s ↦ (s.1, none, none)) (.goto fun _ ↦ .inr 1)))
        (.load (fun s ↦ (s.1, none, none)) (.goto fun _ ↦ .inr 2)))
  let flipAns : Turing.TM2.Stmt (liftTM2Gamma Mf.tm.Γ αΓ) (Mf.tm.Λ ⊕ Fin 4)
      (Mf.tm.σ × Option αΓ × Option Bool) :=
    .pop (.inr 1) (fun s o ↦ (s.1, none, o))
      (.branch (fun s ↦ s.2.2.isSome)
        (.load (fun _ ↦ (Mf.tm.initialState, none, none)) .halt)
        (.push (.inr 1) (fun _ ↦ true) (.load (fun _ ↦ (Mf.tm.initialState, none, none)) .halt)))
  let m' : Mf.tm.Λ ⊕ Fin 4 →
      Turing.TM2.Stmt (liftTM2Gamma Mf.tm.Γ αΓ) (Mf.tm.Λ ⊕ Fin 4)
        (Mf.tm.σ × Option αΓ × Option Bool) ⊕ (Mf.tm.Λ ⊕ Fin 4)
    | .inl l => .inl (liftTM2Stmt αΓ Mf.tm.initialState (Mf.tm.m l))
    | .inr 0 => .inl moveOut
    | .inr 1 => .inl moveRev
    | .inr 2 => .inr (.inr 3)
    | .inr 3 => .inl flipAns
  let tm' : Turing.OracleFinTM2 :=
    { K := Mf.tm.K ⊕ Fin 3, k₀ := .inl Mf.tm.k₀, k₁ := .inr 1
      kQuery := .inr 0, kAns := .inr 1, Γ := liftTM2Gamma Mf.tm.Γ αΓ, Λ := Mf.tm.Λ ⊕ Fin 4
      main := .inl Mf.tm.main, σ := Mf.tm.σ × Option αΓ × Option Bool
      initialState := (Mf.tm.initialState, none, none)
      Γk₀Fin := Mf.tm.Γk₀Fin, ΓkQueryFin := inferInstanceAs (Fintype αΓ)
      ΓkAnsFin := Bool.fintype, m := m' }
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  refine polyTimeTuringReducibleFun_iff.mpr
    ⟨⟨tm', Mf.inputAlphabet, Equiv.refl Bool, Equiv.refl αΓ, Equiv.refl Bool,
      Mf.time + Polynomial.C 2 * Bf + Polynomial.C 6, fun x ↦ ?_⟩⟩
  let orc : List (tm'.Γ tm'.kQuery) → List (tm'.Γ tm'.kAns) :=
    fun q ↦ oracleOf ea (langIndicator L₂) q
  have hcfg_ext : ∀ {c₁ c₂ : tm'.Cfg}, c₁.l = c₂.l → c₁.var = c₂.var →
      (∀ k, c₁.stk k = c₂.stk k) → c₁ = c₂ := by
    rintro ⟨l₁, v₁, s₁⟩ ⟨l₂, v₂, s₂⟩ hl hv hs
    dsimp only at hl hv
    subst hl hv
    exact congrArg (Turing.TM2.Cfg.mk l₁ v₁) (funext hs)
  have hstep_run : ∀ {c c' : tm'.Cfg} {cost : ℕ},
      tm'.step orc c = some (c', cost) →
      (flip bind (tm'.stepCfg orc))^[1] (some c) = some c' ∧
        tm'.runCost orc 1 c = cost := fun h ↦ by
    refine ⟨?_, by simp [Turing.OracleFinTM2.runCost_succ, h]⟩
    rw [Function.iterate_one]
    change Option.bind (some _) (tm'.stepCfg orc) = _
    rw [Option.bind_some, Turing.OracleFinTM2.stepCfg_def, h, Option.map_some]
  have htrans : ∀ {c₁ c₂ c₃ : tm'.Cfg} {s₁ s₂ : ℕ},
      (flip bind (tm'.stepCfg orc))^[s₁] (some c₁) = some c₂ →
      (flip bind (tm'.stepCfg orc))^[s₂] (some c₂) = some c₃ →
      (flip bind (tm'.stepCfg orc))^[s₂ + s₁] (some c₁) = some c₃ ∧
        tm'.runCost orc (s₂ + s₁) c₁ = tm'.runCost orc s₁ c₁ + tm'.runCost orc s₂ c₂ := by
    intro c₁ c₂ c₃ s₁ s₂ h₁ h₂
    refine ⟨by rw [Function.iterate_add_apply, h₁, h₂], ?_⟩
    induction s₁ generalizing c₁ with
    | zero => obtain rfl := Option.some.inj h₁; simp
    | succ s₁ ih =>
      rcases hs : tm'.step orc c₁ with _ | ⟨c₁', cost⟩
      · rw [Function.iterate_succ_apply] at h₁
        change (flip bind (tm'.stepCfg orc))^[s₁] (tm'.stepCfg orc c₁) = some c₂ at h₁
        have hnone : tm'.stepCfg orc c₁ = none := by simp [Turing.OracleFinTM2.stepCfg_def, hs]
        rw [hnone] at h₁
        have hit : ∀ t, (flip bind (tm'.stepCfg orc))^[t] none = none := fun t ↦ by
          induction t with | zero => rfl | succ _ iht => rw [Function.iterate_succ_apply]; exact iht
        rw [hit] at h₁; cases h₁
      · rw [Function.iterate_succ_apply] at h₁
        change (flip bind (tm'.stepCfg orc))^[s₁] (tm'.stepCfg orc c₁) = some c₂ at h₁
        rw [show tm'.stepCfg orc c₁ = some c₁' by simp [Turing.OracleFinTM2.stepCfg_def, hs]] at h₁
        have ih' := ih h₁
        rw [show s₂ + (s₁ + 1) = (s₂ + s₁) + 1 by omega,
          Turing.OracleFinTM2.runCost_step_some _ _ _ hs,
          Turing.OracleFinTM2.runCost_step_some _ _ _ hs, ih']; omega
  let liftStk (S : ∀ k, List (Mf.tm.Γ k)) :
      ∀ k : Mf.tm.K ⊕ Fin 3, List (liftTM2Gamma Mf.tm.Γ αΓ k)
    | .inl k => S k
    | .inr _ => []
  let liftCfg (c : Mf.tm.Cfg) : tm'.Cfg :=
    ⟨match c.l with | some l => some (.inl l) | none => some (.inr 0),
     (match c.l with | some _ => c.var | none => Mf.tm.initialState, none, none),
     liftStk c.stk⟩
  have hupd_lift : ∀ (S : ∀ k, List (Mf.tm.Γ k)) (k : Mf.tm.K) (u : List (Mf.tm.Γ k)),
      Function.update (liftStk S) (.inl k) u = liftStk (Function.update S k u) := by
    intro S k u; funext j; rcases j with j | _
    · by_cases hj : j = k
      · subst hj; simp [liftStk]
      · rw [Function.update_of_ne (fun h ↦ hj (Sum.inl.inj h))]; simp [liftStk, hj]
    · rw [Function.update_of_ne Sum.inr_ne_inl]
  have haux : ∀ (st : Turing.TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ) (v : Mf.tm.σ)
      (S : ∀ k, List (Mf.tm.Γ k)),
      Turing.TM2.stepAux (liftTM2Stmt αΓ Mf.tm.initialState st) (v, none, none) (liftStk S) =
        liftCfg (Turing.TM2.stepAux st v S) := by
    intro st; induction st with
    | push k g q ih =>
      intro v S; dsimp only [liftTM2Stmt, Turing.TM2.stepAux]
      rw [show liftStk S (.inl k) = S k from rfl, hupd_lift]; exact ih v _
    | peek k g q ih =>
      intro v S; dsimp only [liftTM2Stmt, Turing.TM2.stepAux]
      exact ih (g v (S k).head?) S
    | pop k g q ih =>
      intro v S; dsimp only [liftTM2Stmt, Turing.TM2.stepAux]
      rw [show liftStk S (.inl k) = S k from rfl, hupd_lift]; exact ih (g v (S k).head?) _
    | load g q ih =>
      intro v S; dsimp only [liftTM2Stmt, Turing.TM2.stepAux]; exact ih (g v) S
    | branch c q₁ q₂ ih₁ ih₂ =>
      intro v S; dsimp only [liftTM2Stmt, Turing.TM2.stepAux]
      cases c v <;> [exact ih₂ v S; exact ih₁ v S]
    | goto _ => intro _ _; rfl
    | halt => intro _ _; rfl
  have hsim : ∀ (s : ℕ) (c₁ c₂ : Mf.tm.Cfg),
      c₂.l = none → c₂.var = Mf.tm.initialState →
      (flip bind Mf.tm.step)^[s] (some c₁) = some c₂ →
      (flip bind (tm'.stepCfg orc))^[s] (some (liftCfg c₁)) = some (liftCfg c₂) ∧
      tm'.runCost orc s (liftCfg c₁) ≤ s := by
    intro s; induction s with
    | zero =>
      intro c₁ c₂ _ _ heq; obtain rfl := Option.some.inj heq
      exact ⟨rfl, le_rfl⟩
    | succ s ih =>
      intro c₁ c₂ hl2 hv2 heq
      rcases c₁ with ⟨_ | lbl, v, S⟩
      · rw [Function.iterate_succ_apply] at heq
        change (flip bind Mf.tm.step)^[s] none = some c₂ at heq
        have hit : ∀ t, (flip bind Mf.tm.step)^[t] none = none := fun t ↦ by
          induction t with | zero => rfl | succ _ iht => rw [Function.iterate_succ_apply]; exact iht
        rw [hit] at heq; cases heq
      · rw [Function.iterate_succ_apply] at heq
        change (flip bind Mf.tm.step)^[s] (some (Turing.TM2.stepAux (Mf.tm.m lbl) v S)) = some c₂
          at heq
        obtain ⟨r', c'⟩ := ih _ _ hl2 hv2 heq
        have hst : tm'.step orc (liftCfg ⟨some lbl, v, S⟩) =
            some (liftCfg (Turing.TM2.stepAux (Mf.tm.m lbl) v S), 1) := by
          rw [Turing.OracleFinTM2.step_def]
          exact congrArg (fun c ↦ some (c, 1)) (haux (Mf.tm.m lbl) v S)
        obtain ⟨r1, c1⟩ := hstep_run hst
        obtain ⟨rt, ct⟩ := htrans r1 r'
        exact ⟨rt, by rw [ct, c1]; omega⟩
  have hout := Mf.outputsFun x
  obtain ⟨rf, cf⟩ := hsim hout.steps _ _ rfl rfl hout.evals_in_steps
  let y := ea (f x)
  let outRaw := y.map Mf.outputAlphabet.invFun
  let cfgPost (l : Option (Mf.tm.Λ ⊕ Fin 4))
      (sOut : List (Mf.tm.Γ Mf.tm.k₁)) (sQ : List αΓ) (sA : List Bool) (sR : List αΓ) : tm'.Cfg :=
    ⟨l, (Mf.tm.initialState, none, none), fun
      | .inl k => @dite _ (k = Mf.tm.k₁) (Mf.tm.kDecidableEq k Mf.tm.k₁)
          (fun h ↦ by rw [h]; exact sOut) (fun _ ↦ [])
      | .inr 0 => sQ | .inr 1 => sA | .inr 2 => sR⟩
  have hinit_eq : liftCfg (Turing.initList Mf.tm ((ea x).map Mf.inputAlphabet.invFun)) =
      tm'.initList ((ea x).map Mf.inputAlphabet.invFun) := by
    refine hcfg_ext rfl rfl fun k ↦ ?_
    rcases k with k | j
    · by_cases hk : k = Mf.tm.k₀
      · subst hk
        have hL : (liftCfg (Turing.initList Mf.tm ((ea x).map Mf.inputAlphabet.invFun))).stk
            (Sum.inl Mf.tm.k₀) = (ea x).map Mf.inputAlphabet.invFun := by
          change (Turing.initList Mf.tm ((ea x).map Mf.inputAlphabet.invFun)).stk Mf.tm.k₀ = _
          simp [Turing.initList]
        have hR : (tm'.initList ((ea x).map Mf.inputAlphabet.invFun)).stk (Sum.inl Mf.tm.k₀) =
            (ea x).map Mf.inputAlphabet.invFun :=
          oracleFinTM2_initList_stk_self tm' _
        exact hL.trans hR.symm
      · have hneg : (Sum.inl k : Mf.tm.K ⊕ Fin 3) ≠ tm'.k₀ := fun h ↦ hk (Sum.inl.inj h)
        have hL : (liftCfg (Turing.initList Mf.tm ((ea x).map Mf.inputAlphabet.invFun))).stk
            (Sum.inl k) = [] := by
          change (Turing.initList Mf.tm ((ea x).map Mf.inputAlphabet.invFun)).stk k = _
          simp [Turing.initList, hk]
        exact hL.trans (oracleFinTM2_initList_stk_ne tm' _ hneg).symm
    · exact (oracleFinTM2_initList_stk_ne tm' _ Sum.inr_ne_inl).symm
  have hmid_eq : liftCfg (Turing.haltList Mf.tm outRaw) = cfgPost (some (.inr 0)) outRaw [] [] [] :=
    hcfg_ext rfl rfl fun k ↦ by
      rcases k with k | j
      · rfl
      · fin_cases j <;> rfl
  rw [hinit_eq, hmid_eq] at rf
  rw [hinit_eq] at cf
  have hstk_out : ∀ l (u : List (Mf.tm.Γ Mf.tm.k₁)) q a r,
      (cfgPost l u q a r).stk (.inl Mf.tm.k₁) = u := fun l u q a r ↦ by
    simp [cfgPost]
  have hmoveOut_nil : ∀ (S : ∀ k, List (tm'.Γ k)),
      S (.inl Mf.tm.k₁) = [] →
      Turing.TM2.stepAux moveOut (Mf.tm.initialState, none, none) S =
        ⟨some (.inr 1), (Mf.tm.initialState, none, none),
          Function.update S (.inl Mf.tm.k₁) []⟩ := fun S hS ↦ by
    simp [moveOut, Turing.TM2.stepAux, hS]
  have hmoveOut_cons : ∀ (S : ∀ k, List (tm'.Γ k)) b us,
      S (.inl Mf.tm.k₁) = b :: us →
      Turing.TM2.stepAux moveOut (Mf.tm.initialState, none, none) S =
        ⟨some (.inr 0), (Mf.tm.initialState, none, none),
          Function.update (Function.update S (.inl Mf.tm.k₁) us) (.inr 2)
            (Mf.outputAlphabet b :: S (.inr 2))⟩ := fun S b us hS ↦ by
    simp [moveOut, Turing.TM2.stepAux, hS]
  have hmOut : ∀ (u : List (Mf.tm.Γ Mf.tm.k₁)) (acc : List αΓ),
      (flip bind (tm'.stepCfg orc))^[u.length + 1] (some (cfgPost (some (.inr 0)) u [] [] acc)) =
        some (cfgPost (some (.inr 1)) [] [] [] ((u.map Mf.outputAlphabet).reverse ++ acc)) ∧
      tm'.runCost orc (u.length + 1) (cfgPost (some (.inr 0)) u [] [] acc) ≤ u.length + 1 :=
    fun u ↦ by
    induction u with
    | nil =>
      intro acc
      have hst : tm'.step orc (cfgPost (some (.inr 0)) [] [] [] acc) =
          some (cfgPost (some (.inr 1)) [] [] [] acc, 1) := by
        rw [Turing.OracleFinTM2.step_def]
        refine congrArg (fun c ↦ some (c, 1)) ?_
        change Turing.TM2.stepAux moveOut (Mf.tm.initialState, none, none)
          (cfgPost (some (.inr 0)) [] [] [] acc).stk = _
        rw [hmoveOut_nil _ (hstk_out _ [] _ _ _)]
        refine hcfg_ext rfl rfl fun k ↦ ?_
        rcases k with k | j
        · by_cases hk : k = Mf.tm.k₁
          · subst hk; simp [cfgPost, Function.update, tm']
          · simp [cfgPost, hk, Function.update, tm']
        · fin_cases j <;> simp [cfgPost, Function.update, tm']
      obtain ⟨r1, c1⟩ := hstep_run hst
      exact ⟨by simpa using r1, c1.le⟩
    | cons b us ih =>
      intro acc
      have hst : tm'.step orc (cfgPost (some (.inr 0)) (b :: us) [] [] acc) =
          some (cfgPost (some (.inr 0)) us [] [] (Mf.outputAlphabet b :: acc), 1) := by
        rw [Turing.OracleFinTM2.step_def]
        refine congrArg (fun c ↦ some (c, 1)) ?_
        change Turing.TM2.stepAux moveOut (Mf.tm.initialState, none, none)
          (cfgPost (some (.inr 0)) (b :: us) [] [] acc).stk = _
        rw [hmoveOut_cons _ b us (hstk_out _ (b :: us) _ _ _)]
        refine hcfg_ext rfl rfl fun k ↦ ?_
        rcases k with k | j
        · by_cases hk : k = Mf.tm.k₁
          · subst hk; simp [cfgPost, Function.update, tm']
          · simp [cfgPost, hk, Function.update, tm']
        · fin_cases j <;> simp [cfgPost, Function.update, tm']
      obtain ⟨r1, c1⟩ := hstep_run hst
      obtain ⟨r2, c2⟩ := ih (Mf.outputAlphabet b :: acc)
      obtain ⟨rt, ct⟩ := htrans r1 r2
      refine ⟨?_, ?_⟩
      · simpa [List.length_cons, Nat.add_assoc, List.reverse_cons, List.append_assoc] using rt
      · simp only [List.length_cons] at c2 ⊢
        rw [ct, c1]
        omega
  have hmRev : ∀ (u acc : List αΓ),
      (flip bind (tm'.stepCfg orc))^[u.length + 1] (some (cfgPost (some (.inr 1)) [] acc [] u)) =
        some (cfgPost (some (.inr 2)) [] (u.reverse ++ acc) [] []) ∧
      tm'.runCost orc (u.length + 1) (cfgPost (some (.inr 1)) [] acc [] u) ≤ u.length + 1 :=
    fun u ↦ by
    induction u with
    | nil =>
      intro acc
      have hst : tm'.step orc (cfgPost (some (.inr 1)) [] acc [] []) =
          some (cfgPost (some (.inr 2)) [] acc [] [], 1) := by
        rw [Turing.OracleFinTM2.step_def]
        refine congrArg (fun c ↦ some (c, 1)) (hcfg_ext rfl rfl fun k ↦ ?_)
        rcases k with k | j
        · simp [cfgPost, moveRev, Turing.TM2.stepAux, tm', Function.update]
        · fin_cases j <;> simp [cfgPost, moveRev, Turing.TM2.stepAux, tm', Function.update]
      obtain ⟨r1, c1⟩ := hstep_run hst
      exact ⟨by simpa using r1, c1.le⟩
    | cons b us ih =>
      intro acc
      have hst : tm'.step orc (cfgPost (some (.inr 1)) [] acc [] (b :: us)) =
          some (cfgPost (some (.inr 1)) [] (b :: acc) [] us, 1) := by
        rw [Turing.OracleFinTM2.step_def]
        refine congrArg (fun c ↦ some (c, 1)) (hcfg_ext rfl rfl fun k ↦ ?_)
        rcases k with k | j
        · simp [cfgPost, moveRev, Turing.TM2.stepAux, tm', Function.update]
        · fin_cases j <;> simp [cfgPost, moveRev, Turing.TM2.stepAux, tm', Function.update]
      obtain ⟨r1, c1⟩ := hstep_run hst
      obtain ⟨r2, c2⟩ := ih (b :: acc)
      obtain ⟨rt, ct⟩ := htrans r1 r2
      refine ⟨?_, ?_⟩
      · simpa [List.length_cons, Nat.add_assoc, List.reverse_cons, List.append_assoc] using rt
      · simp only [List.length_cons] at c2 ⊢
        rw [ct, c1]
        omega
  have hmap_out : outRaw.map Mf.outputAlphabet = y := by
    simp [outRaw, y, List.map_map, Function.comp_def]
  obtain ⟨r₁, c₁⟩ := hmOut outRaw []
  rw [hmap_out, List.append_nil] at r₁
  have houtRaw_len : outRaw.length = y.length := by simp [outRaw]
  rw [houtRaw_len] at r₁ c₁
  obtain ⟨r₂, c₂⟩ := hmRev y.reverse []
  rw [List.reverse_reverse, List.append_nil] at r₂
  rw [List.length_reverse] at r₂ c₂
  have horc : orc y = encodeBinaryNat (langIndicator L₂ (f x)) :=
    oracleOf_apply_of_injective hea (langIndicator L₂) (f x)
  have hst_q : tm'.step orc (cfgPost (some (.inr 2)) [] y [] []) =
      some (cfgPost (some (.inr 3)) [] [] (orc y) [], 1 + (orc y).length) := by
    rw [Turing.OracleFinTM2.step_def]
    refine congrArg (fun c ↦ some (c, 1 + (orc y).length)) (hcfg_ext rfl rfl fun k ↦ ?_)
    rcases k with k | j
    · simp [cfgPost, tm']
    · fin_cases j <;> simp [cfgPost, tm']
  obtain ⟨rq, cq⟩ := hstep_run hst_q
  have hflip :
      tm'.step orc (cfgPost (some (.inr 3)) [] [] (orc y) []) =
        some (cfgPost none [] [] (encodeBinaryNat (langIndicator L₁ x)) [], 1) ∧
      (orc y).length ≤ 1 := by
    rw [horc, encodeBinaryNat_langIndicator L₂ (f x), encodeBinaryNat_langIndicator L₁ x]
    by_cases hx : x ∈ L₁
    · have hfx : f x ∉ L₂ := (hfL x).mp hx
      simp only [hx, hfx, ite_true, ite_false, List.length_nil, Nat.zero_le, and_true]
      rw [Turing.OracleFinTM2.step_def]
      refine congrArg (fun c ↦ some (c, 1)) (hcfg_ext rfl rfl fun k ↦ ?_)
      rcases k with k | j
      · simp [cfgPost, flipAns, Turing.TM2.stepAux, tm', Function.update]
      · fin_cases j <;> simp [cfgPost, flipAns, Turing.TM2.stepAux, tm', Function.update]
    · have hfx : f x ∈ L₂ := Classical.not_not.mp (mt (hfL x).mpr hx)
      simp only [hx, hfx, ite_false, ite_true, List.length_singleton, le_rfl, and_true]
      rw [Turing.OracleFinTM2.step_def]
      refine congrArg (fun c ↦ some (c, 1)) (hcfg_ext rfl rfl fun k ↦ ?_)
      rcases k with k | j
      · simp [cfgPost, flipAns, Turing.TM2.stepAux, tm', Function.update]
      · fin_cases j <;> simp [cfgPost, flipAns, Turing.TM2.stepAux, tm', Function.update]
  obtain ⟨rflp, cflp⟩ := hstep_run hflip.1
  obtain ⟨rt1, ct1⟩ := htrans rf r₁
  obtain ⟨rt2, ct2⟩ := htrans rt1 r₂
  obtain ⟨rt3, ct3⟩ := htrans rt2 rq
  obtain ⟨rt4, ct4⟩ := htrans rt3 rflp
  have hhalt_eq :
      tm'.haltList ((encodeBinaryNat (langIndicator L₁ x)).map (Equiv.refl Bool).invFun) =
        cfgPost none [] [] (encodeBinaryNat (langIndicator L₁ x)) [] := by
    refine hcfg_ext rfl rfl fun k ↦ ?_
    rcases k with k | j
    · rw [oracleFinTM2_haltList_stk_ne tm' _ Sum.inl_ne_inr]
      by_cases hk : k = Mf.tm.k₁
      · subst hk; simp [cfgPost]
      · simp [cfgPost, hk]
    · match j with
      | 0 => exact oracleFinTM2_haltList_stk_ne tm' _ (fun h ↦ by cases Sum.inr.inj h)
      | 1 => exact (oracleFinTM2_haltList_stk_self tm' _).trans (by simp; rfl)
      | 2 => exact oracleFinTM2_haltList_stk_ne tm' _ (fun h ↦ by cases Sum.inr.inj h)
  have hq :
      (fun q ↦ (oracleOf ea (langIndicator L₂) (q.map (Equiv.refl αΓ))).map
        (Equiv.refl Bool).invFun) = orc := by
    funext q; simp [orc]
  refine ⟨1 + (1 + (y.length + 1 + (y.length + 1 + hout.steps))), ?_, ?_⟩
  · rw [hq]
    rw [show Option.map tm'.haltList
        (some ((encodeBinaryNat (langIndicator L₁ x)).map (Equiv.refl Bool).invFun)) =
      some (cfgPost none [] [] (encodeBinaryNat (langIndicator L₁ x)) []) from
        congrArg some hhalt_eq]
    exact rt4
  · rw [hq, ct4, ct3, ct2, ct1, cq, cflp]
    have hbf_x := hBf x
    have hsf_bound := cf.trans hout.steps_le_m
    have hlen_orc := hflip.2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have hy_len : y.length = (ea (f x)).length := rfl
    omega

/-- **Theorem 3 (Turing / Cook $\mathrm{NP}$-hardness)**: `fixingSetLanguage` is unconditionally
polynomial-time Turing $\mathrm{NP}$-hard (`IsTuringNPHard encodeGraphSubset fixingSetLanguage`). -/
theorem theorem_complexity_fixing_set_turing :
    IsTuringNPHard encodeGraphSubset fixingSetLanguage := by
  intro L' hL'
  have hco : InCoNP encodeGraphSubset L'ᶜ :=
    inCoNP_iff_compl_inNP.mpr (by simpa only [compl_compl] using hL')
  have hred_compl : PolyTimeManyOneReducible encodeGraphSubset encodeGraphSubset
      L'ᶜ fixingSetLanguage :=
    isCoNPHard_iff.mp fixingSetLanguage_isCoNPComplete.2 L'ᶜ hco
  have hred : PolyTimeManyOneReducible encodeGraphSubset encodeGraphSubset
      L' fixingSetLanguageᶜ := by
    simpa only [compl_compl] using polyTimeManyOneReducible_compl hred_compl
  exact polyTimeTuringReducibleLang_of_manyOne_compl encodeGraphSubset_injective hred

end FixingSetGadget

end Papers.arxiv_2307_05216
