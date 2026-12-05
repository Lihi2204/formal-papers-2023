module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Kinkar Chandra Das, "On
   Zagreb indices of graphs", arXiv:2305.05878, https://arxiv.org/abs/2305.05878. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics
public import PaperLib.Combinatorics.TopologicalIndex.Complement

/-!
# Zagreb Ratio Graph Classes and Complement/Surgery Lemmas

Formalization (under standard Lean axioms) of the Zagreb ratio graph partition `A`, `B`, `C`
and the complement and single-edge surgery lemmas from Sections 1 and 2 of Batmend Horoldagva and
Kinkar Chandra Das, *On Zagreb indices of graphs* (`arXiv:2305.05878`):

1. **Zagreb ratio predicates (`inZagrebClassA`, `inZagrebClassB`, `inZagrebClassC`)**:
   cleared-denominator ratio comparisons between $M_1(G)/|V|$ and $M_2(G)/|E|$, guarded and
   direct division equivalences, edge-positivity on `A` and `C`, trichotomy and pairwise
   disjointness, and graph isomorphism invariance.
2. **Unlabeled Zagreb classes (`unlabeledInZagrebClassA/B/C`, `zagrebClassA/B/C`,
   `zagrebPosClassA/B/C`)**: lifts to `SimpleGraph.UnlabeledGraph n`, finite class partition
   `#(zagrebClassA n) + #(zagrebClassB n) + #(zagrebClassC n) = SimpleGraph.unlabeledGraphCount n`,
   and positive-edge subclasses matching `zagrebClassA n`, `zagrebClassC n`, and
   `(zagrebClassB n).erase ⟦⊥⟧`.
3. **Complement lemma**: `lemma_compl_of_inZagrebClassA` and
   `lemma_compl_of_not_isRegular_of_inZagrebClassB` showing $G^c \in C$ whenever $|V| > 1$ and
   either $G \in A$ or $G$ is irregular with $G \in B$.
4. **Single-edge surgery lemma**: `lemma_deleteEdge_of_isRegular`,
   `lemma_deleteEdge_mem_of_isRegular`, `lemma_sup_edge_of_isRegular`, and
   `lemma_sup_edge_mem_of_isRegular` showing $G - e \in C$ and $G + e \in C$ for every regular
   graph $G$ on $|V| > 3$ vertices.

## Main declarations

- `Papers.arxiv_2305_05878.inZagrebClassA`, `Papers.arxiv_2305_05878.inZagrebClassB`,
  `Papers.arxiv_2305_05878.inZagrebClassC` and API.
- `Papers.arxiv_2305_05878.unlabeledInZagrebClassA`,
  `Papers.arxiv_2305_05878.unlabeledInZagrebClassB`,
  `Papers.arxiv_2305_05878.unlabeledInZagrebClassC`,
  `Papers.arxiv_2305_05878.zagrebClassA`, `Papers.arxiv_2305_05878.zagrebClassB`,
  `Papers.arxiv_2305_05878.zagrebClassC`,
  `Papers.arxiv_2305_05878.card_zagrebClassA_add_card_zagrebClassB_add_card_zagrebClassC`.
- `Papers.arxiv_2305_05878.inZagrebPosClassA`, `Papers.arxiv_2305_05878.inZagrebPosClassB`,
  `Papers.arxiv_2305_05878.inZagrebPosClassC`,
  `Papers.arxiv_2305_05878.zagrebPosClassA`, `Papers.arxiv_2305_05878.zagrebPosClassB`,
  `Papers.arxiv_2305_05878.zagrebPosClassC`.
- `Papers.arxiv_2305_05878.lemma_compl_of_inZagrebClassA`,
  `Papers.arxiv_2305_05878.lemma_compl_of_not_isRegular_of_inZagrebClassB`.
- `Papers.arxiv_2305_05878.lemma_deleteEdge_of_isRegular`,
  `Papers.arxiv_2305_05878.lemma_deleteEdge_mem_of_isRegular`,
  `Papers.arxiv_2305_05878.lemma_sup_edge_of_isRegular`,
  `Papers.arxiv_2305_05878.lemma_sup_edge_mem_of_isRegular`.

## Source correspondence

Corresponds to `arXiv:2305.05878`, Sections 1 and 2:
- Section 1: `inZagrebClassA/B/C`, `unlabeledInZagrebClassA/B/C`, `zagrebClassA/B/C`,
  `inZagrebPosClassA/B/C`, `zagrebPosClassA/B/C`, and
  `card_zagrebClassA_add_card_zagrebClassB_add_card_zagrebClassC`.
- Section 2, `\label{1r1}`: `lemma_compl_of_inZagrebClassA` (part (i)) and
  `lemma_compl_of_not_isRegular_of_inZagrebClassB` (part (ii)).
- Section 2, `\label{1r2}`: `lemma_deleteEdge_of_isRegular` and
  `lemma_deleteEdge_mem_of_isRegular` (part (i)); `lemma_sup_edge_of_isRegular` and
  `lemma_sup_edge_mem_of_isRegular` (part (ii)).

## Formalization Notes

In Section 1 of `arXiv:2305.05878`, the ratio $M_2(G)/m$ in the definition of $A$, $B$, $C$ is
written without explicitly excluding edgeless graphs ($m = 0$). Using cleared denominators
$m\,M_1(G) \lesseqgtr n\,M_2(G)$ (equivalently totalized real division $0 / 0 = 0$) places the
edgeless graph $\overline{K}_n$ in $B$, while `zagrebPosClassA/B/C` captures the $m > 0$
convention (removing $\llbracket\overline{K}_n\rrbracket$ from $B$ and leaving $A$ and $C$
unchanged).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2305_05878

/-! ### 1. Graph-Level Zagreb Ratio Classes `A`, `B`, `C` -/

section GraphClasses

/-- Graph class `A`: `#E(G) * M_1(G) > |V(G)| * M_2(G)`. -/
def inZagrebClassA {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (#G.edgeFinset : ℝ) * G.firstZagrebIndex > (Fintype.card V : ℝ) * G.secondZagrebIndex

/-- Graph class `B`: `#E(G) * M_1(G) = |V(G)| * M_2(G)`. -/
def inZagrebClassB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (#G.edgeFinset : ℝ) * G.firstZagrebIndex = (Fintype.card V : ℝ) * G.secondZagrebIndex

/-- Graph class `C`: `#E(G) * M_1(G) < |V(G)| * M_2(G)`. -/
def inZagrebClassC {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (#G.edgeFinset : ℝ) * G.firstZagrebIndex < (Fintype.card V : ℝ) * G.secondZagrebIndex

theorem inZagrebClassA_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inZagrebClassA G =
      ((#G.edgeFinset : ℝ) * G.firstZagrebIndex > (Fintype.card V : ℝ) * G.secondZagrebIndex) :=
  rfl

theorem inZagrebClassB_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inZagrebClassB G =
      ((#G.edgeFinset : ℝ) * G.firstZagrebIndex = (Fintype.card V : ℝ) * G.secondZagrebIndex) :=
  rfl

theorem inZagrebClassC_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inZagrebClassC G =
      ((#G.edgeFinset : ℝ) * G.firstZagrebIndex < (Fintype.card V : ℝ) * G.secondZagrebIndex) :=
  rfl

private lemma inZagrebClassC_congr {V : Type*} [Fintype V] (G H : SimpleGraph V)
    (dG : DecidableRel G.Adj) (dH : DecidableRel H.Adj) (h : G = H) :
    @inZagrebClassC V _ G dG ↔ @inZagrebClassC V _ H dH := by
  subst h; obtain rfl : dG = dH := Subsingleton.elim dG dH; rfl

private lemma zagrebIndices_eq_zero_of_card_edgeFinset_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : #G.edgeFinset = 0) :
    G.firstZagrebIndex = 0 ∧ G.secondZagrebIndex = 0 := by
  have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hm
  rw [SimpleGraph.firstZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def, hempty, Finset.sum_empty,
    SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def, hempty, Finset.sum_empty]
  exact ⟨rfl, rfl⟩

/-- Guarded ratio characterization of `inZagrebClassA` when `0 < |V(G)|` and `0 < |E(G)|`. -/
theorem inZagrebClassA_iff_div_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) (hm : 0 < #G.edgeFinset) :
    inZagrebClassA G ↔
      G.firstZagrebIndex / (Fintype.card V : ℝ) > G.secondZagrebIndex / (#G.edgeFinset : ℝ) := by
  rw [inZagrebClassA_def, gt_iff_lt, gt_iff_lt,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn),
    mul_comm G.secondZagrebIndex, mul_comm G.firstZagrebIndex]

/-- Guarded ratio characterization of `inZagrebClassB` when `0 < |V(G)|` and `0 < |E(G)|`. -/
theorem inZagrebClassB_iff_div_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) (hm : 0 < #G.edgeFinset) :
    inZagrebClassB G ↔
      G.firstZagrebIndex / (Fintype.card V : ℝ) = G.secondZagrebIndex / (#G.edgeFinset : ℝ) := by
  rw [inZagrebClassB_def,
    div_eq_div_iff (Nat.cast_pos.mpr hn).ne' (Nat.cast_pos.mpr hm).ne',
    mul_comm G.firstZagrebIndex, mul_comm G.secondZagrebIndex]

/-- Guarded ratio characterization of `inZagrebClassC` when `0 < |V(G)|` and `0 < |E(G)|`. -/
theorem inZagrebClassC_iff_div_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) (hm : 0 < #G.edgeFinset) :
    inZagrebClassC G ↔
      G.firstZagrebIndex / (Fintype.card V : ℝ) < G.secondZagrebIndex / (#G.edgeFinset : ℝ) := by
  rw [inZagrebClassC_def, div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm),
    mul_comm G.firstZagrebIndex, mul_comm G.secondZagrebIndex]

/-- Every graph in `inZagrebClassA` has at least one edge. -/
theorem card_edgeFinset_pos_of_inZagrebClassA {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : inZagrebClassA G) : 0 < #G.edgeFinset := by
  by_contra hm
  obtain ⟨h1, h2⟩ := zagrebIndices_eq_zero_of_card_edgeFinset_eq_zero G (Nat.eq_zero_of_not_pos hm)
  simp [inZagrebClassA_def, Nat.eq_zero_of_not_pos hm, h1, h2] at h

/-- Every graph in `inZagrebClassC` has at least one edge. -/
theorem card_edgeFinset_pos_of_inZagrebClassC {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : inZagrebClassC G) : 0 < #G.edgeFinset := by
  by_contra hm
  obtain ⟨h1, h2⟩ := zagrebIndices_eq_zero_of_card_edgeFinset_eq_zero G (Nat.eq_zero_of_not_pos hm)
  simp [inZagrebClassC_def, Nat.eq_zero_of_not_pos hm, h1, h2] at h

/-- Direct ratio characterization of `inZagrebClassA` for `0 < |V(G)|`. -/
theorem inZagrebClassA_iff_div {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) :
    inZagrebClassA G ↔
      G.firstZagrebIndex / (Fintype.card V : ℝ) > G.secondZagrebIndex / (#G.edgeFinset : ℝ) := by
  rcases Nat.eq_zero_or_pos #G.edgeFinset with hm | hm
  · obtain ⟨h1, h2⟩ := zagrebIndices_eq_zero_of_card_edgeFinset_eq_zero G hm
    simp [inZagrebClassA_def, hm, h1, h2]
  · exact inZagrebClassA_iff_div_of_pos G hn hm

/-- Direct ratio characterization of `inZagrebClassB` for `0 < |V(G)|`. -/
theorem inZagrebClassB_iff_div {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) :
    inZagrebClassB G ↔
      G.firstZagrebIndex / (Fintype.card V : ℝ) = G.secondZagrebIndex / (#G.edgeFinset : ℝ) := by
  rcases Nat.eq_zero_or_pos #G.edgeFinset with hm | hm
  · obtain ⟨h1, h2⟩ := zagrebIndices_eq_zero_of_card_edgeFinset_eq_zero G hm
    simp [inZagrebClassB_def, hm, h1, h2]
  · exact inZagrebClassB_iff_div_of_pos G hn hm

/-- Direct ratio characterization of `inZagrebClassC` for `0 < |V(G)|`. -/
theorem inZagrebClassC_iff_div {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) :
    inZagrebClassC G ↔
      G.firstZagrebIndex / (Fintype.card V : ℝ) < G.secondZagrebIndex / (#G.edgeFinset : ℝ) := by
  rcases Nat.eq_zero_or_pos #G.edgeFinset with hm | hm
  · obtain ⟨h1, h2⟩ := zagrebIndices_eq_zero_of_card_edgeFinset_eq_zero G hm
    simp [inZagrebClassC_def, hm, h1, h2]
  · exact inZagrebClassC_iff_div_of_pos G hn hm

/-- Trichotomy: every finite simple graph belongs to `A`, `B`, or `C`. -/
theorem inZagrebClass_trichotomy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inZagrebClassA G ∨ inZagrebClassB G ∨ inZagrebClassC G := by
  rcases lt_trichotomy ((#G.edgeFinset : ℝ) * G.firstZagrebIndex)
      ((Fintype.card V : ℝ) * G.secondZagrebIndex) with hC | hB | hA
  · exact Or.inr (Or.inr hC)
  · exact Or.inr (Or.inl hB)
  · exact Or.inl hA

theorem not_inZagrebClassB_of_inZagrebClassA {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hA : inZagrebClassA G) : ¬ inZagrebClassB G := ne_of_gt hA

theorem not_inZagrebClassC_of_inZagrebClassA {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hA : inZagrebClassA G) : ¬ inZagrebClassC G := not_lt_of_gt hA

theorem not_inZagrebClassC_of_inZagrebClassB {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : inZagrebClassB G) : ¬ inZagrebClassC G := by
  rw [inZagrebClassB_def] at hB; rw [inZagrebClassC_def, hB]; exact lt_irrefl _

private lemma iso_card_edgeFinset_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : #G.edgeFinset = #H.edgeFinset := by
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)

theorem Iso.inZagrebClassA_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : inZagrebClassA G ↔ inZagrebClassA H := by
  rw [inZagrebClassA_def, inZagrebClassA_def, Fintype.card_congr e.toEquiv,
    iso_card_edgeFinset_eq e, e.firstZagrebIndex_eq, e.secondZagrebIndex_eq]

theorem Iso.inZagrebClassB_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : inZagrebClassB G ↔ inZagrebClassB H := by
  rw [inZagrebClassB_def, inZagrebClassB_def, Fintype.card_congr e.toEquiv,
    iso_card_edgeFinset_eq e, e.firstZagrebIndex_eq, e.secondZagrebIndex_eq]

theorem Iso.inZagrebClassC_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : inZagrebClassC G ↔ inZagrebClassC H := by
  rw [inZagrebClassC_def, inZagrebClassC_def, Fintype.card_congr e.toEquiv,
    iso_card_edgeFinset_eq e, e.firstZagrebIndex_eq, e.secondZagrebIndex_eq]

end GraphClasses

/-! ### 2. Unlabeled Zagreb Classes on `SimpleGraph.UnlabeledGraph n` -/

section UnlabeledClasses

private lemma liftUnlabeled_mk_congr {n : ℕ}
    (P : ∀ {m : ℕ}, ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], Prop)
    (hIso : ∀ {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj],
      G ≃g H → (P G ↔ P H))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SimpleGraph.liftUnlabeled (fun H ↦ by classical exact P H)
      (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G) ↔ P G := by
  classical
  rw [SimpleGraph.liftUnlabeled_mk (fun e ↦ hIso e)]
  congr! 1

/-- Unlabeled Zagreb class `A` on `SimpleGraph.UnlabeledGraph n`. -/
def unlabeledInZagrebClassA {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) : Prop :=
  SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebClassA G) C

/-- Unlabeled Zagreb class `B` on `SimpleGraph.UnlabeledGraph n`. -/
def unlabeledInZagrebClassB {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) : Prop :=
  SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebClassB G) C

/-- Unlabeled Zagreb class `C` on `SimpleGraph.UnlabeledGraph n`. -/
def unlabeledInZagrebClassC {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) : Prop :=
  SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebClassC G) C

theorem unlabeledInZagrebClassA_def {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    unlabeledInZagrebClassA C =
      SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebClassA G) C := rfl

theorem unlabeledInZagrebClassB_def {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    unlabeledInZagrebClassB C =
      SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebClassB G) C := rfl

theorem unlabeledInZagrebClassC_def {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    unlabeledInZagrebClassC C =
      SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebClassC G) C := rfl

@[simp]
theorem unlabeledInZagrebClassA_mk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebClassA (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G) ↔
      inZagrebClassA G :=
  liftUnlabeled_mk_congr _ (fun e ↦ Iso.inZagrebClassA_iff e) G

@[simp]
theorem unlabeledInZagrebClassB_mk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebClassB (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G) ↔
      inZagrebClassB G :=
  liftUnlabeled_mk_congr _ (fun e ↦ Iso.inZagrebClassB_iff e) G

@[simp]
theorem unlabeledInZagrebClassC_mk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebClassC (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G) ↔
      inZagrebClassC G :=
  liftUnlabeled_mk_congr _ (fun e ↦ Iso.inZagrebClassC_iff e) G

theorem unlabeledInZagrebClassA_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebClassA (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) Gᶜ) ↔
      inZagrebClassA Gᶜ :=
  unlabeledInZagrebClassA_mk Gᶜ

theorem unlabeledInZagrebClassB_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebClassB (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) Gᶜ) ↔
      inZagrebClassB Gᶜ :=
  unlabeledInZagrebClassB_mk Gᶜ

theorem unlabeledInZagrebClassC_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebClassC (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) Gᶜ) ↔
      inZagrebClassC Gᶜ :=
  unlabeledInZagrebClassC_mk Gᶜ

/-- Trichotomy on unlabeled graphs: every `C : SimpleGraph.UnlabeledGraph n` lies in `A`, `B`,
or `C`. -/
theorem unlabeledInZagrebClass_trichotomy {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    unlabeledInZagrebClassA C ∨ unlabeledInZagrebClassB C ∨ unlabeledInZagrebClassC C := by
  induction C using Quotient.inductionOn with
  | _ G => classical simpa using inZagrebClass_trichotomy G

theorem not_unlabeledInZagrebClassB_of_unlabeledInZagrebClassA {n : ℕ}
    {C : SimpleGraph.UnlabeledGraph n} (hA : unlabeledInZagrebClassA C) :
    ¬ unlabeledInZagrebClassB C := by
  induction C using Quotient.inductionOn with
  | _ G => classical simpa using not_inZagrebClassB_of_inZagrebClassA (by simpa using hA)

theorem not_unlabeledInZagrebClassC_of_unlabeledInZagrebClassA {n : ℕ}
    {C : SimpleGraph.UnlabeledGraph n} (hA : unlabeledInZagrebClassA C) :
    ¬ unlabeledInZagrebClassC C := by
  induction C using Quotient.inductionOn with
  | _ G => classical simpa using not_inZagrebClassC_of_inZagrebClassA (by simpa using hA)

theorem not_unlabeledInZagrebClassC_of_unlabeledInZagrebClassB {n : ℕ}
    {C : SimpleGraph.UnlabeledGraph n} (hB : unlabeledInZagrebClassB C) :
    ¬ unlabeledInZagrebClassC C := by
  induction C using Quotient.inductionOn with
  | _ G => classical simpa using not_inZagrebClassC_of_inZagrebClassB (by simpa using hB)

/-- Finite set of unlabeled graphs of order `n` in Zagreb class `A`. -/
noncomputable def zagrebClassA (n : ℕ) : Finset (SimpleGraph.UnlabeledGraph n) := by
  classical exact Finset.univ.filter unlabeledInZagrebClassA

/-- Finite set of unlabeled graphs of order `n` in Zagreb class `B`. -/
noncomputable def zagrebClassB (n : ℕ) : Finset (SimpleGraph.UnlabeledGraph n) := by
  classical exact Finset.univ.filter unlabeledInZagrebClassB

/-- Finite set of unlabeled graphs of order `n` in Zagreb class `C`. -/
noncomputable def zagrebClassC (n : ℕ) : Finset (SimpleGraph.UnlabeledGraph n) := by
  classical exact Finset.univ.filter unlabeledInZagrebClassC

@[simp]
theorem mem_zagrebClassA_iff {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    C ∈ zagrebClassA n ↔ unlabeledInZagrebClassA C := by
  simp only [zagrebClassA, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem mem_zagrebClassB_iff {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    C ∈ zagrebClassB n ↔ unlabeledInZagrebClassB C := by
  simp only [zagrebClassB, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem mem_zagrebClassC_iff {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    C ∈ zagrebClassC n ↔ unlabeledInZagrebClassC C := by
  simp only [zagrebClassC, Finset.mem_filter, Finset.mem_univ, true_and]

theorem disjoint_zagrebClassA_zagrebClassB (n : ℕ) :
    Disjoint (zagrebClassA n) (zagrebClassB n) := by
  rw [Finset.disjoint_left]; intro C hA hB
  exact not_unlabeledInZagrebClassB_of_unlabeledInZagrebClassA
    ((mem_zagrebClassA_iff C).mp hA) ((mem_zagrebClassB_iff C).mp hB)

theorem disjoint_zagrebClassB_zagrebClassC (n : ℕ) :
    Disjoint (zagrebClassB n) (zagrebClassC n) := by
  rw [Finset.disjoint_left]; intro C hB hC
  exact not_unlabeledInZagrebClassC_of_unlabeledInZagrebClassB
    ((mem_zagrebClassB_iff C).mp hB) ((mem_zagrebClassC_iff C).mp hC)

theorem disjoint_zagrebClassC_zagrebClassA (n : ℕ) :
    Disjoint (zagrebClassC n) (zagrebClassA n) := by
  rw [Finset.disjoint_left]; intro C hC hA
  exact not_unlabeledInZagrebClassC_of_unlabeledInZagrebClassA
    ((mem_zagrebClassA_iff C).mp hA) ((mem_zagrebClassC_iff C).mp hC)

/-- Partition cardinality identity:
`|A_n| + |B_n| + |C_n| = unlabeledGraphCount n`. -/
theorem card_zagrebClassA_add_card_zagrebClassB_add_card_zagrebClassC (n : ℕ) :
    #(zagrebClassA n) + #(zagrebClassB n) + #(zagrebClassC n) =
      SimpleGraph.unlabeledGraphCount n := by
  have hunion : zagrebClassA n ∪ zagrebClassB n ∪ zagrebClassC n = Finset.univ := by
    ext C
    simp only [Finset.mem_union, mem_zagrebClassA_iff, mem_zagrebClassB_iff,
      mem_zagrebClassC_iff, Finset.mem_univ, iff_true]
    rcases unlabeledInZagrebClass_trichotomy C with h | h | h <;> simp [h]
  have hdisjAB := disjoint_zagrebClassA_zagrebClassB n
  have hdisjABC : Disjoint (zagrebClassA n ∪ zagrebClassB n) (zagrebClassC n) :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_zagrebClassC_zagrebClassA n).symm, disjoint_zagrebClassB_zagrebClassC n⟩
  rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjABC, hunion,
    Finset.card_univ, Fintype.card_eq_nat_card, SimpleGraph.unlabeledGraphCount_def]

/-- Positive-edge Zagreb class `A`: graphs with `0 < |E(G)|` and `inZagrebClassA G`. -/
def inZagrebPosClassA {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  0 < #G.edgeFinset ∧ inZagrebClassA G

/-- Positive-edge Zagreb class `B`: graphs with `0 < |E(G)|` and `inZagrebClassB G`. -/
def inZagrebPosClassB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  0 < #G.edgeFinset ∧ inZagrebClassB G

/-- Positive-edge Zagreb class `C`: graphs with `0 < |E(G)|` and `inZagrebClassC G`. -/
def inZagrebPosClassC {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  0 < #G.edgeFinset ∧ inZagrebClassC G

theorem inZagrebPosClassA_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inZagrebPosClassA G = (0 < #G.edgeFinset ∧ inZagrebClassA G) := rfl

theorem inZagrebPosClassB_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inZagrebPosClassB G = (0 < #G.edgeFinset ∧ inZagrebClassB G) := rfl

theorem inZagrebPosClassC_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inZagrebPosClassC G = (0 < #G.edgeFinset ∧ inZagrebClassC G) := rfl

theorem Iso.inZagrebPosClassA_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : inZagrebPosClassA G ↔ inZagrebPosClassA H := by
  rw [inZagrebPosClassA_def, inZagrebPosClassA_def, iso_card_edgeFinset_eq e,
    Iso.inZagrebClassA_iff e]

theorem Iso.inZagrebPosClassB_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : inZagrebPosClassB G ↔ inZagrebPosClassB H := by
  rw [inZagrebPosClassB_def, inZagrebPosClassB_def, iso_card_edgeFinset_eq e,
    Iso.inZagrebClassB_iff e]

theorem Iso.inZagrebPosClassC_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : inZagrebPosClassC G ↔ inZagrebPosClassC H := by
  rw [inZagrebPosClassC_def, inZagrebPosClassC_def, iso_card_edgeFinset_eq e,
    Iso.inZagrebClassC_iff e]

/-- Unlabeled positive-edge Zagreb class `A`. -/
def unlabeledInZagrebPosClassA {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) : Prop :=
  SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebPosClassA G) C

/-- Unlabeled positive-edge Zagreb class `B`. -/
def unlabeledInZagrebPosClassB {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) : Prop :=
  SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebPosClassB G) C

/-- Unlabeled positive-edge Zagreb class `C`. -/
def unlabeledInZagrebPosClassC {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) : Prop :=
  SimpleGraph.liftUnlabeled (fun G ↦ by classical exact inZagrebPosClassC G) C

@[simp]
theorem unlabeledInZagrebPosClassA_mk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebPosClassA (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G) ↔
      inZagrebPosClassA G :=
  liftUnlabeled_mk_congr _ (fun e ↦ Iso.inZagrebPosClassA_iff e) G

@[simp]
theorem unlabeledInZagrebPosClassB_mk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebPosClassB (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G) ↔
      inZagrebPosClassB G :=
  liftUnlabeled_mk_congr _ (fun e ↦ Iso.inZagrebPosClassB_iff e) G

@[simp]
theorem unlabeledInZagrebPosClassC_mk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    unlabeledInZagrebPosClassC (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G) ↔
      inZagrebPosClassC G :=
  liftUnlabeled_mk_congr _ (fun e ↦ Iso.inZagrebPosClassC_iff e) G

/-- Finite set of positive-edge unlabeled graphs of order `n` in Zagreb class `A`. -/
noncomputable def zagrebPosClassA (n : ℕ) : Finset (SimpleGraph.UnlabeledGraph n) := by
  classical exact Finset.univ.filter unlabeledInZagrebPosClassA

/-- Finite set of positive-edge unlabeled graphs of order `n` in Zagreb class `B`. -/
noncomputable def zagrebPosClassB (n : ℕ) : Finset (SimpleGraph.UnlabeledGraph n) := by
  classical exact Finset.univ.filter unlabeledInZagrebPosClassB

/-- Finite set of positive-edge unlabeled graphs of order `n` in Zagreb class `C`. -/
noncomputable def zagrebPosClassC (n : ℕ) : Finset (SimpleGraph.UnlabeledGraph n) := by
  classical exact Finset.univ.filter unlabeledInZagrebPosClassC

@[simp]
theorem mem_zagrebPosClassA_iff {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    C ∈ zagrebPosClassA n ↔ unlabeledInZagrebPosClassA C := by
  simp only [zagrebPosClassA, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem mem_zagrebPosClassB_iff {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    C ∈ zagrebPosClassB n ↔ unlabeledInZagrebPosClassB C := by
  simp only [zagrebPosClassB, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem mem_zagrebPosClassC_iff {n : ℕ} (C : SimpleGraph.UnlabeledGraph n) :
    C ∈ zagrebPosClassC n ↔ unlabeledInZagrebPosClassC C := by
  simp only [zagrebPosClassC, Finset.mem_filter, Finset.mem_univ, true_and]

theorem zagrebPosClassA_eq_zagrebClassA (n : ℕ) : zagrebPosClassA n = zagrebClassA n := by
  ext C
  induction C using Quotient.inductionOn with
  | _ G =>
    classical
    simp only [mem_zagrebPosClassA_iff, unlabeledInZagrebPosClassA_mk, inZagrebPosClassA_def,
      mem_zagrebClassA_iff, unlabeledInZagrebClassA_mk]
    exact ⟨And.right, fun h ↦ ⟨card_edgeFinset_pos_of_inZagrebClassA G h, h⟩⟩

theorem zagrebPosClassC_eq_zagrebClassC (n : ℕ) : zagrebPosClassC n = zagrebClassC n := by
  ext C
  induction C using Quotient.inductionOn with
  | _ G =>
    classical
    simp only [mem_zagrebPosClassC_iff, unlabeledInZagrebPosClassC_mk, inZagrebPosClassC_def,
      mem_zagrebClassC_iff, unlabeledInZagrebClassC_mk]
    exact ⟨And.right, fun h ↦ ⟨card_edgeFinset_pos_of_inZagrebClassC G h, h⟩⟩

theorem zagrebPosClassB_subset_zagrebClassB (n : ℕ) : zagrebPosClassB n ⊆ zagrebClassB n := by
  intro C hC
  induction C using Quotient.inductionOn with
  | _ G =>
    classical
    simp only [mem_zagrebPosClassB_iff, unlabeledInZagrebPosClassB_mk,
      inZagrebPosClassB_def] at hC
    simp only [mem_zagrebClassB_iff, unlabeledInZagrebClassB_mk]
    exact hC.2

private lemma card_edgeFinset_pos_iff_mk_ne_bot {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    0 < #G.edgeFinset ↔
      Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G ≠
        Quotient.mk (SimpleGraph.isoSetoid (Fin n)) ⊥ := by
  constructor
  · rintro hpos heq
    obtain ⟨e⟩ := (SimpleGraph.isoSetoid_iff G ⊥).mp (Quotient.exact heq)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    induction a using Sym2.ind with
    | _ u v => exact absurd (e.map_rel_iff.mpr (G.mem_edgeFinset.mp ha)) (by simp)
  · intro hne
    by_contra hm
    have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hm)
    have hbot : G = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj; have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      rw [hempty] at hmem; simp at hmem
    subst hbot; exact hne rfl

theorem zagrebPosClassB_eq_erase_bot (n : ℕ) :
    zagrebPosClassB n =
      (zagrebClassB n).erase (Quotient.mk (SimpleGraph.isoSetoid (Fin n)) ⊥) := by
  ext C
  induction C using Quotient.inductionOn with
  | _ G =>
    classical
    simp only [mem_zagrebPosClassB_iff, unlabeledInZagrebPosClassB_mk, inZagrebPosClassB_def,
      Finset.mem_erase, mem_zagrebClassB_iff, unlabeledInZagrebClassB_mk,
      card_edgeFinset_pos_iff_mk_ne_bot]

theorem bot_mem_zagrebClassB (n : ℕ) :
    Quotient.mk (SimpleGraph.isoSetoid (Fin n)) ⊥ ∈ zagrebClassB n := by
  classical simp [inZagrebClassB_def]

theorem card_zagrebPosClassB_add_one (n : ℕ) :
    #(zagrebPosClassB n) + 1 = #(zagrebClassB n) := by
  rw [zagrebPosClassB_eq_erase_bot]
  exact Finset.card_erase_add_one (bot_mem_zagrebClassB n)

end UnlabeledClasses

/-! ### 3. Complement Lemma -/

section ComplementLemma

private lemma isRegular_of_card_eq_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 2) : G.IsRegular := by
  classical
  have huniv2 : (Finset.univ : Finset V).card = 2 := by rw [Finset.card_univ, hcard]
  obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp huniv2
  have hmem : ∀ z : V, z = x ∨ z = y := fun z ↦ by
    have : z ∈ ({x, y} : Finset V) := huniv ▸ Finset.mem_univ z; simpa using this
  have hdeg : G.degree x = G.degree y := by
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ ↦ if z = x then y else x)
      (fun z hz ↦ (G.mem_neighborFinset _ _).mpr ?_)
      (fun a _ b _ hab ↦ ?_)
      (fun w hw ↦ ⟨if w = x then y else x, (G.mem_neighborFinset _ _).mpr ?_, ?_⟩)
    · rcases hmem z with hzx | hzy
      · rw [hzx] at hz; simp at hz
      · rw [hzy, ite_eq_right hxy.symm]; exact ((G.mem_neighborFinset x y).mp (hzy ▸ hz)).symm
    · rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;> simp_all
    · rcases hmem w with hwx | hwy
      · rw [hwx, ite_eq_left rfl]; exact ((G.mem_neighborFinset y x).mp (hwx ▸ hw)).symm
      · rw [hwy] at hw; simp at hw
    · rcases hmem w with rfl | rfl <;> simp [hxy.symm]
  refine ⟨G.degree x, fun v ↦ ?_⟩
  rcases hmem v with rfl | rfl <;> [rfl; exact hdeg.symm]

/-- Complement lemma, part (i): if `1 < |V(G)|` and `G` is in class `A`, then `Gᶜ` is in
class `C`. -/
theorem lemma_compl_of_inZagrebClassA {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 1 < Fintype.card V)
    (hA : inZagrebClassA G) : inZagrebClassC Gᶜ := by
  rw [inZagrebClassC_def]
  have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hcs : (0 : ℝ) ≤ (Fintype.card V : ℝ) / 2 * G.firstZagrebIndex -
      2 * (#G.edgeFinset : ℝ) ^ 2 := by
    linarith [G.four_mul_card_edgeFinset_sq_le_card_mul_firstZagrebIndex]
  have hterm1 := mul_nonneg hn2 hcs
  have hterm2 : 0 < (#G.edgeFinset : ℝ) * G.firstZagrebIndex -
      (Fintype.card V : ℝ) * G.secondZagrebIndex := sub_pos.mpr hA
  linarith [G.card_mul_secondZagrebIndex_compl_sub]

/-- Complement lemma, part (ii): if `1 < |V(G)|`, `G` is not regular, and `G` is in class `B`,
then `Gᶜ` is in class `C`. -/
theorem lemma_compl_of_not_isRegular_of_inZagrebClassB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 1 < Fintype.card V)
    (hirreg : ¬ G.IsRegular) (hB : inZagrebClassB G) : inZagrebClassC Gᶜ := by
  rw [inZagrebClassC_def]
  have hn3 : 2 < Fintype.card V := by
    by_contra hle
    exact hirreg (isRegular_of_card_eq_two G (by omega))
  have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn3
    linarith
  have hcs : (0 : ℝ) < (Fintype.card V : ℝ) / 2 * G.firstZagrebIndex -
      2 * (#G.edgeFinset : ℝ) ^ 2 := by
    linarith [G.four_mul_card_edgeFinset_sq_lt_card_mul_firstZagrebIndex_of_not_isRegular hirreg]
  have hterm1 := mul_pos hn2 hcs
  have hterm2 : (#G.edgeFinset : ℝ) * G.firstZagrebIndex -
      (Fintype.card V : ℝ) * G.secondZagrebIndex = 0 := sub_eq_zero.mpr hB
  linarith [G.card_mul_secondZagrebIndex_compl_sub]

end ComplementLemma

/-! ### 4. Single-Edge Surgery Lemma -/

section EdgeSurgeryLemma

private lemma card_edgeFinset_eq_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) / 2 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hd.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hR : (Fintype.card V : ℝ) * (d : ℝ) = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast hsum
  linarith

/-- Single-edge deletion lemma: deleting any edge `s(u, v)` from a regular graph `G` on `|V| > 3`
vertices produces a graph in class `C`. -/
theorem lemma_deleteEdge_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 < Fintype.card V)
    (hreg : G.IsRegular) {u v : V} (huv : G.Adj u v) :
    inZagrebClassC (G.deleteEdges {s(u, v)}) := by
  obtain ⟨d, hd⟩ := hreg
  rw [inZagrebClassC_def]
  have hm1 : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
  have hm_eq := card_edgeFinset_eq_of_isRegularOfDegree hd
  have hdiff : (Fintype.card V : ℝ) * (G.deleteEdges {s(u, v)}).secondZagrebIndex -
      (#(G.deleteEdges {s(u, v)}).edgeFinset : ℝ) *
        (G.deleteEdges {s(u, v)}).firstZagrebIndex =
      ((Fintype.card V : ℝ) - 4) * (d : ℝ) + 2 := by
    rw [G.card_edgeFinset_deleteEdge_of_adj huv, Nat.cast_sub hm1, Nat.cast_one,
      hd.firstZagrebIndex_deleteEdge huv, hd.secondZagrebIndex_deleteEdge huv, hm_eq]
    ring
  have hn4 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 4 := by
    have : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hmul := mul_nonneg hn4 (Nat.cast_nonneg d)
  linarith

/-- Membership version of `lemma_deleteEdge_of_isRegular` for `e ∈ G.edgeFinset`. -/
theorem lemma_deleteEdge_mem_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 < Fintype.card V)
    (hreg : G.IsRegular) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    inZagrebClassC (G.deleteEdges {e}) := by
  induction e using Sym2.ind with
  | _ u v => exact lemma_deleteEdge_of_isRegular hn hreg (G.mem_edgeFinset.mp he)

/-- Single-edge addition lemma: adding any non-edge `SimpleGraph.edge u v` to a regular graph
`G` on `|V| > 3` vertices produces a graph in class `C`. -/
theorem lemma_sup_edge_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 < Fintype.card V)
    (hreg : G.IsRegular) {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) :
    inZagrebClassC (G ⊔ SimpleGraph.edge u v) := by
  obtain ⟨d, hd⟩ := hreg
  rw [inZagrebClassC_def]
  have hm_eq := card_edgeFinset_eq_of_isRegularOfDegree hd
  have h1 : ∀ inst : DecidableRel (G ⊔ SimpleGraph.edge u v).Adj,
      @SimpleGraph.firstZagrebIndex V _ (G ⊔ SimpleGraph.edge u v) inst =
        (#G.edgeFinset : ℝ) * (2 * (d : ℝ)) + 4 * (d : ℝ) + 2 := fun inst ↦ by
    convert hd.firstZagrebIndex_sup_edge hne huv
  have h2 : ∀ inst : DecidableRel (G ⊔ SimpleGraph.edge u v).Adj,
      @SimpleGraph.secondZagrebIndex V _ (G ⊔ SimpleGraph.edge u v) inst =
        (#G.edgeFinset : ℝ) * (d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1 := fun inst ↦ by
    convert hd.secondZagrebIndex_sup_edge hne huv
  have hc : ∀ inst : Fintype (G ⊔ SimpleGraph.edge u v).edgeSet,
      (@Finset.card _ (@SimpleGraph.edgeFinset V (G ⊔ SimpleGraph.edge u v) inst) : ℝ) =
        (#G.edgeFinset : ℝ) + 1 := fun inst ↦ by
    have hnat : @Finset.card _ (@SimpleGraph.edgeFinset V (G ⊔ SimpleGraph.edge u v) inst) =
        #G.edgeFinset + 1 := by
      convert G.card_edgeFinset_sup_edge_of_not_adj hne huv
    rw [hnat, Nat.cast_add, Nat.cast_one]
  have hn4 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 4 := by
    have : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  have hpos : 0 < ((Fintype.card V : ℝ) - 4) * ((d : ℝ) + 1) + 2 := by
    linarith [mul_nonneg hn4 hd1]
  rw [hc _, h1 _, h2 _, hm_eq]
  linarith [show ((Fintype.card V : ℝ) * (d : ℝ) / 2 + 1) *
      ((Fintype.card V : ℝ) * (d : ℝ) / 2 * (2 * (d : ℝ)) + 4 * (d : ℝ) + 2) +
      (((Fintype.card V : ℝ) - 4) * ((d : ℝ) + 1) + 2) =
      (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) * (d : ℝ) / 2 * (d : ℝ) ^ 2 +
          3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1) by ring]

/-- Membership version of `lemma_sup_edge_of_isRegular` for `e ∈ Gᶜ.edgeFinset`. -/
theorem lemma_sup_edge_mem_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 < Fintype.card V)
    (hreg : G.IsRegular) {e : Sym2 V} (he : e ∈ Gᶜ.edgeFinset) :
    inZagrebClassC (G ⊔ SimpleGraph.fromEdgeSet {e}) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : Gᶜ.Adj u v := Gᶜ.mem_edgeFinset.mp he
    have hne : u ≠ v := Gᶜ.ne_of_adj hadj
    have huv : ¬ G.Adj u v := (G.compl_adj u v).mp hadj |>.2
    exact (inZagrebClassC_congr _ _ _ _ rfl).mpr (lemma_sup_edge_of_isRegular hn hreg hne huv)

end EdgeSurgeryLemma

end Papers.arxiv_2305_05878
