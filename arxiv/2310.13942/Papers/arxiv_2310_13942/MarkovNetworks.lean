module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication for
   Probabilistic Graphical Models", arXiv:2310.13942 (v1), https://arxiv.org/abs/2310.13942v1,
   DOI: https://doi.org/10.1613/jair.1.16467. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.MarkovRandomField
public import Papers.arxiv_2310_13942.Defs
public import Papers.arxiv_2310_13942.IntersectionCounterexample

/-!
# Markov Networks, Graphoid Completeness, and Separator Non-Relaxation (`arXiv:2310.13942v1`)

Formalization of finite graphoids and independence graphs for undirected Markov networks,
Geiger–Pearl soundness and completeness of graphoid inference from pairwise saturated conditional
independences, Dawid / Pearl–Paz graphoid closure of strictly positive discrete distributions, and
the impossibility of approximate relaxation for Markov-network separators over strictly positive
distributions, from Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`), under standard Lean axioms.

## Main declarations

- Finite graphoids, graphoid closure, pairwise saturated CIs, and independence graphs:
  `Papers.arxiv_2310_13942.IsFinsetGraphoid`,
  `Papers.arxiv_2310_13942.isGraphoid_iff_isFinsetGraphoid_coe`,
  `Papers.arxiv_2310_13942.GraphoidClosure`,
  `Papers.arxiv_2310_13942.isFinsetGraphoid_graphoidClosure`,
  `Papers.arxiv_2310_13942.graphoidClosure_iff`,
  `Papers.arxiv_2310_13942.graphoidClosure_of_semiGraphoidClosure`,
  `Papers.arxiv_2310_13942.graphPairwiseCIs`,
  `Papers.arxiv_2310_13942.pairwiseSaturatedCIs`,
  `Papers.arxiv_2310_13942.independenceGraph`,
  `Papers.arxiv_2310_13942.graphPairwiseCIs_independenceGraph`.
- Geiger–Pearl graphoid soundness/completeness and strictly positive discrete distributions:
  `Papers.arxiv_2310_13942.graphoidClosure_graphPairwiseCIs_iff_separates`,
  `Papers.arxiv_2310_13942.saturatedGraphoids_tfae`,
  `Papers.arxiv_2310_13942.isFinsetGraphoid_pmfSubsetEntropyReal_of_pos`,
  `Papers.arxiv_2310_13942.isFinsetGraphoid_pmfSubsetEntropyBase_of_pos`,
  `Papers.arxiv_2310_13942.exists_saturatedGraphoids_witness`.
- Non-relaxation of Markov-network separators:
  `Papers.arxiv_2310_13942.markovCounterexampleGraph`,
  `Papers.arxiv_2310_13942.MarkovCounterexampleDom`,
  `Papers.arxiv_2310_13942.markov_separator_does_not_relax`,
  `Papers.arxiv_2310_13942.markov_separator_does_not_relax_real`,
  `Papers.arxiv_2310_13942.pairwiseEpsCIs`,
  `Papers.arxiv_2310_13942.epsIndependenceGraph`,
  `Papers.arxiv_2310_13942.pairwiseEpsCIs_separator_does_not_relax`.

## Source correspondence

From Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`):
- `Preliminaries.tex`, Section 3.1 (`\label{sec:MarkovNets}`,
  lines 255–270): `IsFinsetGraphoid`, `isGraphoid_iff_isFinsetGraphoid_coe`, `GraphoidClosure`,
  `GraphoidClosure.sound`, `isFinsetGraphoid_graphoidClosure`, `graphoidClosure_iff`,
  `graphoidClosure_of_semiGraphoidClosure`, `graphPairwiseCIs`, `pairwiseSaturatedCIs`,
  `independenceGraph`, `graphPairwiseCIs_independenceGraph`,
  `graphoidClosure_graphPairwiseCIs_iff_separates`, `saturatedGraphoids_tfae`,
  `isFinsetGraphoid_pmfSubsetEntropyReal_of_pos`,
  `isFinsetGraphoid_pmfSubsetEntropyBase_of_pos`, `exists_saturatedGraphoids_witness`.
- `FormalStatementOfResults.tex`, Section 4 (`\label{sec:results}`, line 15) and
  `Preliminaries.tex` (line 270): `markovCounterexampleGraph`,
  `markovCounterexampleGraph_separates_zero_one`,
  `markovCounterexampleGraph_separates_zero_one_two`, `MarkovCounterexampleDom`,
  `markov_separator_does_not_relax`, `markov_separator_does_not_relax_real`,
  `pairwiseEpsCIs`, `epsIndependenceGraph`, `pairwiseEpsCIs_separator_does_not_relax`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2310_13942

/-! ### Finite graphoids, graphoid closure, pairwise saturated CIs, and independence graphs -/

section FiniteGraphoidsAndMarkovNetworks

variable {V : Type*}

/-- A ternary relation on `Finset V` is a *finite-set graphoid* if it is a finite-set
semi-graphoid and satisfies the intersection axiom for disjoint `B` and `D`. -/
def IsFinsetGraphoid [DecidableEq V] (I : Finset V → Finset V → Finset V → Prop) : Prop :=
  ProbabilityTheory.IsFinsetSemiGraphoid I ∧
    ∀ ⦃A B D C : Finset V⦄, Disjoint B D → I A B (C ∪ D) → I A D (C ∪ B) → I A (B ∪ D) C

/-- Definitional unfolding of `IsFinsetGraphoid`. -/
lemma isFinsetGraphoid_def [DecidableEq V] (I : Finset V → Finset V → Finset V → Prop) :
    IsFinsetGraphoid I = (ProbabilityTheory.IsFinsetSemiGraphoid I ∧
      ∀ ⦃A B D C : Finset V⦄, Disjoint B D → I A B (C ∪ D) → I A D (C ∪ B) → I A (B ∪ D) C) := by
  rfl

/-- Equivalence characterization of `IsFinsetGraphoid`. -/
@[simp, grind =]
lemma isFinsetGraphoid_iff [DecidableEq V] {I : Finset V → Finset V → Finset V → Prop} :
    IsFinsetGraphoid I ↔ ProbabilityTheory.IsFinsetSemiGraphoid I ∧
      ∀ ⦃A B D C : Finset V⦄, Disjoint B D → I A B (C ∪ D) → I A D (C ∪ B) → I A (B ∪ D) C := by
  rfl

/-- Underlying finite-set semi-graphoid structure of an `IsFinsetGraphoid`. -/
lemma IsFinsetGraphoid.isFinsetSemiGraphoid [DecidableEq V]
    {I : Finset V → Finset V → Finset V → Prop} (hI : IsFinsetGraphoid I) :
    ProbabilityTheory.IsFinsetSemiGraphoid I := (isFinsetGraphoid_iff.mp hI).1

/-- Intersection rule for an `IsFinsetGraphoid`. -/
lemma IsFinsetGraphoid.intersection [DecidableEq V]
    {I : Finset V → Finset V → Finset V → Prop} (hI : IsFinsetGraphoid I)
    {A B D C : Finset V} (hBD : Disjoint B D) (h₁ : I A B (C ∪ D)) (h₂ : I A D (C ∪ B)) :
    I A (B ∪ D) C := (isFinsetGraphoid_iff.mp hI).2 hBD h₁ h₂

/-- Restricting any `Set V` graphoid to `Finset V` coercions yields an `IsFinsetGraphoid`. -/
theorem isFinsetGraphoid_of_isGraphoid [DecidableEq V]
    {J : Set V → Set V → Set V → Prop} (hJ : ProbabilityTheory.IsGraphoid J) :
    IsFinsetGraphoid (fun A B C : Finset V ↦ J A B C) := by
  rw [isFinsetGraphoid_iff]
  refine ⟨⟨fun A C ↦ by simpa using hJ.isSemiGraphoid.trivial_left (A : Set V) (C : Set V),
      fun _ _ _ h ↦ hJ.isSemiGraphoid.symm h,
      fun A B D C h ↦ hJ.isSemiGraphoid.decomp (by simpa [Finset.coe_union] using h),
      fun A B D C h ↦ by
        simpa [Finset.coe_union] using
          hJ.isSemiGraphoid.weak_union (by simpa [Finset.coe_union] using h),
      fun A B D C h₁ h₂ ↦ by
        simpa [Finset.coe_union] using
          hJ.isSemiGraphoid.contraction h₁ (by simpa [Finset.coe_union] using h₂)⟩,
    fun A B D C hBD h₁ h₂ ↦ by
      simpa [Finset.coe_union] using hJ.intersection (Finset.disjoint_coe.mpr hBD)
        (by simpa [Finset.coe_union] using h₁) (by simpa [Finset.coe_union] using h₂)⟩

private def setToFinset [Fintype V] (S : Set V) : Finset V :=
  @Finset.filter V (· ∈ S) (Classical.decPred _) Finset.univ

private lemma coe_setToFinset [Fintype V] (S : Set V) :
    ((setToFinset S : Finset V) : Set V) = S := by ext v; simp [setToFinset]

private lemma setToFinset_coe [Fintype V] (A : Finset V) :
    setToFinset (A : Set V) = A := by ext v; simp [setToFinset]

private lemma setToFinset_empty [Fintype V] :
    setToFinset (∅ : Set V) = ∅ := by ext v; simp [setToFinset]

private lemma setToFinset_union [Fintype V] [DecidableEq V] (S T : Set V) :
    setToFinset (S ∪ T) = setToFinset S ∪ setToFinset T := by ext v; simp [setToFinset]

private lemma setToFinset_disjoint [Fintype V] {S T : Set V} (h : Disjoint S T) :
    Disjoint (setToFinset S) (setToFinset T) := by
  rw [← Finset.disjoint_coe, coe_setToFinset, coe_setToFinset]; exact h

private lemma isGraphoid_set_of_isFinsetGraphoid [Fintype V] [DecidableEq V]
    {I : Finset V → Finset V → Finset V → Prop} (hI : IsFinsetGraphoid I) :
    ProbabilityTheory.IsGraphoid (fun A B C : Set V ↦
      I (setToFinset A) (setToFinset B) (setToFinset C)) := by
  have hSG := hI.isFinsetSemiGraphoid
  refine ⟨⟨fun A C ↦ by dsimp only; rw [setToFinset_empty]; exact hSG.trivial_right _ _,
      fun _ _ _ h ↦ hSG.symm h,
      fun A B D C h ↦ by dsimp only at h ⊢; rw [setToFinset_union] at h; exact hSG.decomp h,
      fun A B D C h ↦ by dsimp only at h ⊢; rw [setToFinset_union] at h ⊢; exact hSG.weak_union h,
      fun A B D C h₁ h₂ ↦ by
        dsimp only at h₁ h₂ ⊢; rw [setToFinset_union] at h₂ ⊢; exact hSG.contraction h₁ h₂⟩,
    fun A B D C hBD h₁ h₂ ↦ by
      dsimp only at h₁ h₂ ⊢; rw [setToFinset_union] at h₁ h₂ ⊢
      exact hI.intersection (setToFinset_disjoint hBD) h₁ h₂⟩

/-- On a finite variable type `V`, `ProbabilityTheory.IsGraphoid J` is equivalent to
`IsFinsetGraphoid` on `Finset V` coercions. -/
theorem isGraphoid_iff_isFinsetGraphoid_coe [Finite V] [DecidableEq V]
    {J : Set V → Set V → Set V → Prop} :
    ProbabilityTheory.IsGraphoid J ↔ IsFinsetGraphoid (fun A B C : Finset V ↦ J A B C) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨isFinsetGraphoid_of_isGraphoid, fun hfin ↦ ?_⟩
  convert isGraphoid_set_of_isFinsetGraphoid hfin using 1
  ext A B C; simp only [coe_setToFinset]

/-- Inductive derivability of a CI triple from a finite antecedent set `S` under the graphoid
axioms (triviality, symmetry, decomposition, weak union, contraction, and disjoint intersection). -/
inductive GraphoidClosure [DecidableEq V] (S : Finset (CITriple V)) : CITriple V → Prop
  | mem {t : CITriple V} : t ∈ S → GraphoidClosure S t
  | trivial_left (A C : Finset V) : GraphoidClosure S (∅, A, C)
  | symm {A B C : Finset V} : GraphoidClosure S (A, B, C) → GraphoidClosure S (B, A, C)
  | decomp {A B D C : Finset V} :
      GraphoidClosure S (A, B ∪ D, C) → GraphoidClosure S (A, B, C)
  | weak_union {A B D C : Finset V} :
      GraphoidClosure S (A, B ∪ D, C) → GraphoidClosure S (A, B, C ∪ D)
  | contraction {A B D C : Finset V} :
      GraphoidClosure S (A, B, C) → GraphoidClosure S (A, D, B ∪ C) →
        GraphoidClosure S (A, B ∪ D, C)
  | intersection {A B D C : Finset V} :
      Disjoint B D → GraphoidClosure S (A, B, C ∪ D) → GraphoidClosure S (A, D, C ∪ B) →
        GraphoidClosure S (A, B ∪ D, C)

/-- Soundness of `GraphoidClosure`: every triple derivable from `S` holds in any finite-set
graphoid `I` containing `S`. -/
theorem GraphoidClosure.sound [DecidableEq V] {S : Finset (CITriple V)}
    {I : Finset V → Finset V → Finset V → Prop} (hI : IsFinsetGraphoid I)
    (hS : ∀ t ∈ S, I t.1 t.2.1 t.2.2) {t : CITriple V} (ht : GraphoidClosure S t) :
    I t.1 t.2.1 t.2.2 := by
  induction ht with
  | mem hm => exact hS _ hm
  | trivial_left A C => exact hI.isFinsetSemiGraphoid.trivial_left A C
  | symm _ ih => exact hI.isFinsetSemiGraphoid.symm ih
  | decomp _ ih => exact hI.isFinsetSemiGraphoid.decomp ih
  | weak_union _ ih => exact hI.isFinsetSemiGraphoid.weak_union ih
  | contraction _ _ ih₁ ih₂ => exact hI.isFinsetSemiGraphoid.contraction ih₁ ih₂
  | intersection hBD _ _ ih₁ ih₂ => exact hI.intersection hBD ih₁ ih₂

/-- `GraphoidClosure S` itself forms a finite-set graphoid. -/
theorem isFinsetGraphoid_graphoidClosure [DecidableEq V] (S : Finset (CITriple V)) :
    IsFinsetGraphoid (fun A B C ↦ GraphoidClosure S (A, B, C)) := by
  rw [isFinsetGraphoid_iff]
  exact ⟨⟨GraphoidClosure.trivial_left, fun _ _ _ ↦ GraphoidClosure.symm,
    fun _ _ _ _ ↦ GraphoidClosure.decomp, fun _ _ _ _ ↦ GraphoidClosure.weak_union,
    fun _ _ _ _ ↦ GraphoidClosure.contraction⟩,
   fun _ _ _ _ ↦ GraphoidClosure.intersection⟩

/-- Characterization of `GraphoidClosure S t` as the smallest finite-set graphoid containing `S`. -/
theorem graphoidClosure_iff [DecidableEq V] {S : Finset (CITriple V)} {t : CITriple V} :
    GraphoidClosure S t ↔
      ∀ I : Finset V → Finset V → Finset V → Prop,
        IsFinsetGraphoid I → (∀ s ∈ S, I s.1 s.2.1 s.2.2) → I t.1 t.2.1 t.2.2 :=
  ⟨fun ht _ hI hS ↦ ht.sound hI hS,
    fun hall ↦ hall _ (isFinsetGraphoid_graphoidClosure S) fun _ hs ↦ GraphoidClosure.mem hs⟩

/-- Every triple in the semi-graphoid closure of `S` also lies in the graphoid closure of `S`. -/
theorem graphoidClosure_of_semiGraphoidClosure [DecidableEq V] {S : Finset (CITriple V)}
    {t : CITriple V} (ht : ProbabilityTheory.SemiGraphoidClosure S t) : GraphoidClosure S t :=
  ht.sound (isFinsetGraphoid_graphoidClosure S).isFinsetSemiGraphoid fun _ hs ↦
    GraphoidClosure.mem hs

/-- Monotonicity of `GraphoidClosure` in the antecedent set `S₁ ⊆ S₂`. -/
theorem GraphoidClosure.mono [DecidableEq V] {S₁ S₂ : Finset (CITriple V)} (hsub : S₁ ⊆ S₂)
    {t : CITriple V} (ht : GraphoidClosure S₁ t) : GraphoidClosure S₂ t :=
  ht.sound (isFinsetGraphoid_graphoidClosure S₂) fun _ hs ↦ GraphoidClosure.mem (hsub hs)

/-- The set of pairwise saturated CI triples $(\{u\}; \{v\} \mid V \setminus \{u, v\})$ associated
to all distinct non-adjacent vertex pairs `u ≠ v` of an undirected graph `G : SimpleGraph V`. -/
def graphPairwiseCIs [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (CITriple V) := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).image
    fun p ↦ ({p.1}, {p.2}, Finset.univ \ {p.1, p.2})

/-- Definitional unfolding of `graphPairwiseCIs`. -/
lemma graphPairwiseCIs_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    graphPairwiseCIs G = (by
      classical
      exact ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).image
        fun p ↦ ({p.1}, {p.2}, Finset.univ \ {p.1, p.2})) := by rfl

/-- Membership characterization for `graphPairwiseCIs G`. -/
@[simp, grind =]
theorem mem_graphPairwiseCIs_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {σ : CITriple V} :
    σ ∈ graphPairwiseCIs G ↔
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ σ = ({u}, {v}, Finset.univ \ {u, v}) := by
  classical
  rw [graphPairwiseCIs_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨u, v, ⟨hne, hnadj⟩, hσ⟩ ↦ ⟨u, v, hne, hnadj, hσ.symm⟩,
    fun ⟨u, v, hne, hnadj, hσ⟩ ↦ ⟨u, v, ⟨hne, hnadj⟩, hσ.symm⟩⟩

/-- Direct membership test in `graphPairwiseCIs G` for a pairwise triple
`({u}, {v}, Finset.univ \ {u, v})`. -/
@[simp 1100]
theorem pair_mem_graphPairwiseCIs_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V} :
    ({u}, {v}, Finset.univ \ {u, v}) ∈ graphPairwiseCIs G ↔ u ≠ v ∧ ¬ G.Adj u v := by
  rw [mem_graphPairwiseCIs_iff]
  refine ⟨fun ⟨u', v', hne, hnadj, heq⟩ ↦ ?_, fun ⟨hne, hnadj⟩ ↦ ⟨u, v, hne, hnadj, rfl⟩⟩
  have hu : u = u' := Finset.singleton_inj.mp (Prod.mk.inj heq).1
  have hv : v = v' := Finset.singleton_inj.mp (Prod.mk.inj (Prod.mk.inj heq).2).1
  subst hu hv; exact ⟨hne, hnadj⟩

/-- Every CI triple in `graphPairwiseCIs G` is saturated. -/
theorem isSaturatedCI_of_mem_graphPairwiseCIs [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {σ : CITriple V} (hσ : σ ∈ graphPairwiseCIs G) : IsSaturatedCI σ := by
  obtain ⟨u, v, _, _, rfl⟩ := mem_graphPairwiseCIs_iff.mp hσ
  rw [isSaturatedCI_iff, ciVars_mk]; ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_univ, true_and]; tauto

/-- Every CI triple in `graphPairwiseCIs G` is elemental. -/
theorem isElementalCI_of_mem_graphPairwiseCIs [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {σ : CITriple V} (hσ : σ ∈ graphPairwiseCIs G) : IsElementalCI σ := by
  obtain ⟨u, v, _, _, rfl⟩ := mem_graphPairwiseCIs_iff.mp hσ; simp [isElementalCI_iff]

/-- The set $\Sigma_{\mathrm{pair}}(h) = \{(\{u\}; \{v\} \mid V \setminus \{u, v\}) : u \ne v \land
I_h(\{u\}; \{v\} \mid V \setminus \{u, v\}) = 0\}$ of pairwise saturated CIs satisfied by `h`. -/
def pairwiseSaturatedCIs [Fintype V] [DecidableEq V] (h : Finset V → ℝ) : Finset (CITriple V) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    p.1 ≠ p.2 ∧ ciEval h ({p.1}, {p.2}, Finset.univ \ {p.1, p.2}) = 0).image
    fun p ↦ ({p.1}, {p.2}, Finset.univ \ {p.1, p.2})

/-- Definitional unfolding of `pairwiseSaturatedCIs`. -/
lemma pairwiseSaturatedCIs_def [Fintype V] [DecidableEq V] (h : Finset V → ℝ) :
    pairwiseSaturatedCIs h =
      (((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        p.1 ≠ p.2 ∧ ciEval h ({p.1}, {p.2}, Finset.univ \ {p.1, p.2}) = 0).image
        fun p ↦ ({p.1}, {p.2}, Finset.univ \ {p.1, p.2})) := by rfl

/-- Membership characterization for `pairwiseSaturatedCIs h`. -/
@[simp, grind =]
theorem mem_pairwiseSaturatedCIs_iff [Fintype V] [DecidableEq V] {h : Finset V → ℝ}
    {σ : CITriple V} :
    σ ∈ pairwiseSaturatedCIs h ↔
      ∃ u v : V, u ≠ v ∧ ciEval h ({u}, {v}, Finset.univ \ {u, v}) = 0 ∧
        σ = ({u}, {v}, Finset.univ \ {u, v}) := by
  rw [pairwiseSaturatedCIs_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨u, v, ⟨hne, hz⟩, hσ⟩ ↦ ⟨u, v, hne, hz, hσ.symm⟩,
    fun ⟨u, v, hne, hz, hσ⟩ ↦ ⟨u, v, ⟨hne, hz⟩, hσ.symm⟩⟩

/-- Direct membership test in `pairwiseSaturatedCIs h` for a pairwise triple
`({u}, {v}, Finset.univ \ {u, v})`. -/
@[simp 1100]
theorem pair_mem_pairwiseSaturatedCIs_iff [Fintype V] [DecidableEq V] {h : Finset V → ℝ}
    {u v : V} :
    ({u}, {v}, Finset.univ \ {u, v}) ∈ pairwiseSaturatedCIs h ↔
      u ≠ v ∧ ciEval h ({u}, {v}, Finset.univ \ {u, v}) = 0 := by
  rw [mem_pairwiseSaturatedCIs_iff]
  refine ⟨fun ⟨u', v', hne, hz, heq⟩ ↦ ?_, fun ⟨hne, hz⟩ ↦ ⟨u, v, hne, hz, rfl⟩⟩
  have hu : u = u' := Finset.singleton_inj.mp (Prod.mk.inj heq).1
  have hv : v = v' := Finset.singleton_inj.mp (Prod.mk.inj (Prod.mk.inj heq).2).1
  subst hu hv; exact ⟨hne, hz⟩

/-- Every CI triple in `pairwiseSaturatedCIs h` is saturated. -/
theorem isSaturatedCI_of_mem_pairwiseSaturatedCIs [Fintype V] [DecidableEq V] {h : Finset V → ℝ}
    {σ : CITriple V} (hσ : σ ∈ pairwiseSaturatedCIs h) : IsSaturatedCI σ := by
  obtain ⟨u, v, _, _, rfl⟩ := mem_pairwiseSaturatedCIs_iff.mp hσ
  rw [isSaturatedCI_iff, ciVars_mk]; ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_univ, true_and]; tauto

/-- Evaluating `h` on its own pairwise saturated CI set `pairwiseSaturatedCIs h` yields `0`. -/
@[simp]
theorem ciSetEval_pairwiseSaturatedCIs_eq_zero [Fintype V] [DecidableEq V] (h : Finset V → ℝ) :
    ciSetEval h (pairwiseSaturatedCIs h) = 0 := by
  rw [ciSetEval_def]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  obtain ⟨_, _, _, hz, rfl⟩ := mem_pairwiseSaturatedCIs_iff.mp hσ; exact hz

/-- The undirected *independence graph* $G(V, E)$ generated from `h : Finset V → ℝ`, in which two
distinct vertices `u ≠ v` are adjacent if and only if
$I_h(\{u\}; \{v\} \mid V \setminus \{u, v\}) \ne 0$. -/
def independenceGraph [Fintype V] [DecidableEq V] (h : Finset V → ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ciEval h ({u}, {v}, Finset.univ \ {u, v}) ≠ 0
  symm := ⟨fun u v huv ↦ ⟨huv.1.symm, by rw [ciEval_comm, Finset.pair_comm v u]; exact huv.2⟩⟩
  loopless := ⟨fun _ hu ↦ hu.1 rfl⟩

/-- Definitional unfolding of `independenceGraph`. -/
lemma independenceGraph_def [Fintype V] [DecidableEq V] (h : Finset V → ℝ) :
    independenceGraph h =
      { Adj := fun u v ↦ u ≠ v ∧ ciEval h ({u}, {v}, Finset.univ \ {u, v}) ≠ 0
        symm := ⟨fun u v huv ↦ ⟨huv.1.symm, by
          rw [ciEval_comm, Finset.pair_comm v u]; exact huv.2⟩⟩
        loopless := ⟨fun _ hu ↦ hu.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `independenceGraph h`. -/
@[simp, grind =]
theorem independenceGraph_adj [Fintype V] [DecidableEq V] (h : Finset V → ℝ) (u v : V) :
    (independenceGraph h).Adj u v ↔ u ≠ v ∧ ciEval h ({u}, {v}, Finset.univ \ {u, v}) ≠ 0 := by
  rfl

/-- Distinct vertices `u ≠ v` are adjacent in `independenceGraph h` if and only if
`({u}, {v}, Finset.univ \ {u, v}) ∉ pairwiseSaturatedCIs h`. -/
theorem independenceGraph_adj_iff_notMem_pairwiseSaturatedCIs [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) {u v : V} (hne : u ≠ v) :
    (independenceGraph h).Adj u v ↔
      ({u}, {v}, Finset.univ \ {u, v}) ∉ pairwiseSaturatedCIs h := by simp [hne]

/-- The non-edge pairwise CIs of `independenceGraph h` recover `pairwiseSaturatedCIs h`
identically. -/
@[simp]
theorem graphPairwiseCIs_independenceGraph [Fintype V] [DecidableEq V] (h : Finset V → ℝ) :
    graphPairwiseCIs (independenceGraph h) = pairwiseSaturatedCIs h := by
  ext σ
  simp only [mem_graphPairwiseCIs_iff, independenceGraph_adj, not_and, not_not,
    mem_pairwiseSaturatedCIs_iff]
  exact ⟨fun ⟨u, v, hne, himp, hσ⟩ ↦ ⟨u, v, hne, himp hne, hσ⟩,
    fun ⟨u, v, hne, hz, hσ⟩ ↦ ⟨u, v, hne, fun _ ↦ hz, hσ⟩⟩

/-! ### Geiger–Pearl soundness and completeness for Markov-network graphoids -/

/-- Soundness of graphoid derivability from `graphPairwiseCIs G` with respect to undirected graph
separation `G.SetSeparates` (valid for arbitrary, not necessarily disjoint or saturated,
subsets). -/
theorem separates_of_graphoidClosure_graphPairwiseCIs [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {X Y Z : Finset V}
    (hderiv : GraphoidClosure (graphPairwiseCIs G) (X, Y, Z)) :
    G.SetSeparates (X : Set V) (Y : Set V) (Z : Set V) := by
  refine hderiv.sound (isFinsetGraphoid_of_isGraphoid (SimpleGraph.isGraphoid_separates G))
    fun σ hσ ↦ ?_
  obtain ⟨u, v, hne, hnadj, rfl⟩ := mem_graphPairwiseCIs_iff.mp hσ
  have hcoe : ((Finset.univ \ {u, v} : Finset V) : Set V) = Set.univ \ {u, v} := by ext x; simp
  simpa [hcoe] using ProbabilityTheory.isPairwiseMarkov_separates G hne hnadj

/-- Soundness and completeness of the graphoid axioms for undirected vertex separation: for any
finite simple graph `G` and any pairwise disjoint subsets `X, Y, Z : Finset V`, `(X, Y, Z)` lies
in `GraphoidClosure (graphPairwiseCIs G)` if and only if `Z` separates `X` from `Y` in `G`. -/
theorem graphoidClosure_graphPairwiseCIs_iff_separates [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {X Y Z : Finset V}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    GraphoidClosure (graphPairwiseCIs G) (X, Y, Z) ↔
      G.SetSeparates (X : Set V) (Y : Set V) (Z : Set V) := by
  refine ⟨separates_of_graphoidClosure_graphPairwiseCIs G, fun hsep ↦ ?_⟩
  let J : Set V → Set V → Set V → Prop := fun A B C ↦
    GraphoidClosure (graphPairwiseCIs G) (setToFinset A, setToFinset B, setToFinset C)
  have hJG : ProbabilityTheory.IsGraphoid J :=
    isGraphoid_set_of_isFinsetGraphoid (isFinsetGraphoid_graphoidClosure (graphPairwiseCIs G))
  have hJPM : ProbabilityTheory.IsPairwiseMarkov G J := fun u v hne hnadj ↦ by
    change GraphoidClosure (graphPairwiseCIs G)
      (setToFinset {u}, setToFinset {v}, setToFinset (Set.univ \ {u, v}))
    have hu : setToFinset ({u} : Set V) = {u} := by ext x; simp [setToFinset]
    have hv : setToFinset ({v} : Set V) = {v} := by ext x; simp [setToFinset]
    have huv : setToFinset (Set.univ \ ({u, v} : Set V)) = Finset.univ \ {u, v} := by
      ext x; simp [setToFinset]
    rw [hu, hv, huv]
    exact GraphoidClosure.mem (pair_mem_graphPairwiseCIs_iff.mpr ⟨hne, hnadj⟩)
  simpa only [J, setToFinset_coe] using (hJPM.isGlobalMarkov_of_isGraphoid hJG)
    (Finset.disjoint_coe.mpr hXY) (Finset.disjoint_coe.mpr hXZ)
    (Finset.disjoint_coe.mpr hYZ) hsep

private lemma exists_adj_of_walk_avoiding_of_saturated [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} (hXY : Disjoint X Y)
    (hsat : X ∪ Y ∪ Z = Finset.univ) {a b : V} (p : G.Walk a b)
    (ha : a ∈ X) (hb : b ∈ Y) (havoid : ∀ v ∈ p.support, v ∉ (Z : Set V)) :
    ∃ u ∈ X, ∃ v ∈ Y, G.Adj u v := by
  induction p with
  | nil => exact False.elim (Finset.disjoint_left.mp hXY ha hb)
  | @cons a w b hadj q ih =>
    have hwZ : w ∉ Z := havoid w (List.mem_cons_of_mem a q.start_mem_support)
    rcases Finset.mem_union.mp (hsat.symm ▸ Finset.mem_univ w) with hwXY | hwZ'
    · exact (Finset.mem_union.mp hwXY).elim
        (fun hwX ↦ ih hwX hb fun v hv ↦ havoid v (List.mem_cons_of_mem a hv))
        (fun hwY ↦ ⟨a, ha, w, hwY, hadj⟩)
    · exact False.elim (hwZ hwZ')

/-- **Geiger–Pearl soundness and completeness for graphoid Markov networks**: if a polymatroid
`h ∈ polymatroidCone V` satisfies the graphoid axioms (`IsFinsetGraphoid`), then for any pairwise
disjoint subsets `X, Y, Z : Finset V` forming a saturated partition (`IsSaturatedCI (X, Y, Z)`),
exact implication from `pairwiseSaturatedCIs h` over all graphoid polymatroids, implication at `h`,
vanishing conditional mutual information `ciEval h (X, Y, Z) = 0`, graphoid derivability from
`pairwiseSaturatedCIs h`, and vertex separation `(independenceGraph h).SetSeparates X Y Z` are
all equivalent. -/
theorem saturatedGraphoids_tfae [Fintype V] [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V)
    (hgraphoid : IsFinsetGraphoid (fun A B C ↦ ciEval h (A, B, C) = 0))
    {X Y Z : Finset V} (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hsat : IsSaturatedCI (X, Y, Z)) :
    List.TFAE
      [ExactImplies
         {f ∈ polymatroidCone V | IsFinsetGraphoid (fun A B C ↦ ciEval f (A, B, C) = 0)}
         (pairwiseSaturatedCIs h) (X, Y, Z),
       ExactImplies {h} (pairwiseSaturatedCIs h) (X, Y, Z),
       ciEval h (X, Y, Z) = 0,
       GraphoidClosure (pairwiseSaturatedCIs h) (X, Y, Z),
       (independenceGraph h).SetSeparates (X : Set V) (Y : Set V) (Z : Set V)] := by
  tfae_have 4 → 1 := fun hcl f ⟨hf_cone, hf_graphoid⟩ hf_zero ↦
    hcl.sound hf_graphoid fun σ hσ ↦ (ciSetEval_eq_zero_iff hf_cone _).mp hf_zero σ hσ
  tfae_have 1 → 2 := fun himp f hf ↦ by
    exact himp f (by rw [Set.mem_singleton_iff.mp hf]; exact ⟨hh, hgraphoid⟩)
  tfae_have 2 → 3 := fun himp ↦ himp h rfl (ciSetEval_pairwiseSaturatedCIs_eq_zero h)
  tfae_have 3 → 5 := by
    intro hzero; by_contra hnotsep
    rw [SimpleGraph.setSeparates_iff] at hnotsep; push Not at hnotsep
    obtain ⟨a, haX, b, hbY, p, havoid⟩ := hnotsep
    have hsat' : X ∪ Y ∪ Z = Finset.univ := by simpa [isSaturatedCI_iff] using hsat
    obtain ⟨u, huX, v, hvY, hadj⟩ :=
      exists_adj_of_walk_avoiding_of_saturated hXY hsat' p haX hbY havoid
    have hZsub : Z ⊆ Finset.univ \ {u, v} := fun z hz ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun hzu ↦ Finset.disjoint_left.mp hXZ huX (hzu ▸ hz),
        fun hzv ↦ Finset.disjoint_left.mp hYZ hvY (hzv ▸ hz)⟩
    have hle := ciEval_le_of_subset hh (Finset.singleton_subset_iff.mpr huX)
      (Finset.singleton_subset_iff.mpr hvY) hZsub (hsat'.symm ▸ Finset.subset_univ _)
    exact (independenceGraph_adj h u v).mp hadj |>.2
      (le_antisymm (hle.trans_eq hzero) (ciEval_nonneg hh _))
  tfae_have 5 → 4 := by
    rw [← graphoidClosure_graphPairwiseCIs_iff_separates (independenceGraph h) hXY hXZ hYZ,
      graphPairwiseCIs_independenceGraph]; exact id
  tfae_finish

end FiniteGraphoidsAndMarkovNetworks

/-! ### Strictly positive discrete joint distributions satisfy the graphoid axioms -/

section StrictlyPositivePMFGraphoid

private lemma toReal_pos_of_pmf_pos {Ω : Type*} {p : PMF Ω} {ω : Ω} (h : 0 < p ω) :
    0 < (p ω).toReal := ENNReal.toReal_pos h.ne' (p.apply_ne_top ω)

private lemma toMeasure_real_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (p : PMF Ω) (E : Set Ω) [DecidablePred (· ∈ E)] :
    p.toMeasure.real E = ∑ ω : Ω, if ω ∈ E then (p ω).toReal else 0 := by
  have hsum : p.toMeasure E = ∑ ω : Ω, if ω ∈ E then p ω else 0 := by
    rw [p.toMeasure_apply_fintype E]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ E <;> simp [Set.indicator, hω]
  have hnt : ∀ ω ∈ (Finset.univ : Finset Ω), (if ω ∈ E then p ω else 0) ≠ ⊤ := fun ω _ ↦ by
    by_cases hω : ω ∈ E <;> [simpa [hω] using p.apply_ne_top ω; simp [hω]]
  rw [Measure.real, hsum, ENNReal.toReal_sum hnt]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ E <;> simp [hω]

private lemma toMeasure_real_pos_of_mem {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {p : PMF Ω} (hpos : ∀ ω, 0 < p ω) {E : Set Ω} {ω₀ : Ω}
    (hω₀ : ω₀ ∈ E) : 0 < p.toMeasure.real E := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [toMeasure_real_eq_sum]
  let g : Ω → ℝ := fun ω ↦ if ω ∈ E then (p ω).toReal else 0
  have hg_nn : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ g ω := fun ω _ ↦ by
    dsimp only [g]; by_cases hω : ω ∈ E <;> simp [hω]
  have hle : g ω₀ ≤ ∑ ω : Ω, g ω := Finset.single_le_sum hg_nn (Finset.mem_univ ω₀)
  have hg₀ : g ω₀ = (p ω₀).toReal := by simp [g, hω₀]
  exact (toReal_pos_of_pmf_pos (hpos ω₀)).trans_le (hg₀ ▸ hle)

private lemma preimage_restrict_eq_cylinder {V : Type*} {α : V → Type*} (S : Finset V)
    (x : ∀ v, α v) :
    S.restrict ⁻¹' {S.restrict x} = {y : ∀ v, α v | ∀ v ∈ S, y v = x v} := by
  ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Subtype.forall,
    Finset.restrict, Set.mem_ofPred]

private lemma preimage_restrict_inter {V : Type*} [DecidableEq V] {α : V → Type*}
    (S T : Finset V) (x : ∀ v, α v) :
    S.restrict ⁻¹' {S.restrict x} ∩ T.restrict ⁻¹' {T.restrict x} =
      (S ∪ T).restrict ⁻¹' {(S ∪ T).restrict x} := by
  ext y
  simp only [preimage_restrict_eq_cylinder, Set.mem_inter_iff, Set.mem_ofPred, Finset.mem_union]
  exact ⟨fun ⟨hS, hT⟩ v hv ↦ hv.elim (hS v) (hT v),
    fun h ↦ ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩⟩

private lemma toMeasure_real_cylinder_eq_cylinderMarginal {V : Type*} [Fintype V]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, DiscreteMeasurableSpace (α v)] (p : PMF (∀ v, α v)) (S : Finset V) (x : ∀ v, α v) :
    p.toMeasure.real {y : ∀ v, α v | ∀ v ∈ S, y v = x v} =
      ProbabilityTheory.cylinderMarginal p.toProbDist (S : Set V) x := by
  classical
  have _ : DiscreteMeasurableSpace (∀ v, α v) := inferInstance
  rw [toMeasure_real_eq_sum, ProbabilityTheory.cylinderMarginal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ S, y v = x v
  · simp [PMF.toProbDist_apply]
  · simp [hy]

private lemma ciEval_pmfSubsetEntropyReal_eq_zero_iff_configCondIndep_of_disjoint
    {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    (p : PMF (∀ v, α v)) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ciEval (pmfSubsetEntropyReal p) (A, B, C) = 0 ↔
      ProbabilityTheory.configCondIndep p.isProbDist_toProbDist (A : Set V) (B : Set V)
        (C : Set V) := by
  let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
  have _ : ∀ v, MeasurableSingletonClass (α v) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have _ : ∀ v, DiscreteMeasurableSpace (α v) := fun _ ↦ inferInstance
  rw [← pmfCondMutualInfoReal_eq_ciEval, pmfCondMutualInfoReal_eq_condMutualInfoRVReal]
  have hmA : AEMeasurable (fun ω : ∀ v, α v ↦ A.restrict ω) p.toMeasure :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
  have hmB : AEMeasurable (fun ω : ∀ v, α v ↦ B.restrict ω) p.toMeasure :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
  have hmC : AEMeasurable (fun ω : ∀ v, α v ↦ C.restrict ω) p.toMeasure :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
  change condMutualInfoRVReal A.restrict B.restrict C.restrict p.toMeasure = 0 ↔ _
  rw [condMutualInfoRVReal_eq_zero_iff hmA hmB hmC,
    ProbabilityTheory.configCondIndep_iff_cylinderMarginal_of_disjoint p.isProbDist_toProbDist
      (Finset.disjoint_coe.mpr hAB)]
  have hcyl : ∀ x : ∀ v, α v,
      (p.toMeasure.real (A.restrict ⁻¹' {A.restrict x} ∩
          (B.restrict ⁻¹' {B.restrict x} ∩ C.restrict ⁻¹' {C.restrict x})) *
        p.toMeasure.real (C.restrict ⁻¹' {C.restrict x}) =
        p.toMeasure.real (A.restrict ⁻¹' {A.restrict x} ∩ C.restrict ⁻¹' {C.restrict x}) *
        p.toMeasure.real (B.restrict ⁻¹' {B.restrict x} ∩ C.restrict ⁻¹' {C.restrict x})) ↔
      ProbabilityTheory.cylinderMarginal p.toProbDist ((A : Set V) ∪ B ∪ C) x *
          ProbabilityTheory.cylinderMarginal p.toProbDist (C : Set V) x =
        ProbabilityTheory.cylinderMarginal p.toProbDist ((A : Set V) ∪ C) x *
          ProbabilityTheory.cylinderMarginal p.toProbDist ((B : Set V) ∪ C) x := by
    intro x
    rw [preimage_restrict_inter B C x, preimage_restrict_inter A (B ∪ C) x,
      ← Finset.union_assoc, preimage_restrict_inter A C x,
      preimage_restrict_eq_cylinder (A ∪ B ∪ C) x, preimage_restrict_eq_cylinder C x,
      preimage_restrict_eq_cylinder (A ∪ C) x, preimage_restrict_eq_cylinder (B ∪ C) x]
    simp only [toMeasure_real_cylinder_eq_cylinderMarginal, Finset.coe_union]
  refine ⟨fun hall x ↦ (hcyl x).mp (hall (A.restrict x) (B.restrict x) (C.restrict x)),
    fun hall a b c ↦ ?_⟩
  obtain ⟨x₀⟩ := p.isProbDist_toProbDist.nonempty
  let x : ∀ v, α v := fun v ↦
    if hvA : v ∈ A then a ⟨v, hvA⟩ else if hvB : v ∈ B then b ⟨v, hvB⟩
    else if hvC : v ∈ C then c ⟨v, hvC⟩ else x₀ v
  have hxA : A.restrict x = a := by ext ⟨v, hvA⟩; simp [x, hvA]
  have hxB : B.restrict x = b := by
    ext ⟨v, hvB⟩; simp [x, Finset.disjoint_right.mp hAB hvB, hvB]
  have hxC : C.restrict x = c := by
    ext ⟨v, hvC⟩
    simp [x, Finset.disjoint_right.mp hAC hvC, Finset.disjoint_right.mp hBC hvC, hvC]
  rw [← hxA, ← hxB, ← hxC]; exact (hcyl x).mpr (hall x)

private lemma subsingleton_of_ciEval_singleton_self_eq_zero {V : Type*} [Finite V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] {p : PMF (∀ v, α v)} (hpos : ∀ ω, 0 < p ω)
    {v : V} {S : Finset V} (hvS : v ∉ S)
    (hzero : ciEval (pmfSubsetEntropyReal p) ({v}, {v}, S) = 0) : Subsingleton (α v) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ w, MeasurableSpace (α w) := fun _ ↦ ⊤
  have _ : ∀ w, MeasurableSingletonClass (α w) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have _ : ∀ w, DiscreteMeasurableSpace (α w) := fun _ ↦ inferInstance
  have _ : DiscreteMeasurableSpace (∀ w, α w) := inferInstance
  rw [← pmfCondMutualInfoReal_eq_ciEval, pmfCondMutualInfoReal_eq_condMutualInfoRVReal] at hzero
  have hmV : AEMeasurable (fun ω : ∀ w, α w ↦ ({v} : Finset V).restrict ω) p.toMeasure :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
  have hmS : AEMeasurable (fun ω : ∀ w, α w ↦ S.restrict ω) p.toMeasure :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
  change condMutualInfoRVReal ({v} : Finset V).restrict ({v} : Finset V).restrict S.restrict
    p.toMeasure = 0 at hzero
  have hcond := (condMutualInfoRVReal_eq_zero_iff hmV hmV hmS).mp hzero
  obtain ⟨ω₀⟩ := p.isProbDist_toProbDist.nonempty
  refine ⟨fun a₁ a₂ ↦ ?_⟩
  let ω₁ : ∀ w, α w := Function.update ω₀ v a₁
  let ω₂ : ∀ w, α w := Function.update ω₀ v a₂
  have hS_eq : S.restrict ω₁ = S.restrict ω₂ := by
    ext ⟨w, hwS⟩; simp [ω₁, ω₂, Function.update_of_ne (fun h : w = v ↦ hvS (h ▸ hwS))]
  have heq := hcond (({v} : Finset V).restrict ω₁) (({v} : Finset V).restrict ω₂) (S.restrict ω₁)
  have hpos₁ : 0 < p.toMeasure.real
      (({v} : Finset V).restrict ⁻¹' {({v} : Finset V).restrict ω₁} ∩
        S.restrict ⁻¹' {S.restrict ω₁}) := toMeasure_real_pos_of_mem hpos ⟨rfl, rfl⟩
  have hpos₂ : 0 < p.toMeasure.real
      (({v} : Finset V).restrict ⁻¹' {({v} : Finset V).restrict ω₂} ∩
        S.restrict ⁻¹' {S.restrict ω₁}) := toMeasure_real_pos_of_mem hpos ⟨rfl, hS_eq.symm⟩
  have hrhs := mul_pos hpos₁ hpos₂
  rw [← heq] at hrhs
  have hne_empty : (({v} : Finset V).restrict ⁻¹' {({v} : Finset V).restrict ω₁} ∩
      (({v} : Finset V).restrict ⁻¹' {({v} : Finset V).restrict ω₂} ∩
        S.restrict ⁻¹' {S.restrict ω₁})).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Measure.real, measure_empty, ENNReal.toReal_zero,
      zero_mul] at hrhs
    exact lt_irrefl 0 hrhs
  obtain ⟨ω, hω₁, hω₂, _⟩ := hne_empty
  have hv₁ : ω v = ω₁ v := congrFun hω₁ ⟨v, Finset.mem_singleton_self v⟩
  have hv₂ : ω v = ω₂ v := congrFun hω₂ ⟨v, Finset.mem_singleton_self v⟩
  simpa [ω₁, ω₂] using hv₁.symm.trans hv₂

private lemma pmfSubsetEntropyReal_insert_of_subsingleton {V : Type*} [Finite V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (p : PMF (∀ v, α v)) {v : V}
    (hsub : Subsingleton (α v)) (U : Finset V) :
    pmfSubsetEntropyReal p (insert v U) = pmfSubsetEntropyReal p U := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hv : v ∈ U
  · rw [Finset.insert_eq_of_mem hv]
  · rw [pmfSubsetEntropyReal_eq_pmfShannonEntropyReal,
      pmfSubsetEntropyReal_eq_pmfShannonEntropyReal]
    obtain ⟨x₀⟩ := p.isProbDist_toProbDist.nonempty
    let e : (∀ i : ↥(insert v U), α i.1) ≃ (∀ i : U, α i.1) :=
      { toFun := fun f i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        invFun := fun g i ↦ if hi : i.1 ∈ U then g ⟨i.1, hi⟩ else x₀ i.1
        left_inv := fun f ↦ by
          funext ⟨w, hw⟩; by_cases hwU : w ∈ U
          · simp [hwU]
          · have hwv : w = v := (Finset.mem_insert.mp hw).resolve_right hwU
            subst hwv
            exact @Subsingleton.elim (α w) hsub _ _
        right_inv := fun g ↦ by funext ⟨w, hw⟩; simp [hw] }
    have hcomp : (⇑e ∘ (insert v U).restrict) = U.restrict := by funext ω ⟨w, hw⟩; rfl
    rw [← pmfShannonEntropyReal_map_of_injective _ e.injective, PMF.map_comp, hcomp]

private lemma ciEval_left_eq_zero_of_forall_subsingleton {V : Type*} [Finite V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (p : PMF (∀ v, α v)) {S : Finset V}
    (hsub : ∀ v ∈ S, Subsingleton (α v)) (Y Z : Finset V) :
    ciEval (pmfSubsetEntropyReal p) (S, Y, Z) = 0 := by
  induction S using Finset.induction_on generalizing Z with
  | empty => simp
  | @insert v S _ ih =>
    have hv_zero : ciEval (pmfSubsetEntropyReal p) ({v}, Y, Z) = 0 := by
      have hv_sub := hsub v (Finset.mem_insert_self v S)
      rw [ciEval_apply, Finset.singleton_union, Finset.union_assoc, Finset.singleton_union,
        pmfSubsetEntropyReal_insert_of_subsingleton p hv_sub Z,
        pmfSubsetEntropyReal_insert_of_subsingleton p hv_sub (Y ∪ Z)]
      ring
    rw [ciEval_insert_left, hv_zero,
      ih (fun w hw ↦ hsub w (Finset.mem_insert_of_mem hw)) (insert v Z), zero_add]

/-- **Dawid / Pearl–Paz discrete entropy graphoid theorem**: for any strictly positive discrete
joint distribution `p : PMF (∀ v : V, α v)` (`∀ ω, 0 < p ω`) on a finite variable set `V`, the
natural-logarithm conditional mutual information relation
`ciEval (pmfSubsetEntropyReal p) (A, B, C) = 0` is a finite-set graphoid. -/
theorem isFinsetGraphoid_pmfSubsetEntropyReal_of_pos {V : Type*} [Finite V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (p : PMF (∀ v, α v)) (hpos : ∀ ω, 0 < p ω) :
    IsFinsetGraphoid (fun A B C ↦ ciEval (pmfSubsetEntropyReal p) (A, B, C) = 0) := by
  let _ : Fintype V := Fintype.ofFinite V
  set h := pmfSubsetEntropyReal p
  have hh_cone : h ∈ polymatroidCone V := pmfSubsetEntropyReal_mem_polymatroidCone p
  have hSG : ProbabilityTheory.IsFinsetSemiGraphoid (fun A B C ↦ ciEval h (A, B, C) = 0) :=
    (isPolymatroidRank_pmfSubsetEntropyReal p).isFinsetSemiGraphoid_condMutualInfo_eq_zero
  rw [isFinsetGraphoid_iff]
  refine ⟨hSG, fun A B D C hBD h1 h2 ↦ ?_⟩
  let B' : Finset V := B \ C
  let D' : Finset V := D \ C
  have hB'D' : Disjoint B' D' := hBD.mono Finset.sdiff_subset Finset.sdiff_subset
  have hB'C : Disjoint B' C := Finset.sdiff_disjoint
  have hD'C : Disjoint D' C := Finset.sdiff_disjoint
  have h1' : ciEval h (A, B', C ∪ D') = 0 := by
    have hs : B' \ (C ∪ D) = B \ (C ∪ D) := by
      ext v; simp only [B', Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [Finset.union_sdiff_self_eq_union, ← ciEval_sdiff_right h A B' (C ∪ D), hs,
      ciEval_sdiff_right]; exact h1
  have h2' : ciEval h (A, D', C ∪ B') = 0 := by
    have hs : D' \ (C ∪ B) = D \ (C ∪ B) := by
      ext v; simp only [D', Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [Finset.union_sdiff_self_eq_union, ← ciEval_sdiff_right h A D' (C ∪ B), hs,
      ciEval_sdiff_right]; exact h2
  rw [← ciEval_sdiff_right h A (B ∪ D) C, Finset.union_sdiff_distrib]
  let A₀ : Finset V := A \ (B' ∪ D' ∪ C)
  let A₁ : Finset V := A ∩ (B' ∪ D' ∪ C)
  rw [(Finset.sdiff_union_inter A (B' ∪ D' ∪ C)).symm, ciEval_union_left]
  have hA₀_zero : ciEval h (A₀, B' ∪ D', C) = 0 := by
    have hd_all : Disjoint A₀ (B' ∪ D' ∪ C) := Finset.sdiff_disjoint
    have hdB' : Disjoint A₀ B' :=
      hd_all.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    have hdD' : Disjoint A₀ D' :=
      hd_all.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
    have hdC : Disjoint A₀ C := hd_all.mono_right Finset.subset_union_right
    have hc1 := (ciEval_pmfSubsetEntropyReal_eq_zero_iff_configCondIndep_of_disjoint p
      hdB' (hdC.sup_right hdD') (hB'C.sup_right hB'D')).mp
      (hSG.mono_left Finset.sdiff_subset h1')
    have hc2 := (ciEval_pmfSubsetEntropyReal_eq_zero_iff_configCondIndep_of_disjoint p
      hdD' (hdC.sup_right hdB') (hD'C.sup_right hB'D'.symm)).mp
      (hSG.mono_left Finset.sdiff_subset h2')
    have hcfg_G := ProbabilityTheory.isGraphoid_configCondIndep_of_pos
      p.isProbDist_toProbDist fun ω ↦ toReal_pos_of_pmf_pos (hpos ω)
    rw [Finset.coe_union] at hc1 hc2
    have hc_inter := hcfg_G.intersection (Finset.disjoint_coe.mpr hB'D') hc1 hc2
    rw [← Finset.coe_union] at hc_inter
    exact (ciEval_pmfSubsetEntropyReal_eq_zero_iff_configCondIndep_of_disjoint p
      (hdB'.sup_right hdD') hdC (hB'C.sup_left hD'C)).mpr hc_inter
  have hsub_mem : ∀ {X Y : Finset V} {v : V}, v ∈ A → v ∈ X → v ∉ C ∪ Y →
      ciEval h (A, X, C ∪ Y) = 0 → Subsingleton (α v) := fun hvA hvX hvCY hz ↦
    subsingleton_of_ciEval_singleton_self_eq_zero hpos hvCY <|
      le_antisymm ((ciEval_le_of_subset hh_cone (Finset.singleton_subset_iff.mpr hvA)
        (Finset.singleton_subset_iff.mpr hvX) Finset.Subset.rfl
        Finset.subset_union_right).trans_eq hz) (ciEval_nonneg hh_cone _)
  have hA₁_zero : ciEval h (A₁, B' ∪ D', A₀ ∪ C) = 0 := by
    rw [← ciEval_sdiff_left h A₁ (B' ∪ D') (A₀ ∪ C)]
    refine ciEval_left_eq_zero_of_forall_subsingleton p (fun v hv ↦ ?_) (B' ∪ D') (A₀ ∪ C)
    have hvC : v ∉ C := fun hc ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hc)
    obtain ⟨hvA, hvBDC⟩ := Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1
    rcases Finset.mem_union.mp hvBDC with hvBD | hvC'
    · rcases Finset.mem_union.mp hvBD with hvB' | hvD'
      · exact hsub_mem hvA hvB'
          (by simp [Finset.mem_union, hvC, Finset.disjoint_left.mp hB'D' hvB']) h1'
      · exact hsub_mem hvA hvD'
          (by simp [Finset.mem_union, hvC, Finset.disjoint_right.mp hB'D' hvD']) h2'
    · exact False.elim (hvC hvC')
  rw [hA₀_zero, hA₁_zero, add_zero]

/-- For any strictly positive discrete joint distribution `p : PMF (∀ v : V, α v)` (`∀ ω, 0 < p ω`)
on a finite variable set `V`, the base-$2$ conditional mutual information relation
`ciEval (pmfSubsetEntropyBase p) (A, B, C) = 0` is a finite-set graphoid. -/
theorem isFinsetGraphoid_pmfSubsetEntropyBase_of_pos {V : Type*} [Finite V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (p : PMF (∀ v, α v)) (hpos : ∀ ω, 0 < p ω) :
    IsFinsetGraphoid (fun A B C ↦ ciEval (pmfSubsetEntropyBase p) (A, B, C) = 0) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (fun A B C : Finset V ↦ ciEval (pmfSubsetEntropyBase p) (A, B, C) = 0) =
      fun A B C : Finset V ↦ ciEval (pmfSubsetEntropyReal p) (A, B, C) = 0 := by
    ext A B C
    rw [← pmfCondMutualInfoBase_eq_ciEval, ← pmfCondMutualInfoReal_eq_ciEval,
      pmfCondMutualInfoBase_eq_div_log_two, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hlog2.ne', fun h ↦ Or.inl h⟩
  rw [heq]; exact isFinsetGraphoid_pmfSubsetEntropyReal_of_pos p hpos

end StrictlyPositivePMFGraphoid

/-! ### Non-relaxation of Markov-network separators over strictly positive distributions -/

section SeparatorNonRelaxation

private lemma fin3_forall2 {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) : ∀ u v : Fin 3, P u v := by
  intro u v; fin_cases u <;> fin_cases v
  exacts [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Three-vertex undirected graph on `Fin 3` with unique edge `{1, 2}` and isolated vertex `0`. -/
def markovCounterexampleGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> revert h <;> decide⟩

/-- Definitional unfolding of `markovCounterexampleGraph`. -/
lemma markovCounterexampleGraph_def :
    markovCounterexampleGraph =
      { Adj := fun u v : Fin 3 ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
        loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> revert h <;> decide⟩ } := by rfl

/-- Adjacency characterization for `markovCounterexampleGraph`. -/
@[simp, grind =]
theorem markovCounterexampleGraph_adj (u v : Fin 3) :
    markovCounterexampleGraph.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

private instance instDecidableRelMarkovCounterexampleGraphAdj :
    DecidableRel markovCounterexampleGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (markovCounterexampleGraph_adj u v)

/-- `markovCounterexampleGraph` is neither empty nor complete. -/
theorem markovCounterexampleGraph_ne_bot_and_ne_top :
    markovCounterexampleGraph ≠ ⊥ ∧ markovCounterexampleGraph ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadj : markovCounterexampleGraph.Adj 1 2 := by decide
    rw [h] at hadj; exact hadj
  · have hnadj : ¬ markovCounterexampleGraph.Adj 0 1 := by decide
    rw [h] at hnadj; exact hnadj (by decide)

private lemma not_adj_zero_markovCounterexampleGraph (w : Fin 3) :
    ¬ markovCounterexampleGraph.Adj 0 w := by fin_cases w <;> decide

/-- The empty vertex set separates `{0}` from `{1, 2}` in `markovCounterexampleGraph`. -/
theorem markovCounterexampleGraph_separates_zero_one_two :
    markovCounterexampleGraph.SetSeparates ({0} : Set (Fin 3)) ({1, 2} : Set (Fin 3))
      (∅ : Set (Fin 3)) := by
  rw [SimpleGraph.setSeparates_iff]
  intro a ha b hb p; rw [Set.mem_singleton_iff] at ha; subst ha
  cases p with
  | nil => simp at hb
  | @cons _ w _ hadj _ => exact False.elim (not_adj_zero_markovCounterexampleGraph w hadj)

/-- The empty vertex set separates `{0}` from `{1}` in `markovCounterexampleGraph`. -/
theorem markovCounterexampleGraph_separates_zero_one :
    markovCounterexampleGraph.SetSeparates ({0} : Set (Fin 3)) ({1} : Set (Fin 3))
      (∅ : Set (Fin 3)) :=
  markovCounterexampleGraph_separates_zero_one_two.mono_right (by simp)

/-- Explicit evaluation of `ciSetEval h (graphPairwiseCIs markovCounterexampleGraph)` as twice
the sum of the two pairwise conditional mutual informations `I_h(0; 1 | 2) + I_h(0; 2 | 1)`. -/
theorem ciSetEval_graphPairwiseCIs_markovCounterexampleGraph (h : Finset (Fin 3) → ℝ) :
    ciSetEval h (graphPairwiseCIs markovCounterexampleGraph) =
      2 * (ciEval h ({0}, {1}, {2}) + ciEval h ({0}, {2}, {1})) := by
  have hset : graphPairwiseCIs markovCounterexampleGraph =
      {({0}, {1}, {2}), ({1}, {0}, {2}), ({0}, {2}, {1}), ({2}, {0}, {1})} := by
    ext ⟨X, Y, Z⟩; rw [mem_graphPairwiseCIs_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hne, hnadj, rfl, rfl, rfl⟩
      fin_cases u <;> fin_cases v <;> dsimp only at hne hnadj ⊢
      all_goals first | exact False.elim (hne rfl) | exact False.elim (hnadj (by decide)) | decide
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      exacts [⟨0, 1, by decide, by decide, by decide⟩, ⟨1, 0, by decide, by decide, by decide⟩,
        ⟨0, 2, by decide, by decide, by decide⟩, ⟨2, 0, by decide, by decide, by decide⟩]
  rw [hset, ciSetEval_insert h (by decide), ciSetEval_insert h (by decide),
    ciSetEval_insert h (by decide), ciSetEval_singleton,
    ciEval_comm h {1} {0} {2}, ciEval_comm h {2} {0} {1}]; ring

/-- Three-variable domain family on `Fin 3` (`0 ↦ DomA`, `1 ↦ DomB`, `2 ↦ DomC`) for the
Markov-network separator counterexample. -/
@[expose] def MarkovCounterexampleDom : Fin 3 → Type
  | ⟨0, _⟩ => DomA
  | ⟨1, _⟩ => DomB
  | ⟨2, _⟩ => DomC

/-- Definitional unfolding of `MarkovCounterexampleDom`. -/
lemma markovCounterexampleDom_def (i : Fin 3) :
    MarkovCounterexampleDom i =
      match i with | ⟨0, _⟩ => DomA | ⟨1, _⟩ => DomB | ⟨2, _⟩ => DomC := by
  fin_cases i <;> rfl

/-- Canonical `Fintype` instance on each fiber `MarkovCounterexampleDom i`. -/
instance instFintypeMarkovCounterexampleDom : ∀ i : Fin 3, Fintype (MarkovCounterexampleDom i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype DomA)
  | ⟨1, _⟩ => inferInstanceAs (Fintype DomB)
  | ⟨2, _⟩ => inferInstanceAs (Fintype DomC)

/-- Equivalence identifying `DomA × DomB × DomC` with configurations
`∀ i : Fin 3, MarkovCounterexampleDom i`. -/
def markovCounterexampleEquiv :
    (DomA × DomB × DomC) ≃ (∀ i : Fin 3, MarkovCounterexampleDom i) where
  toFun abc
    | ⟨0, _⟩ => abc.1
    | ⟨1, _⟩ => abc.2.1
    | ⟨2, _⟩ => abc.2.2
  invFun ω := (ω 0, ω 1, ω 2)
  left_inv := by rintro ⟨_, _, _⟩; rfl
  right_inv ω := by ext i; fin_cases i <;> rfl

/-- Definitional unfolding of `markovCounterexampleEquiv`. -/
lemma markovCounterexampleEquiv_def :
    markovCounterexampleEquiv =
      { toFun := fun abc i ↦ match i with
          | ⟨0, _⟩ => abc.1 | ⟨1, _⟩ => abc.2.1 | ⟨2, _⟩ => abc.2.2
        invFun := fun ω ↦ (ω 0, ω 1, ω 2)
        left_inv := by rintro ⟨_, _, _⟩; rfl
        right_inv := fun ω ↦ by ext i; fin_cases i <;> rfl } := by rfl

private def domFiberEquivBool4 :
    ∀ i : Fin 3, MarkovCounterexampleDom i ≃ (Bool × Bool × Bool × Bool)
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ => Equiv.refl _
  | ⟨2, _⟩ => Equiv.refl _

private lemma pmfSubsetEntropyBase_map_markovCounterexampleEquiv
    (p : PMF (DomA × DomB × DomC)) (S : Finset (Fin 3)) :
    pmfSubsetEntropyBase (p.map markovCounterexampleEquiv) S = abcEntropyBase2 p S := by
  rw [pmfSubsetEntropyBase_eq_pmfEntropyBase, abcEntropyBase2_def, PMF.map_comp]
  let e : (∀ j : S, MarkovCounterexampleDom j.1) ≃ (↥S → Bool × Bool × Bool × Bool) :=
    Equiv.piCongrRight fun j ↦ domFiberEquivBool4 j.1
  have hcomp : (⇑e ∘ S.restrict ∘ ⇑markovCounterexampleEquiv) = S.restrict ∘ abcTuple := by
    funext abc ⟨i, _⟩; rw [markovCounterexampleEquiv_def]; fin_cases i <;> rfl
  have hinj : pmfEntropyBase 2 (((p.map (S.restrict ∘ ⇑markovCounterexampleEquiv)).map e)) =
      pmfEntropyBase 2 (p.map (S.restrict ∘ ⇑markovCounterexampleEquiv)) := by
    rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_of_injective _ e.injective]
  rw [← hinj, PMF.map_comp, hcomp]

private lemma pmf_map_equiv_pos {α β : Type*} (e : α ≃ β) {p : PMF α}
    (hpos : ∀ a, 0 < (p a).toReal) (b : β) : 0 < (p.map e) b := by
  have happ : p.map e b = p (e.symm b) := by
    rw [PMF.map_apply, tsum_eq_single (e.symm b)]
    · simp
    · intro a ha; simp [show b ≠ e a from fun h ↦ ha (e.symm_apply_eq.mpr h).symm]
  rw [happ, pos_iff_ne_zero]; intro hz
  have h0 := hpos (e.symm b); rw [hz, ENNReal.toReal_zero] at h0; exact lt_irrefl 0 h0

/-- **Markov-network separators do not relax (base-$2$ entropy)**: although `{0}` is separated
from `{1}` and `{1, 2}` by `∅` in `markovCounterexampleGraph`, for *every* `lam > 0` there exists
a strictly positive joint distribution `p : PMF (∀ i : Fin 3, MarkovCounterexampleDom i)` whose
base-$2$ entropy `h = pmfSubsetEntropyBase p` is a graphoid polymatroid yet violates both
`ciEval h ({0}, {1}, ∅) ≤ lam * ciSetEval h (graphPairwiseCIs markovCounterexampleGraph)` and
`ciEval h ({0}, {1, 2}, ∅) ≤ lam * ciSetEval h (graphPairwiseCIs markovCounterexampleGraph)`. -/
theorem markov_separator_does_not_relax (lam : ℝ) (hlam : 0 < lam) :
    ∃ p : PMF (∀ i : Fin 3, MarkovCounterexampleDom i),
      (∀ ω, 0 < p ω) ∧
      pmfSubsetEntropyBase p ∈ polymatroidCone (Fin 3) ∧
      IsFinsetGraphoid (fun A B C ↦ ciEval (pmfSubsetEntropyBase p) (A, B, C) = 0) ∧
      lam * ciSetEval (pmfSubsetEntropyBase p) (graphPairwiseCIs markovCounterexampleGraph) <
        ciEval (pmfSubsetEntropyBase p) ({0}, {1}, ∅) ∧
      lam * ciSetEval (pmfSubsetEntropyBase p) (graphPairwiseCIs markovCounterexampleGraph) <
        ciEval (pmfSubsetEntropyBase p) ({0}, {1, 2}, ∅) := by
  obtain ⟨p₀, hp₀, hlt₁, hlt₂⟩ := intersection_axiom_does_not_relax (2 * lam) (by positivity)
  let p : PMF (∀ i : Fin 3, MarkovCounterexampleDom i) := p₀.map markovCounterexampleEquiv
  have hp_pos : ∀ ω, 0 < p ω := pmf_map_equiv_pos markovCounterexampleEquiv fun abc ↦ (hp₀ abc).1
  have hh_eq : pmfSubsetEntropyBase p = abcEntropyBase2 p₀ :=
    funext (pmfSubsetEntropyBase_map_markovCounterexampleEquiv p₀)
  refine ⟨p, hp_pos, pmfSubsetEntropyBase_mem_polymatroidCone p,
    isFinsetGraphoid_pmfSubsetEntropyBase_of_pos p hp_pos, ?_, ?_⟩
  · rw [ciSetEval_graphPairwiseCIs_markovCounterexampleGraph, hh_eq]
    simp only [ciEval_mk] at hlt₁ ⊢; linarith
  · rw [ciSetEval_graphPairwiseCIs_markovCounterexampleGraph, hh_eq,
      show ({1, 2} : Finset (Fin 3)) = {1} ∪ {2} by decide]
    simp only [ciEval_mk] at hlt₂ ⊢; linarith

/-- **Markov-network separators do not relax (natural-logarithm entropy)**: natural-log version
of `markov_separator_does_not_relax` for `pmfSubsetEntropyReal p`. -/
theorem markov_separator_does_not_relax_real (lam : ℝ) (hlam : 0 < lam) :
    ∃ p : PMF (∀ i : Fin 3, MarkovCounterexampleDom i),
      (∀ ω, 0 < p ω) ∧
      pmfSubsetEntropyReal p ∈ polymatroidCone (Fin 3) ∧
      IsFinsetGraphoid (fun A B C ↦ ciEval (pmfSubsetEntropyReal p) (A, B, C) = 0) ∧
      lam * ciSetEval (pmfSubsetEntropyReal p) (graphPairwiseCIs markovCounterexampleGraph) <
        ciEval (pmfSubsetEntropyReal p) ({0}, {1}, ∅) ∧
      lam * ciSetEval (pmfSubsetEntropyReal p) (graphPairwiseCIs markovCounterexampleGraph) <
        ciEval (pmfSubsetEntropyReal p) ({0}, {1, 2}, ∅) := by
  obtain ⟨p, hp_pos, _, _, hlt₁, hlt₂⟩ := markov_separator_does_not_relax lam hlam
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : ∀ σ : CITriple (Fin 3),
      ciEval (pmfSubsetEntropyReal p) σ = Real.log 2 * ciEval (pmfSubsetEntropyBase p) σ := by
    intro ⟨A, B, C⟩
    rw [← pmfCondMutualInfoReal_eq_ciEval, ← pmfCondMutualInfoBase_eq_ciEval,
      pmfCondMutualInfoBase_eq_div_log_two, mul_div_cancel₀ _ hlog2.ne']
  have hset_scale : ∀ S : Finset (CITriple (Fin 3)),
      ciSetEval (pmfSubsetEntropyReal p) S = Real.log 2 * ciSetEval (pmfSubsetEntropyBase p) S := by
    intro S
    rw [ciSetEval_def (pmfSubsetEntropyReal p) S, ciSetEval_def (pmfSubsetEntropyBase p) S,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hscale σ
  refine ⟨p, hp_pos, pmfSubsetEntropyReal_mem_polymatroidCone p,
    isFinsetGraphoid_pmfSubsetEntropyReal_of_pos p hp_pos, ?_, ?_⟩
  · rw [hset_scale, hscale]; nlinarith [mul_lt_mul_of_pos_left hlt₁ hlog2]
  · rw [hset_scale, hscale]; nlinarith [mul_lt_mul_of_pos_left hlt₂ hlog2]

/-- The $\varepsilon$-approximate pairwise saturated CI set
$\Sigma_{\mathrm{pair}}^{\varepsilon}(h) = \{(\{u\}; \{v\} \mid V \setminus \{u, v\}) : u \ne v
\land I_h(\{u\}; \{v\} \mid V \setminus \{u, v\}) \le \varepsilon\}$. -/
def pairwiseEpsCIs {V : Type*} [Fintype V] [DecidableEq V] (eps : ℝ) (h : Finset V → ℝ) :
    Finset (CITriple V) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    p.1 ≠ p.2 ∧ ciEval h ({p.1}, {p.2}, Finset.univ \ {p.1, p.2}) ≤ eps).image
    fun p ↦ ({p.1}, {p.2}, Finset.univ \ {p.1, p.2})

/-- Definitional unfolding of `pairwiseEpsCIs`. -/
lemma pairwiseEpsCIs_def {V : Type*} [Fintype V] [DecidableEq V] (eps : ℝ) (h : Finset V → ℝ) :
    pairwiseEpsCIs eps h =
      (((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        p.1 ≠ p.2 ∧ ciEval h ({p.1}, {p.2}, Finset.univ \ {p.1, p.2}) ≤ eps).image
        fun p ↦ ({p.1}, {p.2}, Finset.univ \ {p.1, p.2})) := by rfl

/-- Membership characterization for `pairwiseEpsCIs eps h`. -/
@[simp, grind =]
theorem mem_pairwiseEpsCIs_iff {V : Type*} [Fintype V] [DecidableEq V] {eps : ℝ}
    {h : Finset V → ℝ} {σ : CITriple V} :
    σ ∈ pairwiseEpsCIs eps h ↔
      ∃ u v : V, u ≠ v ∧ ciEval h ({u}, {v}, Finset.univ \ {u, v}) ≤ eps ∧
        σ = ({u}, {v}, Finset.univ \ {u, v}) := by
  rw [pairwiseEpsCIs_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨u, v, ⟨hne, hle⟩, hσ⟩ ↦ ⟨u, v, hne, hle, hσ.symm⟩,
    fun ⟨u, v, hne, hle, hσ⟩ ↦ ⟨u, v, ⟨hne, hle⟩, hσ.symm⟩⟩

/-- The $\varepsilon$-independence graph generated by `pairwiseEpsCIs eps h`, with edges between
distinct vertices `u ≠ v` satisfying $I_h(\{u\}; \{v\} \mid V \setminus \{u, v\}) > \varepsilon$. -/
def epsIndependenceGraph {V : Type*} [Fintype V] [DecidableEq V] (eps : ℝ) (h : Finset V → ℝ) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ eps < ciEval h ({u}, {v}, Finset.univ \ {u, v})
  symm := ⟨fun u v huv ↦ ⟨huv.1.symm, by rw [ciEval_comm, Finset.pair_comm v u]; exact huv.2⟩⟩
  loopless := ⟨fun _ hu ↦ hu.1 rfl⟩

/-- Definitional unfolding of `epsIndependenceGraph`. -/
lemma epsIndependenceGraph_def {V : Type*} [Fintype V] [DecidableEq V] (eps : ℝ)
    (h : Finset V → ℝ) :
    epsIndependenceGraph eps h =
      { Adj := fun u v ↦ u ≠ v ∧ eps < ciEval h ({u}, {v}, Finset.univ \ {u, v})
        symm := ⟨fun u v huv ↦ ⟨huv.1.symm, by
          rw [ciEval_comm, Finset.pair_comm v u]; exact huv.2⟩⟩
        loopless := ⟨fun _ hu ↦ hu.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `epsIndependenceGraph eps h`. -/
@[simp, grind =]
theorem epsIndependenceGraph_adj {V : Type*} [Fintype V] [DecidableEq V] (eps : ℝ)
    (h : Finset V → ℝ) (u v : V) :
    (epsIndependenceGraph eps h).Adj u v ↔
      u ≠ v ∧ eps < ciEval h ({u}, {v}, Finset.univ \ {u, v}) := by rfl

/-- **Approximate CIs cannot be derived from $\Sigma_{\mathrm{pair}}^{\varepsilon}$**: for *every*
threshold `eps > 0` and *every* approximation factor `lam > 0`, there exists a strictly positive
joint distribution `p : PMF (∀ i : Fin 3, MarkovCounterexampleDom i)` such that `∅` separates
`{0}` from `{1}` and `{1, 2}` in `epsIndependenceGraph eps (pmfSubsetEntropyBase p)`, yet
`lam * ciSetEval (pmfSubsetEntropyBase p) (pairwiseEpsCIs eps (pmfSubsetEntropyBase p))` is
strictly smaller than both `ciEval (pmfSubsetEntropyBase p) ({0}, {1}, ∅)` and
`ciEval (pmfSubsetEntropyBase p) ({0}, {1, 2}, ∅)`. -/
theorem pairwiseEpsCIs_separator_does_not_relax (eps lam : ℝ) (heps : 0 < eps)
    (hlam : 0 < lam) :
    ∃ p : PMF (∀ i : Fin 3, MarkovCounterexampleDom i),
      (∀ ω, 0 < p ω) ∧
      (epsIndependenceGraph eps (pmfSubsetEntropyBase p)).SetSeparates
        ({0} : Set (Fin 3)) ({1} : Set (Fin 3)) (∅ : Set (Fin 3)) ∧
      (epsIndependenceGraph eps (pmfSubsetEntropyBase p)).SetSeparates
        ({0} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) (∅ : Set (Fin 3)) ∧
      lam * ciSetEval (pmfSubsetEntropyBase p)
          (pairwiseEpsCIs eps (pmfSubsetEntropyBase p)) <
        ciEval (pmfSubsetEntropyBase p) ({0}, {1}, ∅) ∧
      lam * ciSetEval (pmfSubsetEntropyBase p)
          (pairwiseEpsCIs eps (pmfSubsetEntropyBase p)) <
        ciEval (pmfSubsetEntropyBase p) ({0}, {1, 2}, ∅) := by
  let ci : ℝ → ℝ := fun t ↦ 2 * delta2 t - delta1 t + 2 * f2 t - f1 t - 1
  let mi : ℝ → ℝ := fun t ↦ 2 * delta2 t - delta1 t - f2 t + 2
  have hci : Filter.Tendsto ci (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := ((((tendsto_delta2.const_mul 2).sub tendsto_delta1).add
      (tendsto_f2.const_mul 2)).sub tendsto_f1).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (2 * 0 - 0 + 2 * 1 - 1 - 1 : ℝ) = 0 by ring] at h
  have hmi : Filter.Tendsto mi (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (((tendsto_delta2.const_mul 2).sub tendsto_delta1).sub tendsto_f2).add
      (tendsto_const_nhds (x := (2 : ℝ)))
    rwa [show (2 * 0 - 0 - 1 + 2 : ℝ) = 1 by ring] at h
  have hbnd_pos : 0 < min eps (1 / (12 * lam)) := lt_min heps (by positivity)
  have hev_ioo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) (1 / 6) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)
  have hev_ci : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ci t < min eps (1 / (12 * lam)) :=
    (tendsto_order.mp hci).2 _ hbnd_pos
  have hev_mi : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 / 2 : ℝ) < mi t :=
    (tendsto_order.mp hmi).1 (1 / 2) (by norm_num)
  obtain ⟨t, ⟨ht0, ht1⟩, ht_ci, ht_mi⟩ := (hev_ioo.and (hev_ci.and hev_mi)).exists
  have ht1' : t < 1 / 3 := by linarith
  let p₀ := jointABC t t ht0 ht1' ht0 ht1
  let p : PMF (∀ i : Fin 3, MarkovCounterexampleDom i) := p₀.map markovCounterexampleEquiv
  have hp_pos : ∀ ω, 0 < p ω := pmf_map_equiv_pos markovCounterexampleEquiv
    fun abc ↦ (jointABC_pos_and_lt_one t t ht0 ht1' ht0 ht1 abc).1
  set h := pmfSubsetEntropyBase p
  have hh_eq : h = abcEntropyBase2 p₀ :=
    funext (pmfSubsetEntropyBase_map_markovCounterexampleEquiv p₀)
  obtain ⟨hc01, hc02, hc12⟩ := condMutualInfo_abcEntropyBase2_eq t t ht0 ht1' ht0 ht1
  obtain ⟨hm01, _, _⟩ := mutualInfo_abcEntropyBase2_eq t t ht0 ht1' ht0 ht1
  have hpair_val : ∀ u v : Fin 3, u ≠ v →
      ciEval h ({u}, {v}, Finset.univ \ {u, v}) = ci t := by
    refine fin3_forall2 (fun hne ↦ False.elim (hne rfl)) ?_ ?_ ?_ (fun hne ↦ False.elim (hne rfl))
      ?_ ?_ ?_ (fun hne ↦ False.elim (hne rfl))
    · intro _; rw [hh_eq, show (Finset.univ \ {0, 1} : Finset (Fin 3)) = {2} by decide, ciEval_mk]
      exact hc01
    · intro _; rw [hh_eq, show (Finset.univ \ {0, 2} : Finset (Fin 3)) = {1} by decide, ciEval_mk]
      exact hc02
    · intro _; rw [hh_eq, show (Finset.univ \ {1, 0} : Finset (Fin 3)) = {2} by decide,
        ciEval_comm, ciEval_mk]; exact hc01
    · intro _; rw [hh_eq, show (Finset.univ \ {1, 2} : Finset (Fin 3)) = {0} by decide, ciEval_mk]
      exact hc12
    · intro _; rw [hh_eq, show (Finset.univ \ {2, 0} : Finset (Fin 3)) = {1} by decide,
        ciEval_comm, ciEval_mk]; exact hc02
    · intro _; rw [hh_eq, show (Finset.univ \ {2, 1} : Finset (Fin 3)) = {0} by decide,
        ciEval_comm, ciEval_mk]; exact hc12
  have hbot : epsIndependenceGraph eps h = ⊥ := by
    ext u v; simp only [epsIndependenceGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_lt]
    intro hne; rw [hpair_val u v hne]; exact (ht_ci.trans_le (min_le_left _ _)).le
  have hsep₂ : (epsIndependenceGraph eps h).SetSeparates
      ({0} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) (∅ : Set (Fin 3)) := by
    rw [hbot]; exact markovCounterexampleGraph_separates_zero_one_two.anti bot_le
  let allPairs : Finset (CITriple (Fin 3)) :=
    ((Finset.univ ×ˢ Finset.univ).filter fun q : Fin 3 × Fin 3 ↦ q.1 ≠ q.2).image
      fun q ↦ ({q.1}, {q.2}, Finset.univ \ {q.1, q.2})
  have hsum_le : ciSetEval h (pairwiseEpsCIs eps h) ≤ 6 * ci t := by
    rw [ciSetEval_def]
    have hsub : pairwiseEpsCIs eps h ⊆ allPairs := fun σ hσ ↦ by
      obtain ⟨u, v, hne, _, rfl⟩ := mem_pairwiseEpsCIs_iff.mp hσ
      exact Finset.mem_image.mpr ⟨(u, v), by simp [hne], rfl⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun τ _ _ ↦ ciEval_nonneg (pmfSubsetEntropyBase_mem_polymatroidCone p) τ
    have hcard : allPairs.card = 6 := by decide
    have hconst : ∀ σ ∈ allPairs, ciEval h σ = ci t := fun σ hσ ↦ by
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hσ
      exact hpair_val u v (Finset.mem_filter.mp huv).2
    refine h1.trans_eq ?_
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have hci_lt : ci t < 1 / (12 * lam) := ht_ci.trans_le (min_le_right _ _)
  have hgap₁ : lam * ciSetEval h (pairwiseEpsCIs eps h) < ciEval h ({0}, {1}, ∅) := by
    have hmul₁ := mul_le_mul_of_nonneg_left hsum_le hlam.le
    have hlt : 6 * ci t < 6 * (1 / (12 * lam)) := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt hlam
    have hhalf : lam * (6 * (1 / (12 * lam))) = 1 / 2 := by field_simp [hlam.ne']; ring
    have hval_01 : ciEval h ({0}, {1}, ∅) = mi t := by
      rw [hh_eq, ciEval_mk]; exact hm01
    rw [hval_01]; linarith
  refine ⟨p, hp_pos, hsep₂.mono_right (by simp), hsep₂, hgap₁, hgap₁.trans_le ?_⟩
  exact ciEval_le_of_subset (pmfSubsetEntropyBase_mem_polymatroidCone p)
    Finset.Subset.rfl (by decide) Finset.Subset.rfl (Finset.empty_subset _)

/-! ### Non-vacuity witness for Geiger–Pearl graphoid completeness -/

/-- **Non-vacuity witness for `saturatedGraphoids_tfae`**: there exists a strictly positive joint
distribution `p : PMF (Fin 3 → Bool)` whose independence graph is `markovCounterexampleGraph`
(neither `⊥` nor `⊤`), where all hypotheses of `saturatedGraphoids_tfae` hold on the non-elemental
saturated target `({0}, {1, 2}, ∅)`. -/
theorem exists_saturatedGraphoids_witness :
    ∃ p : PMF (Fin 3 → Bool),
      (∀ ω, 0 < p ω) ∧
      pmfSubsetEntropyReal p ∈ polymatroidCone (Fin 3) ∧
      IsFinsetGraphoid (fun A B C ↦ ciEval (pmfSubsetEntropyReal p) (A, B, C) = 0) ∧
      independenceGraph (pmfSubsetEntropyReal p) = markovCounterexampleGraph ∧
      IsSaturatedCI (({0}, {1, 2}, ∅) : CITriple (Fin 3)) ∧
      (({0}, {1, 2}, ∅) : CITriple (Fin 3)) ∉
        pairwiseSaturatedCIs (pmfSubsetEntropyReal p) ∧
      ciEval (pmfSubsetEntropyReal p) ({0}, {1, 2}, ∅) = 0 ∧
      GraphoidClosure (pairwiseSaturatedCIs (pmfSubsetEntropyReal p)) ({0}, {1, 2}, ∅) ∧
      (independenceGraph (pmfSubsetEntropyReal p)).SetSeparates
        ({0} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) (∅ : Set (Fin 3)) := by
  let w : (Fin 3 → Bool) → ℝ := fun ω ↦ if ω 1 = false ∧ ω 2 = false then 1 / 4 else 1 / 12
  have hw_pos : ∀ ω, 0 < w ω := fun ω ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hw_dist : ProbabilityTheory.IsProbDist w := by
    rw [ProbabilityTheory.isProbDist_iff]; refine ⟨fun ω ↦ (hw_pos ω).le, ?_⟩
    rw [ProbabilityTheory.sum_fin_three_bool]
    dsimp only [w]
    simp_rw [Fintype.sum_bool, ProbabilityTheory.finThreeBoolEquiv_apply]
    norm_num
  let p : PMF (Fin 3 → Bool) := hw_dist.toPMF
  have hp_prob : p.toProbDist = w := hw_dist.toProbDist_toPMF
  have hp_pos : ∀ ω, 0 < p ω := fun ω ↦ by
    rw [ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.ofReal_pos]; exact hw_pos ω
  set h := pmfSubsetEntropyReal p
  have hh_cone : h ∈ polymatroidCone (Fin 3) := pmfSubsetEntropyReal_mem_polymatroidCone p
  have hG : IsFinsetGraphoid (fun A B C ↦ ciEval h (A, B, C) = 0) :=
    isFinsetGraphoid_pmfSubsetEntropyReal_of_pos p hp_pos
  have hzero_012 : ciEval h ({0}, {1, 2}, ∅) = 0 := by
    rw [ciEval_pmfSubsetEntropyReal_eq_zero_iff_configCondIndep_of_disjoint p
      (by decide) (by decide) (by decide),
      ProbabilityTheory.configCondIndep_iff_cylinderMarginal_of_disjoint p.isProbDist_toProbDist
        (Finset.disjoint_coe.mpr (by decide))]
    intro ω; classical
    simp_rw [hp_prob, ProbabilityTheory.cylinderMarginal_fin_three_set, Fintype.sum_bool]
    dsimp only [w]
    simp_rw [ProbabilityTheory.finThreeBoolEquiv_apply]
    cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> norm_num
  have hzero_01 : ciEval h ({0}, {1}, {2}) = 0 :=
    le_antisymm ((ciEval_le_of_subset hh_cone Finset.Subset.rfl (by decide) (by decide)
      (by decide)).trans_eq hzero_012) (ciEval_nonneg hh_cone _)
  have hzero_02 : ciEval h ({0}, {2}, {1}) = 0 :=
    le_antisymm ((ciEval_le_of_subset hh_cone Finset.Subset.rfl (by decide) (by decide)
      (by decide)).trans_eq hzero_012) (ciEval_nonneg hh_cone _)
  have hne_12 : ciEval h ({1}, {2}, {0}) ≠ 0 := by
    intro hz
    have hc := (ciEval_pmfSubsetEntropyReal_eq_zero_iff_configCondIndep_of_disjoint p
      (by decide) (by decide) (by decide)).mp hz
    have hm := (ProbabilityTheory.configCondIndep_iff_cylinderMarginal_of_disjoint
      p.isProbDist_toProbDist (Finset.disjoint_coe.mpr (by decide))).mp hc (fun _ ↦ false)
    classical
    simp_rw [hp_prob, ProbabilityTheory.cylinderMarginal_fin_three_set, Fintype.sum_bool] at hm
    dsimp only [w] at hm
    simp_rw [ProbabilityTheory.finThreeBoolEquiv_apply] at hm
    norm_num at hm
  have hindep_eq : independenceGraph h = markovCounterexampleGraph := by
    ext u v; revert u v
    refine fin3_forall2 (by simp) ?_ ?_ ?_ (by simp) ?_ ?_ ?_ (by simp)
    · rw [independenceGraph_adj, markovCounterexampleGraph_adj,
        show (Finset.univ \ {0, 1} : Finset (Fin 3)) = {2} by decide, hzero_01]; norm_num
    · rw [independenceGraph_adj, markovCounterexampleGraph_adj,
        show (Finset.univ \ {0, 2} : Finset (Fin 3)) = {1} by decide, hzero_02]; norm_num
    · rw [independenceGraph_adj, markovCounterexampleGraph_adj,
        show (Finset.univ \ {1, 0} : Finset (Fin 3)) = {2} by decide, ciEval_comm, hzero_01]
      norm_num
    · rw [independenceGraph_adj, markovCounterexampleGraph_adj,
        show (Finset.univ \ {1, 2} : Finset (Fin 3)) = {0} by decide]
      exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, hne_12⟩⟩
    · rw [independenceGraph_adj, markovCounterexampleGraph_adj,
        show (Finset.univ \ {2, 0} : Finset (Fin 3)) = {1} by decide, ciEval_comm, hzero_02]
      norm_num
    · rw [independenceGraph_adj, markovCounterexampleGraph_adj,
        show (Finset.univ \ {2, 1} : Finset (Fin 3)) = {0} by decide, ciEval_comm]
      exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, hne_12⟩⟩
  have hsat : IsSaturatedCI (({0}, {1, 2}, ∅) : CITriple (Fin 3)) := by
    rw [isSaturatedCI_iff, ciVars_mk]; decide
  have hnotMem : (({0}, {1, 2}, ∅) : CITriple (Fin 3)) ∉ pairwiseSaturatedCIs h := by
    rintro hmem; obtain ⟨_, v, _, _, heq⟩ := mem_pairwiseSaturatedCIs_iff.mp hmem
    have hcard := congrArg Finset.card (Prod.mk.inj (Prod.mk.inj heq).2).1
    simp at hcard
  have hsep : (independenceGraph h).SetSeparates
      ({0} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) (∅ : Set (Fin 3)) := by
    rw [hindep_eq]; exact markovCounterexampleGraph_separates_zero_one_two
  have hcl : GraphoidClosure (pairwiseSaturatedCIs h) ({0}, {1, 2}, ∅) := by
    rw [← graphPairwiseCIs_independenceGraph]
    refine (graphoidClosure_graphPairwiseCIs_iff_separates (independenceGraph h)
      (by decide) (by decide) (by decide)).mpr ?_
    simpa using hsep
  exact ⟨p, hp_pos, hh_cone, hG, hindep_eq, hsat, hnotMem, hzero_012, hcl, hsep⟩

end SeparatorNonRelaxation

end Papers.arxiv_2310_13942

end
