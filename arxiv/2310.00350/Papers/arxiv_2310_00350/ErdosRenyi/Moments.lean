module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.ErdosRenyi.Components
public import PaperLib.Combinatorics.SimpleGraph.RandomGraph

import PaperLib.Combinatorics.LabeledTree.Cayley
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Exact Component Moments and Cayley Bounds for $G(n, p)$

This module establishes the probabilistic moment formulas for connected-component counts $N_j$ in
the Erdős–Rényi random graph $G(n, p)$ (Appendix A of Bobrowski–Skraba, `arXiv:2310.00350v1`):

- `Papers.arxiv_2310_00350.connProb`: connectedness probability of $G(j, p)$.
- `Papers.arxiv_2310_00350.erdosRenyiMeasure_real_isComponentOf` and
  `Papers.arxiv_2310_00350.erdosRenyiMeasure_real_isComponentOf_inter`: exact single- and
  two-component probabilities obtained by factoring independent internal and boundary edge blocks
  under `ProbabilityTheory.bernoulliHomMeasure`.
- `Papers.arxiv_2310_00350.connProb_le_cayley` and `Papers.arxiv_2310_00350.le_connProb_tree`:
  spanning-tree upper and lower bounds on `connProb j p` via Cayley's formula
  `SimpleGraph.fintypeCard_isTree`.
- `Papers.arxiv_2310_00350.integral_numComponentsOfSize_eq`,
  `Papers.arxiv_2310_00350.integral_numComponentsOfSize_le` (Equation (3)), and
  `Papers.arxiv_2310_00350.le_integral_numComponentsOfSize`: exact first moment and upper/lower
  estimates for $\mathbb{E}[N_j]$.
- `Papers.arxiv_2310_00350.integral_sq_numComponentsOfSize_le` and
  `Papers.arxiv_2310_00350.erdosRenyiMeasure_real_numComponentsOfSize_eq_zero_le`: second-moment
  upper bound and Chebyshev zero-tail estimate for $N_k$.

## Source correspondence

- `main.tex` Appendix A (`eqn:N_j_bound`, lines 600–633): `connProb_le_cayley`, `le_connProb_tree`,
  `integral_numComponentsOfSize_le`, `le_integral_numComponentsOfSize`,
  `integral_sq_numComponentsOfSize_le`, `erdosRenyiMeasure_real_numComponentsOfSize_eq_zero_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Filter MeasureTheory ProbabilityTheory SimpleGraph

section ComponentMoments

private lemma measurableSet_simpleGraph {V : Type*} [Finite V] (s : Set (SimpleGraph V)) :
    MeasurableSet s := by
  change MeasurableSet[inferInstance] s
  rw [measurableSpace_simpleGraph_eq_top]
  trivial

/-- Probability `connProb j p` that `G(j, p)` on `Fin j` is connected. -/
noncomputable def connProb (j : ℕ) (p : unitInterval) : ℝ :=
  (erdosRenyiMeasure (Fin j) p).real {H : SimpleGraph (Fin j) | H.Connected}

/-- Definitional equality for `connProb`. -/
theorem connProb_def (j : ℕ) (p : unitInterval) :
    connProb j p = (erdosRenyiMeasure (Fin j) p).real {H : SimpleGraph (Fin j) | H.Connected} := by
  rfl

/-- `connProb j p` is nonnegative. -/
theorem connProb_nonneg (j : ℕ) (p : unitInterval) : 0 ≤ connProb j p :=
  measureReal_nonneg

private def internalEdgeSet {n : ℕ} (S : Finset (Fin n)) :
    Set {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  {e | ∀ v ∈ e.1, v ∈ S}

private def crossEdgeFinset {n : ℕ} (A B : Finset (Fin n)) :
    Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  Finset.univ.filter fun e ↦ (∃ u ∈ e.1, u ∈ A) ∧ (∃ v ∈ e.1, v ∈ B)

private def boundaryEdgeFinset {n : ℕ} (S : Finset (Fin n)) :
    Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  crossEdgeFinset S (Finset.univ \ S)

private lemma mem_crossEdgeFinset_iff {n : ℕ} {A B : Finset (Fin n)}
    {e : {e : Sym2 (Fin n) // ¬ e.IsDiag}} :
    e ∈ crossEdgeFinset A B ↔ (∃ u ∈ e.1, u ∈ A) ∧ (∃ v ∈ e.1, v ∈ B) := by
  simp [crossEdgeFinset]

private lemma card_crossEdgeFinset {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    (crossEdgeFinset A B).card = A.card * B.card := by
  rw [← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : Fin n × Fin n) (hp : p ∈ A ×ˢ B) ↦
      (⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr fun hEq ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp).1
          (hEq ▸ (Finset.mem_product.mp hp).2)⟩ :
        {e : Sym2 (Fin n) // ¬ e.IsDiag}))
    ?_ ?_ ?_).symm
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    exact mem_crossEdgeFinset_iff.mpr
      ⟨⟨a, Sym2.mem_mk_left a b, ha⟩, ⟨b, Sym2.mem_mk_right a b, hb⟩⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
    have hsym : s(a₁, b₁) = s(a₂, b₂) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hb₂ (Finset.disjoint_left.mp hdisj ha₁)
  · rintro ⟨e, hnd⟩ he
    rcases mem_crossEdgeFinset_iff.mp he with ⟨⟨u, hu_e, huA⟩, ⟨v, hv_e, hvB⟩⟩
    have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj huA (h ▸ hvB)
    refine ⟨(u, v), Finset.mem_product.mpr ⟨huA, hvB⟩, Subtype.ext ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hu_e with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv_e with rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl huv

private lemma card_boundaryEdgeFinset {n : ℕ} (S : Finset (Fin n)) :
    (boundaryEdgeFinset S).card = S.card * (n - S.card) := by
  have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
  rw [boundaryEdgeFinset, card_crossEdgeFinset hdisj,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

private lemma boundaryEdgeFinset_inter {n : ℕ} {S T : Finset (Fin n)} (hdisj : Disjoint S T) :
    boundaryEdgeFinset S ∩ boundaryEdgeFinset T = crossEdgeFinset S T := by
  ext e
  simp only [Finset.mem_inter, boundaryEdgeFinset, mem_crossEdgeFinset_iff, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨u, hu, huS⟩, _⟩, ⟨⟨v, hv, hvT⟩, _⟩⟩
    exact ⟨⟨u, hu, huS⟩, ⟨v, hv, hvT⟩⟩
  · rintro ⟨⟨u, hu, huS⟩, ⟨v, hv, hvT⟩⟩
    have huT : u ∉ T := Finset.disjoint_left.mp hdisj huS
    have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hvT
    exact ⟨⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩, ⟨⟨v, hv, hvT⟩, ⟨u, hu, huT⟩⟩⟩

private lemma card_boundaryEdgeFinset_union {n : ℕ} {S T : Finset (Fin n)} {k : ℕ}
    (hS : S.card = k) (hT : T.card = k) (hdisj : Disjoint S T) :
    (boundaryEdgeFinset S ∪ boundaryEdgeFinset T).card = 2 * k * (n - k) - k ^ 2 := by
  have huni := Finset.card_union_add_card_inter (boundaryEdgeFinset S) (boundaryEdgeFinset T)
  rw [boundaryEdgeFinset_inter hdisj, card_crossEdgeFinset hdisj, card_boundaryEdgeFinset,
    card_boundaryEdgeFinset, hS, hT] at huni
  have hsq : k * k = k ^ 2 := (sq k).symm
  have h2 : k * (n - k) + k * (n - k) = 2 * k * (n - k) := by ring
  omega

private lemma bernoulliHomMeasure_real_domRestrict_pair {ι : Type*} [Finite ι]
    (p : unitInterval) {A B : Set ι} (hdisj : Disjoint A B)
    (E₁ : Set (A → Bool)) (E₂ : Set (B → Bool)) :
    (bernoulliHomMeasure ι p).real
        {ω : ι → Bool | A.domRestrict ω ∈ E₁ ∧ B.domRestrict ω ∈ E₂} =
      (bernoulliHomMeasure A p).real E₁ * (bernoulliHomMeasure B p).real E₂ := by
  let φ : (ι → Bool) → (A → Bool) × (B → Bool) := fun ω ↦ (A.domRestrict ω, B.domRestrict ω)
  have hmeas_φ : Measurable φ :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  have hE₁ : MeasurableSet E₁ := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hE₂ : MeasurableSet E₂ := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : {ω : ι → Bool | A.domRestrict ω ∈ E₁ ∧ B.domRestrict ω ∈ E₂} =
      φ ⁻¹' (E₁ ×ˢ E₂) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply hmeas_φ (hE₁.prod hE₂),
    bernoulliHomMeasure_def, map_pair_domRestrict_bernoulliProdMeasure _ hdisj, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rfl

private lemma bernoulliHomMeasure_real_comp_equiv {α β : Type*} [Finite α]
    (p : unitInterval) (e : α ≃ β) (E : Set (α → Bool)) :
    (bernoulliHomMeasure β p).real {ω : β → Bool | (fun a ↦ ω (e a)) ∈ E} =
      (bernoulliHomMeasure α p).real E := by
  have hmE : MeasurableSet E := by rw [measurableSpace_pi_bool_eq_top]; trivial
  let ψ : (β → Bool) ≃ᵐ (α → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm
  have hpre : {ω : β → Bool | (fun a ↦ ω (e a)) ∈ E} = ψ ⁻¹' E := by
    ext ω
    change (fun a ↦ ω (e a)) ∈ E ↔ ψ ω ∈ E
    have hfun : ψ ω = fun a ↦ ω (e a) := by
      ext a
      simp [ψ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hfun]
  have hmap : (bernoulliHomMeasure β p).map ψ = bernoulliHomMeasure α p :=
    map_piCongrLeft_bernoulliProdMeasure (fun _ : α ↦ p) e.symm
  rw [hpre, measureReal_def, ← Measure.map_apply ψ.measurable hmE, hmap, ← measureReal_def]

private lemma bernoulliHomMeasure_real_domRestrict_triple {ι : Type*} [Finite ι]
    (p : unitInterval) {A B C : Set ι} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (E₁ : Set (A → Bool)) (E₂ : Set (B → Bool)) (E₃ : Set (C → Bool)) :
    (bernoulliHomMeasure ι p).real
        {ω : ι → Bool | A.domRestrict ω ∈ E₁ ∧ B.domRestrict ω ∈ E₂ ∧ C.domRestrict ω ∈ E₃} =
      (bernoulliHomMeasure A p).real E₁ *
        ((bernoulliHomMeasure B p).real E₂ * (bernoulliHomMeasure C p).real E₃) := by
  let E₂₃ : Set ((B ∪ C : Set ι) → Bool) :=
    {τ | (fun x : B ↦ τ ⟨x.1, Or.inl x.2⟩) ∈ E₂ ∧ (fun x : C ↦ τ ⟨x.1, Or.inr x.2⟩) ∈ E₃}
  have h1 :
      {ω : ι → Bool | A.domRestrict ω ∈ E₁ ∧ B.domRestrict ω ∈ E₂ ∧ C.domRestrict ω ∈ E₃} =
        {ω : ι → Bool | A.domRestrict ω ∈ E₁ ∧ (B ∪ C : Set ι).domRestrict ω ∈ E₂₃} := rfl
  rw [h1, bernoulliHomMeasure_real_domRestrict_pair p (Disjoint.union_right hAB hAC)]
  congr 1
  let B' : Set (B ∪ C : Set ι) := {x | x.1 ∈ B}
  let C' : Set (B ∪ C : Set ι) := {x | x.1 ∈ C}
  have hdisj' : Disjoint B' C' := Set.disjoint_left.mpr fun x hxB hxC ↦
    Set.disjoint_left.mp hBC hxB hxC
  let eB : B ≃ B' :=
    { toFun := fun x ↦ ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eC : C ≃ C' :=
    { toFun := fun x ↦ ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let E₂' : Set (B' → Bool) := {τ | (fun x : B ↦ τ (eB x)) ∈ E₂}
  let E₃' : Set (C' → Bool) := {τ | (fun x : C ↦ τ (eC x)) ∈ E₃}
  have h2 : E₂₃ = {τ : (B ∪ C : Set ι) → Bool |
      B'.domRestrict τ ∈ E₂' ∧ C'.domRestrict τ ∈ E₃'} := rfl
  rw [h2, bernoulliHomMeasure_real_domRestrict_pair p hdisj' E₂' E₃',
    bernoulliHomMeasure_real_comp_equiv p eB E₂,
    bernoulliHomMeasure_real_comp_equiv p eC E₃]

private lemma bernoulliHomMeasure_real_allFalse {ι : Type*} [Fintype ι] (p : unitInterval) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ∀ i, ω i = false} =
      (1 - (p : ℝ)) ^ Fintype.card ι := by
  have hsing : {ω : ι → Bool | ∀ i, ω i = false} = {fun _ ↦ false} := by
    ext ω; simp [funext_iff]
  rw [hsing, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  simp [Finset.prod_const]

private lemma bernoulliHomMeasure_real_forall_mem_true {ι : Type*}
    (p : unitInterval) (E : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ∀ e ∈ E, ω e = true} = (p : ℝ) ^ E.card := by
  let S : Set ι := (E : Set ι)
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_sing : MeasurableSet ({fun _ : S ↦ true} : Set (S → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : {ω : ι → Bool | ∀ e ∈ E, ω e = true} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool)) := by
    ext ω; simp [S, Set.domRestrict, funext_iff]
  rw [hpre, bernoulliHomMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
    map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
  simp [S, Finset.prod_const]

private noncomputable def internalEdgeEquiv {n j : ℕ} {S : Finset (Fin n)} (eV : Fin j ≃ S) :
    {e : Sym2 (Fin j) // ¬ e.IsDiag} ≃ internalEdgeSet S := by
  refine Equiv.ofBijective
    (fun e ↦ ⟨⟨e.1.map (fun i ↦ (eV i).1), by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
          exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hab (eV.injective (Subtype.ext h))⟩,
      fun v hv ↦ by
        rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩
        exact (eV w).2⟩)
    ⟨?_, ?_⟩
  · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    have hinj : Function.Injective (fun i : Fin j ↦ (eV i).1) :=
      Subtype.val_injective.comp eV.injective
    exact Subtype.ext (Sym2.map.injective hinj (congrArg (fun x : internalEdgeSet S ↦ x.1.1) h))
  · rintro ⟨⟨e, hnd⟩, hmem⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ S := hmem u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hmem v (Sym2.mem_mk_right u v)
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
      have hne : eV.symm ⟨u, hu⟩ ≠ eV.symm ⟨v, hv⟩ := fun h ↦
        huv (congrArg Subtype.val (eV.symm.injective h))
      refine ⟨⟨s(eV.symm ⟨u, hu⟩, eV.symm ⟨v, hv⟩), Sym2.mk_isDiag_iff.not.mpr hne⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change Sym2.map (fun i ↦ (eV i).1) s(eV.symm ⟨u, hu⟩, eV.symm ⟨v, hv⟩) = s(u, v)
      simp

private lemma internalEdgeEquiv_apply_val {n j : ℕ} {S : Finset (Fin n)} (eV : Fin j ≃ S)
    {a b : Fin j} (hab : a ≠ b) :
    (internalEdgeEquiv eV ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩).1 =
      ⟨s((eV a).1, (eV b).1),
        Sym2.mk_isDiag_iff.not.mpr fun h ↦ hab (eV.injective (Subtype.ext h))⟩ := by
  apply Subtype.ext
  change Sym2.map (fun i ↦ (eV i).1) s(a, b) = s((eV a).1, (eV b).1)
  rfl

private lemma induce_connected_edgeBoolEquiv_iff {n j : ℕ} {S : Finset (Fin n)} (eV : Fin j ≃ S)
    (ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :
    ((edgeBoolEquiv (Fin n) ω).induce (S : Set (Fin n))).Connected ↔
      (edgeBoolEquiv (Fin j)
        (fun e ↦ (internalEdgeSet S).domRestrict ω (internalEdgeEquiv eV e))).Connected := by
  let H : SimpleGraph (Fin j) :=
    edgeBoolEquiv (Fin j) (fun e ↦ (internalEdgeSet S).domRestrict ω (internalEdgeEquiv eV e))
  let iso : H ≃g (edgeBoolEquiv (Fin n) ω).induce (S : Set (Fin n)) :=
    { toEquiv := eV
      map_rel_iff' := fun {a b} ↦ by
        change (edgeBoolEquiv (Fin n) ω).Adj (eV a).1 (eV b).1 ↔ H.Adj a b
        simp only [H, edgeBoolEquiv_adj, Set.domRestrict]
        constructor
        · rintro ⟨hne, hω⟩
          have hab : a ≠ b := fun h ↦ hne (by rw [h])
          exact ⟨hab, by rw [internalEdgeEquiv_apply_val eV hab]; exact hω⟩
        · rintro ⟨hab, hω⟩
          have hne : (eV a).1 ≠ (eV b).1 := fun h ↦ hab (eV.injective (Subtype.ext h))
          rw [internalEdgeEquiv_apply_val eV hab] at hω
          exact ⟨hne, hω⟩ }
  exact iso.connected_iff.symm

private lemma no_boundary_adj_edgeBoolEquiv_iff {n : ℕ} (S : Finset (Fin n))
    (ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :
    (∀ u ∈ S, ∀ v ∉ S, ¬ (edgeBoolEquiv (Fin n) ω).Adj u v) ↔
      ∀ e : (boundaryEdgeFinset S : Set {e : Sym2 (Fin n) // ¬ e.IsDiag}),
        (boundaryEdgeFinset S : Set _).domRestrict ω e = false := by
  constructor
  · intro hno ⟨⟨e, hnd⟩, he⟩
    rcases mem_crossEdgeFinset_iff.mp (Finset.mem_coe.mp he) with ⟨⟨u, hu, huS⟩, ⟨v, hv, hvSc⟩⟩
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hvSc).2
    have huv : u ≠ v := fun h ↦ hvS (h ▸ huS)
    have heq : e = s(u, v) := by
      induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huv
    change ω ⟨e, hnd⟩ = false
    cases hval : ω ⟨e, hnd⟩ with
    | false => rfl
    | true =>
      exfalso
      apply hno u huS v hvS
      refine (edgeBoolEquiv_adj (Fin n) ω u v).mpr ⟨huv, ?_⟩
      have hsub : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ :
          {e : Sym2 (Fin n) // ¬ e.IsDiag}) = ⟨e, hnd⟩ := Subtype.ext heq.symm
      rw [hsub]
      exact hval
  · intro hall u hu v hv hadj
    rcases (edgeBoolEquiv_adj (Fin n) ω u v).mp hadj with ⟨huv, htrue⟩
    let e : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
    have he : e ∈ (boundaryEdgeFinset S : Set _) := by
      rw [Finset.mem_coe, boundaryEdgeFinset, mem_crossEdgeFinset_iff]
      exact ⟨⟨u, Sym2.mem_mk_left u v, hu⟩,
        ⟨v, Sym2.mem_mk_right u v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩⟩
    have hfalse := hall ⟨e, he⟩
    change ω e = false at hfalse
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

private lemma bernoulliHomMeasure_real_internal_connected {n j : ℕ} (p : unitInterval)
    {S : Finset (Fin n)} (hS : S.card = j) :
    (bernoulliHomMeasure (internalEdgeSet S) p).real
        {τ | ∃ (eV : Fin j ≃ S), (edgeBoolEquiv (Fin j)
          (fun e ↦ τ (internalEdgeEquiv eV e))).Connected} = connProb j p := by
  let eV₀ : Fin j ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  have hset :
      {τ : internalEdgeSet S → Bool | ∃ (eV : Fin j ≃ S),
        (edgeBoolEquiv (Fin j) (fun e ↦ τ (internalEdgeEquiv eV e))).Connected} =
      {τ : internalEdgeSet S → Bool |
        (fun e ↦ τ (internalEdgeEquiv eV₀ e)) ∈
          (edgeBoolEquiv (Fin j)) ⁻¹' {H : SimpleGraph (Fin j) | H.Connected}} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨eV, hconn⟩
      let ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool := fun e ↦
        by classical exact if he : e ∈ internalEdgeSet S then τ ⟨e, he⟩ else false
      have hdom : (internalEdgeSet S).domRestrict ω = τ := by
        classical ext ⟨e, he⟩; simp [ω, Set.domRestrict, he]
      rw [← hdom] at hconn ⊢
      exact (induce_connected_edgeBoolEquiv_iff eV₀ ω).mp
        ((induce_connected_edgeBoolEquiv_iff eV ω).mpr hconn)
    · intro hconn
      exact ⟨eV₀, hconn⟩
  rw [hset, bernoulliHomMeasure_real_comp_equiv p (internalEdgeEquiv eV₀), connProb_def,
    erdosRenyiMeasure_real_apply]

/-- Exact probability that a `j`-element subset `S ⊆ Fin n` forms a connected component of
$G(n, p)$: internal edges and boundary edges are independent. -/
theorem erdosRenyiMeasure_real_isComponentOf (n : ℕ) (p : unitInterval)
    {S : Finset (Fin n)} {j : ℕ} (hS : S.card = j) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | IsComponentOf G S} =
      connProb j p * (1 - (p : ℝ)) ^ (j * (n - j)) := by
  let eV : Fin j ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  let A := internalEdgeSet S
  let B : Set {e : Sym2 (Fin n) // ¬ e.IsDiag} := (boundaryEdgeFinset S : Set _)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun e heA heB ↦ by
    rcases mem_crossEdgeFinset_iff.mp (Finset.mem_coe.mp heB) with ⟨_, ⟨v, hv_e, hvSc⟩⟩
    exact (Finset.mem_sdiff.mp hvSc).2 (heA v hv_e)
  let E₁ : Set (A → Bool) :=
    {τ | ∃ (eV' : Fin j ≃ S),
      (edgeBoolEquiv (Fin j) (fun e ↦ τ (internalEdgeEquiv eV' e))).Connected}
  let E₂ : Set (B → Bool) := {τ | ∀ i, τ i = false}
  have hpre :
      edgeBoolEquiv (Fin n) ⁻¹' {G : SimpleGraph (Fin n) | IsComponentOf G S} =
        {ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool |
          A.domRestrict ω ∈ E₁ ∧ B.domRestrict ω ∈ E₂} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, isComponentOf_iff]
    constructor
    · rintro ⟨hconn, hno⟩
      exact ⟨⟨eV, (induce_connected_edgeBoolEquiv_iff eV ω).mp hconn⟩,
        (no_boundary_adj_edgeBoolEquiv_iff S ω).mp hno⟩
    · rintro ⟨⟨eV', hconn⟩, hfalse⟩
      exact ⟨(induce_connected_edgeBoolEquiv_iff eV' ω).mpr hconn,
        (no_boundary_adj_edgeBoolEquiv_iff S ω).mpr hfalse⟩
  rw [erdosRenyiMeasure_real_apply, hpre, bernoulliHomMeasure_real_domRestrict_pair p hdisj E₁ E₂,
    bernoulliHomMeasure_real_internal_connected p hS, bernoulliHomMeasure_real_allFalse p]
  have hcardB : Fintype.card B = j * (n - j) := by
    simp [B, card_boundaryEdgeFinset, hS]
  rw [hcardB]

/-- Exact joint probability that two disjoint `k`-element subsets `S, T ⊆ Fin n` are both
connected components of $G(n, p)$. -/
theorem erdosRenyiMeasure_real_isComponentOf_inter (n : ℕ) (p : unitInterval)
    {S T : Finset (Fin n)} {k : ℕ} (hS : S.card = k) (hT : T.card = k) (hdisj : Disjoint S T) :
    (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | IsComponentOf G S ∧ IsComponentOf G T} =
      connProb k p ^ 2 * (1 - (p : ℝ)) ^ (2 * k * (n - k) - k ^ 2) := by
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])).symm
  let A := internalEdgeSet S
  let B := internalEdgeSet T
  let C : Set {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    ((boundaryEdgeFinset S ∪ boundaryEdgeFinset T : Finset _) : Set _)
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun ⟨e, hnd⟩ heA heB ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      exact Finset.disjoint_left.mp hdisj (heA u (Sym2.mem_mk_left u v))
        (heB u (Sym2.mem_mk_left u v))
  have hAC : Disjoint A C := Set.disjoint_left.mpr fun e heA heC ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp heC) with h1 | h2
    · rcases mem_crossEdgeFinset_iff.mp h1 with ⟨_, ⟨v, hv_e, hvSc⟩⟩
      exact (Finset.mem_sdiff.mp hvSc).2 (heA v hv_e)
    · rcases mem_crossEdgeFinset_iff.mp h2 with ⟨⟨u, hu_e, huT⟩, _⟩
      exact Finset.disjoint_left.mp hdisj (heA u hu_e) huT
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun e heB heC ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp heC) with h1 | h2
    · rcases mem_crossEdgeFinset_iff.mp h1 with ⟨⟨u, hu_e, huS⟩, _⟩
      exact Finset.disjoint_left.mp hdisj huS (heB u hu_e)
    · rcases mem_crossEdgeFinset_iff.mp h2 with ⟨_, ⟨v, hv_e, hvTc⟩⟩
      exact (Finset.mem_sdiff.mp hvTc).2 (heB v hv_e)
  let E₁ : Set (A → Bool) :=
    {τ | ∃ (eV' : Fin k ≃ S),
      (edgeBoolEquiv (Fin k) (fun e ↦ τ (internalEdgeEquiv eV' e))).Connected}
  let E₂ : Set (B → Bool) :=
    {τ | ∃ (eV' : Fin k ≃ T),
      (edgeBoolEquiv (Fin k) (fun e ↦ τ (internalEdgeEquiv eV' e))).Connected}
  let E₃ : Set (C → Bool) := {τ | ∀ i, τ i = false}
  have hpre :
      edgeBoolEquiv (Fin n) ⁻¹'
          {G : SimpleGraph (Fin n) | IsComponentOf G S ∧ IsComponentOf G T} =
        {ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool |
          A.domRestrict ω ∈ E₁ ∧ B.domRestrict ω ∈ E₂ ∧ C.domRestrict ω ∈ E₃} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, isComponentOf_iff]
    constructor
    · rintro ⟨⟨hcS, hnoS⟩, ⟨hcT, hnoT⟩⟩
      refine ⟨⟨eS, (induce_connected_edgeBoolEquiv_iff eS ω).mp hcS⟩,
        ⟨eT, (induce_connected_edgeBoolEquiv_iff eT ω).mp hcT⟩, ?_⟩
      rintro ⟨e, he⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h1 | h2
      · exact (no_boundary_adj_edgeBoolEquiv_iff S ω).mp hnoS ⟨e, Finset.mem_coe.mpr h1⟩
      · exact (no_boundary_adj_edgeBoolEquiv_iff T ω).mp hnoT ⟨e, Finset.mem_coe.mpr h2⟩
    · rintro ⟨⟨eS', hcS⟩, ⟨eT', hcT⟩, hfalse⟩
      refine ⟨⟨(induce_connected_edgeBoolEquiv_iff eS' ω).mpr hcS,
          (no_boundary_adj_edgeBoolEquiv_iff S ω).mpr fun ⟨e, he⟩ ↦
            hfalse ⟨e, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp he))⟩⟩,
        ⟨(induce_connected_edgeBoolEquiv_iff eT' ω).mpr hcT,
          (no_boundary_adj_edgeBoolEquiv_iff T ω).mpr fun ⟨e, he⟩ ↦
            hfalse ⟨e, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp he))⟩⟩⟩
  rw [erdosRenyiMeasure_real_apply, hpre,
    bernoulliHomMeasure_real_domRestrict_triple p hAB hAC hBC E₁ E₂ E₃,
    bernoulliHomMeasure_real_internal_connected p hS,
    bernoulliHomMeasure_real_internal_connected p hT,
    bernoulliHomMeasure_real_allFalse p]
  have hcardC : Fintype.card C = 2 * k * (n - k) - k ^ 2 := by
    simp [C, card_boundaryEdgeFinset_union hS hT hdisj]
  rw [hcardC]
  ring

private noncomputable def graphEdgeFinset {j : ℕ} (T : SimpleGraph (Fin j)) :
    Finset {e : Sym2 (Fin j) // ¬ e.IsDiag} := by
  classical
  exact Finset.univ.filter fun e ↦ e.1 ∈ T.edgeSet

private lemma card_graphEdgeFinset {j : ℕ} (T : SimpleGraph (Fin j)) [DecidableRel T.Adj] :
    (graphEdgeFinset T).card = T.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    simp only [graphEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact mem_edgeFinset.mpr he
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    have heSet : e ∈ T.edgeSet := mem_edgeFinset.mp he
    refine ⟨⟨e, T.not_isDiag_of_mem_edgeSet heSet⟩, ?_, rfl⟩
    simp [graphEdgeFinset, heSet]

private lemma card_graphEdgeFinset_of_isTree {j : ℕ} {T : SimpleGraph (Fin j)} (hT : T.IsTree) :
    (graphEdgeFinset T).card = j - 1 := by
  classical
  rw [card_graphEdgeFinset]
  have hcard := hT.card_edgeFinset
  rw [Fintype.card_fin] at hcard
  omega

private lemma erdosRenyiMeasure_real_ge_graph {j : ℕ} (T : SimpleGraph (Fin j)) (p : unitInterval) :
    (erdosRenyiMeasure (Fin j) p).real {H : SimpleGraph (Fin j) | T ≤ H} =
      (p : ℝ) ^ (graphEdgeFinset T).card := by
  classical
  rw [erdosRenyiMeasure_real_apply]
  have hpre :
      edgeBoolEquiv (Fin j) ⁻¹' {H : SimpleGraph (Fin j) | T ≤ H} =
        {ω | ∀ e ∈ graphEdgeFinset T, ω e = true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, graphEdgeFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hle e he
      exact (edgeBoolEquiv_mem_edgeSet (Fin j) ω e).mp (edgeSet_mono hle he)
    · intro hall u v huv
      have hne : u ≠ v := huv.ne
      have he : s(u, v) ∈ T.edgeSet := huv
      exact (edgeBoolEquiv_adj (Fin j) ω u v).mpr
        ⟨hne, hall ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ he⟩
  rw [hpre, bernoulliHomMeasure_real_forall_mem_true]

private lemma erdosRenyiMeasure_real_singleton_graph {j : ℕ} (T : SimpleGraph (Fin j))
    (p : unitInterval) :
    (erdosRenyiMeasure (Fin j) p).real {T} =
      (p : ℝ) ^ (graphEdgeFinset T).card *
        (1 - (p : ℝ)) ^ (j.choose 2 - (graphEdgeFinset T).card) := by
  classical
  let ι := {e : Sym2 (Fin j) // ¬ e.IsDiag}
  have hpre : edgeBoolEquiv (Fin j) ⁻¹' {T} = {(edgeBoolEquiv (Fin j)).symm T} := by
    ext ω
    simp [Equiv.eq_symm_apply]
  rw [erdosRenyiMeasure_real_apply, hpre, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_singleton]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι)
    (fun e : ι ↦ e.1 ∈ T.edgeSet)
    (fun e : ι ↦ if (edgeBoolEquiv (Fin j)).symm T e then (p : ℝ) else 1 - (p : ℝ))
  rw [← hsplit]
  have h1 :
      ∏ e ∈ Finset.univ.filter (fun e : ι ↦ e.1 ∈ T.edgeSet),
          (if (edgeBoolEquiv (Fin j)).symm T e then (p : ℝ) else 1 - (p : ℝ)) =
        (p : ℝ) ^ (graphEdgeFinset T).card := by
    have hcongr :
        ∏ e ∈ Finset.univ.filter (fun e : ι ↦ e.1 ∈ T.edgeSet),
            (if (edgeBoolEquiv (Fin j)).symm T e then (p : ℝ) else 1 - (p : ℝ)) =
          ∏ _e ∈ graphEdgeFinset T, (p : ℝ) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hmem : e.1 ∈ T.edgeSet := (Finset.mem_filter.mp he).2
      simp [(edgeBoolEquiv_symm_apply_eq_true (Fin j) T e).mpr hmem]
    rw [hcongr, Finset.prod_const]
  have h2 :
      ∏ e ∈ Finset.univ.filter (fun e : ι ↦ ¬ e.1 ∈ T.edgeSet),
          (if (edgeBoolEquiv (Fin j)).symm T e then (p : ℝ) else 1 - (p : ℝ)) =
        (1 - (p : ℝ)) ^ (j.choose 2 - (graphEdgeFinset T).card) := by
    have hcongr :
        ∏ e ∈ Finset.univ.filter (fun e : ι ↦ ¬ e.1 ∈ T.edgeSet),
            (if (edgeBoolEquiv (Fin j)).symm T e then (p : ℝ) else 1 - (p : ℝ)) =
          ∏ _e ∈ Finset.univ.filter (fun e : ι ↦ ¬ e.1 ∈ T.edgeSet), (1 - (p : ℝ)) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hnot : e.1 ∉ T.edgeSet := (Finset.mem_filter.mp he).2
      have hfalse : (edgeBoolEquiv (Fin j)).symm T e ≠ true := fun ht ↦
        hnot ((edgeBoolEquiv_symm_apply_eq_true (Fin j) T e).mp ht)
      simp [hfalse]
    have hcard_not :
        (Finset.univ.filter (fun e : ι ↦ ¬ e.1 ∈ T.edgeSet)).card =
          j.choose 2 - (graphEdgeFinset T).card := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (p := fun e : ι ↦ e.1 ∈ T.edgeSet)
      have hcard_ι : (Finset.univ : Finset ι).card = j.choose 2 := by
        simpa [ι, Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin j)
      have hcard_graph :
          (Finset.univ.filter (fun e : ι ↦ e.1 ∈ T.edgeSet)).card =
            (graphEdgeFinset T).card := rfl
      rw [hcard_graph, hcard_ι] at hadd
      omega
    rw [hcongr, Finset.prod_const, hcard_not]
  rw [h1, h2]

/-- **Cayley spanning-tree upper bound**: for `1 ≤ j`,
$\mathbb{P}(G(j, p) \text{ is connected}) \le j^{j - 2} p^{j - 1}$. -/
theorem connProb_le_cayley {j : ℕ} (hj : 1 ≤ j) (p : unitInterval) :
    connProb j p ≤ (j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) := by
  classical
  let _ : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  let trees : Finset (SimpleGraph (Fin j)) :=
    Finset.univ.filter fun T : SimpleGraph (Fin j) ↦ T.IsTree
  have hsub : {H : SimpleGraph (Fin j) | H.Connected} ⊆
      ⋃ T ∈ trees, {H : SimpleGraph (Fin j) | T ≤ H} := by
    intro H hH
    let τ : Fin (Fintype.card ↥H.edgeFinset) ≃ ↥H.edgeFinset := (Fintype.equivFin _).symm
    have hsp := hH.isSpanningTree_kruskalFinset τ
    let T : SimpleGraph (Fin j) := fromEdgeSet (H.kruskalFinset τ : Set (Sym2 (Fin j)))
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hsp.2⟩) ?_
    exact H.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hsp.1)
  have hcard_trees : trees.card = j ^ (j - 2) := by
    have h1 : trees.card = Fintype.card {T : SimpleGraph (Fin j) // T.IsTree} := by
      simp [trees, Fintype.card_subtype]
    rw [h1, SimpleGraph.fintypeCard_isTree, Fintype.card_fin]
  calc
    connProb j p
      ≤ (erdosRenyiMeasure (Fin j) p).real
          (⋃ T ∈ trees, {H : SimpleGraph (Fin j) | T ≤ H}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ T ∈ trees, (erdosRenyiMeasure (Fin j) p).real {H : SimpleGraph (Fin j) | T ≤ H} :=
        measureReal_biUnion_finset_le trees _
    _ = ∑ _T ∈ trees, (p : ℝ) ^ (j - 1) := Finset.sum_congr rfl fun T hT ↦ by
        rw [erdosRenyiMeasure_real_ge_graph,
          card_graphEdgeFinset_of_isTree (Finset.mem_filter.mp hT).2]
    _ = (j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_trees]
        push_cast; rfl

/-- **Spanning-tree lower bound**: for `1 ≤ j`,
$j^{j - 2} p^{j - 1} (1 - p)^{\binom{j}{2} - (j - 1)} \le
\mathbb{P}(G(j, p) \text{ is connected})$. -/
theorem le_connProb_tree {j : ℕ} (hj : 1 ≤ j) (p : unitInterval) :
    (j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) * (1 - (p : ℝ)) ^ (j.choose 2 - (j - 1)) ≤
      connProb j p := by
  classical
  let _ : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  let trees : Finset (SimpleGraph (Fin j)) :=
    Finset.univ.filter fun T : SimpleGraph (Fin j) ↦ T.IsTree
  have hsub : (⋃ T ∈ trees, ({T} : Set (SimpleGraph (Fin j)))) ⊆
      {H : SimpleGraph (Fin j) | H.Connected} := by
    intro H hH
    rcases Set.mem_iUnion₂.mp hH with ⟨T, hT, rfl⟩
    exact (Finset.mem_filter.mp hT).2.connected
  have hcard_trees : trees.card = j ^ (j - 2) := by
    have h1 : trees.card = Fintype.card {T : SimpleGraph (Fin j) // T.IsTree} := by
      simp [trees, Fintype.card_subtype]
    rw [h1, SimpleGraph.fintypeCard_isTree, Fintype.card_fin]
  calc
    (j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) * (1 - (p : ℝ)) ^ (j.choose 2 - (j - 1))
      = ∑ _T ∈ trees, (p : ℝ) ^ (j - 1) * (1 - (p : ℝ)) ^ (j.choose 2 - (j - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_trees, mul_assoc]
          push_cast; rfl
    _ = ∑ T ∈ trees, (erdosRenyiMeasure (Fin j) p).real {T} := Finset.sum_congr rfl fun T hT ↦ by
          rw [erdosRenyiMeasure_real_singleton_graph,
            card_graphEdgeFinset_of_isTree (Finset.mem_filter.mp hT).2]
    _ = (erdosRenyiMeasure (Fin j) p).real (⋃ T ∈ trees, ({T} : Set (SimpleGraph (Fin j)))) := by
          symm
          exact measureReal_biUnion_finset
            (fun T₁ _ T₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
            (fun _ _ ↦ measurableSet_simpleGraph _)
    _ ≤ connProb j p := measureReal_mono hsub (measure_ne_top _ _)

private lemma numComponentsOfSize_eq_sum_indicator {n j : ℕ} (G : SimpleGraph (Fin n)) :
    (numComponentsOfSize G j : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ({G' : SimpleGraph (Fin n) | IsComponentOf G' S} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
  classical
  rw [numComponentsOfSize_eq_card_powersetCard_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : IsComponentOf G S
  · simp only [hS, ↓reduceIte, Set.indicator_of_mem, Set.mem_ofPred_eq, Pi.one_apply, Nat.cast_one]
  · simp only [hS, ↓reduceIte, Set.indicator_of_notMem, Set.mem_ofPred_eq, Nat.cast_zero,
      not_false_eq_true]

/-- Exact first moment of $N_j$ in $G(n, p)$:
$\mathbb{E}[N_j] = \binom{n}{j} \cdot \mathrm{connProb}(j, p) \cdot (1 - p)^{j(n - j)}$. -/
theorem integral_numComponentsOfSize_eq (n j : ℕ) (p : unitInterval) :
    ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) p =
      (n.choose j : ℝ) * connProb j p * (1 - (p : ℝ)) ^ (j * (n - j)) := by
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard j
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (numComponentsOfSize G j : ℝ)) =
      fun G ↦ ∑ S ∈ K,
        ({G' : SimpleGraph (Fin n) | IsComponentOf G' S} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
    funext fun G ↦ numComponentsOfSize_eq_sum_indicator G
  rw [hfun, integral_sum_indicator_one (erdosRenyiMeasure (Fin n) p) K _
    fun _ _ ↦ measurableSet_simpleGraph _]
  have hterm : ∀ S ∈ K,
      (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | IsComponentOf G S} =
        connProb j p * (1 - (p : ℝ)) ^ (j * (n - j)) := fun S hS ↦
    erdosRenyiMeasure_real_isComponentOf n p (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  simp [K, Finset.card_powersetCard]

/-- **Equation (3) (`eqn:N_j_bound`, `main.tex:603`)**: for `1 ≤ j`,
$\mathbb{E}[N_j] \le \binom{n}{j} j^{j - 2} p^{j - 1} (1 - p)^{j(n - j)}$. -/
theorem integral_numComponentsOfSize_le (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (p : unitInterval) :
    ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) p ≤
      (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) *
        (1 - (p : ℝ)) ^ (j * (n - j)) := by
  rw [integral_numComponentsOfSize_eq]
  have h1p : 0 ≤ (1 - (p : ℝ)) ^ (j * (n - j)) := pow_nonneg (sub_nonneg.mpr p.2.2) _
  have hch : 0 ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (connProb_le_cayley hj p) hch) h1p
  linarith [show (n.choose j : ℝ) * ((j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1)) *
      (1 - (p : ℝ)) ^ (j * (n - j)) =
      (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) *
        (1 - (p : ℝ)) ^ (j * (n - j)) by ring]

/-- Matching tree lower bound on $\mathbb{E}[N_j]$ for `1 ≤ j`. -/
theorem le_integral_numComponentsOfSize (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (p : unitInterval) :
    (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) *
        (1 - (p : ℝ)) ^ (j.choose 2 - (j - 1) + j * (n - j)) ≤
      ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) p := by
  rw [integral_numComponentsOfSize_eq, pow_add]
  have h1p : 0 ≤ (1 - (p : ℝ)) ^ (j * (n - j)) := pow_nonneg (sub_nonneg.mpr p.2.2) _
  have hch : 0 ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_connProb_tree hj p) hch) h1p
  linarith [show (n.choose j : ℝ) *
      ((j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) * (1 - (p : ℝ)) ^ (j.choose 2 - (j - 1))) *
      (1 - (p : ℝ)) ^ (j * (n - j)) =
      (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) * (p : ℝ) ^ (j - 1) *
        ((1 - (p : ℝ)) ^ (j.choose 2 - (j - 1)) * (1 - (p : ℝ)) ^ (j * (n - j))) by ring]

/-- **Second-moment upper bound for $N_k$**: whenever $p < 1$,
$\mathbb{E}[N_k^2] \le \mathbb{E}[N_k] + (1 - p)^{-k^2} (\mathbb{E}[N_k])^2$. -/
theorem integral_sq_numComponentsOfSize_le (n k : ℕ) {p : unitInterval} (hp : (p : ℝ) < 1) :
    ∫ G, (numComponentsOfSize G k : ℝ) ^ 2 ∂erdosRenyiMeasure (Fin n) p ≤
      (∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) p) +
        (1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) *
          (∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) p) ^ 2 := by
  classical
  let μ := erdosRenyiMeasure (Fin n) p
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let A : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun S ↦ {G | IsComponentOf G S}
  have hsq : (fun G : SimpleGraph (Fin n) ↦ (numComponentsOfSize G k : ℝ) ^ 2) =
      fun G ↦ (∑ S ∈ K, (A S).indicator (1 : SimpleGraph (Fin n) → ℝ) G) ^ 2 :=
    funext fun G ↦ by rw [numComponentsOfSize_eq_sum_indicator G]
  have h1 : (fun G : SimpleGraph (Fin n) ↦ (numComponentsOfSize G k : ℝ)) =
      fun G ↦ ∑ S ∈ K, (A S).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
    funext fun G ↦ numComponentsOfSize_eq_sum_indicator G
  change ∫ G, (numComponentsOfSize G k : ℝ) ^ 2 ∂μ ≤ _
  rw [hsq, integral_sq_sum_indicator_one μ K A fun _ _ ↦ measurableSet_simpleGraph _]
  have hE1 : ∫ G, (numComponentsOfSize G k : ℝ) ∂μ = ∑ S ∈ K, μ.real (A S) := by
    rw [h1, integral_sum_indicator_one μ K A fun _ _ ↦ measurableSet_simpleGraph _]
  rw [hE1]
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have hoff : ∀ S ∈ K, ∀ T ∈ K.erase S,
      μ.real (A S ∩ A T) ≤ (1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) * (μ.real (A S) * μ.real (A T)) := by
    intro S hS T hT
    have hne : S ≠ T := (Finset.mem_erase.mp hT).1.symm
    have hTK : T ∈ K := (Finset.mem_erase.mp hT).2
    by_cases hdisj : Disjoint S T
    · have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hTc : T.card = k := (Finset.mem_powersetCard.mp hTK).2
      have h2k : 2 * k ≤ n := by
        have hu : (S ∪ T).card ≤ n := by
          simpa using Finset.card_le_univ (S ∪ T)
        rw [Finset.card_union_of_disjoint hdisj, hSc, hTc] at hu
        omega
      have hk2_le : k ^ 2 ≤ 2 * k * (n - k) := by
        have hkn : k ≤ n - k := by omega
        calc k ^ 2 = k * k := sq k
          _ ≤ 2 * k * k := Nat.mul_le_mul_right k (by omega)
          _ ≤ 2 * k * (n - k) := Nat.mul_le_mul_left (2 * k) hkn
      have hpow :
          (1 - (p : ℝ)) ^ (2 * k * (n - k) - k ^ 2) =
            (1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) *
              ((1 - (p : ℝ)) ^ (k * (n - k)) * (1 - (p : ℝ)) ^ (k * (n - k))) := by
        rw [← pow_add, show k * (n - k) + k * (n - k) = 2 * k * (n - k) by ring,
          zpow_neg, show (k : ℤ) ^ 2 = ((k ^ 2 : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, inv_mul_eq_div, eq_div_iff (pow_ne_zero _ h1p_pos.ne'),
          ← pow_add, Nat.sub_add_cancel hk2_le]
      have hL := erdosRenyiMeasure_real_isComponentOf_inter n p hSc hTc hdisj
      have hRS := erdosRenyiMeasure_real_isComponentOf n p hSc
      have hRT := erdosRenyiMeasure_real_isComponentOf n p hTc
      change μ.real (A S ∩ A T) ≤ _
      have hEq : A S ∩ A T = {G : SimpleGraph (Fin n) | IsComponentOf G S ∧ IsComponentOf G T} :=
        rfl
      rw [hEq, hL, hRS, hRT, hpow]
      exact le_of_eq (by ring)
    · have hempty : A S ∩ A T = ∅ := by
        ext G
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, A]
        rintro ⟨hGS, hGT⟩
        exact hdisj (isComponentOf_disjoint_of_ne hGS hGT hne)
      rw [hempty, measureReal_empty]
      exact mul_nonneg (zpow_nonneg h1p_pos.le _) (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have hsplit :
      ∑ S ∈ K, ∑ T ∈ K, μ.real (A S ∩ A T) =
        (∑ S ∈ K, μ.real (A S)) + ∑ S ∈ K, ∑ T ∈ K.erase S, μ.real (A S ∩ A T) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [← Finset.add_sum_erase K (fun T ↦ μ.real (A S ∩ A T)) hS, Set.inter_self]
  rw [hsplit]
  refine add_le_add le_rfl ?_
  calc
    ∑ S ∈ K, ∑ T ∈ K.erase S, μ.real (A S ∩ A T)
      ≤ ∑ S ∈ K, ∑ T ∈ K.erase S,
          (1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) * (μ.real (A S) * μ.real (A T)) :=
        Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun T hT ↦ hoff S hS T hT
    _ ≤ ∑ S ∈ K, ∑ T ∈ K,
          (1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) * (μ.real (A S) * μ.real (A T)) :=
        Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset S K) fun T _ _ ↦
            mul_nonneg (zpow_nonneg h1p_pos.le _)
              (mul_nonneg measureReal_nonneg measureReal_nonneg)
    _ = (1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) * (∑ S ∈ K, μ.real (A S)) ^ 2 := by
        simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]

/-- **Chebyshev / second-moment zero-tail bound for $N_k$**: when $p < 1$ and $\mathbb{E}[N_k] > 0$,
$\mathbb{P}(N_k = 0) \le (\mathbb{E}[N_k])^{-1} + ((1 - p)^{-k^2} - 1)$. -/
theorem erdosRenyiMeasure_real_numComponentsOfSize_eq_zero_le (n k : ℕ) {p : unitInterval}
    (hp : (p : ℝ) < 1)
    (hpos : 0 < ∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) p) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | numComponentsOfSize G k = 0} ≤
      (∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) p)⁻¹ +
        ((1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) - 1) := by
  let μ := erdosRenyiMeasure (Fin n) p
  let X : SimpleGraph (Fin n) → ℝ := fun G ↦ (numComponentsOfSize G k : ℝ)
  have hX_Lp : MemLp X 2 μ := by
    let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
    have hfun : X = fun G ↦ ∑ S ∈ K,
        ({G' : SimpleGraph (Fin n) | IsComponentOf G' S} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
      funext fun G ↦ numComponentsOfSize_eq_sum_indicator G
    rw [hfun]
    exact memLp_finsetSum K fun S _ ↦
      (memLp_const (μ := μ) (p := 2) (1 : ℝ)).indicator
        (measurableSet_simpleGraph _).nullMeasurableSet
  have hX_nn : 0 ≤ᵐ[μ] X := Eventually.of_forall fun G ↦ Nat.cast_nonneg _
  have hset : {G : SimpleGraph (Fin n) | numComponentsOfSize G k = 0} = {G | X G = 0} := by
    ext G; simp [X]
  rw [hset]
  have hcheb := measureReal_eq_zero_le_variance_div_sq hX_Lp hX_nn hpos
  rw [variance_eq_sub hX_Lp] at hcheb
  change μ.real {G | X G = 0} ≤ ((∫ G, X G ^ 2 ∂μ) - (∫ G, X G ∂μ) ^ 2) / (∫ G, X G ∂μ) ^ 2
    at hcheb
  have h2 := integral_sq_numComponentsOfSize_le n k hp
  change ∫ G, X G ^ 2 ∂μ ≤ (∫ G, X G ∂μ) + (1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) * (∫ G, X G ∂μ) ^ 2
    at h2
  have hE_ne : ∫ G, X G ∂μ ≠ 0 := hpos.ne'
  calc
    μ.real {G | X G = 0}
      ≤ ((∫ G, X G ^ 2 ∂μ) - (∫ G, X G ∂μ) ^ 2) / (∫ G, X G ∂μ) ^ 2 := hcheb
    _ ≤ (((∫ G, X G ∂μ) + (1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) * (∫ G, X G ∂μ) ^ 2) -
          (∫ G, X G ∂μ) ^ 2) / (∫ G, X G ∂μ) ^ 2 := by
        gcongr
    _ = (∫ G, X G ∂μ)⁻¹ + ((1 - (p : ℝ)) ^ (-(k ^ 2 : ℤ)) - 1) := by
        field_simp [hE_ne]
        ring

end ComponentMoments

end Papers.arxiv_2310_00350
