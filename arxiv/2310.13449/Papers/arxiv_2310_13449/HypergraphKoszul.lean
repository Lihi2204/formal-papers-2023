module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v1), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_13449.Defs
public import Papers.arxiv_2310_13449.HypergraphDifferential
public import Papers.arxiv_2310_13449.KoszulComplex

/-!
# Hypergraph Admissibility and Koszul Complexes

Formalization of Section 3 (`\label{s3}`, lines 601–731) of Shiquan Ren, *Differential Calculus on
Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology*
(`arXiv:2310.13449v1`), covering $\mathcal{H}$-admissible vertex operators,
hypergraph Koszul complexes, simplicial/independence specializations, functoriality, repairs,
and counterexamples under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section
open CategoryTheory CliffordAlgebra
open scoped BigOperators Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Hypergraph-Admissible Vertices (Definition 2) -/

section Admissibility
universe u v
section Defs
variable {V : Type u} [LinearOrder V]

/-- A vertex `v : V` has $\mathcal{H}$-admissible partial derivative $\frac{\partial}{\partial v}$
over `R` if `hyperedgePartialDeriv v n` preserves $R_*(\mathcal{H})$. -/
def IsLowerHyperedgeAdmissible (H : Hypergraph V) (R : Type v) [CommRing R] (v : V) : Prop :=
  ∀ n : ℕ, Set.MapsTo (hyperedgePartialDeriv (R := R) v n)
    (hyperedgeSubmodule H R (n + 1)) (hyperedgeSubmodule H R n)
/-- Definitional formula for `IsLowerHyperedgeAdmissible`. -/
theorem isLowerHyperedgeAdmissible_def (H : Hypergraph V) (R : Type v) [CommRing R] (v : V) :
    IsLowerHyperedgeAdmissible H R v ↔ ∀ n : ℕ, Set.MapsTo (hyperedgePartialDeriv (R := R) v n)
      (hyperedgeSubmodule H R (n + 1)) (hyperedgeSubmodule H R n) := by rfl
/-- A vertex `v : V` has $\mathcal{H}$-admissible partial differentiation $dv$ over `R` if
`hyperedgePartialDiff v n` preserves $R_*(\mathcal{H})$. -/
def IsUpperHyperedgeAdmissible (H : Hypergraph V) (R : Type v) [CommRing R] (v : V) : Prop :=
  ∀ n : ℕ, Set.MapsTo (hyperedgePartialDiff (R := R) v n)
    (hyperedgeSubmodule H R n) (hyperedgeSubmodule H R (n + 1))
/-- Definitional formula for `IsUpperHyperedgeAdmissible`. -/
theorem isUpperHyperedgeAdmissible_def (H : Hypergraph V) (R : Type v) [CommRing R] (v : V) :
    IsUpperHyperedgeAdmissible H R v ↔ ∀ n : ℕ, Set.MapsTo (hyperedgePartialDiff (R := R) v n)
      (hyperedgeSubmodule H R n) (hyperedgeSubmodule H R (n + 1)) := by rfl
/-- Set $V_\mathcal{H}$ of vertices with $\mathcal{H}$-admissible partial derivative over `R`. -/
def lowerAdmissibleVertices (H : Hypergraph V) (R : Type v) [CommRing R] : Set V :=
  {v : V | IsLowerHyperedgeAdmissible H R v}
/-- Definitional formula for `lowerAdmissibleVertices`. -/
theorem lowerAdmissibleVertices_def (H : Hypergraph V) (R : Type v) [CommRing R] :
    lowerAdmissibleVertices H R = {v : V | IsLowerHyperedgeAdmissible H R v} := by rfl
/-- Set $V^\mathcal{H}$ of vertices with $\mathcal{H}$-admissible partial differentiation over `R`.
-/
def upperAdmissibleVertices (H : Hypergraph V) (R : Type v) [CommRing R] : Set V :=
  {v : V | IsUpperHyperedgeAdmissible H R v}
/-- Definitional formula for `upperAdmissibleVertices`. -/
theorem upperAdmissibleVertices_def (H : Hypergraph V) (R : Type v) [CommRing R] :
    upperAdmissibleVertices H R = {v : V | IsUpperHyperedgeAdmissible H R v} := by rfl

private lemma mapsTo_supported_single {α β S : Type*} [Semiring S] {s : Set α} {t : Set β}
    (f : (α →₀ S) →ₗ[S] (β →₀ S))
    (hf : ∀ a ∈ s, f (Finsupp.single a 1) ∈ Finsupp.supported S S t) :
    Set.MapsTo f (Finsupp.supported S S s) (Finsupp.supported S S t) := fun _ hx ↦ by
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨a, ha, rfl⟩; exact hf a ha
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
end Defs

section Properties
variable {V : Type u} [LinearOrder V] {R : Type v} [CommRing R]

@[simp] theorem mem_lowerAdmissibleVertices {H : Hypergraph V} {v : V} :
    v ∈ lowerAdmissibleVertices H R ↔ IsLowerHyperedgeAdmissible H R v := by rfl
@[simp] theorem mem_upperAdmissibleVertices {H : Hypergraph V} {v : V} :
    v ∈ upperAdmissibleVertices H R ↔ IsUpperHyperedgeAdmissible H R v := by rfl

private lemma neg_one_pow_ne_zero_of_nontrivial [Nontrivial R] (k : ℕ) : (-1 : R) ^ k ≠ 0 :=
  fun h ↦ one_ne_zero (α := R) <| by
    calc (1 : R) = ((-1 : R) ^ k) * ((-1 : R) ^ k) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
      _ = 0 := by rw [h, zero_mul]

/-- Erasing `v` from finite hyperedges containing `v` implies lower $\mathcal{H}$-admissibility. -/
theorem isLowerHyperedgeAdmissible_of_erase_mem {H : Hypergraph V} {v : V}
    (h : ∀ σ ∈ finEdges H, v ∈ σ → (σ.erase v).Nonempty → σ.erase v ∈ finEdges H) :
    IsLowerHyperedgeAdmissible H R v := fun n ↦ by
  rw [hyperedgeSubmodule_def, hyperedgeSubmodule_def]
  refine mapsTo_supported_single _ fun e he ↦ ?_
  rw [hyperedgePartialDeriv_single]; split_ifs with hv
  · refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 ?_)
    change (eraseCompleteEdge e hv).1 ∈ finEdges H
    have hne := (val_eraseCompleteEdge e hv) ▸ (eraseCompleteEdge e hv).nonempty
    rw [val_eraseCompleteEdge]; exact h e.1 he hv hne
  · exact zero_mem _

/-- Inserting `v` into finite hyperedges missing `v` implies upper $\mathcal{H}$-admissibility. -/
theorem isUpperHyperedgeAdmissible_of_insert_mem {H : Hypergraph V} {v : V}
    (h : ∀ σ ∈ finEdges H, v ∉ σ → insert v σ ∈ finEdges H) :
    IsUpperHyperedgeAdmissible H R v := fun n ↦ by
  rw [hyperedgeSubmodule_def, hyperedgeSubmodule_def]
  refine mapsTo_supported_single _ fun e he ↦ ?_
  rw [hyperedgePartialDiff_single]; split_ifs with hv
  · exact zero_mem _
  · refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 ?_)
    change (insertCompleteEdge e hv).1 ∈ finEdges H
    rw [val_insertCompleteEdge]; exact h e.1 he hv

/-- Combinatorial characterization of $V_\mathcal{H}$ over a nontrivial commutative ring `R`. -/
theorem mem_lowerAdmissibleVertices_iff [Nontrivial R] {H : Hypergraph V} {v : V} :
    v ∈ lowerAdmissibleVertices H R ↔
      ∀ σ ∈ finEdges H, v ∈ σ → (σ.erase v).Nonempty → σ.erase v ∈ finEdges H := by
  classical
  refine ⟨fun hmaps σ hσ hv hne ↦ ?_, isLowerHyperedgeAdmissible_of_erase_mem⟩
  have hcard : 1 ≤ (σ.erase v).card := Finset.one_le_card.mpr hne
  let n : ℕ := (σ.erase v).card - 1
  have hσcard : σ.card = (n + 1) + 1 := by have := Finset.card_erase_add_one hv; omega
  let e : EdgeOfDim (completeFinsetHypergraph V) (n + 1) :=
    ⟨σ, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr hσ.1, hσcard⟩
  have hmem := hmaps n (by rw [hyperedgeSubmodule_def]
                           exact Finsupp.single_mem_supported R 1 (show e.1 ∈ finEdges H from hσ))
  rw [hyperedgePartialDeriv_single, dite_eq_left_of_eq_true (eq_true hv), SetLike.mem_coe,
    mem_hyperedgeSubmodule_iff] at hmem
  have hin : (eraseCompleteEdge e hv).1 ∈ finEdges H := hmem <| Finset.mem_coe.mpr <| by
    rw [Finsupp.mem_support_iff, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
    exact neg_one_pow_ne_zero_of_nontrivial _
  rwa [val_eraseCompleteEdge] at hin

/-- Combinatorial characterization of $V^\mathcal{H}$ over a nontrivial commutative ring `R`. -/
theorem mem_upperAdmissibleVertices_iff [Nontrivial R] {H : Hypergraph V} {v : V} :
    v ∈ upperAdmissibleVertices H R ↔
      ∀ σ ∈ finEdges H, v ∉ σ → insert v σ ∈ finEdges H := by
  classical
  refine ⟨fun hmaps σ hσ hv ↦ ?_, isUpperHyperedgeAdmissible_of_insert_mem⟩
  have hcard : 1 ≤ σ.card := Finset.one_le_card.mpr hσ.1
  let n : ℕ := σ.card - 1
  let e : EdgeOfDim (completeFinsetHypergraph V) n :=
    ⟨σ, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr hσ.1, by omega⟩
  have hmem := hmaps n (by rw [hyperedgeSubmodule_def]
                           exact Finsupp.single_mem_supported R 1 (show e.1 ∈ finEdges H from hσ))
  rw [hyperedgePartialDiff_single, dite_eq_right_of_eq_false (eq_false hv), SetLike.mem_coe,
    mem_hyperedgeSubmodule_iff] at hmem
  have hin : (insertCompleteEdge e hv).1 ∈ finEdges H := hmem <| Finset.mem_coe.mpr <| by
    rw [Finsupp.mem_support_iff, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
    exact neg_one_pow_ne_zero_of_nontrivial _
  rwa [val_insertCompleteEdge] at hin

/-- Every vertex is lower-admissible on a simplicial hypergraph. -/
theorem IsSimplicialHypergraph.lowerAdmissibleVertices_eq_univ {H : Hypergraph V}
    (hH : IsSimplicialHypergraph H) : lowerAdmissibleVertices H R = Set.univ :=
  Set.eq_univ_of_forall fun v n ↦ hH.mapsTo_hyperedgePartialDeriv v n
@[simp] theorem lowerAdmissibleVertices_simplicialToHypergraph
    (K : PreAbstractSimplicialComplex V) :
    lowerAdmissibleVertices (simplicialToHypergraph K) R = Set.univ :=
  (isSimplicialHypergraph_simplicialToHypergraph K).lowerAdmissibleVertices_eq_univ
/-- Every vertex is upper-admissible on an independence hypergraph. -/
theorem IsIndependenceHypergraph.upperAdmissibleVertices_eq_univ {H : Hypergraph V}
    (hH : IsIndependenceHypergraph H) : upperAdmissibleVertices H R = Set.univ :=
  Set.eq_univ_of_forall fun v n ↦ hH.mapsTo_hyperedgePartialDiff v n
@[simp] theorem upperAdmissibleVertices_toHypergraph (L : IndependenceHypergraph V) :
    upperAdmissibleVertices L.toHypergraph R = Set.univ :=
  (isIndependenceHypergraph_toHypergraph L).upperAdmissibleVertices_eq_univ
@[simp] theorem lowerAdmissibleVertices_completeFinsetHypergraph :
    lowerAdmissibleVertices (completeFinsetHypergraph V) R = Set.univ :=
  IsSimplicialHypergraph.lowerAdmissibleVertices_eq_univ
    ⟨isFinsetHypergraph_completeFinsetHypergraph V,
      fun _ _ _ hτ _ ↦ ⟨hτ, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr hτ⟩⟩
@[simp] theorem upperAdmissibleVertices_completeFinsetHypergraph :
    upperAdmissibleVertices (completeFinsetHypergraph V) R = Set.univ :=
  IsIndependenceHypergraph.upperAdmissibleVertices_eq_univ
    ⟨isFinsetHypergraph_completeFinsetHypergraph V, fun _ _ hσ hστ ↦
      ⟨hσ.1.mono hστ, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr (hσ.1.mono hστ)⟩⟩
/-- Over a nontrivial ring `R`, a finset hypergraph satisfies $V_\mathcal{H} = V$ iff simplicial
(`\label{le-3.1ccv}`(1)). -/
theorem lowerAdmissibleVertices_eq_univ_iff [Nontrivial R] {H : Hypergraph V}
    (hH : IsFinsetHypergraph H) :
    lowerAdmissibleVertices H R = Set.univ ↔ IsSimplicialHypergraph H := by
  rw [Set.eq_univ_iff_forall, isSimplicialHypergraph_iff_mapsTo_hyperedgePartialDeriv (R := R) hH]
  rfl
/-- Over a nontrivial ring `R`, a finset hypergraph satisfies $V^\mathcal{H} = V$ iff independence
(`\label{le-3.1ccv}`(2)). -/
theorem upperAdmissibleVertices_eq_univ_iff [Nontrivial R] {H : Hypergraph V}
    (hH : IsFinsetHypergraph H) :
    upperAdmissibleVertices H R = Set.univ ↔ IsIndependenceHypergraph H := by
  rw [Set.eq_univ_iff_forall, isIndependenceHypergraph_iff_mapsTo_hyperedgePartialDiff (R := R) hH]
  rfl
end Properties

/-- Over nontrivial commutative rings, $V_\mathcal{H}$ is independent of the ring. -/
theorem lowerAdmissibleVertices_eq_of_nontrivial {V : Type u} [LinearOrder V] (H : Hypergraph V)
    (R S : Type*) [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S] :
    lowerAdmissibleVertices H R = lowerAdmissibleVertices H S := by
  ext v; rw [mem_lowerAdmissibleVertices_iff, mem_lowerAdmissibleVertices_iff]
/-- Over nontrivial commutative rings, $V^\mathcal{H}$ is independent of the ring. -/
theorem upperAdmissibleVertices_eq_of_nontrivial {V : Type u} [LinearOrder V] (H : Hypergraph V)
    (R S : Type*) [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S] :
    upperAdmissibleVertices H R = upperAdmissibleVertices H S := by
  ext v; rw [mem_upperAdmissibleVertices_iff, mem_upperAdmissibleVertices_iff]
end Admissibility

/-! ### 2. Hypergraph Koszul Complexes and Theorem 3.2 (Main Result I) -/

section HypergraphKoszulComplexes
universe u v
variable {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]

/-- Lower Koszul chain complex $K_*(\mathcal{H}, w; R)$ (`\label{th-3.2ccv}`(1)). -/
@[expose] def hypergraphLowerKoszulComplex (H : Hypergraph V)
    (w : lowerAdmissibleVertices H R → R) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  vertexKoszulComplex w
/-- $\mathbb{Z}$-graded lower Koszul chain complex of `H` with respect to `w`. -/
@[expose] def hypergraphLowerKoszulComplexInt (H : Hypergraph V)
    (w : lowerAdmissibleVertices H R → R) : ChainComplex (ModuleCat.{max u v} R) ℤ :=
  vertexKoszulComplexInt w
/-- Upper Koszul chain complex $K^*(\mathcal{H}, w; R)$ (`\label{th-3.2ccv}`(2)). -/
@[expose] def hypergraphUpperKoszulComplex (H : Hypergraph V)
    (w : upperAdmissibleVertices H R → R) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  vertexKoszulComplex w
/-- $\mathbb{Z}$-graded upper Koszul chain complex of `H` with respect to `w`. -/
@[expose] def hypergraphUpperKoszulComplexInt (H : Hypergraph V)
    (w : upperAdmissibleVertices H R → R) : ChainComplex (ModuleCat.{max u v} R) ℤ :=
  vertexKoszulComplexInt w
/-- Convenience form of $K_*(\mathcal{H}, w; R)$ restricting an ambient weight `w : V → R`. -/
@[expose] def hypergraphLowerKoszulComplexOfWeight (H : Hypergraph V) (w : V → R) :
    ChainComplex (ModuleCat.{max u v} R) ℕ := hypergraphLowerKoszulComplex H fun v ↦ w v.1
/-- Convenience form of $K^*(\mathcal{H}, w; R)$ restricting an ambient weight `w : V → R`. -/
@[expose] def hypergraphUpperKoszulComplexOfWeight (H : Hypergraph V) (w : V → R) :
    ChainComplex (ModuleCat.{max u v} R) ℕ := hypergraphUpperKoszulComplex H fun v ↦ w v.1
/-- Underlying additive-group chain complex of $K_*(\mathcal{H}, w; R)$ for `w : V → R`. -/
@[expose] def hypergraphLowerKoszulAddComplexOfWeight (H : Hypergraph V) (w : V → R) :
    ChainComplex AddCommGrpCat.{max u v} ℕ :=
  vertexKoszulAddComplex fun v : lowerAdmissibleVertices H R ↦ w v.1
/-- Underlying additive-group chain complex of $K^*(\mathcal{H}, w; R)$ for `w : V → R`. -/
@[expose] def hypergraphUpperKoszulAddComplexOfWeight (H : Hypergraph V) (w : V → R) :
    ChainComplex AddCommGrpCat.{max u v} ℕ :=
  vertexKoszulAddComplex fun v : upperAdmissibleVertices H R ↦ w v.1
/-- Bijection between `lowerAdmissibleVertices H R` and `s` when they are equal. -/
@[expose] def lowerAdmissibleEquivOfEq {H : Hypergraph V} {s : Set V}
    (hs : lowerAdmissibleVertices H R = s) : lowerAdmissibleVertices H R ≃ s :=
  ⟨fun x ↦ ⟨x.1, hs ▸ x.2⟩, fun y ↦ ⟨y.1, hs.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Bijection between `upperAdmissibleVertices H R` and `s` when they are equal. -/
@[expose] def upperAdmissibleEquivOfEq {H : Hypergraph V} {s : Set V}
    (hs : upperAdmissibleVertices H R = s) : upperAdmissibleVertices H R ≃ s :=
  ⟨fun x ↦ ⟨x.1, hs ▸ x.2⟩, fun y ↦ ⟨y.1, hs.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Bijection between `lowerAdmissibleVertices H R` and `V` when $V_\mathcal{H} = V$. -/
@[expose] def lowerAdmissibleEquivUniv {H : Hypergraph V}
    (h : lowerAdmissibleVertices H R = Set.univ) : lowerAdmissibleVertices H R ≃ V :=
  ⟨Subtype.val, fun v ↦ ⟨v, h.symm ▸ Set.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Bijection between `upperAdmissibleVertices H R` and `V` when $V^\mathcal{H} = V$. -/
@[expose] def upperAdmissibleEquivUniv {H : Hypergraph V}
    (h : upperAdmissibleVertices H R = Set.univ) : upperAdmissibleVertices H R ≃ V :=
  ⟨Subtype.val, fun v ↦ ⟨v, h.symm ▸ Set.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Canonical chain isomorphism identifying $K_*(\mathcal{H}, w; R)$ when $V_\mathcal{H} = s$. -/
def hypergraphLowerKoszulChainIsoOfEq {H : Hypergraph V} {s : Set V}
    (hs : lowerAdmissibleVertices H R = s) (w : V → R) :
    hypergraphLowerKoszulComplexOfWeight H w ≅ vertexKoszulComplex fun y : s ↦ w y.1 :=
  vertexKoszulChainIso (lowerAdmissibleEquivOfEq hs) fun _ ↦ rfl
/-- Canonical chain isomorphism identifying $K^*(\mathcal{H}, w; R)$ when $V^\mathcal{H} = s$. -/
def hypergraphUpperKoszulChainIsoOfEq {H : Hypergraph V} {s : Set V}
    (hs : upperAdmissibleVertices H R = s) (w : V → R) :
    hypergraphUpperKoszulComplexOfWeight H w ≅ vertexKoszulComplex fun y : s ↦ w y.1 :=
  vertexKoszulChainIso (upperAdmissibleEquivOfEq hs) fun _ ↦ rfl
/-- Canonical chain isomorphism `K_*(H, w; R) ≅ vertexKoszulComplex w` when $V_\mathcal{H} = V$. -/
def hypergraphLowerKoszulChainIsoUniv {H : Hypergraph V}
    (h : lowerAdmissibleVertices H R = Set.univ) (w : V → R) :
    hypergraphLowerKoszulComplexOfWeight H w ≅ vertexKoszulComplex w :=
  vertexKoszulChainIso (lowerAdmissibleEquivUniv h) fun _ ↦ rfl
/-- Canonical chain isomorphism `K^*(H, w; R) ≅ vertexKoszulComplex w` when $V^\mathcal{H} = V$. -/
def hypergraphUpperKoszulChainIsoUniv {H : Hypergraph V}
    (h : upperAdmissibleVertices H R = Set.univ) (w : V → R) :
    hypergraphUpperKoszulComplexOfWeight H w ≅ vertexKoszulComplex w :=
  vertexKoszulChainIso (upperAdmissibleEquivUniv h) fun _ ↦ rfl
/-- Sharp exactness characterization for Theorem 3.2(1) (`Ideal.span (Set.range w) = ⊤`). -/
theorem hypergraphLowerKoszulComplex_exact_and_surjective_iff_span_eq_top (H : Hypergraph V)
    (w : lowerAdmissibleVertices H R → R) :
    ((∀ k : ℕ, (hypergraphLowerKoszulComplex H w).ExactAt (k + 1)) ∧
        Function.Surjective (koszulWeightDiff w 0)) ↔ Ideal.span (Set.range w) = ⊤ :=
  vertexKoszulComplex_exact_and_surjective_iff_span_eq_top w
/-- Integer-graded sharp exactness characterization for Theorem 3.2(1). -/
theorem forall_hypergraphLowerKoszulComplexInt_exactAt_iff_span_eq_top (H : Hypergraph V)
    (w : lowerAdmissibleVertices H R → R) :
    (∀ n : ℤ, (hypergraphLowerKoszulComplexInt H w).ExactAt n) ↔ Ideal.span (Set.range w) = ⊤ :=
  forall_vertexKoszulComplexInt_exactAt_iff_span_eq_top w
/-- Sharp exactness characterization for Theorem 3.2(2) (`Ideal.span (Set.range w) = ⊤`). -/
theorem hypergraphUpperKoszulComplex_exact_and_surjective_iff_span_eq_top (H : Hypergraph V)
    (w : upperAdmissibleVertices H R → R) :
    ((∀ k : ℕ, (hypergraphUpperKoszulComplex H w).ExactAt (k + 1)) ∧
        Function.Surjective (koszulWeightDiff w 0)) ↔ Ideal.span (Set.range w) = ⊤ :=
  vertexKoszulComplex_exact_and_surjective_iff_span_eq_top w
/-- Integer-graded sharp exactness characterization for Theorem 3.2(2). -/
theorem forall_hypergraphUpperKoszulComplexInt_exactAt_iff_span_eq_top (H : Hypergraph V)
    (w : upperAdmissibleVertices H R → R) :
    (∀ n : ℤ, (hypergraphUpperKoszulComplexInt H w).ExactAt n) ↔ Ideal.span (Set.range w) = ⊤ :=
  forall_vertexKoszulComplexInt_exactAt_iff_span_eq_top w

/-- Sharp exactness characterization for `hypergraphLowerKoszulComplexOfWeight`. -/
theorem hypergraphLowerKoszulComplexOfWeight_exact_and_surjective_iff_span_eq_top
    (H : Hypergraph V) (w : V → R) :
    ((∀ k : ℕ, (hypergraphLowerKoszulComplexOfWeight H w).ExactAt (k + 1)) ∧
        Function.Surjective (koszulWeightDiff (fun v : lowerAdmissibleVertices H R ↦ w v.1) 0)) ↔
      Ideal.span (w '' lowerAdmissibleVertices H R) = ⊤ := by
  have hEq : (Set.range fun v : lowerAdmissibleVertices H R ↦ w v.1) =
      w '' lowerAdmissibleVertices H R := by ext r; simp
  rw [hypergraphLowerKoszulComplexOfWeight,
    hypergraphLowerKoszulComplex_exact_and_surjective_iff_span_eq_top, hEq]
/-- Sharp exactness characterization for `hypergraphUpperKoszulComplexOfWeight`. -/
theorem hypergraphUpperKoszulComplexOfWeight_exact_and_surjective_iff_span_eq_top
    (H : Hypergraph V) (w : V → R) :
    ((∀ k : ℕ, (hypergraphUpperKoszulComplexOfWeight H w).ExactAt (k + 1)) ∧
        Function.Surjective (koszulWeightDiff (fun v : upperAdmissibleVertices H R ↦ w v.1) 0)) ↔
      Ideal.span (w '' upperAdmissibleVertices H R) = ⊤ := by
  have hEq : (Set.range fun v : upperAdmissibleVertices H R ↦ w v.1) =
      w '' upperAdmissibleVertices H R := by ext r; simp
  rw [hypergraphUpperKoszulComplexOfWeight,
    hypergraphUpperKoszulComplex_exact_and_surjective_iff_span_eq_top, hEq]

/-- Repaired Theorem 3.2(1) for unit weights on nonempty $V_\mathcal{H}$. -/
theorem hypergraphLowerKoszulComplex_exact_of_forall_isUnit {H : Hypergraph V}
    (hne : (lowerAdmissibleVertices H R).Nonempty) {w : lowerAdmissibleVertices H R → R}
    (hw : ∀ v, IsUnit (w v)) :
    (∀ k : ℕ, (hypergraphLowerKoszulComplex H w).ExactAt (k + 1)) ∧
      Function.Surjective (koszulWeightDiff w 0) :=
  @vertexKoszulComplex_exact_of_forall_isUnit _ _ _ hne.to_subtype _ hw
/-- Repaired Theorem 3.2(2) for unit weights on nonempty $V^\mathcal{H}$. -/
theorem hypergraphUpperKoszulComplex_exact_of_forall_isUnit {H : Hypergraph V}
    (hne : (upperAdmissibleVertices H R).Nonempty) {w : upperAdmissibleVertices H R → R}
    (hw : ∀ v, IsUnit (w v)) :
    (∀ k : ℕ, (hypergraphUpperKoszulComplex H w).ExactAt (k + 1)) ∧
      Function.Surjective (koszulWeightDiff w 0) :=
  @vertexKoszulComplex_exact_of_forall_isUnit _ _ _ hne.to_subtype _ hw
/-- Repaired Theorem 3.2(1) over a field `K` on nonempty $V_\mathcal{H}$. -/
theorem hypergraphLowerKoszulComplex_exact_of_ne_zero {K : Type v} [Field K] {H : Hypergraph V}
    (hne : (lowerAdmissibleVertices H K).Nonempty) {w : lowerAdmissibleVertices H K → K}
    (hw : ∀ v, w v ≠ 0) :
    (∀ k : ℕ, (hypergraphLowerKoszulComplex H w).ExactAt (k + 1)) ∧
      Function.Surjective (koszulWeightDiff w 0) :=
  @vertexKoszulComplex_exact_of_ne_zero _ _ _ hne.to_subtype _ hw
/-- Repaired Theorem 3.2(2) over a field `K` on nonempty $V^\mathcal{H}$. -/
theorem hypergraphUpperKoszulComplex_exact_of_ne_zero {K : Type v} [Field K] {H : Hypergraph V}
    (hne : (upperAdmissibleVertices H K).Nonempty) {w : upperAdmissibleVertices H K → K}
    (hw : ∀ v, w v ≠ 0) :
    (∀ k : ℕ, (hypergraphUpperKoszulComplex H w).ExactAt (k + 1)) ∧
      Function.Surjective (koszulWeightDiff w 0) :=
  @vertexKoszulComplex_exact_of_ne_zero _ _ _ hne.to_subtype _ hw

end HypergraphKoszulComplexes

/-! ### 3. Corollaries 3.3 & 3.4 and Counterexamples to Theorem 3.2 & Corollaries 3.3–3.4 -/

section CorollariesAndCounterexamples
section AdmissibleEquivs
universe u v
variable {V : Type u} [LinearOrder V]

/-- Canonical bijection $V_\mathcal{K} \simeq V$ for a simplicial complex `K`. -/
@[expose] def simplicialLowerAdmissibleEquiv (K : PreAbstractSimplicialComplex V) (R : Type v)
    [CommRing R] : lowerAdmissibleVertices (simplicialToHypergraph K) R ≃ V :=
  lowerAdmissibleEquivUniv (lowerAdmissibleVertices_simplicialToHypergraph K)
@[simp] theorem simplicialLowerAdmissibleEquiv_apply (K : PreAbstractSimplicialComplex V)
    {R : Type v} [CommRing R] (v : lowerAdmissibleVertices (simplicialToHypergraph K) R) :
    simplicialLowerAdmissibleEquiv K R v = v.1 := rfl
/-- Canonical bijection $V^\mathcal{L} \simeq V$ for an independence hypergraph `L`. -/
@[expose] def independenceUpperAdmissibleEquiv (L : IndependenceHypergraph V) (R : Type v)
    [CommRing R] : upperAdmissibleVertices L.toHypergraph R ≃ V :=
  upperAdmissibleEquivUniv (upperAdmissibleVertices_toHypergraph L)
@[simp] theorem independenceUpperAdmissibleEquiv_apply (L : IndependenceHypergraph V)
    {R : Type v} [CommRing R] (v : upperAdmissibleVertices L.toHypergraph R) :
    independenceUpperAdmissibleEquiv L R v = v.1 := rfl
end AdmissibleEquivs

section SimplicialAndIndependence
universe u v
variable {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]

/-- Corollary 3.3: $K_*(\mathcal{K}, w; R) \cong \mathrm{vertexKoszulComplex}
\,w$. -/
def simplicialLowerKoszulChainIso (K : PreAbstractSimplicialComplex V) (w : V → R) :
    hypergraphLowerKoszulComplexOfWeight (simplicialToHypergraph K) w ≅ vertexKoszulComplex w :=
  hypergraphLowerKoszulChainIsoUniv (lowerAdmissibleVertices_simplicialToHypergraph K) w
/-- Corollary 3.4: $K^*(\mathcal{L}, w; R) \cong \mathrm{vertexKoszulComplex}
\,w$. -/
def independenceUpperKoszulChainIso (L : IndependenceHypergraph V) (w : V → R) :
    hypergraphUpperKoszulComplexOfWeight L.toHypergraph w ≅ vertexKoszulComplex w :=
  hypergraphUpperKoszulChainIsoUniv (upperAdmissibleVertices_toHypergraph L) w

/-- Sharp exactness characterization for Corollary 3.3. -/
theorem simplicialLowerKoszulComplex_exact_and_surjective_iff_span_eq_top
    (K : PreAbstractSimplicialComplex V) (w : V → R) :
    ((∀ k : ℕ, (hypergraphLowerKoszulComplexOfWeight (simplicialToHypergraph K) w).ExactAt (k + 1))
        ∧ Function.Surjective (koszulWeightDiff
            (fun v : lowerAdmissibleVertices (simplicialToHypergraph K) R ↦ w v.1) 0)) ↔
      Ideal.span (Set.range w) = ⊤ := by
  rw [hypergraphLowerKoszulComplexOfWeight_exact_and_surjective_iff_span_eq_top,
    lowerAdmissibleVertices_simplicialToHypergraph, Set.image_univ]
/-- Sharp exactness characterization for Corollary 3.4. -/
theorem independenceUpperKoszulComplex_exact_and_surjective_iff_span_eq_top
    (L : IndependenceHypergraph V) (w : V → R) :
    ((∀ k : ℕ, (hypergraphUpperKoszulComplexOfWeight L.toHypergraph w).ExactAt (k + 1)) ∧
        Function.Surjective
          (koszulWeightDiff (fun v : upperAdmissibleVertices L.toHypergraph R ↦ w v.1) 0)) ↔
      Ideal.span (Set.range w) = ⊤ := by
  rw [hypergraphUpperKoszulComplexOfWeight_exact_and_surjective_iff_span_eq_top,
    upperAdmissibleVertices_toHypergraph, Set.image_univ]

/-- Repaired Corollary 3.3 for unit weights on a nonempty vertex type `V`. -/
theorem simplicialLowerKoszulComplex_exact_of_forall_isUnit [Nonempty V]
    (K : PreAbstractSimplicialComplex V) {w : V → R} (hw : ∀ v, IsUnit (w v)) :
    (∀ k : ℕ, (hypergraphLowerKoszulComplexOfWeight (simplicialToHypergraph K) w).ExactAt (k + 1))
      ∧ Function.Surjective (koszulWeightDiff
          (fun v : lowerAdmissibleVertices (simplicialToHypergraph K) R ↦ w v.1) 0) :=
  hypergraphLowerKoszulComplex_exact_of_forall_isUnit (by simp [Set.univ_nonempty]) fun v ↦ hw v.1
/-- Repaired Corollary 3.3 over a field `F` on a nonempty vertex type `V`. -/
theorem simplicialLowerKoszulComplex_exact_of_ne_zero {F : Type v} [Field F] [Nonempty V]
    (K : PreAbstractSimplicialComplex V) {w : V → F} (hw : ∀ v, w v ≠ 0) :
    (∀ k : ℕ, (hypergraphLowerKoszulComplexOfWeight (simplicialToHypergraph K) w).ExactAt (k + 1))
      ∧ Function.Surjective (koszulWeightDiff
          (fun v : lowerAdmissibleVertices (simplicialToHypergraph K) F ↦ w v.1) 0) :=
  simplicialLowerKoszulComplex_exact_of_forall_isUnit K fun v ↦ (hw v).isUnit
/-- Repaired Corollary 3.4 for unit weights on a nonempty vertex type `V`. -/
theorem independenceUpperKoszulComplex_exact_of_forall_isUnit [Nonempty V]
    (L : IndependenceHypergraph V) {w : V → R} (hw : ∀ v, IsUnit (w v)) :
    (∀ k : ℕ, (hypergraphUpperKoszulComplexOfWeight L.toHypergraph w).ExactAt (k + 1)) ∧
      Function.Surjective
        (koszulWeightDiff (fun v : upperAdmissibleVertices L.toHypergraph R ↦ w v.1) 0) :=
  hypergraphUpperKoszulComplex_exact_of_forall_isUnit (by simp [Set.univ_nonempty]) fun v ↦ hw v.1
/-- Repaired Corollary 3.4 over a field `F` on a nonempty vertex type `V`. -/
theorem independenceUpperKoszulComplex_exact_of_ne_zero {F : Type v} [Field F] [Nonempty V]
    (L : IndependenceHypergraph V) {w : V → F} (hw : ∀ v, w v ≠ 0) :
    (∀ k : ℕ, (hypergraphUpperKoszulComplexOfWeight L.toHypergraph w).ExactAt (k + 1)) ∧
      Function.Surjective
        (koszulWeightDiff (fun v : upperAdmissibleVertices L.toHypergraph F ↦ w v.1) 0) :=
  independenceUpperKoszulComplex_exact_of_forall_isUnit L fun v ↦ (hw v).isUnit
end SimplicialAndIndependence

section Counterexamples32To34
attribute [local instance] Classical.propDecidable

/-- The $2$-uniform complete hypergraph on `Fin 3` ($V_\mathcal{H} = V^\mathcal{H} = \emptyset$). -/
def thm32EmptyAdmissibleHypergraph : Hypergraph (Fin 3) :=
  ofFinsets {σ : Finset (Fin 3) | σ.card = 2}

private lemma lowerAdmissible_thm32Empty :
    lowerAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false]; rw [mem_lowerAdmissibleVertices_iff]
  intro h; have huv : v ≠ v + 1 := by fin_cases v <;> decide
  have hmem : ({v, v + 1} : Finset (Fin 3)) ∈ finEdges thm32EmptyAdmissibleHypergraph := by
    rw [thm32EmptyAdmissibleHypergraph, finEdges_ofFinsets]; exact ⟨Finset.card_pair huv, by simp⟩
  have her : ({v, v + 1} : Finset (Fin 3)).erase v = {v + 1} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, hx⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨hx ▸ huv.symm, Or.inr hx⟩⟩
  have hbad := h {v, v + 1} hmem (Finset.mem_insert_self v _) (by rw [her]; exact ⟨v + 1, by simp⟩)
  rw [her, thm32EmptyAdmissibleHypergraph, finEdges_ofFinsets] at hbad
  exact absurd hbad.1 (by simp)

private lemma upperAdmissible_thm32Empty :
    upperAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false]; rw [mem_upperAdmissibleVertices_iff]
  intro h; have hmem : Finset.univ.erase v ∈ finEdges thm32EmptyAdmissibleHypergraph := by
    rw [thm32EmptyAdmissibleHypergraph, finEdges_ofFinsets]
    exact ⟨by simp, Finset.card_pos.mp (by simp)⟩
  have hbad := h _ hmem (Finset.notMem_erase v Finset.univ)
  rw [thm32EmptyAdmissibleHypergraph, finEdges_ofFinsets,
    Finset.insert_erase (Finset.mem_univ v)] at hbad; exact absurd hbad.1 (by decide)

private lemma not_surjective_and_not_exactAt_zero_of_isEmpty {α : Type} [IsEmpty α] (w : α → ℚ) :
    ¬ Function.Surjective (koszulWeightDiff w 0) ∧ ¬ (vertexKoszulComplexInt w).ExactAt 0 := by
  have hns : ¬ Function.Surjective (koszulWeightDiff w 0) := fun hsurj ↦ by
    obtain ⟨x, hx⟩ := hsurj ((exteriorPower.zeroEquiv ℚ (α →₀ ℚ)).symm 1)
    have h1 := congrArg (exteriorPower.zeroEquiv ℚ (α →₀ ℚ)) hx
    rw [LinearEquiv.apply_symm_apply, zeroEquiv_koszulWeightDiff_zero,
      Subsingleton.elim (exteriorPower.oneEquiv ℚ (α →₀ ℚ) x) 0, map_zero, neg_zero] at h1
    exact zero_ne_one h1
  refine ⟨hns, fun h0 ↦ hns ?_⟩
  change (vertexKoszulComplexInt w).ExactAt (Int.ofNat 0) at h0
  rw [HomologicalComplex.exactAt_iff' _ (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (by simp)
    (by simp), ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h0
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g] at h0
  rw [vertexKoszulComplexInt_d_ofNat] at h0
  change Function.Exact (koszulWeightDiff w 0) (0 : ⋀[ℚ]^0 (α →₀ ℚ) →ₗ[ℚ] PUnit.{1}) at h0
  exact fun y ↦ (h0 y).1 rfl

/-- Counterexample (a) to Theorem 3.2(1)–(2): over $\mathbb{Q}$ on `thm32EmptyAdmissibleHypergraph`,
$V_\mathcal{H} = V^\mathcal{H} = \emptyset$ and `w = 1` fail degree-$0$ surjectivity/exactness. -/
theorem thm32_counterexample_empty_admissible :
    IsFinsetHypergraph thm32EmptyAdmissibleHypergraph ∧
    (finEdges thm32EmptyAdmissibleHypergraph).Nonempty ∧
    lowerAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ = ∅ ∧
    upperAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ = ∅ ∧
    (∀ _ : lowerAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ, (1 : ℚ) ≠ 0) ∧
    ¬ Function.Surjective (koszulWeightDiff
        (fun _ : lowerAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ ↦ (1 : ℚ)) 0) ∧
    ¬ (hypergraphLowerKoszulComplexInt thm32EmptyAdmissibleHypergraph (fun _ ↦ (1 : ℚ))).ExactAt 0 ∧
    ¬ Function.Surjective (koszulWeightDiff
        (fun _ : upperAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ ↦ (1 : ℚ)) 0) ∧
    ¬ (hypergraphUpperKoszulComplexInt thm32EmptyAdmissibleHypergraph
        (fun _ ↦ (1 : ℚ))).ExactAt 0 := by
  have hl := lowerAdmissible_thm32Empty; have hu := upperAdmissible_thm32Empty
  have : IsEmpty (lowerAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ) := hl ▸ inferInstance
  have : IsEmpty (upperAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ) := hu ▸ inferInstance
  obtain ⟨hnsl, h0l⟩ := not_surjective_and_not_exactAt_zero_of_isEmpty
    (fun _ : lowerAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ ↦ (1 : ℚ))
  obtain ⟨hnsu, h0u⟩ := not_surjective_and_not_exactAt_zero_of_isEmpty
    (fun _ : upperAdmissibleVertices thm32EmptyAdmissibleHypergraph ℚ ↦ (1 : ℚ))
  refine ⟨isFinsetHypergraph_ofFinsets _, ⟨{0, 1}, ?_⟩, hl, hu, fun _ ↦ one_ne_zero, hnsl, h0l,
    hnsu, h0u⟩; rw [thm32EmptyAdmissibleHypergraph, finEdges_ofFinsets]; decide

private lemma surjective_zero_iff_of_equiv {U U' R : Type*} [CommRing R] (φ : U ≃ U')
    {w : U → R} {w' : U' → R} (hw : ∀ u, w' (φ u) = w u) :
    Function.Surjective (koszulWeightDiff w 0) ↔ Function.Surjective (koszulWeightDiff w' 0) := by
  have hc := koszulWeightDiff_extPowerEquivOfEquiv (R := R) φ hw 0
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h ((extPowerEquivOfEquiv R φ 0).symm y); have h1 := LinearMap.congr_fun hc z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h1
    exact ⟨extPowerEquivOfEquiv R φ 1 z, by rw [h1, hz, LinearEquiv.apply_symm_apply]⟩
  · obtain ⟨z, hz⟩ := h (extPowerEquivOfEquiv R φ 0 x)
    refine ⟨(extPowerEquivOfEquiv R φ 1).symm z, (extPowerEquivOfEquiv R φ 0).injective ?_⟩
    have h1 := LinearMap.congr_fun hc ((extPowerEquivOfEquiv R φ 1).symm z)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at h1; rw [← h1, hz]

/-- Counterexample to Corollary 3.3 on `K = ⊤` over $\mathbb{Z}[1/2]$. -/
theorem cor33_counterexample :
    IsDomain Prop22CounterexampleRing ∧ IsUnit (2 : Prop22CounterexampleRing) ∧
    (∀ v : Fin 2, prop22CounterexampleWeight v ≠ 0) ∧
    ¬ Function.Surjective (koszulWeightDiff (fun v : lowerAdmissibleVertices
        (simplicialToHypergraph (⊤ : PreAbstractSimplicialComplex (Fin 2)))
        Prop22CounterexampleRing ↦ prop22CounterexampleWeight v.1) 0) ∧
    ¬ (hypergraphLowerKoszulComplexOfWeight
        (simplicialToHypergraph (⊤ : PreAbstractSimplicialComplex (Fin 2)))
        prop22CounterexampleWeight).ExactAt 1 := by
  obtain ⟨h2, hw, hns, hne1⟩ := prop22_counterexample
  refine ⟨isDomain_prop22CounterexampleRing, h2, hw, mt (surjective_zero_iff_of_equiv
    (simplicialLowerAdmissibleEquiv ⊤ Prop22CounterexampleRing) (fun _ ↦ rfl)).mp hns,
    fun h1 ↦ hne1 (h1.of_iso (simplicialLowerKoszulChainIso ⊤ prop22CounterexampleWeight))⟩

/-- Counterexample to Corollary 3.4 on `L = ⊤` over $\mathbb{Z}[1/2]$. -/
theorem cor34_counterexample :
    IsDomain Prop22CounterexampleRing ∧ IsUnit (2 : Prop22CounterexampleRing) ∧
    (∀ v : Fin 2, prop22CounterexampleWeight v ≠ 0) ∧
    ¬ Function.Surjective (koszulWeightDiff (fun v : upperAdmissibleVertices
        (⊤ : IndependenceHypergraph (Fin 2)).toHypergraph Prop22CounterexampleRing ↦
        prop22CounterexampleWeight v.1) 0) ∧
    ¬ (hypergraphUpperKoszulComplexOfWeight (⊤ : IndependenceHypergraph (Fin 2)).toHypergraph
        prop22CounterexampleWeight).ExactAt 1 := by
  obtain ⟨h2, hw, hns, hne1⟩ := prop22_counterexample
  refine ⟨isDomain_prop22CounterexampleRing, h2, hw, mt (surjective_zero_iff_of_equiv
    (independenceUpperAdmissibleEquiv ⊤ Prop22CounterexampleRing) (fun _ ↦ rfl)).mp hns,
    fun h1 ↦ hne1 (h1.of_iso (independenceUpperKoszulChainIso ⊤ prop22CounterexampleWeight))⟩

/-- Counterexample (b) to Theorem 3.2(1)–(2): over $\mathbb{Z}[1/2]$ on $\Delta[\mathrm{Fin}\,2]$,
non-vanishing `prop22CounterexampleWeight = ![3, 6]` fails degree-$1$ exactness in $K_*$ and $K^*$.
-/
theorem thm32_counterexample_domain :
    IsDomain Prop22CounterexampleRing ∧ IsUnit (2 : Prop22CounterexampleRing) ∧
    (lowerAdmissibleVertices (completeFinsetHypergraph (Fin 2)) Prop22CounterexampleRing).Nonempty ∧
    (upperAdmissibleVertices (completeFinsetHypergraph (Fin 2)) Prop22CounterexampleRing).Nonempty ∧
    (∀ v : Fin 2, prop22CounterexampleWeight v ≠ 0) ∧
    ¬ (hypergraphLowerKoszulComplexOfWeight (completeFinsetHypergraph (Fin 2))
        prop22CounterexampleWeight).ExactAt 1 ∧
    ¬ (hypergraphUpperKoszulComplexOfWeight (completeFinsetHypergraph (Fin 2))
        prop22CounterexampleWeight).ExactAt 1 := by
  obtain ⟨hd, h2, hw, _, hne1⟩ := cor33_counterexample
  have heqK : completeFinsetHypergraph (Fin 2) =
      simplicialToHypergraph (⊤ : PreAbstractSimplicialComplex (Fin 2)) :=
    IsFinsetHypergraph.ext (isFinsetHypergraph_completeFinsetHypergraph _)
      (isFinsetHypergraph_simplicialToHypergraph _) (by
        ext σ; rw [mem_finEdges_completeFinsetHypergraph_iff, finEdges_simplicialToHypergraph]; rfl)
  have heqL : completeFinsetHypergraph (Fin 2) =
      (⊤ : IndependenceHypergraph (Fin 2)).toHypergraph :=
    IsFinsetHypergraph.ext (isFinsetHypergraph_completeFinsetHypergraph _)
      (IndependenceHypergraph.isFinsetHypergraph_toHypergraph _) (by
        ext σ; rw [mem_finEdges_completeFinsetHypergraph_iff,
          IndependenceHypergraph.finEdges_toHypergraph]; rfl)
  refine ⟨hd, h2, ?_, ?_, hw, heqK ▸ hne1, heqL ▸ cor34_counterexample.2.2.2.2⟩ <;>
    simp [Set.univ_nonempty]
end Counterexamples32To34
end CorollariesAndCounterexamples

/-! ### 4. Functoriality, Counterexamples, and Repairs (Propositions 3.5 & 3.6) -/

section Functoriality
section AdmissibleCongr
universe u v
variable {V V' : Type u} [LinearOrder V] [LinearOrder V']

/-- Induced bijection $V_\mathcal{K} \simeq V_{\mathcal{K}'}$ associated to `φ : V ≃ V'`. -/
@[expose] def simplicialLowerAdmissibleCongr (K : PreAbstractSimplicialComplex V)
    (K' : PreAbstractSimplicialComplex V') (R S : Type v) [CommRing R] [CommRing S] (φ : V ≃ V') :
    lowerAdmissibleVertices (simplicialToHypergraph K) R ≃
      lowerAdmissibleVertices (simplicialToHypergraph K') S :=
  (simplicialLowerAdmissibleEquiv K R).trans (φ.trans (simplicialLowerAdmissibleEquiv K' S).symm)
@[simp] theorem val_simplicialLowerAdmissibleCongr_apply (K : PreAbstractSimplicialComplex V)
    (K' : PreAbstractSimplicialComplex V') {R S : Type v} [CommRing R] [CommRing S] (φ : V ≃ V')
    (v : lowerAdmissibleVertices (simplicialToHypergraph K) R) :
    (simplicialLowerAdmissibleCongr K K' R S φ v).1 = φ v.1 := rfl
/-- Induced bijection $V^\mathcal{L} \simeq V^{\mathcal{L}'}$ associated to `φ : V ≃ V'`. -/
@[expose] def independenceUpperAdmissibleCongr (L : IndependenceHypergraph V)
    (L' : IndependenceHypergraph V') (R S : Type v) [CommRing R] [CommRing S] (φ : V ≃ V') :
    upperAdmissibleVertices L.toHypergraph R ≃ upperAdmissibleVertices L'.toHypergraph S :=
  (independenceUpperAdmissibleEquiv L R).trans
    (φ.trans (independenceUpperAdmissibleEquiv L' S).symm)
@[simp] theorem val_independenceUpperAdmissibleCongr_apply (L : IndependenceHypergraph V)
    (L' : IndependenceHypergraph V') {R S : Type v} [CommRing R] [CommRing S] (φ : V ≃ V')
    (v : upperAdmissibleVertices L.toHypergraph R) :
    (independenceUpperAdmissibleCongr L L' R S φ v).1 = φ v.1 := rfl
end AdmissibleCongr

section MorphismRepairs
universe u v
variable {V V' : Type u} {R S : Type v} [LinearOrder V] [LinearOrder V'] [CommRing R] [CommRing S]

/-- Repaired Proposition 3.5: $f$-semilinear Koszul chain map in
`ChainComplex AddCommGrpCat ℕ` for a vertex-bijective simplicial map `ψ : K → K'`. -/
@[expose] def simplicialLowerKoszulSemilinearChainMap {K : PreAbstractSimplicialComplex V}
    {K' : PreAbstractSimplicialComplex V'} (ψ : K.SimplicialMap K') (hψ : Function.Bijective ψ)
    (f : R →+* S) {w : V → R} {w' : V' → S} (hw : ∀ v : V, f (w v) = w' (ψ v)) :
    hypergraphLowerKoszulAddComplexOfWeight (simplicialToHypergraph K) w ⟶
      hypergraphLowerKoszulAddComplexOfWeight (simplicialToHypergraph K') w' :=
  vertexKoszulSemilinearChainMap
    (simplicialLowerAdmissibleCongr K K' R S (Equiv.ofBijective ψ hψ)) f fun v ↦ hw v.1
@[simp] theorem simplicialLowerKoszulSemilinearChainMap_f {K : PreAbstractSimplicialComplex V}
    {K' : PreAbstractSimplicialComplex V'} (ψ : K.SimplicialMap K') (hψ : Function.Bijective ψ)
    (f : R →+* S) {w : V → R} {w' : V' → S} (hw : ∀ v : V, f (w v) = w' (ψ v)) (n : ℕ) :
    (simplicialLowerKoszulSemilinearChainMap ψ hψ f hw).f n = AddCommGrpCat.ofHom
      (extSemilinearMap (simplicialLowerAdmissibleCongr K K' R S (Equiv.ofBijective ψ hψ))
        f n).toAddMonoidHom :=
  vertexKoszulSemilinearChainMap_f
    (simplicialLowerAdmissibleCongr K K' R S (Equiv.ofBijective ψ hψ)) f (fun v ↦ hw v.1) n
/-- Repaired Proposition 3.6: $f$-semilinear Koszul chain map in
`ChainComplex AddCommGrpCat ℕ` for a vertex-bijective independence morphism `ψ : L → L'`. -/
@[expose] def independenceUpperKoszulSemilinearChainMap {L : IndependenceHypergraph V}
    {L' : IndependenceHypergraph V'} (ψ : L.Hom L') (hψ : Function.Bijective ψ)
    (f : R →+* S) {w : V → R} {w' : V' → S} (hw : ∀ v : V, f (w v) = w' (ψ v)) :
    hypergraphUpperKoszulAddComplexOfWeight L.toHypergraph w ⟶
      hypergraphUpperKoszulAddComplexOfWeight L'.toHypergraph w' :=
  vertexKoszulSemilinearChainMap
    (independenceUpperAdmissibleCongr L L' R S (Equiv.ofBijective ψ hψ)) f fun v ↦ hw v.1
@[simp] theorem independenceUpperKoszulSemilinearChainMap_f {L : IndependenceHypergraph V}
    {L' : IndependenceHypergraph V'} (ψ : L.Hom L') (hψ : Function.Bijective ψ)
    (f : R →+* S) {w : V → R} {w' : V' → S} (hw : ∀ v : V, f (w v) = w' (ψ v)) (n : ℕ) :
    (independenceUpperKoszulSemilinearChainMap ψ hψ f hw).f n = AddCommGrpCat.ofHom
      (extSemilinearMap (independenceUpperAdmissibleCongr L L' R S (Equiv.ofBijective ψ hψ))
        f n).toAddMonoidHom :=
  vertexKoszulSemilinearChainMap_f
    (independenceUpperAdmissibleCongr L L' R S (Equiv.ofBijective ψ hψ)) f (fun v ↦ hw v.1) n
/-- $R$-linear Koszul chain isomorphism in `ChainComplex (ModuleCat R) ℕ` for a vertex-bijective
simplicial map `ψ : K → K'` preserving weights (`∀ v, w' (ψ v) = w v`). -/
def simplicialLowerKoszulChainIsoOfEquiv {K : PreAbstractSimplicialComplex V}
    {K' : PreAbstractSimplicialComplex V'} (ψ : K.SimplicialMap K') (hψ : Function.Bijective ψ)
    {w : V → R} {w' : V' → R} (hw : ∀ v : V, w' (ψ v) = w v) :
    hypergraphLowerKoszulComplexOfWeight (simplicialToHypergraph K) w ≅
      hypergraphLowerKoszulComplexOfWeight (simplicialToHypergraph K') w' :=
  vertexKoszulChainIso
    (simplicialLowerAdmissibleCongr K K' R R (Equiv.ofBijective ψ hψ)) fun v ↦ hw v.1
/-- $R$-linear Koszul chain isomorphism in `ChainComplex (ModuleCat R) ℕ` for a vertex-bijective
independence morphism `ψ : L → L'` preserving weights (`∀ v, w' (ψ v) = w v`). -/
def independenceUpperKoszulChainIsoOfEquiv {L : IndependenceHypergraph V}
    {L' : IndependenceHypergraph V'} (ψ : L.Hom L') (hψ : Function.Bijective ψ)
    {w : V → R} {w' : V' → R} (hw : ∀ v : V, w' (ψ v) = w v) :
    hypergraphUpperKoszulComplexOfWeight L.toHypergraph w ≅
      hypergraphUpperKoszulComplexOfWeight L'.toHypergraph w' :=
  vertexKoszulChainIso
    (independenceUpperAdmissibleCongr L L' R R (Equiv.ofBijective ψ hψ)) fun v ↦ hw v.1
end MorphismRepairs

/-- Any ring homomorphism `f : R →+* S` intertwining `w` and `w'` along `φ : V ≃ V'` preserves
unit-ideal generation (hence preserves exactness of the Koszul complex). -/
theorem span_range_eq_top_of_ringHom {U U' A B : Type*} [CommRing A] [CommRing B] (φ : U ≃ U')
    (f : A →+* B) {w : U → A} {w' : U' → B} (hw : ∀ u : U, f (w u) = w' (φ u))
    (h : Ideal.span (Set.range w) = ⊤) : Ideal.span (Set.range w') = ⊤ := by
  have himg : f '' Set.range w = Set.range w' := by
    ext b; constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨φ u, (hw u).symm⟩
    · rintro ⟨u', rfl⟩; exact ⟨w (φ.symm u'), ⟨φ.symm u', rfl⟩, (hw _).trans (by simp)⟩
  rw [← himg, ← Ideal.map_span f, h, Ideal.map_top]
/-- Under a ring equivalence `e : R ≃+* S` intertwining `w` and `w'` along `φ : V ≃ V'`, unit-ideal
generation (hence full Koszul exactness) is preserved and reflected. -/
theorem span_range_eq_top_iff_of_ringEquiv {U U' A B : Type*} [CommRing A] [CommRing B] (φ : U ≃ U')
    (e : A ≃+* B) {w : U → A} {w' : U' → B} (hw : ∀ v : U, e (w v) = w' (φ v)) :
    Ideal.span (Set.range w) = ⊤ ↔ Ideal.span (Set.range w') = ⊤ :=
  ⟨span_range_eq_top_of_ringHom φ e.toRingHom hw,
    span_range_eq_top_of_ringHom φ.symm e.symm.toRingHom fun v' ↦
      e.injective (by simp [hw (φ.symm v')])⟩

section Prop35And36Counterexamples
private abbrev PolyQ := Polynomial ℚ

private lemma prop24_transfer_of_equiv {U : Type*} (e : U ≃ Fin 2) :
    let ψ : U ≃ U := e.trans (prop24CounterexamplePerm.trans e.symm)
    let wU : U → PolyQ := fun u ↦ prop24CounterexampleWeight (e u)
    (∃ x, exteriorPower.zeroEquiv PolyQ _ (koszulWeightDiff wU 0 (extPowerEquivOfEquiv PolyQ ψ 1 x))
        ≠ prop24CounterexampleEnd (exteriorPower.zeroEquiv PolyQ _ (koszulWeightDiff wU 0 x))) ∧
    koszulWeightDiff wU 1 ∘ₗ (extPowerEquivOfEquiv PolyQ ψ 2).toLinearMap ≠
      (extPowerEquivOfEquiv PolyQ ψ 1).toLinearMap ∘ₗ koszulWeightDiff wU 1 := by
  intro ψ wU; obtain ⟨_, x₀, hx₀⟩ := prop24_counterexample_deg_one_zero
  have he0 := koszulWeightDiff_extPowerEquivOfEquiv (R := PolyQ) e
    (w := wU) (w' := prop24CounterexampleWeight) (fun _ ↦ rfl) 0
  have he1 := koszulWeightDiff_extPowerEquivOfEquiv (R := PolyQ) e
    (w := wU) (w' := prop24CounterexampleWeight) (fun _ ↦ rfl) 1
  have hψ : ∀ n x, extPowerEquivOfEquiv PolyQ e n
      (extPowerEquivOfEquiv PolyQ ψ n ((extPowerEquivOfEquiv PolyQ e n).symm x)) =
      extPowerEquivOfEquiv PolyQ prop24CounterexamplePerm n x := fun n x ↦ by
    change ((Finsupp.domLCongr e).exteriorPower n)
        (((Finsupp.domLCongr ψ).exteriorPower n) (((Finsupp.domLCongr e.symm).exteriorPower n) x)) =
      ((Finsupp.domLCongr prop24CounterexamplePerm).exteriorPower n) x
    rw [← LinearEquiv.trans_apply, ← LinearEquiv.trans_apply, ← LinearEquiv.exteriorPower_trans,
      ← LinearEquiv.exteriorPower_trans]; congr 2; ext f i; simp [ψ]
  have hzero : ∀ z, exteriorPower.zeroEquiv PolyQ _ (extPowerEquivOfEquiv PolyQ e 0 z) =
      exteriorPower.zeroEquiv PolyQ _ z := fun z ↦ by
    have hz : z = (exteriorPower.zeroEquiv PolyQ _ z) • exteriorPower.ιMulti PolyQ 0 Fin.elim0 :=
      (exteriorPower.zeroEquiv PolyQ _).injective (by simp)
    rw [hz, map_smul, extPowerEquivOfEquiv_ιMulti]; simp
  refine ⟨⟨(extPowerEquivOfEquiv PolyQ e 1).symm x₀, fun h ↦ hx₀ ?_⟩, fun hc ↦
    prop24_counterexample_deg_two_one ?_⟩
  · have h1 := LinearMap.congr_fun he0 ((extPowerEquivOfEquiv PolyQ e 1).symm x₀)
    have h1' := LinearMap.congr_fun he0
      (extPowerEquivOfEquiv PolyQ ψ 1 ((extPowerEquivOfEquiv PolyQ e 1).symm x₀))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at h1 h1'
    rw [hψ 1 x₀] at h1'; rw [h1', hzero, h, ← hzero (koszulWeightDiff wU 0 _), ← h1]
  · refine LinearMap.ext fun z ↦ ?_
    have hz := LinearMap.congr_fun hc ((extPowerEquivOfEquiv PolyQ e 2).symm z)
    have ha := LinearMap.congr_fun he1
      (extPowerEquivOfEquiv PolyQ ψ 2 ((extPowerEquivOfEquiv PolyQ e 2).symm z))
    have hb := LinearMap.congr_fun he1 ((extPowerEquivOfEquiv PolyQ e 2).symm z)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at hz ha hb ⊢
    rw [hψ 2 z] at ha
    rw [ha, hz, ← hψ 1 (koszulWeightDiff prop24CounterexampleWeight 1 z), hb,
      LinearEquiv.symm_apply_apply]

/-- Simplicial automorphism of `⊤ : PreAbstractSimplicialComplex (Fin 2)` swapping `0` and `1`. -/
def prop35CounterexampleSimplicialMap : (⊤ : PreAbstractSimplicialComplex (Fin 2)).SimplicialMap
    (⊤ : PreAbstractSimplicialComplex (Fin 2)) :=
  ⟨prop24CounterexamplePerm, fun _ hσ ↦ Finset.image_nonempty.mpr hσ⟩
/-- Independence automorphism of `⊤ : IndependenceHypergraph (Fin 2)` swapping `0` and `1`. -/
def prop36CounterexampleIndependenceHom :
    (⊤ : IndependenceHypergraph (Fin 2)).Hom (⊤ : IndependenceHypergraph (Fin 2)) :=
  IndependenceHypergraph.Hom.ofMapFace prop24CounterexamplePerm fun _ ↦ Finset.image_nonempty.mpr

/-- Counterexample to Proposition 3.5 on `K = K' = ⊤` over `Polynomial ℚ`. -/
theorem prop35_counterexample :
    IsUnit (2 : Polynomial ℚ) ∧ (∀ v : Fin 2, prop24CounterexampleWeight v ≠ 0) ∧
    (∀ v : Fin 2, prop24CounterexampleEnd (prop24CounterexampleWeight v) =
      prop24CounterexampleWeight (prop35CounterexampleSimplicialMap v)) ∧
    (let ψ := simplicialLowerAdmissibleCongr (⊤ : PreAbstractSimplicialComplex (Fin 2)) ⊤
        (Polynomial ℚ) (Polynomial ℚ) prop24CounterexamplePerm
      let wK : lowerAdmissibleVertices
          (simplicialToHypergraph (⊤ : PreAbstractSimplicialComplex (Fin 2))) (Polynomial ℚ) →
          Polynomial ℚ := fun v ↦ prop24CounterexampleWeight v.1
      (∃ x, exteriorPower.zeroEquiv (Polynomial ℚ) _
          (koszulWeightDiff wK 0 (extPowerEquivOfEquiv (Polynomial ℚ) ψ 1 x)) ≠
        prop24CounterexampleEnd
          (exteriorPower.zeroEquiv (Polynomial ℚ) _ (koszulWeightDiff wK 0 x))) ∧
      koszulWeightDiff wK 1 ∘ₗ (extPowerEquivOfEquiv (Polynomial ℚ) ψ 2).toLinearMap ≠
        (extPowerEquivOfEquiv (Polynomial ℚ) ψ 1).toLinearMap ∘ₗ koszulWeightDiff wK 1) :=
  ⟨prop24_counterexample_deg_one_zero.1, prop24CounterexampleWeight_ne_zero,
    prop24CounterexampleEnd_apply_weight,
    prop24_transfer_of_equiv (simplicialLowerAdmissibleEquiv ⊤ (Polynomial ℚ))⟩
/-- Counterexample to Proposition 3.6 on `L = L' = ⊤` over `Polynomial ℚ`. -/
theorem prop36_counterexample :
    IsUnit (2 : Polynomial ℚ) ∧ (∀ v : Fin 2, prop24CounterexampleWeight v ≠ 0) ∧
    (∀ v : Fin 2, prop24CounterexampleEnd (prop24CounterexampleWeight v) =
      prop24CounterexampleWeight (prop36CounterexampleIndependenceHom v)) ∧
    (let ψ := independenceUpperAdmissibleCongr (⊤ : IndependenceHypergraph (Fin 2)) ⊤
        (Polynomial ℚ) (Polynomial ℚ) prop24CounterexamplePerm
      let wL : upperAdmissibleVertices (⊤ : IndependenceHypergraph (Fin 2)).toHypergraph
          (Polynomial ℚ) → Polynomial ℚ := fun v ↦ prop24CounterexampleWeight v.1
      (∃ x, exteriorPower.zeroEquiv (Polynomial ℚ) _
          (koszulWeightDiff wL 0 (extPowerEquivOfEquiv (Polynomial ℚ) ψ 1 x)) ≠
        prop24CounterexampleEnd
          (exteriorPower.zeroEquiv (Polynomial ℚ) _ (koszulWeightDiff wL 0 x))) ∧
      koszulWeightDiff wL 1 ∘ₗ (extPowerEquivOfEquiv (Polynomial ℚ) ψ 2).toLinearMap ≠
        (extPowerEquivOfEquiv (Polynomial ℚ) ψ 1).toLinearMap ∘ₗ koszulWeightDiff wL 1) :=
  ⟨prop24_counterexample_deg_one_zero.1, prop24CounterexampleWeight_ne_zero,
    prop24CounterexampleEnd_apply_weight,
    prop24_transfer_of_equiv (independenceUpperAdmissibleEquiv ⊤ (Polynomial ℚ))⟩
end Prop35And36Counterexamples
end Functoriality
end
end Papers.arxiv_2310_13449
end
