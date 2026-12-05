module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Klingelhoefer, Alantha Newman,
   "Bounding the Chromatic Number of Dense Digraphs by Arc Neighborhoods", arXiv:2307.04446,
   https://arxiv.org/abs/2307.04446, DOI: https://doi.org/10.1007/s00493-024-00098-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04446.ClusterReduction
public import Papers.arxiv_2307_04446.DigraphLocalToGlobal

/-!
# Equivalence of the El-Zahar–Erdős and Nguyen–Scott–Seymour Conjectures

This module formalizes the main proof of Section 4 of Klingelhoefer and Newman (*Bounding the
Chromatic Number of Dense Digraphs by Arc Neighborhoods*, arXiv:2307.04446), showing that the
El-Zahar–Erdős conjecture implies the Nguyen–Scott–Seymour conjecture for tournaments, and
combining this with `Digraph.elZaharErdosConjecture_of_nguyenScottSeymourConjecture` from
`PaperLib.Combinatorics.Digraph.ElZaharErdos` to obtain their full equivalence:

1. **Explicit recursive bound (`nssBound`)**:
   explicit computable threshold `nssBound ee t c` matching the inductive step
   `ee (k + 3) (2 * (k + 3) * c) * denseArcBound (nssBound ee (k + 2) c) (k + 2)` for `t = k + 3`.
2. **No-cluster contrapositive implication**:
   `noClusterNguyenScottSeymourContrapositive_of_elZaharErdosConjecture` proves
   `NoClusterNguyenScottSeymourContrapositive s` for every growth function `s` satisfying
   `IsClusterGrowth s` under `SimpleGraph.ElZaharErdosConjecture`.
3. **Conjecture implication and equivalence**:
   `nguyenScottSeymourConjecture_of_elZaharErdosConjecture` and
   `elZaharErdosConjecture_iff_nguyenScottSeymourConjecture`.

## Main declarations

- `nssBound`, `nssBound_def`, `nssBound_zero`, `nssBound_one`, `nssBound_two`, `nssBound_add_three`
- `noClusterNguyenScottSeymourContrapositive_of_elZaharErdosConjecture`
- `nguyenScottSeymourConjecture_of_elZaharErdosConjecture`
- `elZaharErdosConjecture_iff_nguyenScottSeymourConjecture`

## Source correspondence

- `main.tex`:
  - `\label{sec:equiv}`, `\label{conj:big_to_big2}`: `nssBound`,
    `noClusterNguyenScottSeymourContrapositive_of_elZaharErdosConjecture`,
    `nguyenScottSeymourConjecture_of_elZaharErdosConjecture`,
    `elZaharErdosConjecture_iff_nguyenScottSeymourConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open Digraph

namespace Papers.arxiv_2307_04446

/-! ### 1. Recursive Chromatic Bound -/

section Bound

/-- Explicit recursive chromatic bound `nssBound ee t c` for finite tournaments avoiding
`(t, s t)`-clusters and complete pairs `(A, B)` of chromatic number at least `c`, parameterized by
an El-Zahar–Erdős threshold function `ee : ℕ → ℕ → ℕ`. -/
def nssBound (ee : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 1
  | k + 3, c => ee (k + 3) (2 * (k + 3) * c) * denseArcBound (nssBound ee (k + 2) c) (k + 2)

/-- Definitional unfolding of `nssBound`. -/
lemma nssBound_def (ee : ℕ → ℕ → ℕ) (t c : ℕ) :
    nssBound ee t c =
      match t with
      | 0 => 0
      | 1 => 0
      | 2 => 1
      | k + 3 => ee (k + 3) (2 * (k + 3) * c) * denseArcBound (nssBound ee (k + 2) c) (k + 2) := by
  rcases t with _ | _ | _ | k <;> rfl

@[simp] theorem nssBound_zero (ee : ℕ → ℕ → ℕ) (c : ℕ) : nssBound ee 0 c = 0 := rfl

@[simp] theorem nssBound_one (ee : ℕ → ℕ → ℕ) (c : ℕ) : nssBound ee 1 c = 0 := rfl

@[simp] theorem nssBound_two (ee : ℕ → ℕ → ℕ) (c : ℕ) : nssBound ee 2 c = 1 := rfl

@[simp] theorem nssBound_add_three (ee : ℕ → ℕ → ℕ) (k c : ℕ) :
    nssBound ee (k + 3) c =
      ee (k + 3) (2 * (k + 3) * c) * denseArcBound (nssBound ee (k + 2) c) (k + 2) := rfl

end Bound

/-! ### 2. Main Proof: El-Zahar–Erdős Implies Nguyen–Scott–Seymour -/

section Equivalence

private lemma induce_isCompletePair_image {V : Type*} {T : Digraph V} {U : Set V}
    {A B : Set U} (hAB : (T.induce U).IsCompletePair A B) :
    T.IsCompletePair (Subtype.val '' A) (Subtype.val '' B) :=
  hAB.induce_image

private lemma chromaticNumber_induce_image_eq {V : Type*} {T : Digraph V} {U : Set V}
    (A : Set U) :
    (T.induce (Subtype.val '' A)).chromaticNumber = ((T.induce U).induce A).chromaticNumber := by
  let φ : ((T.induce U).induce A).Iso (T.induce (Subtype.val '' A)) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, let ⟨u, _, hu⟩ := y.2; hu ▸ u.2⟩,
        let ⟨u, hu, heq⟩ := y.2; (Subtype.ext heq : u = ⟨y.1, heq ▸ u.2⟩) ▸ hu⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by simp [induce_adj] }
  exact φ.chromaticNumber_eq.symm

private lemma backedgeGraph_induce_eq {V : Type*} {D : Digraph V} (l : LinearOrder V)
    (S : Set V) :
    (D.backedgeGraph l).induce S =
      (D.induce S).backedgeGraph (LinearOrder.lift' Subtype.val Subtype.val_injective) := by
  ext x y
  simp [backedgeGraph_adj, induce_adj]

private lemma backedgeGraph_le_heavyGraph_induce {V : Type*} {T : Digraph V}
    {s : ℕ → ℕ} {t : ℕ} {C : Set V} (l : LinearOrder C)
    (hl : ∀ ⦃u v : C⦄, ((lightDigraph T s t).induce C).Adj u v → @LT.lt C l.toLT u v) :
    (T.induce C).backedgeGraph l ≤ (heavyGraph T s t).induce C := by
  intro x y hxy
  rw [SimpleGraph.induce_adj, heavyGraph_adj_iff]
  have hne_C : x ≠ y := ((T.induce C).backedgeGraph l).ne_of_adj hxy
  have hne : x.1 ≠ y.1 := Subtype.val_injective.ne hne_C
  refine ⟨hne, ?_⟩
  rw [backedgeGraph_adj] at hxy
  rcases hxy with ⟨hlt, hyx⟩ | ⟨hlt, hxy⟩
  · have hyxT : T.Adj y.1 x.1 := induce_adj.mp hyx
    have hnot_light : ¬ IsLightArc T s t y.1 x.1 := by
      intro hL
      have hlt' : @LT.lt C l.toLT y x :=
        hl (induce_adj.mpr ((lightDigraph_adj T s t y.1 x.1).mpr hL))
      exact @lt_asymm C l.toPreorder x y hlt hlt'
    have hheavy : IsHeavyArc T s t y.1 x.1 :=
      not_not.mp fun hn ↦ hnot_light ⟨hyxT, hn⟩
    exact .inr hheavy
  · have hxyT : T.Adj x.1 y.1 := induce_adj.mp hxy
    have hnot_light : ¬ IsLightArc T s t x.1 y.1 := by
      intro hL
      have hlt' : @LT.lt C l.toLT x y :=
        hl (induce_adj.mpr ((lightDigraph_adj T s t x.1 y.1).mpr hL))
      exact @lt_asymm C l.toPreorder y x hlt hlt'
    have hheavy : IsHeavyArc T s t x.1 y.1 :=
      not_not.mp fun hn ↦ hnot_light ⟨hxyT, hn⟩
    exact .inl hheavy

private lemma chromaticNumber_induce_ge_of_backedgeGraph_le {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) (l : LinearOrder V) {t c : ℕ}
    (hcf : (T.backedgeGraph l).CliqueFree (t + 1))
    {A : Set V}
    (hchi : (t + 1) * c ≤ ((T.backedgeGraph l).induce A).chromaticNumber.toNat) :
    c ≤ (T.induce A).chromaticNumber := by
  let lA : LinearOrder A := LinearOrder.lift' Subtype.val Subtype.val_injective
  have hEq : (T.backedgeGraph l).induce A = (T.induce A).backedgeGraph lA :=
    backedgeGraph_induce_eq l A
  have hle1 : (t + 1) * c ≤ ((T.induce A).backedgeGraph lA).chromaticNumber.toNat := by
    rwa [← hEq]
  have hle2 := (hT.induce A).chromaticNumber_toNat_backedgeGraph_le_cliqueNum_mul lA
  have hcfA : ((T.backedgeGraph l).induce A).CliqueFree (t + 1) :=
    hcf.comap (SimpleGraph.Embedding.induce A).isContained
  have hclA : ((T.induce A).backedgeGraph lA).cliqueNum ≤ t + 1 := by
    rw [← hEq]
    exact le_of_lt (SimpleGraph.cliqueFree_iff_cliqueNum_lt.mp hcfA)
  have hmul : (t + 1) * c ≤ (t + 1) * (T.induce A).chromaticNumber :=
    hle1.trans (hle2.trans (Nat.mul_le_mul_right _ hclA))
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma chromaticNumber_le_one_of_not_exists_two_cluster {V : Type*} [Finite V]
    {s : ℕ → ℕ} (hs : IsClusterGrowth s) {T : Digraph V} (hT : T.IsTournament)
    (hno_cl : ¬ ∃ S : Set V, T.IsCluster 2 (s 2) S) :
    T.chromaticNumber ≤ 1 := by
  have hno_tri : ¬ ∃ C : Set V, T.IsCyclicTriangle C := by
    rintro ⟨C, hC⟩
    refine hno_cl ⟨C, ?_⟩
    rw [isCluster_iff_chromaticNumber hT.isLoopless]
    obtain ⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩ := hC
    let u' : ({u, v, w} : Set V) := ⟨u, Set.mem_insert u _⟩
    let v' : ({u, v, w} : Set V) := ⟨v, Set.mem_insert_of_mem u (Set.mem_insert v _)⟩
    let w' : ({u, v, w} : Set V) :=
      ⟨w, Set.mem_insert_of_mem u (Set.mem_insert_of_mem v (Set.mem_singleton w))⟩
    have h1' : (T.induce ({u, v, w} : Set V)).Adj u' v' := induce_adj.mpr h1
    have h2' : (T.induce ({u, v, w} : Set V)).Adj v' w' := induce_adj.mpr h2
    have h3' : (T.induce ({u, v, w} : Set V)).Adj w' u' := induce_adj.mpr h3
    have hC_chi : 2 ≤ (T.induce ({u, v, w} : Set V)).chromaticNumber := by
      by_contra hlt
      have hle1 : (T.induce ({u, v, w} : Set V)).chromaticNumber ≤ 1 := by omega
      obtain ⟨col, hcol⟩ := ((hT.induce _).chromaticNumber_le_iff_acyclicColorable).mp hle1
      have hacyc : (T.induce ({u, v, w} : Set V)).IsAcyclic :=
        acyclicColorable_one_iff.mp ⟨col, hcol⟩
      exact hacyc u' (((Relation.TransGen.single h1').tail h2').tail h3')
    have hC_card : ({u, v, w} : Set V).ncard ≤ s 2 := by
      have hC' : T.IsCyclicTriangle {u, v, w} := ⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩
      rw [hC'.ncard_eq_three]
      exact le_trans (by omega) hs.six_le_apply_two
    have hC_sc : (T.induce ({u, v, w} : Set V)).IsStronglyConnected := by
      rw [isStronglyConnected_iff_forall_reflTransGen]
      rintro ⟨xa, hxa⟩ ⟨xb, hxb⟩
      rcases hxa with rfl | rfl | rfl <;> rcases hxb with rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h1'
      · exact (Relation.ReflTransGen.single h1').tail h2'
      · exact (Relation.ReflTransGen.single h2').tail h3'
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h2'
      · exact Relation.ReflTransGen.single h3'
      · exact (Relation.ReflTransGen.single h3').tail h1'
      · exact Relation.ReflTransGen.refl
    exact ⟨hC_chi, hC_card, hC_sc⟩
  have htrans : IsTrans V T.Adj := hT.isTrans_iff_not_exists_isCyclicTriangle.mpr hno_tri
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · rw [hT.chromaticNumber_eq_one_of_isTrans htrans]

private lemma chromaticNumber_induce_le_ee_of_light_acyclic {V : Type} [Finite V]
    {s : ℕ → ℕ} {ee : ℕ → ℕ → ℕ}
    (hEE : ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
      1 ≤ ee t c ∧
      ∀ (W : Type) [Finite W] (G : SimpleGraph W),
        ee t c ≤ G.chromaticNumber.toNat → G.cliqueNum < t →
          ∃ A B : Set W, G.IsAnticompletePair A B ∧
            c ≤ (G.induce A).chromaticNumber.toNat ∧
            c ≤ (G.induce B).chromaticNumber.toNat)
    {T : Digraph V} (hT : T.IsTournament) {k c : ℕ} (hc : 1 ≤ c)
    (hGH_cf : (heavyGraph T s (k + 3)).CliqueFree (k + 3))
    (hno_pair : ¬ ∃ A B : Set V, T.IsCompletePair A B ∧
      c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber)
    {C : Set V} (hacyc : ((lightDigraph T s (k + 3)).induce C).IsAcyclic) :
    (T.induce C).chromaticNumber ≤ ee (k + 3) (2 * (k + 3) * c) := by
  classical
  let T_C := T.induce C
  have hTC : T_C.IsTournament := hT.induce C
  obtain ⟨l_C, hl_C⟩ := isAcyclic_iff_exists_linearOrder.mp hacyc
  let G_C := T_C.backedgeGraph l_C
  have hGC_le : G_C ≤ (heavyGraph T s (k + 3)).induce C :=
    backedgeGraph_le_heavyGraph_induce l_C hl_C
  have hGC_cf : G_C.CliqueFree (k + 3) := by
    intro K hK
    have hK' : ((heavyGraph T s (k + 3)).induce C).CliqueFree (k + 3) :=
      hGH_cf.comap (SimpleGraph.Embedding.induce C).isContained
    exact hK' K ⟨hK.isClique.mono hGC_le, hK.card_eq⟩
  have hGC_cl_lt : G_C.cliqueNum < k + 3 :=
    SimpleGraph.cliqueFree_iff_cliqueNum_lt.mp hGC_cf
  have hGC_chi_le : G_C.chromaticNumber.toNat ≤ ee (k + 3) (2 * (k + 3) * c) := by
    by_contra hlt
    have hge : ee (k + 3) (2 * (k + 3) * c) ≤ G_C.chromaticNumber.toNat :=
      (Nat.lt_of_not_ge hlt).le
    have h2kc_pos : 1 ≤ 2 * (k + 3) * c := Nat.mul_pos (by omega) hc
    obtain ⟨S₁, S₂, hanti, hS₁, hS₂⟩ :=
      (hEE (k + 3) (2 * (k + 3) * c) (by omega) h2kc_pos).2 (↥C) G_C hge hGC_cl_lt
    let f : Set C → ℕ := fun S ↦ (G_C.induce S).chromaticNumber.toNat
    have hf0 : f ∅ = 0 := SimpleGraph.chromaticNumber_toNat_induce_empty G_C
    have hf_mono : ∀ ⦃S U : Set C⦄, S ⊆ U → f S ≤ f U := by
      intro S U hSU
      have _ : Fintype ↥S := Fintype.ofFinite _
      have _ : Fintype ↥U := Fintype.ofFinite _
      have hneS : (G_C.induce S).chromaticNumber ≠ ⊤ :=
        SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
          ⟨_, (G_C.induce S).colorable_of_fintype⟩
      have hneU : (G_C.induce U).chromaticNumber ≠ ⊤ :=
        SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
          ⟨_, (G_C.induce U).colorable_of_fintype⟩
      have hle := SimpleGraph.chromaticNumber_induce_mono G_C hSU
      rwa [← ENat.natCast_toNat hneS, ← ENat.natCast_toNat hneU, Nat.cast_le] at hle
    have hf_add : ∀ S U : Set C, f (S ∪ U) ≤ f S + f U :=
      SimpleGraph.chromaticNumber_toNat_induce_union_le G_C
    have hf_sing : ∀ v : C, f {v} ≤ 1 := by
      intro v
      have _ : Fintype ↥({v} : Set C) := Fintype.ofFinite _
      have hne : (G_C.induce ({v} : Set C)).chromaticNumber ≠ ⊤ :=
        SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
          ⟨_, (G_C.induce ({v} : Set C)).colorable_of_fintype⟩
      have hle := SimpleGraph.chromaticNumber_induce_singleton_le_one G_C v
      rw [← ENat.natCast_toNat hne] at hle
      exact Nat.cast_le.mp hle
    have hS₁' : 2 * ((k + 3) * c) ≤ f S₁ := by simpa [f, Nat.mul_assoc] using hS₁
    have hS₂' : 2 * ((k + 3) * c) ≤ f S₂ := by simpa [f, Nat.mul_assoc] using hS₂
    have hm_pos : 1 ≤ (k + 3) * c := Nat.mul_pos (by omega) hc
    obtain ⟨A', B', hA'_sub, hB'_sub, hA'_f, hB'_f, hord⟩ :=
      exists_ordered_split_of_subadditive l_C hf0 hf_mono hf_add hf_sing hm_pos hS₁' hS₂'
    have hanti' : G_C.IsAnticompletePair A' B' := hanti.mono hA'_sub hB'_sub
    have hTC_chi_A : c ≤ (T_C.induce A').chromaticNumber :=
      chromaticNumber_induce_ge_of_backedgeGraph_le hTC l_C hGC_cf hA'_f
    have hTC_chi_B : c ≤ (T_C.induce B').chromaticNumber :=
      chromaticNumber_induce_ge_of_backedgeGraph_le hTC l_C hGC_cf hB'_f
    rcases hord with hAB | hBA
    · have hcompTC : T_C.IsCompletePair A' B' :=
        hTC.isCompletePair_of_isAnticompletePair_backedgeGraph l_C hanti' hAB
      refine hno_pair ⟨Subtype.val '' A', Subtype.val '' B',
        induce_isCompletePair_image hcompTC, ?_, ?_⟩
      · rwa [chromaticNumber_induce_image_eq A']
      · rwa [chromaticNumber_induce_image_eq B']
    · have hcompTC : T_C.IsCompletePair B' A' :=
        hTC.isCompletePair_of_isAnticompletePair_backedgeGraph l_C hanti'.symm hBA
      refine hno_pair ⟨Subtype.val '' B', Subtype.val '' A',
        induce_isCompletePair_image hcompTC, ?_, ?_⟩
      · rwa [chromaticNumber_induce_image_eq B']
      · rwa [chromaticNumber_induce_image_eq A']
  exact (hTC.chromaticNumber_le_chromaticNumber_toNat_backedgeGraph l_C).trans hGC_chi_le

private lemma exists_nssBound_bound_of_elZaharErdos {s : ℕ → ℕ} (hs : IsClusterGrowth s)
    {ee : ℕ → ℕ → ℕ}
    (hEE : ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
      1 ≤ ee t c ∧
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        ee t c ≤ G.chromaticNumber.toNat → G.cliqueNum < t →
          ∃ A B : Set V, G.IsAnticompletePair A B ∧
            c ≤ (G.induce A).chromaticNumber.toNat ∧
            c ≤ (G.induce B).chromaticNumber.toNat)
    {c : ℕ} (hc : 1 ≤ c) :
    ∀ t : ℕ, 1 ≤ t → ∀ (V : Type) [Finite V] (T : Digraph V), T.IsTournament →
      (¬ ∃ S : Set V, T.IsCluster t (s t) S) →
      (¬ ∃ A B : Set V, T.IsCompletePair A B ∧
        c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber) →
      T.chromaticNumber ≤ nssBound ee t c
  | 0, ht, _, _, _, _, _, _ => by omega
  | 1, _, V, _, T, hT, hno_cl, _ => by
    have hV_empty : IsEmpty V := by
      refine ⟨fun v ↦ hno_cl ⟨{v}, ?_⟩⟩
      rw [isCluster_iff_chromaticNumber hT.isLoopless]
      have _ : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
      have htr : IsTrans ({v} : Set V) (T.induce {v}).Adj :=
        ⟨fun a b _ hab _ ↦ ((hT.induce {v}).isLoopless.ne_of_adj hab (Subsingleton.elim a b)).elim⟩
      refine ⟨?_, ?_, isStronglyConnected_of_subsingleton _⟩
      · rw [(hT.induce {v}).chromaticNumber_eq_one_of_isTrans htr]
      · simpa using hs.one_le_apply_one
    simp
  | 2, _, _, _, _, hT, hno_cl, _ => by
    simpa [nssBound_two] using chromaticNumber_le_one_of_not_exists_two_cluster hs hT hno_cl
  | k + 3, _, V, _, T, hT, hno_cl, hno_pair => by
    classical
    let D_L := lightDigraph T s (k + 3)
    let M := nssBound ee (k + 2) c
    have hIH_U : ∀ U : Set V, (T.induce U).IsTournament →
        (¬ ∃ S : Set U, (T.induce U).IsCluster (k + 3 - 1) (s (k + 3 - 1)) S) →
        (T.induce U).chromaticNumber ≤ M := by
      intro U hTU hU_no_cl
      have hU_no_pair : ¬ ∃ A B : Set U, (T.induce U).IsCompletePair A B ∧
          c ≤ ((T.induce U).induce A).chromaticNumber ∧
          c ≤ ((T.induce U).induce B).chromaticNumber := by
        rintro ⟨A, B, hAB, hA, hB⟩
        refine hno_pair
          ⟨Subtype.val '' A, Subtype.val '' B, induce_isCompletePair_image hAB, ?_, ?_⟩
        · rwa [chromaticNumber_induce_image_eq A]
        · rwa [chromaticNumber_induce_image_eq B]
      have hrec := exists_nssBound_bound_of_elZaharErdos hs hEE hc (k + 2) (by omega)
        (↥U) (T.induce U) hTU hU_no_cl hU_no_pair
      simpa [M] using hrec
    have hDL_or : D_L.IsOriented := isTournament_lightDigraph_isOriented hT s (k + 3)
    have hDL_ind : D_L.indepNum ≤ k + 2 := by
      simpa using isTournament_lightDigraph_indepNum_le hT hs (by omega : 2 ≤ k + 3) hno_cl
    have hDL_arc : IsArcBounded D_L M := by
      rw [isArcBounded_iff_chromaticNumber hDL_or.isLoopless]
      intro u v huv
      exact isTournament_lightDigraph_arcNeighborSet_chromaticNumber_le hT huv hIH_U
    have hGH_cf : (heavyGraph T s (k + 3)).CliqueFree (k + 3) :=
      isTournament_heavyGraph_cliqueFree hT hs (by omega : 2 ≤ k + 3) hno_cl
    have hDL_chi : D_L.chromaticNumber ≤ denseArcBound M (k + 2) :=
      isOriented_chromaticNumber_le_denseArcBound hDL_or hDL_ind hDL_arc
    obtain ⟨col, hcol⟩ :=
      (chromaticNumber_le_iff_acyclicColorable hDL_or.isLoopless).mp hDL_chi
    have hclass_le : ∀ i : Fin (denseArcBound M (k + 2)),
        (T.induce (col ⁻¹' {i})).chromaticNumber ≤ ee (k + 3) (2 * (k + 3) * c) := fun i ↦
      chromaticNumber_induce_le_ee_of_light_acyclic hEE hT hc hGH_cf hno_pair (hcol i)
    let φ_univ : (T.induce (Set.univ : Set V)).Iso T :=
      { toEquiv := Equiv.Set.univ V
        map_rel_iff' := by simp [induce_adj] }
    have hcov : (Set.univ : Set V) =
        ⋃ i ∈ (Finset.univ : Finset (Fin (denseArcBound M (k + 2)))), col ⁻¹' {i} := by
      ext v
      simp
    have hsum : T.chromaticNumber ≤
        ∑ _i ∈ (Finset.univ : Finset (Fin (denseArcBound M (k + 2)))),
          ee (k + 3) (2 * (k + 3) * c) := by
      calc
        T.chromaticNumber = (T.induce (Set.univ : Set V)).chromaticNumber :=
          φ_univ.chromaticNumber_eq.symm
        _ = (T.induce (⋃ i ∈ (Finset.univ : Finset (Fin (denseArcBound M (k + 2)))),
              col ⁻¹' {i})).chromaticNumber := by rw [hcov]
        _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (denseArcBound M (k + 2)))),
              (T.induce (col ⁻¹' {i})).chromaticNumber :=
          chromaticNumber_induce_biUnion_le Finset.univ hT.isLoopless _
        _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (denseArcBound M (k + 2)))),
              ee (k + 3) (2 * (k + 3) * c) :=
          Finset.sum_le_sum fun i _ ↦ hclass_le i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
    simpa [nssBound_add_three, M] using hsum
termination_by t => t

/-- **El-Zahar–Erdős implies contrapositive no-cluster Nguyen–Scott–Seymour**: for any cluster-size
growth function `s` satisfying `IsClusterGrowth s`, assuming `SimpleGraph.ElZaharErdosConjecture`
yields `NoClusterNguyenScottSeymourContrapositive s`. -/
theorem noClusterNguyenScottSeymourContrapositive_of_elZaharErdosConjecture {s : ℕ → ℕ}
    (hs : IsClusterGrowth s) (hEE : SimpleGraph.ElZaharErdosConjecture) :
    NoClusterNguyenScottSeymourContrapositive s := by
  obtain ⟨ee, hEE_fun⟩ := SimpleGraph.elZaharErdosConjecture_iff_exists_fun_toNat.{0}.mp hEE
  refine noClusterNguyenScottSeymourContrapositive_iff_finite.{0}.mpr ⟨nssBound ee, ?_⟩
  intro t c ht hc V _ T hT hno_cl hno_pair
  exact exists_nssBound_bound_of_elZaharErdos hs hEE_fun hc t ht V T hT hno_cl hno_pair

/-- **El-Zahar–Erdős implies Nguyen–Scott–Seymour**: assuming the El-Zahar–Erdős conjecture for
simple graphs, the Nguyen–Scott–Seymour conjecture holds for finite tournaments. -/
theorem nguyenScottSeymourConjecture_of_elZaharErdosConjecture
    (hEE : SimpleGraph.ElZaharErdosConjecture) : NguyenScottSeymourConjecture := by
  have hcont := noClusterNguyenScottSeymourContrapositive_of_elZaharErdosConjecture
    isClusterGrowth_canonicalClusterSize hEE
  exact ((tfae_nguyenScottSeymour_noCluster canonicalClusterSize).out 3 1).mp hcont

/-- **Equivalence of the El-Zahar–Erdős and Nguyen–Scott–Seymour conjectures**:
`SimpleGraph.ElZaharErdosConjecture` holds if and only if `Digraph.NguyenScottSeymourConjecture`
holds. -/
theorem elZaharErdosConjecture_iff_nguyenScottSeymourConjecture :
    SimpleGraph.ElZaharErdosConjecture ↔ NguyenScottSeymourConjecture :=
  ⟨nguyenScottSeymourConjecture_of_elZaharErdosConjecture,
    elZaharErdosConjecture_of_nguyenScottSeymourConjecture⟩

end Equivalence

end Papers.arxiv_2307_04446
