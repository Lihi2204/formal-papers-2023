module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dodongeh, A. Moussavi, R. Nikandish,
   "Strong resolving graph of the intersection graph in commutative rings", arXiv:2309.13284 (v1),
   https://arxiv.org/abs/2309.13284. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongResolving
public import PaperLib.RingTheory.Ideal.IntersectionGraph

/-!
# Strong Resolving Graph of the Ideal Intersection Graph: Non-Reduced Case

This module formalizes Section 3 (Part 1) of E. Dodongeh, A. Moussavi, and R. Nikandish,
"Strong resolving graph of the intersection graph in commutative rings" (`arXiv:2309.13284v1`,
`main.tex`), treating finite direct products of local Artinian
principal ideal rings that are not fields.

## Main declarations

* `Papers.arxiv_2309_13284.sameSupport`,
  `Papers.arxiv_2309_13284.sameSupport_def`,
  `Papers.arxiv_2309_13284.sameSupport_iff`,
  `Papers.arxiv_2309_13284.sameSupport_equivalence`,
  `Papers.arxiv_2309_13284.adj_of_sameSupport`,
  `Papers.arxiv_2309_13284.neighborSet_eq_of_sameSupport`,
  `Papers.arxiv_2309_13284.card_quotient_sameSupport`,
  `Papers.arxiv_2309_13284.zeroCompCount`,
  `Papers.arxiv_2309_13284.zeroCompCount_def`: support-equivalence relation on proper
  nonzero ideals, twin-vertex properties in `Ideal.intersectionGraph R`, quotient cardinality
  `2 ^ m - 1`, and zero-component count.
* `Papers.arxiv_2309_13284.dimprod4_vertex`,
  `Papers.arxiv_2309_13284.dimprod4_adj_of_sameSupport`,
  `Papers.arxiv_2309_13284.dimprod4_adj_of_not_sameSupport`: full characterization of the
  vertex set and adjacency relation of `(Ideal.intersectionGraph R).strongResolvingVertexGraph`.
* `Papers.arxiv_2309_13284.nonZeroCompSubgraph`,
  `Papers.arxiv_2309_13284.nonZeroCompSubgraph_def`,
  `Papers.arxiv_2309_13284.nonZeroCompSubgraph_verts`,
  `Papers.arxiv_2309_13284.nonZeroCompSubgraph_adj`,
  `Papers.arxiv_2309_13284.nonZeroCompSubgraph_coe_adj`,
  `Papers.arxiv_2309_13284.dimprod5`,
  `Papers.arxiv_2309_13284.dimprod5_iso`,
  `Papers.arxiv_2309_13284.dimprod5_connected`: disjoint-sum decomposition of
  `(Ideal.intersectionGraph R).strongResolvingVertexGraph` into a complete graph and a connected
  induced subgraph on vertices with at least one zero component.
* `Papers.arxiv_2309_13284.dimprod6`: exact independence number `2 ^ (m - 1)` of
  `(Ideal.intersectionGraph R).strongResolvingVertexGraph`.
* `Papers.arxiv_2309_13284.isomorphism3`: exact strong metric dimension of
  `Ideal.intersectionGraph R`.

## Source correspondence

* `main.tex` (Section 3, Part 1):
  * `\label{dimfin1}`: `sameSupport`, `sameSupport_def`, `sameSupport_iff`,
    `sameSupport_equivalence`, `adj_of_sameSupport`, `neighborSet_eq_of_sameSupport`,
    `card_quotient_sameSupport`, `zeroCompCount`, `zeroCompCount_def`.
  * `\label{dimprod4}`: `dimprod4_vertex`, `dimprod4_adj_of_sameSupport`,
    `dimprod4_adj_of_not_sameSupport`.
  * `\label{dimprod5}`: `nonZeroCompSubgraph`, `nonZeroCompSubgraph_def`,
    `nonZeroCompSubgraph_verts`, `nonZeroCompSubgraph_adj`, `nonZeroCompSubgraph_coe_adj`,
    `dimprod5`, `dimprod5_iso`, `dimprod5_connected`.
  * `\label{dimprod6}`: `dimprod6`.
  * `\label{isomorphism3}`: `isomorphism3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_13284

universe u

/-! ### 1. Support Equivalence and Zero-Component Count -/

section SupportEquivalence

/-- Two proper nonzero ideals of `R` have the same support under `e : R ≃+* ∀ i, S i`
if their images under `e` vanish at the exact same coordinates. -/
@[expose] def sameSupport {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I J : Ideal.nonTrivialIdeals R) : Prop :=
  ∀ i, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i = ⊥ ↔
    Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) i = ⊥

/-- Definitional unfolding of `sameSupport`. -/
theorem sameSupport_def {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I J : Ideal.nonTrivialIdeals R) :
    sameSupport e I J ↔
      ∀ i, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i = ⊥ ↔
        Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) i = ⊥ :=
  Iff.rfl

/-- Coordinate characterization of `sameSupport`. -/
@[simp, grind =]
theorem sameSupport_iff {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I J : Ideal.nonTrivialIdeals R) :
    sameSupport e I J ↔
      ∀ i, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i = ⊥ ↔
        Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) i = ⊥ :=
  Iff.rfl

/-- `sameSupport e` is an equivalence relation on `Ideal.nonTrivialIdeals R`. -/
theorem sameSupport_equivalence {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) : Equivalence (sameSupport e) where
  refl _ _ := Iff.rfl
  symm h i := (h i).symm
  trans h1 h2 i := (h1 i).trans (h2 i)

private noncomputable def supportFinset {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I : Ideal.nonTrivialIdeals R) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦
    Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥

private lemma mem_supportFinset {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I : Ideal.nonTrivialIdeals R) (i : Fin m) :
    i ∈ supportFinset e I ↔
      Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
  classical
  rw [supportFinset, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

private lemma sameSupport_iff_supportFinset_eq {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I J : Ideal.nonTrivialIdeals R) :
    sameSupport e I J ↔ supportFinset e I = supportFinset e J := by
  rw [sameSupport_def, Finset.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mem_supportFinset, mem_supportFinset, not_iff_not]

private lemma supportFinset_nonempty {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I : Ideal.nonTrivialIdeals R) :
    (supportFinset e I).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hpi : Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) = ⊥ := by
    ext1 i
    by_contra hne
    have hi : i ∈ supportFinset e I := (mem_supportFinset e I i).mpr hne
    rw [hemp] at hi
    exact Finset.notMem_empty i hi
  have hmap : I.1.map (e : R →+* ∀ i, S i) = ⊥ := by
    rw [← Ideal.piOrderIso.symm_apply_apply (I.1.map (e : R →+* ∀ i, S i)), hpi,
      Ideal.piOrderIso_symm_apply, Ideal.pi_bot]
  exact (Ideal.ringEquivIntersectionGraphCongr e I).2.1 hmap

private lemma exists_nonTrivialIdeal_supportFinset_eq {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i)
    {A : Finset (Fin m)} (hA : A.Nonempty) :
    ∃ I : Ideal.nonTrivialIdeals R, supportFinset e I = A := by
  classical
  let J : (i : Fin m) → Ideal (S i) :=
    fun i ↦ if i ∈ A then IsLocalRing.maximalIdeal (S i) else ⊥
  obtain ⟨i₀, hi₀⟩ := hA
  have hM₀ := IsLocalRing.maximalIdeal_mem_nonTrivialIdeals (hnotfield i₀)
  have hJ_bot : Ideal.pi J ≠ ⊥ := by
    rw [ne_eq, Ideal.pi_eq_bot_iff]
    intro hbot
    have h0 : J i₀ = ⊥ := congrFun hbot i₀
    simp only [J, hi₀, ↓reduceIte] at h0
    exact hM₀.1 h0
  have hJ_top : Ideal.pi J ≠ ⊤ := by
    rw [ne_eq, Ideal.pi_eq_top_iff]
    intro htop
    have h0 : J i₀ = ⊤ := congrFun htop i₀
    simp only [J, hi₀, ↓reduceIte] at h0
    exact hM₀.2 h0
  let I : Ideal.nonTrivialIdeals R :=
    (Ideal.ringEquivIntersectionGraphCongr e).symm ⟨Ideal.pi J, hJ_bot, hJ_top⟩
  have hmap : I.1.map (e : R →+* ∀ i, S i) = Ideal.pi J := by
    change ((Ideal.ringEquivIntersectionGraphCongr e I : Ideal (∀ i, S i))) = Ideal.pi J
    rw [Ideal.ringEquivIntersectionGraphCongr_apply]
    exact congrArg Subtype.val ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)
  refine ⟨I, Finset.ext fun i ↦ ?_⟩
  rw [mem_supportFinset, hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
  by_cases hi : i ∈ A
  · simp only [J, hi, ↓reduceIte, iff_true]
    exact (IsLocalRing.maximalIdeal_mem_nonTrivialIdeals (hnotfield i)).1
  · simp [J, hi]

private lemma adj_pi_iff_exists_inf_ne_bot {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I J : Ideal.nonTrivialIdeals R) :
    (Ideal.intersectionGraph R).Adj I J ↔
      I ≠ J ∧ ∃ i, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i ⊓
        Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
  let f := Ideal.ringEquivIntersectionGraphCongr e
  rw [← f.map_rel_iff, Ideal.intersectionGraph_adj, f.injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  have hI : (f I).1 = Ideal.pi (Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i))) :=
    (Ideal.piOrderIso.symm_apply_apply _).symm
  have hJ : (f J).1 = Ideal.pi (Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i))) :=
    (Ideal.piOrderIso.symm_apply_apply _).symm
  rw [hI, hJ, Ideal.pi_inf_ne_bot_iff]

/-- Distinct proper nonzero ideals with the same support are adjacent in
`Ideal.intersectionGraph R`. -/
theorem adj_of_sameSupport {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (e : R ≃+* ∀ i, S i) {I J : Ideal.nonTrivialIdeals R}
    (hne : I ≠ J) (hsame : sameSupport e I J) :
    (Ideal.intersectionGraph R).Adj I J := by
  rw [adj_pi_iff_exists_inf_ne_bot e]
  refine ⟨hne, ?_⟩
  obtain ⟨i, hi⟩ := supportFinset_nonempty e I
  rw [mem_supportFinset] at hi
  have hj : Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ :=
    mt (hsame i).mpr hi
  exact ⟨i, IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing hi hj⟩

private lemma adj_iff_of_sameSupport_of_ne {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (e : R ≃+* ∀ i, S i) {I J K : Ideal.nonTrivialIdeals R}
    (hsame : sameSupport e I J) (hIK : I ≠ K) (hJK : J ≠ K) :
    (Ideal.intersectionGraph R).Adj I K ↔ (Ideal.intersectionGraph R).Adj J K := by
  rw [adj_pi_iff_exists_inf_ne_bot e, adj_pi_iff_exists_inf_ne_bot e]
  refine ⟨fun ⟨_, i, hi⟩ ↦ ⟨hJK, i, ?_⟩, fun ⟨_, i, hi⟩ ↦ ⟨hIK, i, ?_⟩⟩
  · have hIi : Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
      intro hbot
      rw [hbot, bot_inf_eq] at hi
      exact hi rfl
    have hKi : Ideal.piOrderIso (K.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
      intro hbot
      rw [hbot, inf_bot_eq] at hi
      exact hi rfl
    exact IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing (mt (hsame i).mpr hIi) hKi
  · have hJi : Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
      intro hbot
      rw [hbot, bot_inf_eq] at hi
      exact hi rfl
    have hKi : Ideal.piOrderIso (K.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
      intro hbot
      rw [hbot, inf_bot_eq] at hi
      exact hi rfl
    exact IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing (mt (hsame i).mp hJi) hKi

/-- Distinct proper nonzero ideals with the same support are true twins in
`Ideal.intersectionGraph R`: their open neighborhoods outside `{I, J}` coincide. -/
theorem neighborSet_eq_of_sameSupport {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (e : R ≃+* ∀ i, S i) {I J : Ideal.nonTrivialIdeals R}
    (hne : I ≠ J) (hsame : sameSupport e I J) :
    (Ideal.intersectionGraph R).neighborSet I \ {J} =
      (Ideal.intersectionGraph R).neighborSet J \ {I} := by
  have hadjIJ : (Ideal.intersectionGraph R).Adj I J := adj_of_sameSupport e hne hsame
  have hclosed : insert I ((Ideal.intersectionGraph R).neighborSet I) =
      insert J ((Ideal.intersectionGraph R).neighborSet J) := by
    ext K
    simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
    by_cases hKI : K = I
    · subst hKI
      exact iff_of_true (Or.inl rfl) (Or.inr hadjIJ.symm)
    · by_cases hKJ : K = J
      · subst hKJ
        exact iff_of_true (Or.inr hadjIJ) (Or.inl rfl)
      · have hadj := adj_iff_of_sameSupport_of_ne e hsame (Ne.symm hKI) (Ne.symm hKJ)
        exact ⟨fun h ↦ Or.inr (hadj.mp (h.resolve_left hKI)),
          fun h ↦ Or.inr (hadj.mpr (h.resolve_left hKJ))⟩
  ext K
  have hK := congrArg (fun s : Set (Ideal.nonTrivialIdeals R) ↦ K ∈ s) hclosed
  simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet] at hK
  simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨hIK, hKJ⟩ ↦ ⟨?_, hIK.ne.symm⟩, fun ⟨hJK, hKI⟩ ↦ ⟨?_, hJK.ne.symm⟩⟩
  · rcases hK.mp (Or.inr hIK) with rfl | hJK
    · exact absurd rfl hKJ
    · exact hJK
  · rcases hK.mpr (Or.inr hJK) with rfl | hIK
    · exact absurd rfl hKI
    · exact hIK

private noncomputable def quotientSameSupportEquivNonemptyFinset {m : ℕ} {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i) :
    Quotient ⟨sameSupport e, sameSupport_equivalence e⟩ ≃
      {A : Finset (Fin m) // A.Nonempty} where
  toFun := Quotient.lift (fun I ↦ ⟨supportFinset e I, supportFinset_nonempty e I⟩)
    (fun _ _ h ↦ Subtype.ext ((sameSupport_iff_supportFinset_eq e _ _).mp h))
  invFun A := Quotient.mk _
    (Classical.choose (exists_nonTrivialIdeal_supportFinset_eq hnotfield e A.2))
  left_inv := by
    refine Quotient.ind fun I ↦ Quotient.sound ?_
    change sameSupport e _ I
    rw [sameSupport_iff_supportFinset_eq]
    exact Classical.choose_spec
      (exists_nonTrivialIdeal_supportFinset_eq hnotfield e (supportFinset_nonempty e I))
  right_inv A := Subtype.ext
    (Classical.choose_spec (exists_nonTrivialIdeal_supportFinset_eq hnotfield e A.2))

private def nonemptyFinsetEquivEraseEmpty (m : ℕ) :
    {A : Finset (Fin m) // A.Nonempty} ≃
      ↥((Finset.univ : Finset (Finset (Fin m))).erase ∅) where
  toFun A := ⟨A.1, Finset.mem_erase.mpr ⟨A.2.ne_empty, Finset.mem_univ A.1⟩⟩
  invFun A := ⟨A.1, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp A.2).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of support-equivalence classes of proper nonzero ideals of `R` equals
`2 ^ m - 1`. -/
theorem card_quotient_sameSupport {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i) :
    Nat.card (Quotient ⟨sameSupport e, sameSupport_equivalence e⟩) = 2 ^ m - 1 := by
  have h1 : Nat.card (Quotient ⟨sameSupport e, sameSupport_equivalence e⟩) =
      Nat.card ↥((Finset.univ : Finset (Finset (Fin m))).erase ∅) :=
    Nat.card_congr ((quotientSameSupportEquivNonemptyFinset hnotfield e).trans
      (nonemptyFinsetEquivEraseEmpty m))
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- Number of coordinates `i : Fin m` at which the image of `I` under `e` vanishes. -/
@[expose] noncomputable def zeroCompCount {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I : Ideal.nonTrivialIdeals R) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦
    Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i = ⊥).card

/-- Definitional unfolding of `zeroCompCount`. -/
theorem zeroCompCount_def {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    (e : R ≃+* ∀ i, S i) (I : Ideal.nonTrivialIdeals R) :
    zeroCompCount e I =
      (by
        classical
        exact (Finset.univ.filter fun i : Fin m ↦
          Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i = ⊥).card) :=
  rfl

end SupportEquivalence

/-! ### 2. Structure of the Strong Resolving Graph -/

section StrongResolvingStructure

private lemma one_le_edist_of_ne {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    1 ≤ G.edist u v := by
  by_cases htop : G.edist u v = ⊤
  · rw [htop]
    exact le_top
  · have h : ((G.edist u v).toNat : ℕ∞) = G.edist u v := ENat.natCast_toNat htop
    have hne0 : (G.edist u v).toNat ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at h
      exact hne (SimpleGraph.edist_eq_zero_iff.mp h.symm)
    rw [← h]
    exact Nat.cast_le.mpr (Nat.pos_of_ne_zero hne0)

private lemma edist_eq_two_of_ne_of_not_adj_of_edist_le_two {V : Type*} {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) (hnotadj : ¬ G.Adj u v) (hle : G.edist u v ≤ 2) :
    G.edist u v = 2 := by
  by_cases htop : G.edist u v = ⊤
  · rw [htop] at hle
    exact absurd hle (by decide)
  · have h : ((G.edist u v).toNat : ℕ∞) = G.edist u v := ENat.natCast_toNat htop
    have hle' : (G.edist u v).toNat ≤ 2 := Nat.cast_le.mp (h ▸ hle)
    have hn_ne0 : (G.edist u v).toNat ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at h
      exact hne (SimpleGraph.edist_eq_zero_iff.mp h.symm)
    have hn_ne1 : (G.edist u v).toNat ≠ 1 := by
      intro h1
      rw [h1, Nat.cast_one] at h
      exact hnotadj (SimpleGraph.edist_eq_one_iff_adj.mp h.symm)
    have hn2 : (G.edist u v).toNat = 2 := by omega
    rw [← h, hn2]
    rfl

private lemma mutuallyMaximallyDistant_of_neighborSet_sdiff_eq {V : Type*} {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) (hN : G.neighborSet u \ {v} = G.neighborSet v \ {u}) :
    G.MutuallyMaximallyDistant u v := by
  refine ⟨hne, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases hwv : w = v
    · subst hwv
      simp
    · have hw_mem : w ∈ G.neighborSet v \ {u} := hN ▸ ⟨hw, hwv⟩
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hw_mem.1]
      exact one_le_edist_of_ne hne
  · by_cases hwu : w = u
    · subst hwu
      simp
    · have hw_mem : w ∈ G.neighborSet u \ {v} := hN.symm ▸ ⟨hw, hwu⟩
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hw_mem.1]
      exact one_le_edist_of_ne hne

private lemma intersectionGraph_edist_le_two {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i) :
    ∀ u v : Ideal.nonTrivialIdeals R, (Ideal.intersectionGraph R).edist u v ≤ 2 := by
  have hpi := (Ideal.intersectionGraph_pi_connected_and_edist_le_two S
    (Or.inr ⟨by simpa using hm, ⟨⟨0, by omega⟩, _,
      IsLocalRing.maximalIdeal_mem_nonTrivialIdeals (hnotfield _)⟩⟩)).2
  intro u v
  let f := Ideal.ringEquivIntersectionGraphCongr e
  rw [← f.edist_eq u v]
  exact hpi (f u) (f v)

private lemma intersectionGraph_ediam_le_two {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i) :
    (Ideal.intersectionGraph R).ediam ≤ 2 :=
  SimpleGraph.ediam_le_of_edist_le (intersectionGraph_edist_le_two hm hnotfield e)

private lemma mem_strongResolvingVertex_of_exists_eq_bot {m : ℕ} (hm : 2 ≤ m)
    {S : Fin m → Type*} {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) {I : Ideal.nonTrivialIdeals R}
    (hzero : ∃ i₀, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i₀ = ⊥) :
    I ∈ (Ideal.intersectionGraph R).strongResolvingVertex := by
  rw [SimpleGraph.mem_strongResolvingVertex]
  let A : ∀ i, Ideal (S i) := Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i))
  have hI_map : I.1.map (e : R →+* ∀ i, S i) = Ideal.pi A :=
    (Ideal.piOrderIso.symm_apply_apply _).symm
  obtain ⟨i₁, hi₁⟩ := supportFinset_nonempty e I
  rw [mem_supportFinset] at hi₁
  have hi₁' : A i₁ ≠ ⊥ := hi₁
  have hJ_mem : Ideal.pi (Ideal.idealComplement A) ∈ Ideal.nonTrivialIdeals (∀ i, S i) :=
    Ideal.pi_idealComplement_mem_nonTrivialIdeals hzero ⟨i₁, hi₁'⟩
  let J : Ideal.nonTrivialIdeals R :=
    (Ideal.ringEquivIntersectionGraphCongr e).symm ⟨Ideal.pi (Ideal.idealComplement A), hJ_mem⟩
  have hJ_map : J.1.map (e : R →+* ∀ i, S i) = Ideal.pi (Ideal.idealComplement A) := by
    change ((Ideal.ringEquivIntersectionGraphCongr e J : Ideal (∀ i, S i))) = _
    rw [Ideal.ringEquivIntersectionGraphCongr_apply]
    exact congrArg Subtype.val ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)
  have hne : I ≠ J := by
    intro heq
    have hpi : Ideal.pi A = Ideal.pi (Ideal.idealComplement A) := by
      rw [← hI_map, ← hJ_map, heq]
    rw [Ideal.pi_inj] at hpi
    have h1 : A i₁ = Ideal.idealComplement A i₁ := congrFun hpi i₁
    simp only [Ideal.idealComplement_apply, hi₁', ↓reduceIte] at h1
  have hnotadj : ¬ (Ideal.intersectionGraph R).Adj I J := by
    rw [adj_pi_iff_exists_inf_ne_bot e]
    rintro ⟨_, k, hk⟩
    have hk' : A k ⊓ Ideal.idealComplement A k ≠ ⊥ := by
      change A k ⊓ Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) k ≠ ⊥ at hk
      rw [hJ_map, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply] at hk
      exact hk
    have hbot : A k ⊓ Ideal.idealComplement A k = ⊥ :=
      congrFun (Ideal.inf_idealComplement A) k
    exact hk' hbot
  exact ⟨J, SimpleGraph.MutuallyMaximallyDistant.of_edist_eq_two_of_ediam_le_two
    (edist_eq_two_of_ne_of_not_adj_of_edist_le_two hne hnotadj
      (intersectionGraph_edist_le_two hm hnotfield e I J))
    (intersectionGraph_ediam_le_two hm hnotfield e)⟩

/-- Every proper nonzero ideal of `R` is a strong resolving vertex of
`Ideal.intersectionGraph R`. -/
theorem dimprod4_vertex {m : ℕ} (hm : 2 ≤ m) (S : Fin m → Type*)
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ∀ i, S i)) :
    (Ideal.intersectionGraph R).strongResolvingVertex = Set.univ := by
  classical
  obtain ⟨e⟩ := hR
  rw [Set.eq_univ_iff_forall]
  intro I
  let A : ∀ i, Ideal (S i) := Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i))
  have hI_map : I.1.map (e : R →+* ∀ i, S i) = Ideal.pi A :=
    (Ideal.piOrderIso.symm_apply_apply _).symm
  by_cases hzero : ∃ i₀, A i₀ = ⊥
  · exact mem_strongResolvingVertex_of_exists_eq_bot hm hnotfield e hzero
  · push Not at hzero
    rw [SimpleGraph.mem_strongResolvingVertex]
    have hA_top : A ≠ ⊤ := by
      intro htop
      apply (Ideal.ringEquivIntersectionGraphCongr e I).2.2
      change I.1.map (e : R →+* ∀ i, S i) = ⊤
      rw [hI_map, htop, Ideal.pi_top]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, A i₀ ≠ ⊤ := by
      by_contra h
      push Not at h
      exact hA_top (funext h)
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin m, i₁ ≠ i₀ :=
      Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i₀
    let B : ∀ i, Ideal (S i) :=
      if A i₁ = ⊤ then Function.update A i₁ (IsLocalRing.maximalIdeal (S i₁))
      else Function.update A i₀ ⊤
    have hB_ne_A : B ≠ A := by
      by_cases h1 : A i₁ = ⊤
      · intro heq
        have hval := congrFun heq i₁
        simp only [B, h1, ↓reduceIte, Function.update_self] at hval
        exact (IsLocalRing.maximalIdeal_mem_nonTrivialIdeals (hnotfield i₁)).2 hval
      · intro heq
        have hval := congrFun heq i₀
        simp only [B, h1, ↓reduceIte, Function.update_self] at hval
        exact hi₀ hval.symm
    have hB_ne_bot : Ideal.pi B ≠ ⊥ := by
      rw [ne_eq, Ideal.pi_eq_bot_iff]
      intro hbot
      have h0 : B i₀ = ⊥ := congrFun hbot i₀
      by_cases h1 : A i₁ = ⊤
      · simp only [B, h1, ↓reduceIte, Function.update_of_ne hi₁.symm] at h0
        exact hzero i₀ h0
      · simp only [B, h1, ↓reduceIte, Function.update_self] at h0
        exact top_ne_bot h0
    have hB_ne_top : Ideal.pi B ≠ ⊤ := by
      rw [ne_eq, Ideal.pi_eq_top_iff]
      intro htop
      have hval : B i₁ = ⊤ := congrFun htop i₁
      by_cases h1 : A i₁ = ⊤
      · simp only [B, h1, ↓reduceIte, Function.update_self] at hval
        exact (IsLocalRing.maximalIdeal_mem_nonTrivialIdeals (hnotfield i₁)).2 hval
      · simp only [B, h1, ↓reduceIte, Function.update_of_ne hi₁] at hval
    let J : Ideal.nonTrivialIdeals R :=
      (Ideal.ringEquivIntersectionGraphCongr e).symm ⟨Ideal.pi B, hB_ne_bot, hB_ne_top⟩
    have hJ_map : J.1.map (e : R →+* ∀ i, S i) = Ideal.pi B := by
      change ((Ideal.ringEquivIntersectionGraphCongr e J : Ideal (∀ i, S i))) = Ideal.pi B
      rw [Ideal.ringEquivIntersectionGraphCongr_apply]
      exact congrArg Subtype.val ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)
    have hne : I ≠ J := by
      intro heq
      apply hB_ne_A
      rw [← Ideal.pi_inj, ← hI_map, ← hJ_map, heq]
    have hsame : sameSupport e I J := by
      intro i
      have hBi : Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) i = B i := by
        rw [hJ_map, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
      rw [hBi]
      have hB_ne : B i ≠ ⊥ := by
        by_cases h1 : A i₁ = ⊤ <;> simp only [B, h1, ↓reduceIte]
        · by_cases hi : i = i₁
          · subst hi
            simp only [Function.update_self]
            exact (IsLocalRing.maximalIdeal_mem_nonTrivialIdeals (hnotfield i)).1
          · simp only [Function.update_of_ne hi]
            exact hzero i
        · by_cases hi : i = i₀
          · subst hi
            simp
          · simp only [Function.update_of_ne hi]
            exact hzero i
      exact iff_of_false (hzero i) hB_ne
    exact ⟨J, mutuallyMaximallyDistant_of_neighborSet_sdiff_eq hne
      (neighborSet_eq_of_sameSupport e hne hsame)⟩

/-- Distinct strong resolving vertices with the same support are adjacent in
`(Ideal.intersectionGraph R).strongResolvingVertexGraph`. -/
theorem dimprod4_adj_of_sameSupport {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (e : R ≃+* ∀ i, S i)
    (I J : (Ideal.intersectionGraph R).strongResolvingVertex)
    (hne : I ≠ J) (hsame : sameSupport e I.1 J.1) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj I J := by
  rw [SimpleGraph.strongResolvingVertexGraph_adj]
  have hne' : I.1 ≠ J.1 := Subtype.coe_ne_coe.mpr hne
  exact mutuallyMaximallyDistant_of_neighborSet_sdiff_eq hne'
    (neighborSet_eq_of_sameSupport e hne' hsame)

private lemma not_mutuallyMaximallyDistant_of_ne_bot_of_eq_bot {m : ℕ} (hm : 2 ≤ m)
    {S : Fin m → Type*} {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) {I J : Ideal.nonTrivialIdeals R}
    (hadj : (Ideal.intersectionGraph R).Adj I J) {k : Fin m}
    (hIk : Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) k ≠ ⊥)
    (hJk : Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i)) k = ⊥) :
    ¬ (Ideal.intersectionGraph R).MutuallyMaximallyDistant I J := by
  let B : ∀ i, Ideal (S i) := Ideal.piOrderIso (J.1.map (e : R →+* ∀ i, S i))
  have hJ_map : J.1.map (e : R →+* ∀ i, S i) = Ideal.pi B :=
    (Ideal.piOrderIso.symm_apply_apply _).symm
  obtain ⟨j, hj⟩ := supportFinset_nonempty e J
  rw [mem_supportFinset] at hj
  have hj' : B j ≠ ⊥ := hj
  have hK_mem : Ideal.pi (Ideal.idealComplement B) ∈ Ideal.nonTrivialIdeals (∀ i, S i) :=
    Ideal.pi_idealComplement_mem_nonTrivialIdeals ⟨k, hJk⟩ ⟨j, hj'⟩
  let K : Ideal.nonTrivialIdeals R :=
    (Ideal.ringEquivIntersectionGraphCongr e).symm ⟨Ideal.pi (Ideal.idealComplement B), hK_mem⟩
  have hK_map : K.1.map (e : R →+* ∀ i, S i) = Ideal.pi (Ideal.idealComplement B) := by
    change ((Ideal.ringEquivIntersectionGraphCongr e K : Ideal (∀ i, S i))) = _
    rw [Ideal.ringEquivIntersectionGraphCongr_apply]
    exact congrArg Subtype.val ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)
  have hJK_disj : J.1 ⊓ K.1 = ⊥ := by
    apply e.idealComapOrderIso.symm.injective
    change e.idealComapOrderIso.symm (J.1 ⊓ K.1) = e.idealComapOrderIso.symm ⊥
    rw [OrderIso.map_inf e.idealComapOrderIso.symm, OrderIso.map_bot]
    change J.1.map (e : R →+* ∀ i, S i) ⊓ K.1.map (e : R →+* ∀ i, S i) = ⊥
    rw [hJ_map, hK_map, Ideal.pi_inf, Ideal.inf_idealComplement, Ideal.pi_bot]
  have hIK_ne : I ≠ K := by
    intro hIK
    rw [hIK] at hadj
    exact hadj.2 (inf_comm J.1 K.1 ▸ hJK_disj)
  have hIK_adj : (Ideal.intersectionGraph R).Adj I K := by
    rw [adj_pi_iff_exists_inf_ne_bot e]
    refine ⟨hIK_ne, k, ?_⟩
    have hKk : Ideal.piOrderIso (K.1.map (e : R →+* ∀ i, S i)) k = ⊤ := by
      rw [hK_map, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
      simp [B, hJk]
    rw [hKk, inf_top_eq]
    exact hIk
  have hJK_ne : J ≠ K := by
    intro heq
    have hpi : Ideal.pi B = Ideal.pi (Ideal.idealComplement B) := by
      rw [← hJ_map, ← hK_map, heq]
    rw [Ideal.pi_inj] at hpi
    have h1 : B j = Ideal.idealComplement B j := congrFun hpi j
    simp only [Ideal.idealComplement_apply, hj', ↓reduceIte] at h1
  have hJK_notadj : ¬ (Ideal.intersectionGraph R).Adj J K := by
    rw [Ideal.intersectionGraph_adj]
    rintro ⟨_, h⟩
    exact h hJK_disj
  have hJK_edist : (Ideal.intersectionGraph R).edist J K = 2 :=
    edist_eq_two_of_ne_of_not_adj_of_edist_le_two hJK_ne hJK_notadj
      (intersectionGraph_edist_le_two hm hnotfield e J K)
  exact SimpleGraph.not_mutuallyMaximallyDistant_of_adj_of_edist_eq_two hadj hIK_adj hJK_edist

/-- Strong resolving vertices with distinct supports are adjacent in
`(Ideal.intersectionGraph R).strongResolvingVertexGraph` if and only if they are not adjacent
in `Ideal.intersectionGraph R`. -/
theorem dimprod4_adj_of_not_sameSupport {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i)
    (I J : (Ideal.intersectionGraph R).strongResolvingVertex)
    (hne : ¬ sameSupport e I.1 J.1) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj I J ↔
      ¬ (Ideal.intersectionGraph R).Adj I.1 J.1 := by
  rw [SimpleGraph.strongResolvingVertexGraph_adj]
  refine ⟨fun hmmd hadj ↦ ?_, fun hnotadj ↦ ?_⟩
  · rw [sameSupport_def, not_forall] at hne
    obtain ⟨k, hk⟩ := hne
    by_cases hIk : Ideal.piOrderIso (I.1.1.map (e : R →+* ∀ i, S i)) k = ⊥
    · have hJk : Ideal.piOrderIso (J.1.1.map (e : R →+* ∀ i, S i)) k ≠ ⊥ :=
        fun h ↦ hk (iff_of_true hIk h)
      exact not_mutuallyMaximallyDistant_of_ne_bot_of_eq_bot hm hnotfield e
        hadj.symm hJk hIk hmmd.symm
    · have hJk : Ideal.piOrderIso (J.1.1.map (e : R →+* ∀ i, S i)) k = ⊥ := by
        by_contra hneJ
        exact hk (iff_of_false hIk hneJ)
      exact not_mutuallyMaximallyDistant_of_ne_bot_of_eq_bot hm hnotfield e
        hadj hIk hJk hmmd
  · have hne_val : I.1 ≠ J.1 := fun heq ↦ hne (heq ▸ (sameSupport_equivalence e).refl I.1)
    exact SimpleGraph.MutuallyMaximallyDistant.of_edist_eq_two_of_ediam_le_two
      (edist_eq_two_of_ne_of_not_adj_of_edist_le_two hne_val hnotadj
        (intersectionGraph_edist_le_two hm hnotfield e I.1 J.1))
      (intersectionGraph_ediam_le_two hm hnotfield e)

end StrongResolvingStructure

/-! ### 3. Disjoint-Sum Decomposition of the Strong Resolving Graph -/

section StrongResolvingDecomposition

/-- Induced subgraph of `(Ideal.intersectionGraph R).strongResolvingVertexGraph` on vertices
having at least one zero component under `e`. -/
@[expose] noncomputable def nonZeroCompSubgraph {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.Subgraph :=
  (⊤ : (Ideal.intersectionGraph R).strongResolvingVertexGraph.Subgraph).induce
    {I | 0 < zeroCompCount e I.1}

/-- Definitional unfolding of `nonZeroCompSubgraph`. -/
theorem nonZeroCompSubgraph_def {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i) :
    nonZeroCompSubgraph e =
      (⊤ : (Ideal.intersectionGraph R).strongResolvingVertexGraph.Subgraph).induce
        {I | 0 < zeroCompCount e I.1} :=
  rfl

/-- Vertex set characterization for `nonZeroCompSubgraph`. -/
@[simp, grind =]
theorem nonZeroCompSubgraph_verts {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i) :
    (nonZeroCompSubgraph e).verts = {I | 0 < zeroCompCount e I.1} :=
  rfl

/-- Adjacency characterization for `nonZeroCompSubgraph`. -/
@[simp, grind =]
theorem nonZeroCompSubgraph_adj {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i)
    (u v : (Ideal.intersectionGraph R).strongResolvingVertex) :
    (nonZeroCompSubgraph e).Adj u v ↔
      0 < zeroCompCount e u.1 ∧ 0 < zeroCompCount e v.1 ∧
        (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj u v := by
  simp [nonZeroCompSubgraph_def]

/-- Adjacency characterization for `(nonZeroCompSubgraph e).coe`. -/
theorem nonZeroCompSubgraph_coe_adj {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i)
    (u v : (nonZeroCompSubgraph e).verts) :
    (nonZeroCompSubgraph e).coe.Adj u v ↔
      (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj u.1 v.1 :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨u.2, v.2, h⟩⟩

private lemma zeroCompCount_eq_zero_iff {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i)
    (I : Ideal.nonTrivialIdeals R) :
    zeroCompCount e I = 0 ↔
      ∀ i, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
  classical
  rw [zeroCompCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

private lemma zeroCompCount_pos_iff {m : ℕ} {S : Fin m → Type*} {R : Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i)
    (I : Ideal.nonTrivialIdeals R) :
    0 < zeroCompCount e I ↔
      ∃ i, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i = ⊥ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, zeroCompCount_eq_zero_iff]
  push Not
  rfl

private noncomputable def idealEquivUnitSumNeBot (R : Type*) [Semiring R] :
    Ideal R ≃ Unit ⊕ {J : Ideal R // J ≠ ⊥} where
  toFun J := by
    classical
    exact if h : J = ⊥ then Sum.inl () else Sum.inr ⟨J, h⟩
  invFun
    | Sum.inl () => ⊥
    | Sum.inr J => J.1
  left_inv J := by
    classical
    by_cases h : J = ⊥ <;> simp [h]
  right_inv := by
    classical
    rintro (⟨⟩ | ⟨J, hJ⟩)
    · simp
    · simp [hJ]

private lemma card_ideal_ne_bot {R : Type*} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [IsPrincipalIdealRing R] :
    Nat.card {J : Ideal R // J ≠ ⊥} = Nat.card (Ideal.nonTrivialIdeals R) + 1 := by
  have hfin : Finite (Ideal R) :=
    IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing
  have hfin_ne : Finite {J : Ideal R // J ≠ ⊥} := Subtype.finite
  have h1 : Nat.card (Ideal R) = 1 + Nat.card {J : Ideal R // J ≠ ⊥} := by
    rw [Nat.card_congr (idealEquivUnitSumNeBot R), Nat.card_sum, Nat.card_unique]
  have h2 := IsLocalRing.card_ideal_eq_nonTrivial_add_two (R := R)
  omega

private lemma pi_ne_bot_of_forall_ne_bot {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    [∀ i, CommRing (S i)] (T : ∀ i, {J : Ideal (S i) // J ≠ ⊥}) :
    Ideal.pi (fun i ↦ (T i).1) ≠ ⊥ := by
  rw [ne_eq, Ideal.pi_eq_bot_iff]
  intro hbot
  exact (T ⟨0, by omega⟩).2 (congrFun hbot ⟨0, by omega⟩)

private lemma pi_ne_top_of_ne_topTuple {m : ℕ} {S : Fin m → Type*}
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] {T : ∀ i, {J : Ideal (S i) // J ≠ ⊥}}
    (hT : T ≠ fun _ ↦ ⟨⊤, top_ne_bot⟩) :
    Ideal.pi (fun i ↦ (T i).1) ≠ ⊤ := by
  rw [ne_eq, Ideal.pi_eq_top_iff]
  intro htop
  apply hT
  ext1 i
  exact Subtype.ext (congrFun htop i)

private lemma card_zeroFree_eq {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) :
    Nat.card {I : (Ideal.intersectionGraph R).strongResolvingVertex // zeroCompCount e I.1 = 0} =
      (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1 := by
  classical
  have hfin_ideal : ∀ i, Finite (Ideal (S i)) := fun i ↦
    IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing
  have hfin_ne : ∀ i, Finite {J : Ideal (S i) // J ≠ ⊥} := fun i ↦ Subtype.finite
  have hfin_pi : Finite (∀ i, {J : Ideal (S i) // J ≠ ⊥}) := inferInstance
  let _ : Fintype (∀ i, {J : Ideal (S i) // J ≠ ⊥}) := Fintype.ofFinite _
  let topT : ∀ i, {J : Ideal (S i) // J ≠ ⊥} := fun _ ↦ ⟨⊤, top_ne_bot⟩
  let eqv1 :
      {I : (Ideal.intersectionGraph R).strongResolvingVertex // zeroCompCount e I.1 = 0} ≃
        {T : ∀ i, {J : Ideal (S i) // J ≠ ⊥} // T ≠ topT} :=
    { toFun := fun I ↦
        ⟨fun i ↦ ⟨Ideal.piOrderIso (I.1.1.1.map (e : R →+* ∀ i, S i)) i,
          (zeroCompCount_eq_zero_iff e I.1.1).mp I.2 i⟩, by
          intro htop
          apply (Ideal.ringEquivIntersectionGraphCongr e I.1.1).2.2
          change I.1.1.1.map (e : R →+* ∀ i, S i) = ⊤
          have hpi : Ideal.piOrderIso (I.1.1.1.map (e : R →+* ∀ i, S i)) = ⊤ := by
            ext1 i
            exact congrArg Subtype.val (congrFun htop i)
          rw [← Ideal.piOrderIso.symm_apply_apply (I.1.1.1.map (e : R →+* ∀ i, S i)), hpi,
            Ideal.piOrderIso_symm_apply, Ideal.pi_top]⟩
      invFun := fun T ↦ by
        let I₁ : Ideal.nonTrivialIdeals R :=
          (Ideal.ringEquivIntersectionGraphCongr e).symm
            ⟨Ideal.pi (fun i ↦ (T.1 i).1),
              pi_ne_bot_of_forall_ne_bot hm T.1, pi_ne_top_of_ne_topTuple T.2⟩
        have hmem : I₁ ∈ (Ideal.intersectionGraph R).strongResolvingVertex := by
          rw [dimprod4_vertex hm S hnotfield R ⟨e⟩]
          exact Set.mem_univ _
        have hzero : zeroCompCount e I₁ = 0 := by
          rw [zeroCompCount_eq_zero_iff]
          intro i
          have hmap : I₁.1.map (e : R →+* ∀ i, S i) = Ideal.pi (fun i ↦ (T.1 i).1) := by
            change ((Ideal.ringEquivIntersectionGraphCongr e I₁ : Ideal (∀ i, S i))) = _
            rw [Ideal.ringEquivIntersectionGraphCongr_apply]
            exact congrArg Subtype.val
              ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)
          rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
          exact (T.1 i).2
        exact ⟨⟨I₁, hmem⟩, hzero⟩
      left_inv := by
        rintro ⟨⟨I, hmem⟩, hzero⟩
        ext1
        ext1
        apply (Ideal.ringEquivIntersectionGraphCongr e).injective
        ext1
        change ((Ideal.ringEquivIntersectionGraphCongr e
          ((Ideal.ringEquivIntersectionGraphCongr e).symm _) : Ideal (∀ i, S i))) =
          I.1.map (e : R →+* ∀ i, S i)
        rw [(Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply]
        exact Ideal.piOrderIso.symm_apply_apply _
      right_inv := by
        rintro ⟨T, hT⟩
        ext1
        ext1 i
        apply Subtype.ext
        dsimp only
        have hmap :
            ((Ideal.ringEquivIntersectionGraphCongr e).symm
              ⟨Ideal.pi (fun i ↦ (T i).1),
                pi_ne_bot_of_forall_ne_bot hm T, pi_ne_top_of_ne_topTuple hT⟩).1.map
              (e : R →+* ∀ i, S i) = Ideal.pi (fun i ↦ (T i).1) := by
          change ((Ideal.ringEquivIntersectionGraphCongr e
            ((Ideal.ringEquivIntersectionGraphCongr e).symm _) : Ideal (∀ i, S i))) = _
          rw [(Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply]
        rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply] }
  let eqv2 :
      {T : ∀ i, {J : Ideal (S i) // J ≠ ⊥} // T ≠ topT} ≃
        ↥((Finset.univ : Finset (∀ i, {J : Ideal (S i) // J ≠ ⊥})).erase topT) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (eqv1.trans eqv2), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ topT), Finset.card_univ, Fintype.card_eq_nat_card,
    Nat.card_pi]
  simp_rw [card_ideal_ne_bot]

/-- `(Ideal.intersectionGraph R).strongResolvingVertexGraph` decomposes as the disjoint sum of a
complete graph on `(∏ i, (n i + 1)) - 1` vertices and `(nonZeroCompSubgraph e).coe`. -/
noncomputable def dimprod5_iso {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
      (⊤ : SimpleGraph
        (Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1))) ⊕g
        (nonZeroCompSubgraph e).coe := by
  classical
  let Z := {I : (Ideal.intersectionGraph R).strongResolvingVertex // zeroCompCount e I.1 = 0}
  have hfin_ideal : ∀ i, Finite (Ideal (S i)) := fun i ↦
    IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing
  have hfin_pi : Finite (Ideal (∀ i, S i)) :=
    Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv
  have hfin_R : Finite (Ideal R) := Finite.of_equiv _ e.idealComapOrderIso.toEquiv
  have hfin_nt : Finite (Ideal.nonTrivialIdeals R) := Subtype.finite
  have hfin_srv : Finite (Ideal.intersectionGraph R).strongResolvingVertex := Subtype.finite
  have hfin_Z : Finite Z := Subtype.finite
  let _ : Fintype Z := Fintype.ofFinite Z
  let fZ : Z ≃ Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1) :=
    Fintype.equivFinOfCardEq
      (by rw [Fintype.card_eq_nat_card]; exact card_zeroFree_eq hm hnotfield e)
  let toFun : (Ideal.intersectionGraph R).strongResolvingVertex →
      Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1) ⊕
        (nonZeroCompSubgraph e).verts := fun I ↦
    if h : zeroCompCount e I.1 = 0 then Sum.inl (fZ ⟨I, h⟩)
    else Sum.inr ⟨I, Nat.pos_of_ne_zero h⟩
  let invFun :
      Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1) ⊕
        (nonZeroCompSubgraph e).verts →
      (Ideal.intersectionGraph R).strongResolvingVertex :=
    Sum.elim (fun x ↦ (fZ.symm x).1) Subtype.val
  have left_inv : Function.LeftInverse invFun toFun := by
    intro I
    dsimp only [toFun, invFun]
    split_ifs with h
    · exact congrArg Subtype.val (fZ.symm_apply_apply ⟨I, h⟩)
    · rfl
  have right_inv : Function.RightInverse invFun toFun := by
    rintro (x | ⟨I, h⟩)
    · dsimp only [toFun, invFun]
      have h0 : zeroCompCount e (fZ.symm x).1.1 = 0 := (fZ.symm x).2
      split_ifs with h'
      · exact congrArg Sum.inl (fZ.apply_symm_apply x)
      · exact absurd h0 h'
    · dsimp only [toFun, invFun]
      split_ifs with h'
      · exact absurd h' (Nat.ne_of_gt h)
      · rfl
  have map_rel_iff' : ∀ {a b : (Ideal.intersectionGraph R).strongResolvingVertex},
      ((⊤ : SimpleGraph (Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1))) ⊕g
        (nonZeroCompSubgraph e).coe).Adj (toFun a) (toFun b) ↔
        (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj a b := by
    intro a b
    dsimp only [toFun]
    split_ifs with ha hb1 hb2
    · simp only [SimpleGraph.sum_adj, SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
      refine ⟨fun hab ↦ ?_, fun hadj heq ↦ hadj.ne (congrArg Subtype.val heq)⟩
      have ha' := (zeroCompCount_eq_zero_iff e a.1).mp ha
      have hb' := (zeroCompCount_eq_zero_iff e b.1).mp hb1
      have hsame : sameSupport e a.1 b.1 := fun i ↦ iff_of_false (ha' i) (hb' i)
      exact dimprod4_adj_of_sameSupport e a b (fun heq ↦ hab (Subtype.ext heq)) hsame
    · have hpos : 0 < zeroCompCount e b.1 := Nat.pos_of_ne_zero hb1
      simp only [SimpleGraph.sum_adj, false_iff]
      have ha' := (zeroCompCount_eq_zero_iff e a.1).mp ha
      obtain ⟨k, hk⟩ := (zeroCompCount_pos_iff e b.1).mp hpos
      have hnsame : ¬ sameSupport e a.1 b.1 := fun h ↦ ha' k ((h k).mpr hk)
      rw [dimprod4_adj_of_not_sameSupport hm hnotfield e a b hnsame, not_not,
        adj_pi_iff_exists_inf_ne_bot e]
      refine ⟨fun h ↦ hnsame (h ▸ (sameSupport_equivalence e).refl a.1), ?_⟩
      obtain ⟨j, hj⟩ := supportFinset_nonempty e b.1
      rw [mem_supportFinset] at hj
      exact ⟨j, IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing (ha' j) hj⟩
    · have hpos : 0 < zeroCompCount e a.1 := Nat.pos_of_ne_zero ha
      simp only [SimpleGraph.sum_adj, false_iff]
      have hb' := (zeroCompCount_eq_zero_iff e b.1).mp hb2
      obtain ⟨k, hk⟩ := (zeroCompCount_pos_iff e a.1).mp hpos
      have hnsame : ¬ sameSupport e a.1 b.1 := fun h ↦ hb' k ((h k).mp hk)
      rw [dimprod4_adj_of_not_sameSupport hm hnotfield e a b hnsame, not_not,
        adj_pi_iff_exists_inf_ne_bot e]
      refine ⟨fun h ↦ hnsame (h ▸ (sameSupport_equivalence e).refl a.1), ?_⟩
      obtain ⟨j, hj⟩ := supportFinset_nonempty e a.1
      rw [mem_supportFinset] at hj
      exact ⟨j, IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing hj (hb' j)⟩
    · simp only [SimpleGraph.sum_adj, nonZeroCompSubgraph_coe_adj]
  exact ⟨⟨toFun, invFun, left_inv, right_inv⟩, map_rel_iff'⟩

private lemma update_bot_top_ne_bot {m : ℕ} {S : Fin m → Type*}
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] (k : Fin m) :
    Ideal.pi (Function.update (fun i : Fin m ↦ (⊥ : Ideal (S i))) k ⊤) ≠ ⊥ := by
  rw [ne_eq, Ideal.pi_eq_bot_iff]
  intro hbot
  have hk : Function.update (fun i : Fin m ↦ (⊥ : Ideal (S i))) k ⊤ k = ⊥ := congrFun hbot k
  simp only [Function.update_self] at hk
  exact top_ne_bot hk

private lemma update_bot_top_ne_top {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] (k : Fin m) :
    Ideal.pi (Function.update (fun i : Fin m ↦ (⊥ : Ideal (S i))) k ⊤) ≠ ⊤ := by
  let j : Fin m := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : j ≠ k := by
    apply Fin.ne_of_val_ne
    by_cases hk0 : k.1 = 0
    · simp [j, hk0]
    · simp [j, hk0]
      omega
  rw [ne_eq, Ideal.pi_eq_top_iff]
  intro htop
  have hj' : Function.update (fun i : Fin m ↦ (⊥ : Ideal (S i))) k ⊤ j = ⊤ := congrFun htop j
  simp only [Function.update_of_ne hj] at hj'
  exact bot_ne_top hj'

private noncomputable def unitIdealAt {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) (k : Fin m) :
    (nonZeroCompSubgraph e).verts := by
  classical
  let J : ∀ i, Ideal (S i) := Function.update (fun _ ↦ ⊥) k ⊤
  let j : Fin m := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : j ≠ k := by
    apply Fin.ne_of_val_ne
    by_cases hk0 : k.1 = 0
    · simp [j, hk0]
    · simp [j, hk0]
      omega
  let I : Ideal.nonTrivialIdeals R :=
    (Ideal.ringEquivIntersectionGraphCongr e).symm
      ⟨Ideal.pi J, update_bot_top_ne_bot k, update_bot_top_ne_top hm k⟩
  have hmap : I.1.map (e : R →+* ∀ i, S i) = Ideal.pi J := by
    change ((Ideal.ringEquivIntersectionGraphCongr e I : Ideal (∀ i, S i))) = Ideal.pi J
    rw [Ideal.ringEquivIntersectionGraphCongr_apply]
    exact congrArg Subtype.val ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)
  have hzero : ∃ i₀, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i₀ = ⊥ := by
    refine ⟨j, ?_⟩
    rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
    simp [J, hj]
  exact ⟨⟨I, mem_strongResolvingVertex_of_exists_eq_bot hm hnotfield e hzero⟩,
    (zeroCompCount_pos_iff e I).mpr hzero⟩

private lemma unitIdealAt_piOrderIso {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) (k : Fin m) :
    Ideal.piOrderIso ((unitIdealAt hm hnotfield e k).1.1.1.map (e : R →+* ∀ i, S i)) =
      Function.update (fun _ ↦ ⊥) k ⊤ := by
  classical
  dsimp only [unitIdealAt]
  set J : ∀ i, Ideal (S i) := Function.update (fun _ ↦ ⊥) k ⊤
  have hmap :
      ((Ideal.ringEquivIntersectionGraphCongr e).symm
        ⟨Ideal.pi J, update_bot_top_ne_bot k, update_bot_top_ne_top hm k⟩).1.map
          (e : R →+* ∀ i, S i) = Ideal.pi J := by
    change ((Ideal.ringEquivIntersectionGraphCongr e
      ((Ideal.ringEquivIntersectionGraphCongr e).symm _) : Ideal (∀ i, S i))) = Ideal.pi J
    rw [(Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply]
  rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]

private lemma adj_unitIdealAt_of_eq_bot {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i)
    (u : (nonZeroCompSubgraph e).verts) {k : Fin m}
    (huk : Ideal.piOrderIso (u.1.1.1.map (e : R →+* ∀ i, S i)) k = ⊥) :
    (nonZeroCompSubgraph e).coe.Adj u (unitIdealAt hm hnotfield e k) := by
  rw [nonZeroCompSubgraph_coe_adj]
  let w := unitIdealAt hm hnotfield e k
  have hwk : Ideal.piOrderIso (w.1.1.1.map (e : R →+* ∀ i, S i)) k = ⊤ := by
    rw [unitIdealAt_piOrderIso]
    simp
  have hnsame : ¬ sameSupport e u.1.1 w.1.1 := by
    intro hsame
    have hbot : (⊤ : Ideal (S k)) = ⊥ := hwk ▸ ((hsame k).mp huk)
    exact top_ne_bot hbot
  rw [dimprod4_adj_of_not_sameSupport hm hnotfield e u.1 w.1 hnsame, adj_pi_iff_exists_inf_ne_bot e]
  rintro ⟨_, i, hi⟩
  rw [unitIdealAt_piOrderIso] at hi
  by_cases hik : i = k
  · subst hik
    simp [huk] at hi
  · simp [hik] at hi

/-- The induced subgraph `(nonZeroCompSubgraph e).coe` on proper nonzero ideals with at least
one zero component is connected. -/
theorem dimprod5_connected {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i) :
    (nonZeroCompSubgraph e).coe.Connected := by
  have hne : Nonempty (nonZeroCompSubgraph e).verts :=
    ⟨unitIdealAt hm hnotfield e ⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨j, hj⟩ := (zeroCompCount_pos_iff e u.1.1).mp u.2
  obtain ⟨i, hi⟩ := (zeroCompCount_pos_iff e v.1.1).mp v.2
  let w₁ := unitIdealAt hm hnotfield e j
  let w₂ := unitIdealAt hm hnotfield e i
  have huw₁ : (nonZeroCompSubgraph e).coe.Adj u w₁ :=
    adj_unitIdealAt_of_eq_bot hm hnotfield e u hj
  have hw₂v : (nonZeroCompSubgraph e).coe.Adj w₂ v :=
    (adj_unitIdealAt_of_eq_bot hm hnotfield e v hi).symm
  by_cases hij : i = j
  · have hw₁₂ : w₁ = w₂ := by
      dsimp only [w₁, w₂]
      rw [hij]
    exact (SimpleGraph.Walk.cons huw₁ (hw₁₂ ▸ SimpleGraph.Walk.cons hw₂v .nil)).reachable
  · have hw₁i : Ideal.piOrderIso (w₁.1.1.1.map (e : R →+* ∀ i, S i)) i = ⊥ := by
      dsimp only [w₁]
      rw [unitIdealAt_piOrderIso, Function.update_of_ne hij]
    have hw₁₂ : (nonZeroCompSubgraph e).coe.Adj w₁ w₂ :=
      adj_unitIdealAt_of_eq_bot hm hnotfield e w₁ hw₁i
    exact (SimpleGraph.Walk.cons huw₁
      (SimpleGraph.Walk.cons hw₁₂ (SimpleGraph.Walk.cons hw₂v .nil))).reachable

/-- Existence form of `dimprod5_iso` and `dimprod5_connected` under
`Nonempty (R ≃+* ∀ i, S i)`. -/
theorem dimprod5 {m : ℕ} (hm : 2 ≤ m) (S : Fin m → Type*)
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (R : Type u) [CommRing R] (hR : Nonempty (R ≃+* ∀ i, S i)) :
    ∃ (V : Type u) (H : SimpleGraph V),
      Nonempty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
        (⊤ : SimpleGraph
          (Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1))) ⊕g H) ∧
        H.Connected := by
  obtain ⟨e⟩ := hR
  exact ⟨(nonZeroCompSubgraph e).verts, (nonZeroCompSubgraph e).coe,
    ⟨dimprod5_iso hm hnotfield e⟩, dimprod5_connected hm hnotfield e⟩

end StrongResolvingDecomposition

/-! ### 4. Independence Number and Strong Metric Dimension -/

section IndependenceAndStrongMetricDim

private lemma exists_nonZeroComp_of_support {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) {s : Finset (Fin m)} (hne : s.Nonempty) (huniv : s ≠ Finset.univ) :
    ∃ u : (nonZeroCompSubgraph e).verts, supportFinset e u.1.1 = s := by
  obtain ⟨I, hspec⟩ := exists_nonTrivialIdeal_supportFinset_eq hnotfield e hne
  have hzero : ∃ i₀, Ideal.piOrderIso (I.1.map (e : R →+* ∀ i, S i)) i₀ = ⊥ := by
    by_contra hall
    push Not at hall
    apply huniv
    rw [← hspec, Finset.eq_univ_iff_forall]
    intro i
    exact (mem_supportFinset e I i).mpr (hall i)
  exact ⟨⟨⟨I, mem_strongResolvingVertex_of_exists_eq_bot hm hnotfield e hzero⟩,
    (zeroCompCount_pos_iff e I).mpr hzero⟩, hspec⟩

private noncomputable def liftSubSupport {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) (s : Finset (Fin m)) :
    (nonZeroCompSubgraph e).verts := by
  classical
  exact if h : s.Nonempty ∧ s ≠ Finset.univ then
    Classical.choose (exists_nonZeroComp_of_support hm hnotfield e h.1 h.2)
  else unitIdealAt hm hnotfield e ⟨0, by omega⟩

private lemma supportFinset_liftSubSupport {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (e : R ≃+* ∀ i, S i) {s : Finset (Fin m)} (hne : s.Nonempty) (huniv : s ≠ Finset.univ) :
    supportFinset e (liftSubSupport hm hnotfield e s).1.1 = s := by
  classical
  dsimp only [liftSubSupport]
  split_ifs with h
  · exact Classical.choose_spec (exists_nonZeroComp_of_support hm hnotfield e h.1 h.2)
  · exact absurd ⟨hne, huniv⟩ h

private lemma not_adj_of_inter_nonempty {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i)
    {u v : (nonZeroCompSubgraph e).verts}
    (hnsupp : supportFinset e u.1.1 ≠ supportFinset e v.1.1)
    {a₀ : Fin m} (ha₀u : a₀ ∈ supportFinset e u.1.1) (ha₀v : a₀ ∈ supportFinset e v.1.1) :
    ¬ (nonZeroCompSubgraph e).coe.Adj u v := by
  have huv : u.1.1 ≠ v.1.1 := fun heq ↦ hnsupp (congrArg (supportFinset e) heq)
  have hnsame : ¬ sameSupport e u.1.1 v.1.1 := by
    rw [sameSupport_iff_supportFinset_eq]
    exact hnsupp
  rw [nonZeroCompSubgraph_coe_adj,
    dimprod4_adj_of_not_sameSupport hm hnotfield e u.1 v.1 hnsame,
    not_not, adj_pi_iff_exists_inf_ne_bot e]
  refine ⟨huv, a₀, ?_⟩
  rw [mem_supportFinset] at ha₀u ha₀v
  exact IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing ha₀u ha₀v

private lemma nonZeroCompSubgraph_indepNum {m : ℕ} (hm : 2 ≤ m) {S : Fin m → Type*}
    {R : Type*} [CommRing R] [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (e : R ≃+* ∀ i, S i)
    [Finite (nonZeroCompSubgraph e).verts] :
    (nonZeroCompSubgraph e).coe.indepNum = 2 ^ (m - 1) - 1 := by
  let _ : Fintype (nonZeroCompSubgraph e).verts := Fintype.ofFinite _
  apply le_antisymm
  · obtain ⟨T, hT_ind, hT_card⟩ := (nonZeroCompSubgraph e).coe.exists_isNIndepSet_indepNum
    let supp : (nonZeroCompSubgraph e).verts → Finset (Fin m) :=
      fun u ↦ supportFinset e u.1.1
    let ℱ : Finset (Finset (Fin m)) := T.image supp
    have hinj : Set.InjOn supp T := by
      intro u hu v hv huv
      by_contra hne
      have hsame : sameSupport e u.1.1 v.1.1 :=
        (sameSupport_iff_supportFinset_eq e u.1.1 v.1.1).mpr huv
      have hadj : (nonZeroCompSubgraph e).coe.Adj u v := by
        rw [nonZeroCompSubgraph_coe_adj]
        exact dimprod4_adj_of_sameSupport e u.1 v.1 (Subtype.coe_ne_coe.mpr hne) hsame
      exact hT_ind hu hv hne hadj
    have hproper : ∀ s ∈ ℱ, s ≠ Finset.univ := by
      intro s hs
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨i, hi⟩ := (zeroCompCount_pos_iff e u.1.1).mp u.2
      intro huniv
      have hi_mem : i ∈ supp u := huniv ▸ Finset.mem_univ i
      exact (mem_supportFinset e u.1.1 i).mp hi_mem hi
    have hinter : (ℱ : Set (Finset (Fin m))).Pairwise fun s t ↦ (s ∩ t).Nonempty := by
      intro s hs t ht hst
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      have huv_ne : u ≠ v := fun h ↦ hst (congrArg supp h)
      have hnsame : ¬ sameSupport e u.1.1 v.1.1 := by
        rw [sameSupport_iff_supportFinset_eq]
        exact hst
      have hnotadj_sr :
          ¬ (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj u.1 v.1 := by
        intro hadj
        exact hT_ind hu hv huv_ne ((nonZeroCompSubgraph_coe_adj e u v).mpr hadj)
      have hadj : (Ideal.intersectionGraph R).Adj u.1.1 v.1.1 := by
        by_contra hnotadj
        exact hnotadj_sr ((dimprod4_adj_of_not_sameSupport hm hnotfield e u.1 v.1 hnsame).mpr
          hnotadj)
      rw [adj_pi_iff_exists_inf_ne_bot e] at hadj
      obtain ⟨_, i, hi⟩ := hadj
      have hiu : Ideal.piOrderIso (u.1.1.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
        intro hbot
        rw [hbot, bot_inf_eq] at hi
        exact hi rfl
      have hiv : Ideal.piOrderIso (v.1.1.1.map (e : R →+* ∀ i, S i)) i ≠ ⊥ := by
        intro hbot
        rw [hbot, inf_bot_eq] at hi
        exact hi rfl
      exact ⟨i, Finset.mem_inter.mpr
        ⟨(mem_supportFinset e u.1.1 i).mpr hiu, (mem_supportFinset e v.1.1 i).mpr hiv⟩⟩
    have hcard_le := Finset.card_le_two_pow_sub_one_of_pairwise_not_disjoint
      (α := Fin m) (by rw [Fintype.card_fin]; omega) ℱ hproper hinter
    rw [Fintype.card_fin] at hcard_le
    rwa [← hT_card, ← Finset.card_image_of_injOn hinj]
  · let a₀ : Fin m := ⟨0, by omega⟩
    let ℱ₀ : Finset (Finset (Fin m)) :=
      (Finset.univ : Finset (Finset (Fin m))).filter fun s ↦ a₀ ∈ s ∧ s ≠ Finset.univ
    have hℱ₀_card : ℱ₀.card = 2 ^ (m - 1) - 1 := by
      simpa [ℱ₀, Fintype.card_fin] using Finset.card_filter_mem_ne_univ a₀
    classical
    let T₀ : Finset (nonZeroCompSubgraph e).verts :=
      ℱ₀.image (liftSubSupport hm hnotfield e)
    have hinj : Set.InjOn (liftSubSupport hm hnotfield e) ℱ₀ := by
      intro s hs t ht hst
      obtain ⟨hs0, hs_univ⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨ht0, ht_univ⟩ := (Finset.mem_filter.mp ht).2
      have hs_eq := supportFinset_liftSubSupport hm hnotfield e ⟨a₀, hs0⟩ hs_univ
      have ht_eq := supportFinset_liftSubSupport hm hnotfield e ⟨a₀, ht0⟩ ht_univ
      have hst' : (liftSubSupport hm hnotfield e s).1.1 =
          (liftSubSupport hm hnotfield e t).1.1 := by
        rw [hst]
      rw [← hs_eq, ← ht_eq, hst']
    have hT₀_ind :
        (nonZeroCompSubgraph e).coe.IsIndepSet (T₀ : Set (nonZeroCompSubgraph e).verts) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_image] at hu hv
      obtain ⟨s, hs, rfl⟩ := hu
      obtain ⟨t, ht, rfl⟩ := hv
      obtain ⟨hs0, hs_univ⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨ht0, ht_univ⟩ := (Finset.mem_filter.mp ht).2
      have hs_eq := supportFinset_liftSubSupport hm hnotfield e ⟨a₀, hs0⟩ hs_univ
      have ht_eq := supportFinset_liftSubSupport hm hnotfield e ⟨a₀, ht0⟩ ht_univ
      have hnsupp : supportFinset e (liftSubSupport hm hnotfield e s).1.1 ≠
          supportFinset e (liftSubSupport hm hnotfield e t).1.1 := by
        rw [hs_eq, ht_eq]
        exact fun h ↦ huv (by rw [h])
      have ha₀u : a₀ ∈ supportFinset e (liftSubSupport hm hnotfield e s).1.1 := by
        rw [hs_eq]
        exact hs0
      have ha₀v : a₀ ∈ supportFinset e (liftSubSupport hm hnotfield e t).1.1 := by
        rw [ht_eq]
        exact ht0
      exact not_adj_of_inter_nonempty hm hnotfield e hnsupp ha₀u ha₀v
    have hcard_T₀ : T₀.card = 2 ^ (m - 1) - 1 := by
      rw [Finset.card_image_of_injOn hinj, hℱ₀_card]
    exact hcard_T₀ ▸ hT₀_ind.card_le_indepNum

/-- The independence number of `(Ideal.intersectionGraph R).strongResolvingVertexGraph` equals
`2 ^ (m - 1)`. -/
theorem dimprod6 {m : ℕ} (hm : 2 ≤ m) (S : Fin m → Type*)
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ∀ i, S i)) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 2 ^ (m - 1) := by
  obtain ⟨e⟩ := hR
  have hfin_ideal : ∀ i, Finite (Ideal (S i)) := fun i ↦
    IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing
  have hfin_pi : Finite (Ideal (∀ i, S i)) :=
    Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv
  have hfin_R : Finite (Ideal R) := Finite.of_equiv _ e.idealComapOrderIso.toEquiv
  have hfin_nt : Finite (Ideal.nonTrivialIdeals R) := Subtype.finite
  have hfin_srv : Finite (Ideal.intersectionGraph R).strongResolvingVertex := Subtype.finite
  have hfin_nz : Finite (nonZeroCompSubgraph e).verts := Subtype.finite
  have hprod_ge : 2 ≤ ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) := by
    let i₀ : Fin m := ⟨0, by omega⟩
    have h1 : 2 ≤ Nat.card (Ideal.nonTrivialIdeals (S i₀)) + 1 := by
      have := IsLocalRing.one_le_card_nonTrivialIdeals_of_not_isField (hnotfield i₀)
      omega
    have hle : Nat.card (Ideal.nonTrivialIdeals (S i₀)) + 1 ≤
        ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) :=
      Finset.single_le_prod (f := fun i ↦ Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)
        (fun _ _ ↦ Nat.le_add_left 1 _) (Finset.mem_univ i₀)
    omega
  have hne_fin : Nonempty (Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1)) :=
    Fin.pos_iff_nonempty.mp (by omega)
  rw [SimpleGraph.indepNum_eq_one_add_of_iso_top_sum (nonZeroCompSubgraph e).coe
    (dimprod5_iso hm hnotfield e), nonZeroCompSubgraph_indepNum hm hnotfield e]
  have hpow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- The strong metric dimension of `Ideal.intersectionGraph R` equals
`(∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) - 2 ^ (m - 1) - 2`. -/
theorem isomorphism3 {m : ℕ} (hm : 2 ≤ m) (S : Fin m → Type*)
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ∀ i, S i)) :
    (Ideal.intersectionGraph R).strongMetricDim =
      (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) - 2 ^ (m - 1) - 2 := by
  obtain ⟨e⟩ := hR
  have hfin_ideal : ∀ i, Finite (Ideal (S i)) := fun i ↦
    IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing
  have hfin_pi : Finite (Ideal (∀ i, S i)) :=
    Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv
  have hfin_R : Finite (Ideal R) := Finite.of_equiv _ e.idealComapOrderIso.toEquiv
  have hfin_nt : Finite (Ideal.nonTrivialIdeals R) := Subtype.finite
  have hfin_srv : Finite (Ideal.intersectionGraph R).strongResolvingVertex := Subtype.finite
  let _ : Fintype (Ideal.intersectionGraph R).strongResolvingVertex := Fintype.ofFinite _
  let f := Ideal.ringEquivIntersectionGraphCongr e
  have hpi_conn := (Ideal.intersectionGraph_pi_connected_and_edist_le_two S
    (Or.inr ⟨by simpa using hm, ⟨⟨0, by omega⟩, _,
      IsLocalRing.maximalIdeal_mem_nonTrivialIdeals (hnotfield _)⟩⟩)).1
  have hconn : (Ideal.intersectionGraph R).Connected := by
    have : Nonempty (Ideal.nonTrivialIdeals R) :=
      ⟨(unitIdealAt hm hnotfield e ⟨0, by omega⟩).1.1⟩
    refine ⟨fun u v ↦ ?_⟩
    have h1 : f.symm (f u) = u := f.symm_apply_apply u
    have h2 : f.symm (f v) = v := f.symm_apply_apply v
    exact h1 ▸ h2 ▸ ((hpi_conn (f u) (f v)).map f.symm.toHom)
  have hsmd := hconn.strongMetricDim_eq_vertexCoverNum_toNat
  have hgallai :=
    (Ideal.intersectionGraph
      R).strongResolvingVertexGraph.vertexCoverNum_toNat_add_indepNum_eq_card
  have hind := dimprod6 hm S hnotfield R ⟨e⟩
  have hprod_ge : 2 ≤ ∏ i, Nat.card (Ideal (S i)) := by
    let i₀ : Fin m := ⟨0, by omega⟩
    have h1 : 2 ≤ Nat.card (Ideal (S i₀)) := by
      rw [IsLocalRing.card_ideal_eq_nonTrivial_add_two]
      omega
    have hle : Nat.card (Ideal (S i₀)) ≤ ∏ i, Nat.card (Ideal (S i)) := by
      refine Finset.single_le_prod (f := fun i ↦ Nat.card (Ideal (S i)))
        (fun i _ ↦ ?_) (Finset.mem_univ i₀)
      rw [IsLocalRing.card_ideal_eq_nonTrivial_add_two]
      omega
    omega
  have hcard_srv : Fintype.card (Ideal.intersectionGraph R).strongResolvingVertex =
      (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) - 2 := by
    rw [Fintype.card_eq_nat_card, dimprod4_vertex hm S hnotfield R ⟨e⟩,
      Nat.card_congr (Equiv.Set.univ (Ideal.nonTrivialIdeals R)),
      Nat.card_congr f.toEquiv, Ideal.card_nonTrivialIdeals_pi S hprod_ge]
    simp_rw [IsLocalRing.card_ideal_eq_nonTrivial_add_two]
  have hsub : (Ideal.intersectionGraph R).strongMetricDim =
      ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) - 2) - 2 ^ (m - 1) := by
    omega
  rw [hsub, Nat.sub_right_comm]

end IndependenceAndStrongMetricDim

end Papers.arxiv_2309_13284
