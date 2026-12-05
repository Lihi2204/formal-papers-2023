module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Vertex
   decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations",
   arXiv:2306.07354, https://arxiv.org/abs/2306.07354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Module

/-!
# Cohen–Macaulay Graphs, Unmixedness, and Pure Shellability

This module formalizes the commutative-algebraic foundations for Cohen–Macaulay simple graphs over
commutative rings and fields under standard Lean axioms, supporting the graph-operation theorems
of Fahimeh Khosh-Ahang Ghasr (`arXiv:2306.07354`).

1. **Cohen–Macaulay graph predicate and isomorphism invariance**:
   `IsCohenMacaulayGraph R G` is defined via `TauCeti.Ring.IsCohenMacaulay (G.EdgeRing R)`, with
   isomorphism invariance (`Iso.isCohenMacaulayGraph_iff`) and unconditional proofs for the
   edgeless graph `⊥` and the complete graph `⊤` on any finite vertex type over a field.
2. **Cohen–Macaulay graphs are unmixed**:
   Every Stanley–Reisner face ring of a nonempty lower set over an integral domain has connected
   prime spectrum (since every idempotent has constant coefficient `0` or `1` consistently across
   all coordinate-subspace projections). Combining
   `Ring.isEquidimensional_of_isCohenMacaulay_of_connectedSpace` with the minimal-prime
   classification of `MvPolynomial.StanleyReisnerRing` proves that every maximal independent set of
   a finite Cohen–Macaulay graph over a field has cardinality `G.indepNum`
   (`ncard_eq_indepNum_of_isCohenMacaulayGraph`, `ncard_eq_ncard_of_isCohenMacaulayGraph`).
3. **Unmixed shellable graphs are Cohen–Macaulay**:
   By induction along a shelling `F₀, …, F_{m-1}` of the facets of `G.indepLowerSet`, monomial
   ideal distributivity identifies `(I_r) ⊔ P_{F_r}` with `P_{F_r} ⊔ ⟨∏_{v ∈ S} X_v⟩` for a
   nonempty subset `S ⊆ F_r`, so `K[V] ⧸ (I_r ⊔ P_{F_r})` is a hypersurface quotient of a
   polynomial ring by a nonzerodivisor and hence Cohen–Macaulay. Localizing the short exact
   sequence `0 → R_Q ⧸ (A_Q ⊓ B_Q) → (R_Q ⧸ A_Q) × (R_Q ⧸ B_Q) → R_Q ⧸ (A_Q ⊔ B_Q) → 0` at every
   prime `Q` of `K[V]` and applying catenary height complementarity and the depth lemma yields
   `isCohenMacaulayGraph_of_pure_facets`.

## Main declarations

- `Papers.arxiv_2306_07354.IsCohenMacaulayGraph`,
  `Papers.arxiv_2306_07354.isCohenMacaulayGraph_def`,
  `Papers.arxiv_2306_07354.isCohenMacaulayGraph_iff`,
  `Papers.arxiv_2306_07354.Iso.isCohenMacaulayGraph_iff`,
  `Papers.arxiv_2306_07354.isCohenMacaulayGraph_bot`,
  `Papers.arxiv_2306_07354.isCohenMacaulayGraph_top`.
- `Papers.arxiv_2306_07354.ncard_eq_indepNum_of_isCohenMacaulayGraph`,
  `Papers.arxiv_2306_07354.ncard_eq_ncard_of_isCohenMacaulayGraph`.
- `Papers.arxiv_2306_07354.isCohenMacaulayGraph_of_pure_facets`.

## Source correspondence

- Section 1 preliminaries (`arXiv:2306.07354`): definition of Cohen–Macaulay graphs via the
  Stanley–Reisner edge ring (`IsCohenMacaulayGraph`), Villarreal's unmixedness theorem
  `\cite[Corollary 5.3.12]{V2}` (`ncard_eq_indepNum_of_isCohenMacaulayGraph`,
  `ncard_eq_ncard_of_isCohenMacaulayGraph`), and Villarreal's pure shellability criterion
  `\cite[Theorem 5.3.18]{V2}` (`isCohenMacaulayGraph_of_pure_facets`), used in Corollaries 2.4,
  2.7, 2.12, 2.17, 2.20, and Proposition 2.8.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_07354

/-! ### 1. Cohen–Macaulay Graph Predicate and Isomorphism Invariance -/

section BasicAPI

/-- A simple graph `G` is Cohen–Macaulay over a commutative ring `R` if its edge ring
`G.EdgeRing R` (`MvPolynomial V R ⧸ G.edgeIdeal R`) is a Cohen–Macaulay ring. -/
@[expose]
def IsCohenMacaulayGraph (R : Type*) [CommRing R] {V : Type*} (G : SimpleGraph V) : Prop :=
  TauCeti.Ring.IsCohenMacaulay (G.EdgeRing R)

/-- Definitional unfolding of `IsCohenMacaulayGraph`. -/
lemma isCohenMacaulayGraph_def (R : Type*) [CommRing R] {V : Type*} (G : SimpleGraph V) :
    IsCohenMacaulayGraph R G = TauCeti.Ring.IsCohenMacaulay (G.EdgeRing R) := rfl

/-- A simple graph `G` is Cohen–Macaulay over `R` if and only if its edge ring `G.EdgeRing R` is
a Cohen–Macaulay ring. -/
@[grind =]
lemma isCohenMacaulayGraph_iff {R : Type*} [CommRing R] {V : Type*} {G : SimpleGraph V} :
    IsCohenMacaulayGraph R G ↔ TauCeti.Ring.IsCohenMacaulay (G.EdgeRing R) := Iff.rfl

/-- Graph isomorphisms preserve the Cohen–Macaulay property over any commutative ring `R`. -/
theorem Iso.isCohenMacaulayGraph_iff {R : Type*} [CommRing R] {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsCohenMacaulayGraph R G ↔ IsCohenMacaulayGraph R H :=
  (SimpleGraph.edgeRingAlgEquivOfIso R e).toRingEquiv.isCohenMacaulay_iff

/-- Over any field `K` and finite vertex type `V`, the edgeless graph `⊥ : SimpleGraph V` is
Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_bot (K : Type*) [Field K] {V : Type*} [Finite V] :
    IsCohenMacaulayGraph K (⊥ : SimpleGraph V) := by
  rw [isCohenMacaulayGraph_iff]
  let e : (⊥ : SimpleGraph V).EdgeRing K ≃+* MvPolynomial V K :=
    (Ideal.quotEquivOfEq (SimpleGraph.edgeIdeal_bot K)).trans
      (RingEquiv.quotientBot (MvPolynomial V K))
  exact e.symm.isCohenMacaulay

end BasicAPI

/-! ### 2. Connectedness of Stanley–Reisner Spectra and Unmixedness of Cohen–Macaulay Graphs -/

section Unmixedness

private lemma idempotent_eq_zero_or_one_of_isDomain {A : Type*} [CommRing A] [NoZeroDivisors A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hmul : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp

private lemma constantCoeff_coordProj {R : Type*} [CommSemiring R] {V : Type*} (S : Set V)
    (p : MvPolynomial V R) :
    MvPolynomial.constantCoeff (PaperLib.MvPolynomial.coordProj R S p) =
      MvPolynomial.constantCoeff p := by
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq,
    PaperLib.MvPolynomial.coeff_coordProj, Finsupp.mapDomain_zero]

private lemma stanleyReisnerMk_eq_zero_of_idempotent_of_constantCoeff_eq_zero
    {K : Type*} [CommRing K] [IsDomain K] {V : Type*} {F : LowerSet (Set V)}
    {p : MvPolynomial V K} (he : IsIdempotentElem (MvPolynomial.stanleyReisnerMk K F p))
    (hc : MvPolynomial.constantCoeff p = 0) :
    MvPolynomial.stanleyReisnerMk K F p = 0 := by
  rw [MvPolynomial.stanleyReisnerMk_eq_zero_iff,
    MvPolynomial.stanleyReisnerIdeal_eq_iInf_coordVarIdeal_compl, Ideal.mem_iInf]
  intro T
  rw [Ideal.mem_iInf]
  intro hT
  rw [← PaperLib.MvPolynomial.ker_coordProj K T, RingHom.mem_ker,
    ← PaperLib.MvPolynomial.stanleyReisnerToFace_mk K hT p]
  have hidemp : IsIdempotentElem
      (PaperLib.MvPolynomial.stanleyReisnerToFace K hT
        (MvPolynomial.stanleyReisnerMk K F p)) :=
    he.map (PaperLib.MvPolynomial.stanleyReisnerToFace K hT).toRingHom
  rcases idempotent_eq_zero_or_one_of_isDomain hidemp with h0 | h1
  · exact h0
  · exfalso
    have hcc := congrArg (MvPolynomial.constantCoeff (R := K)) h1
    rw [PaperLib.MvPolynomial.stanleyReisnerToFace_mk, constantCoeff_coordProj, hc,
      map_one] at hcc
    exact zero_ne_one hcc

private lemma connectedSpace_primeSpectrum_stanleyReisnerRing
    {K : Type*} [CommRing K] [IsDomain K] {V : Type*} {F : LowerSet (Set V)} (hF : F ≠ ⊥) :
    ConnectedSpace (PrimeSpectrum (MvPolynomial.StanleyReisnerRing K F)) := by
  have hnt : Nontrivial (MvPolynomial.StanleyReisnerRing K F) :=
    (MvPolynomial.nontrivial_stanleyReisnerRing_iff K).mpr hF
  have h0F : (∅ : Set V) ∈ F := LowerSet.empty_mem_iff_ne_bot.mpr hF
  refine TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he ↦ ?_
  obtain ⟨p, rfl⟩ := MvPolynomial.stanleyReisnerMk_surjective K F e
  have hc_idemp : IsIdempotentElem (MvPolynomial.constantCoeff p) := by
    rw [← constantCoeff_coordProj (∅ : Set V) p,
      ← PaperLib.MvPolynomial.stanleyReisnerToFace_mk K h0F p]
    exact (he.map (PaperLib.MvPolynomial.stanleyReisnerToFace K h0F).toRingHom).map
      MvPolynomial.constantCoeff
  rcases idempotent_eq_zero_or_one_of_isDomain hc_idemp with hc0 | hc1
  · exact Or.inl (stanleyReisnerMk_eq_zero_of_idempotent_of_constantCoeff_eq_zero he hc0)
  · right
    have hsub : MvPolynomial.stanleyReisnerMk K F (1 - p) = 0 := by
      have he' : IsIdempotentElem (MvPolynomial.stanleyReisnerMk K F (1 - p)) := by
        rw [map_sub, map_one]
        exact he.one_sub
      have hc' : MvPolynomial.constantCoeff (1 - p) = 0 := by
        rw [map_sub, map_one, hc1, sub_self]
      exact stanleyReisnerMk_eq_zero_of_idempotent_of_constantCoeff_eq_zero he' hc'
    rw [map_sub, map_one, sub_eq_zero] at hsub
    exact hsub.symm

private lemma isFacet_indepLowerSet_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    G.indepLowerSet.IsFacet S ↔ Maximal G.IsIndepSet S := by
  rw [LowerSet.isFacet_iff_eq, maximal_iff]
  exact and_congr SimpleGraph.mem_indepLowerSet_iff
    (forall_congr' fun _ ↦ imp_congr SimpleGraph.mem_indepLowerSet_iff
      (imp_congr_right fun _ ↦ eq_comm))

/-- Every maximal independent set `S` of a finite Cohen–Macaulay graph `G` over a field `K` has
cardinality equal to the independence number `G.indepNum`. -/
theorem ncard_eq_indepNum_of_isCohenMacaulayGraph {K : Type*} [Field K] {V : Type*}
    [Finite V] {G : SimpleGraph V} (hCM : IsCohenMacaulayGraph K G)
    {S : Set V} (hS : Maximal G.IsIndepSet S) :
    S.ncard = G.indepNum := by
  let F := G.indepLowerSet
  let SR := MvPolynomial.StanleyReisnerRing K F
  let eSR : G.EdgeRing K ≃ₐ[K] SR :=
    Ideal.quotientEquivAlgOfEq K (G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet K)
  have hCMSR : TauCeti.Ring.IsCohenMacaulay SR :=
    eSR.toRingEquiv.isCohenMacaulay_iff.mp hCM
  have hConn : ConnectedSpace (PrimeSpectrum SR) :=
    connectedSpace_primeSpectrum_stanleyReisnerRing G.indepLowerSet_ne_bot
  have hFT : Algebra.FiniteType K SR :=
    Algebra.FiniteType.of_surjective (MvPolynomial.stanleyReisnerMk K F)
      (MvPolynomial.stanleyReisnerMk_surjective K F)
  have hEqui : Ring.IsEquidimensional SR :=
    Ring.isEquidimensional_of_isCohenMacaulay_of_connectedSpace K SR
  have hSfac : F.IsFacet S := isFacet_indepLowerSet_iff.mpr hS
  have hSF : S ∈ F := SimpleGraph.mem_indepLowerSet_iff.mpr hS.prop
  let p : Ideal SR :=
    Ideal.map (MvPolynomial.stanleyReisnerMk K F) (MvPolynomial.coordVarIdeal K Sᶜ)
  have hpMin : p ∈ minimalPrimes SR := by
    rw [PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerRing K F]
    exact ⟨S, LowerSet.mem_facets_iff.mpr hSfac, rfl⟩
  have hdimEq : ringKrullDim (SR ⧸ p) = ringKrullDim SR := hEqui p hpMin
  have hker : p = RingHom.ker (PaperLib.MvPolynomial.stanleyReisnerToFace K hSF).toRingHom :=
    (PaperLib.MvPolynomial.ker_stanleyReisnerToFace K hSF).symm
  have hdimLHS : ringKrullDim (SR ⧸ p) = (S.ncard : WithBot ℕ∞) := by
    rw [hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective
        (PaperLib.MvPolynomial.stanleyReisnerToFace_surjective K hSF)),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_coe_set_eq]
  have hdimRHS : ringKrullDim SR = (G.indepNum : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv eSR.toRingEquiv, SimpleGraph.ringKrullDim_edgeRing]
  rw [hdimLHS, hdimRHS] at hdimEq
  exact_mod_cast hdimEq

/-- Any two maximal independent sets of a finite Cohen–Macaulay graph `G` over a field `K` have
equal cardinality. -/
theorem ncard_eq_ncard_of_isCohenMacaulayGraph {K : Type*} [Field K] {V : Type*}
    [Finite V] {G : SimpleGraph V} (hCM : IsCohenMacaulayGraph K G)
    {S T : Set V} (hS : Maximal G.IsIndepSet S) (hT : Maximal G.IsIndepSet T) :
    S.ncard = T.ncard :=
  (ncard_eq_indepNum_of_isCohenMacaulayGraph hCM hS).trans
    (ncard_eq_indepNum_of_isCohenMacaulayGraph hCM hT).symm

end Unmixedness

/-! ### 3. Pure Shellability Criterion for Cohen–Macaulay Graphs -/

section PureShellable

private lemma sup_iInf_eq_of_isMonomialIdeal {K : Type*} [Field K] {V : Type*}
    {B : Ideal (MvPolynomial V K)} (hB : MvPolynomial.IsMonomialIdeal B)
    {κ : Sort*} {I : κ → Ideal (MvPolynomial V K)}
    (hI : ∀ k, MvPolynomial.IsMonomialIdeal (I k)) :
    B ⊔ (⨅ k, I k) = ⨅ k, (B ⊔ I k) := by
  have hLHS : MvPolynomial.IsMonomialIdeal (B ⊔ ⨅ k, I k) :=
    hB.sup (MvPolynomial.isMonomialIdeal_iInf hI)
  have hRHS : MvPolynomial.IsMonomialIdeal (⨅ k, (B ⊔ I k)) :=
    MvPolynomial.isMonomialIdeal_iInf fun k ↦ hB.sup (hI k)
  rw [hLHS.ext_iff hRHS]
  intro μ
  rw [hB.monomial_mem_sup_iff (MvPolynomial.isMonomialIdeal_iInf hI), Ideal.mem_iInf,
    Ideal.mem_iInf]
  refine ⟨fun h k ↦ (hB.monomial_mem_sup_iff (hI k)).mpr (h.imp id fun hk ↦ hk k), fun h ↦ ?_⟩
  by_cases hμB : MvPolynomial.monomial μ (1 : K) ∈ B
  · exact Or.inl hμB
  · exact Or.inr fun k ↦ ((hB.monomial_mem_sup_iff (hI k)).mp (h k)).resolve_left hμB

private lemma iInf_sup_eq_of_isMonomialIdeal {K : Type*} [Field K] {V : Type*}
    {κ : Sort*} {I : κ → Ideal (MvPolynomial V K)}
    (hI : ∀ k, MvPolynomial.IsMonomialIdeal (I k))
    {B : Ideal (MvPolynomial V K)} (hB : MvPolynomial.IsMonomialIdeal B) :
    (⨅ k, I k) ⊔ B = ⨅ k, (I k ⊔ B) := by
  rw [sup_comm, sup_iInf_eq_of_isMonomialIdeal hB hI]
  exact iInf_congr fun k ↦ sup_comm B (I k)

private lemma biInf_coordVarIdeal_singleton_eq_span_squarefreeMonomial
    {R : Type*} [CommSemiring R] {V : Type*} (S : Finset V) :
    (⨅ v ∈ S, MvPolynomial.coordVarIdeal R ({v} : Set V)) =
      Ideal.span {MvPolynomial.squarefreeMonomial R S} := by
  have himg : ({MvPolynomial.squarefreeMonomial R S} : Set (MvPolynomial V R)) =
      (fun d ↦ MvPolynomial.monomial d (1 : R)) '' {S.sum fun i ↦ Finsupp.single i 1} := by
    rw [Set.image_singleton, MvPolynomial.squarefreeMonomial_eq_monomial]
  ext f
  simp only [Ideal.mem_iInf, MvPolynomial.mem_coordVarIdeal_iff, Set.mem_singleton_iff,
    exists_eq_left]
  rw [himg, MvPolynomial.mem_ideal_span_monomial_image]
  simp only [Set.mem_singleton_iff, exists_eq_left, MvPolynomial.finset_sum_single_one_le_iff,
    Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff]
  exact ⟨fun h m hm v hv ↦ h v hv m hm, fun h v hv m hm ↦ h m hm v hv⟩

private lemma shelling_sup_eq_biInf {K : Type*} [Field K] {V : Type*} {m : ℕ}
    {F : Fin m → Finset V} {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 1 ≤ m)
    (hExch : ∀ ⦃i j : Fin m⦄, i < j →
      ∃ v ∈ (F j : Set V) \ (F i : Set V), ∃ l : Fin m, l < j ∧
        (F j : Set V) \ (F l : Set V) = {v}) :
    let rFin : Fin m := ⟨r, by omega⟩
    let A : Ideal (MvPolynomial V K) :=
      ⨅ (i : Fin m) (_ : i.val < r), MvPolynomial.coordVarIdeal K (F i : Set V)ᶜ
    let B : Ideal (MvPolynomial V K) := MvPolynomial.coordVarIdeal K (F rFin : Set V)ᶜ
    ∃ S : Finset V, S.Nonempty ∧ S ⊆ F rFin ∧
      A ⊔ B = ⨅ v ∈ S, MvPolynomial.coordVarIdeal K ((F rFin : Set V) \ {v})ᶜ ∧
      A ⊔ B = B ⊔ Ideal.span {MvPolynomial.squarefreeMonomial K S} := by
  classical
  intro rFin A B
  let S : Finset V := (F rFin).filter fun v ↦
    ∃ l : Fin m, l < rFin ∧ (F rFin : Set V) \ (F l : Set V) = {v}
  have hSsub : S ⊆ F rFin := Finset.filter_subset _ _
  have hSne : S.Nonempty := by
    have h0lt : (⟨0, by omega⟩ : Fin m) < rFin := Fin.mk_lt_mk.mpr (by omega)
    obtain ⟨v, hv, l, hlr, hdiff⟩ := hExch h0lt
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hv.1, l, hlr, hdiff⟩⟩
  have hAB_dist : A ⊔ B =
      ⨅ (i : Fin m) (_ : i.val < r),
        MvPolynomial.coordVarIdeal K ((F i : Set V) ∩ (F rFin : Set V))ᶜ := by
    have hA_iInf : A = ⨅ s : {i : Fin m // i.val < r},
        MvPolynomial.coordVarIdeal K (F s.1 : Set V)ᶜ := iInf_subtype'
    rw [hA_iInf, iInf_sup_eq_of_isMonomialIdeal
      (fun s ↦ MvPolynomial.isMonomialIdeal_coordVarIdeal K _)
      (MvPolynomial.isMonomialIdeal_coordVarIdeal K _), iInf_subtype']
    refine iInf_congr fun s ↦ ?_
    change MvPolynomial.coordVarIdeal K (F s.1 : Set V)ᶜ ⊔
        MvPolynomial.coordVarIdeal K (F rFin : Set V)ᶜ = _
    rw [← MvPolynomial.coordVarIdeal_union, ← Set.compl_inter]
  have hAB_iInf : A ⊔ B =
      ⨅ v ∈ S, MvPolynomial.coordVarIdeal K ((F rFin : Set V) \ {v})ᶜ := by
    rw [hAB_dist]
    refine le_antisymm (le_iInf₂ fun v hv ↦ ?_) (le_iInf₂ fun i hi ↦ ?_)
    · obtain ⟨_, l, hlr, hdiff⟩ := Finset.mem_filter.mp hv
      have hinter : (F l : Set V) ∩ (F rFin : Set V) = (F rFin : Set V) \ {v} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxl, hxr⟩ ↦ ⟨hxr, fun hxv ↦ ?_⟩, fun ⟨hxr, hxv⟩ ↦ ⟨?_, hxr⟩⟩
        · subst hxv
          have hmem : x ∈ (F rFin : Set V) \ (F l : Set V) := by rw [hdiff]; exact rfl
          exact hmem.2 hxl
        · by_contra hxl
          have hmem : x ∈ (F rFin : Set V) \ (F l : Set V) := ⟨hxr, hxl⟩
          rw [hdiff, Set.mem_singleton_iff] at hmem
          exact hxv hmem
      rw [← hinter]
      exact iInf₂_le l hlr
    · obtain ⟨v, hv, l, hlr, hdiff⟩ := hExch (Fin.mk_lt_mk.mpr hi)
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hv.1, l, hlr, hdiff⟩
      have hsub : (F i : Set V) ∩ (F rFin : Set V) ⊆ (F rFin : Set V) \ {v} := fun x hx ↦
        ⟨hx.2, fun hxv ↦ hv.2 (hxv ▸ hx.1)⟩
      exact (iInf₂_le v hvS).trans
        (MvPolynomial.coordVarIdeal_mono K (Set.compl_subset_compl.mpr hsub))
  have hAB_span : A ⊔ B = B ⊔ Ideal.span {MvPolynomial.squarefreeMonomial K S} := by
    rw [hAB_iInf]
    have hterm : ∀ v : V, MvPolynomial.coordVarIdeal K ((F rFin : Set V) \ {v})ᶜ =
        B ⊔ MvPolynomial.coordVarIdeal K ({v} : Set V) := fun v ↦ by
      have hc : ((F rFin : Set V) \ {v})ᶜ = (F rFin : Set V)ᶜ ∪ {v} := by
        ext x
        by_cases hx : x ∈ (F rFin : Set V) <;> by_cases hxv : x = v <;> simp [hx, hxv]
      rw [hc, MvPolynomial.coordVarIdeal_union]
    calc (⨅ v ∈ S, MvPolynomial.coordVarIdeal K ((F rFin : Set V) \ {v})ᶜ)
        = ⨅ s : ↥S, (B ⊔ MvPolynomial.coordVarIdeal K ({s.1} : Set V)) := by
          rw [iInf_subtype']
          exact iInf_congr fun s ↦ hterm s.1
      _ = B ⊔ ⨅ s : ↥S, MvPolynomial.coordVarIdeal K ({s.1} : Set V) :=
          (sup_iInf_eq_of_isMonomialIdeal (MvPolynomial.isMonomialIdeal_coordVarIdeal K _)
            fun s ↦ MvPolynomial.isMonomialIdeal_coordVarIdeal K _).symm
      _ = B ⊔ ⨅ v ∈ S, MvPolynomial.coordVarIdeal K ({v} : Set V) := by
          congr 1
          exact (iInf_subtype' (p := (· ∈ S))
            (f := fun v _ ↦ MvPolynomial.coordVarIdeal K ({v} : Set V))).symm
      _ = B ⊔ Ideal.span {MvPolynomial.squarefreeMonomial K S} := by
          rw [biInf_coordVarIdeal_singleton_eq_span_squarefreeMonomial]
  exact ⟨S, hSne, hSsub, hAB_iInf, hAB_span⟩

private lemma isCohenMacaulay_quotient_coordVarIdeal_compl (K : Type*) [Field K] {V : Type*}
    [Finite V] (T : Set V) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ MvPolynomial.coordVarIdeal K Tᶜ) :=
  (PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv K T).symm.toRingEquiv.isCohenMacaulay

private lemma isCohenMacaulay_quotient_coordVarIdeal_compl_sup_span_squarefree
    (K : Type*) [Field K] {V : Type*} [Finite V] {F₀ : Finset V} {S : Finset V}
    (hSne : S.Nonempty) (hSsub : S ⊆ F₀) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial V K ⧸
        (MvPolynomial.coordVarIdeal K (F₀ : Set V)ᶜ ⊔
          Ideal.span {MvPolynomial.squarefreeMonomial K S})) := by
  classical
  let T : Set V := (F₀ : Set V)
  let B : Ideal (MvPolynomial V K) := MvPolynomial.coordVarIdeal K Tᶜ
  let φ : MvPolynomial V K →ₐ[K] MvPolynomial ↥T K := PaperLib.MvPolynomial.coordProj K T
  let g : MvPolynomial ↥T K := φ (MvPolynomial.squarefreeMonomial K S)
  let S' : Finset ↥T := S.subtype (· ∈ T)
  have hg_eq : g = MvPolynomial.squarefreeMonomial K S' := by
    simp only [g, S', MvPolynomial.squarefreeMonomial_def, map_prod]
    rw [← Finset.prod_subtype_of_mem (f := fun v ↦ φ (MvPolynomial.X v))
      fun v hv ↦ Finset.mem_coe.mpr (hSsub hv)]
    exact Finset.prod_congr rfl fun x _ ↦ PaperLib.MvPolynomial.coordProj_X_mem K x.2
  have hg_ne_zero : g ≠ 0 := by
    intro h0
    have hsupp := congrArg MvPolynomial.support (hg_eq.symm.trans h0)
    rw [MvPolynomial.support_squarefreeMonomial, MvPolynomial.support_zero] at hsupp
    exact Finset.singleton_ne_empty _ hsupp
  have hS'ne : S'.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hSne
    let x₀ : ↥T := ⟨v₀, Finset.mem_coe.mpr (hSsub hv₀)⟩
    exact ⟨x₀, (Finset.mem_subtype (p := (· ∈ T)) (a := x₀)).mpr hv₀⟩
  have hIg_ne_top : Ideal.ofList [g] ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hS'ne
    intro htop
    have hle : Ideal.ofList [g] ≤ MvPolynomial.coordVarIdeal K ({x₀} : Set ↥T) := by
      rw [Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem, hg_eq,
        MvPolynomial.mem_coordVarIdeal_iff]
      intro μ hμ
      rw [MvPolynomial.support_squarefreeMonomial, Finset.mem_singleton] at hμ
      refine ⟨x₀, Set.mem_singleton x₀, ?_⟩
      rw [hμ, ← Finsupp.mem_support_iff, MvPolynomial.support_finset_sum_single_one]
      exact hx₀
    exact (MvPolynomial.isPrime_coordVarIdeal K ({x₀} : Set ↥T)).ne_top
      (top_le_iff.mp (htop ▸ hle))
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial ↥T K) [g] :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr
      (IsSMulRegular.of_ne_zero hg_ne_zero)
  have hCM_quot : TauCeti.Ring.IsCohenMacaulay (MvPolynomial ↥T K ⧸ Ideal.ofList [g]) :=
    TauCeti.Ring.IsCohenMacaulay.quotient_of_isWeaklyRegular hreg hIg_ne_top
  let ψ : MvPolynomial V K →+* MvPolynomial ↥T K ⧸ Ideal.ofList [g] :=
    (Ideal.Quotient.mk (Ideal.ofList [g])).comp φ.toRingHom
  have hψ_surj : Function.Surjective ψ :=
    Ideal.Quotient.mk_surjective.comp (PaperLib.MvPolynomial.coordProj_surjective K T)
  have hker : RingHom.ker ψ = B ⊔ Ideal.span {MvPolynomial.squarefreeMonomial K S} := by
    refine le_antisymm (fun p hp ↦ ?_) (sup_le ?_ ?_)
    · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.ofList_singleton, Ideal.mem_span_singleton] at hp
      obtain ⟨q, hq⟩ := hp
      let q₀ : MvPolynomial V K := MvPolynomial.rename Subtype.val q
      have hdiff : p - q₀ * MvPolynomial.squarefreeMonomial K S ∈ B := by
        have hq' : φ p = g * q := hq
        change p - q₀ * MvPolynomial.squarefreeMonomial K S ∈ MvPolynomial.coordVarIdeal K Tᶜ
        rw [← PaperLib.MvPolynomial.ker_coordProj K T, RingHom.mem_ker]
        change φ (p - q₀ * MvPolynomial.squarefreeMonomial K S) = 0
        rw [map_sub, map_mul, PaperLib.MvPolynomial.coordProj_rename_subtypeVal, hq',
          mul_comm, sub_self]
      have hmul : q₀ * MvPolynomial.squarefreeMonomial K S ∈
          Ideal.span {MvPolynomial.squarefreeMonomial K S} :=
        Ideal.mul_mem_left _ q₀ (Ideal.mem_span_singleton_self _)
      simpa using add_mem (Ideal.mem_sup_left hdiff) (Ideal.mem_sup_right hmul)
    · intro p hp
      rw [RingHom.mem_ker, RingHom.comp_apply]
      have hp0 : φ p = 0 := by
        have hp' : p ∈ MvPolynomial.coordVarIdeal K Tᶜ := hp
        rwa [← PaperLib.MvPolynomial.ker_coordProj K T, RingHom.mem_ker] at hp'
      change Ideal.Quotient.mk (Ideal.ofList [g]) (φ p) = 0
      rw [hp0, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.ofList_singleton]
      exact Ideal.mem_span_singleton_self g
  exact ((Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hψ_surj)).symm.isCohenMacaulay

private lemma height_coordVarIdeal_compl (K : Type*) [Field K] {V : Type*} [Finite V] (T : Set V) :
    (MvPolynomial.coordVarIdeal K Tᶜ).height = (Nat.card V - T.ncard : ℕ) := by
  let p := MvPolynomial.coordVarIdeal K Tᶜ
  have hp : p.IsPrime := MvPolynomial.isPrime_coordVarIdeal K Tᶜ
  have : IrreducibleSpace (PrimeSpectrum (MvPolynomial V K)) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
      (by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot)
  have hform := Ideal.height_add_ringKrullDim_quotient_of_finiteType K p
  rw [PaperLib.MvPolynomial.ringKrullDim_quotient_coordVarIdeal_compl K T,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, zero_add, Nat.card_coe_set_eq] at hform
  have hle : T.ncard ≤ Nat.card V := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ T)
  have hsum : (((Nat.card V - T.ncard : ℕ) : ℕ∞) : WithBot ℕ∞) + (T.ncard : WithBot ℕ∞) =
      (Nat.card V : WithBot ℕ∞) := by
    exact_mod_cast Nat.sub_add_cancel hle
  rw [← hsum, ENat.WithBot.add_natCast_cancel] at hform
  exact WithBot.coe_inj.mp hform

private lemma exists_le_of_iInf_le_prime {R : Type*} [CommRing R] {κ : Type*} [Finite κ]
    (I : κ → Ideal R) {P : Ideal R} [P.IsPrime] (hle : (⨅ k, I k) ≤ P) :
    ∃ k : κ, I k ≤ P := by
  classical
  cases nonempty_fintype κ
  rw [← Finset.inf_univ_eq_iInf] at hle
  have hfin : ∀ (s : Finset κ), s.inf I ≤ P → ∃ k ∈ s, I k ≤ P := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
      intro htop
      rw [Finset.inf_empty] at htop
      exact (Ideal.IsPrime.ne_top ‹_› (top_le_iff.mp htop)).elim
    | insert a t _ ih =>
      intro hinf
      rw [Finset.inf_insert] at hinf
      by_cases ha : I a ≤ P
      · exact ⟨a, Finset.mem_insert_self a t, ha⟩
      · obtain ⟨x, hxa, hxP⟩ := Set.not_subset.mp ha
        have htP : t.inf I ≤ P := fun y hy ↦ by
          have hxy : x * y ∈ I a ⊓ t.inf I :=
            ⟨Ideal.mul_mem_right y _ hxa, Ideal.mul_mem_left _ x hy⟩
          exact (Ideal.IsPrime.mem_or_mem ‹_› (hinf hxy)).resolve_left hxP
        obtain ⟨k, hkt, hkP⟩ := ih htP
        exact ⟨k, Finset.mem_insert_of_mem hkt, hkP⟩
  obtain ⟨k, _, hkP⟩ := hfin Finset.univ hle
  exact ⟨k, hkP⟩

private lemma height_map_localization_of_iInf_isPrime {R : Type*} [CommRing R] {κ : Type*}
    [Finite κ] (P_fam : κ → Ideal R) (hPrime : ∀ k, (P_fam k).IsPrime) {h : ℕ}
    (hHt : ∀ k, (P_fam k).height = h) (Q : Ideal R) [Q.IsPrime] (hle : (⨅ k, P_fam k) ≤ Q) :
    ((⨅ k, P_fam k).map (algebraMap R (Localization.AtPrime Q))).height = h := by
  let J := ⨅ k, P_fam k
  let R_Q := Localization.AtPrime Q
  let locJ : Ideal R_Q := J.map (algebraMap R R_Q)
  have hloc_le_max : locJ ≤ IsLocalRing.maximalIdeal R_Q := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R_Q Q x).mpr (hle hx)
  obtain ⟨R₀, hR₀, -⟩ :=
    Ideal.exists_minimalPrimes_le (J := IsLocalRing.maximalIdeal R_Q) hloc_le_max
  have hmin_ht : ∀ R' ∈ locJ.minimalPrimes, R'.height = h := by
    intro R' hR'
    have hR'p : R'.IsPrime := hR'.isPrime
    let P' : Ideal R := R'.under R
    have hP'p : P'.IsPrime := Ideal.comap_isPrime (algebraMap R R_Q) R'
    have hP'Q : P' ≤ Q := fun x hx ↦ by
      by_contra hxQ
      have hu : IsUnit (algebraMap R R_Q x) :=
        IsLocalization.map_units R_Q (⟨x, hxQ⟩ : Q.primeCompl)
      exact hR'p.ne_top (Ideal.eq_top_of_isUnit_mem R' hx hu)
    have hJP' : J ≤ P' := Ideal.le_comap_map.trans (Ideal.comap_mono hR'.le)
    obtain ⟨k, hkP'⟩ := exists_le_of_iInf_le_prime P_fam hJP'
    have hdisj : Disjoint (Q.primeCompl : Set R) (P_fam k) :=
      Set.disjoint_left.mpr fun x hxQ hxk ↦ hxQ (hP'Q (hkP' hxk))
    have hPk_prime := hPrime k
    let Rk : Ideal R_Q := (P_fam k).map (algebraMap R R_Q)
    have hRk_prime : Rk.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl R_Q (P_fam k) hPk_prime hdisj
    have hloc_le_Rk : locJ ≤ Rk := Ideal.map_mono (iInf_le P_fam k)
    have hRk_le_R' : Rk ≤ R' :=
      (Ideal.map_mono hkP').trans (IsLocalization.map_under Q.primeCompl R_Q R').le
    have hR'_eq : R' = Rk := le_antisymm (hR'.2 ⟨hRk_prime, hloc_le_Rk⟩ hRk_le_R') hRk_le_R'
    have hP'_eq : R'.under R = P_fam k := by
      rw [hR'_eq]
      exact IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl R_Q hPk_prime hdisj
    rw [← IsLocalization.height_under Q.primeCompl R', hP'_eq, hHt k]
  rw [locJ.height_eq_inf_minimalPrimes]
  exact le_antisymm ((iInf₂_le R₀ hR₀).trans (hmin_ht R₀ hR₀).le)
    (le_iInf₂ fun R' hR' ↦ (hmin_ht R' hR').ge)

private lemma map_localization_inf_eq {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] (A B : Ideal R) :
    (A ⊓ B).map (algebraMap R S) = A.map (algebraMap R S) ⊓ B.map (algebraMap R S) := by
  refine le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right))
    fun x ⟨hxA, hxB⟩ ↦ ?_
  obtain ⟨⟨⟨a, ha⟩, s₁⟩, hs₁⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hxA
  obtain ⟨⟨⟨b, hb⟩, s₂⟩, hs₂⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hxB
  dsimp only at hs₁ hs₂
  have heq : algebraMap R S ((s₂ : R) * a) = algebraMap R S ((s₁ : R) * b) := by
    calc algebraMap R S ((s₂ : R) * a)
        = algebraMap R S s₂ * (x * algebraMap R S s₁) := by rw [map_mul, ← hs₁]
      _ = algebraMap R S s₁ * (x * algebraMap R S s₂) := by ring
      _ = algebraMap R S ((s₁ : R) * b) := by rw [hs₂, ← map_mul]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).mp heq
  let u : R := (c : R) * ((s₂ : R) * a)
  have huAB : u ∈ A ⊓ B := by
    refine ⟨Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ha), ?_⟩
    change (c : R) * ((s₂ : R) * a) ∈ B
    rw [hc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hb)
  refine (IsLocalization.mem_map_algebraMap_iff M S).mpr ⟨(⟨u, huAB⟩, c * (s₁ * s₂)), ?_⟩
  dsimp only [u, Submonoid.coe_mul]
  rw [map_mul, map_mul, map_mul, map_mul, ← hs₁]
  ring

private lemma depth_inf_bound_of_ideals {R : Type*} [CommRing R] [IsLocalRing R]
    (I₁ I₂ : Ideal R) :
    (IsLocalRing.depth (ModuleCat.of R (R ⧸ I₁)) ⊓ IsLocalRing.depth (ModuleCat.of R (R ⧸ I₂))) ⊓
        (IsLocalRing.depth (ModuleCat.of R (R ⧸ (I₁ ⊔ I₂))) + 1) ≤
      IsLocalRing.depth (ModuleCat.of R (R ⧸ (I₁ ⊓ I₂))) := by
  let f₀ : R →ₗ[R] (R ⧸ I₁) × (R ⧸ I₂) :=
    { toFun := fun r ↦ (Submodule.Quotient.mk r, Submodule.Quotient.mk r)
      map_add' := fun x y ↦ by rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]; rfl
      map_smul' := fun c x ↦ by rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]; rfl }
  let first : (R ⧸ (I₁ ⊓ I₂)) →ₗ[R] (R ⧸ I₁) × (R ⧸ I₂) :=
    Submodule.liftQ (I₁ ⊓ I₂) f₀ fun x hx ↦ by
      rw [LinearMap.mem_ker]
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero I₁).mpr hx.1)
        ((Submodule.Quotient.mk_eq_zero I₂).mpr hx.2)
  let g₁ : (R ⧸ I₁) →ₗ[R] R ⧸ (I₁ ⊔ I₂) := Submodule.factor le_sup_left
  let g₂ : (R ⧸ I₂) →ₗ[R] R ⧸ (I₁ ⊔ I₂) := Submodule.factor le_sup_right
  let second : (R ⧸ I₁) × (R ⧸ I₂) →ₗ[R] R ⧸ (I₁ ⊔ I₂) :=
    g₁.comp (LinearMap.fst R (R ⧸ I₁) (R ⧸ I₂)) -
      g₂.comp (LinearMap.snd R (R ⧸ I₁) (R ⧸ I₂))
  have hinj : Function.Injective first := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hprod : (Submodule.Quotient.mk x : R ⧸ I₁) = 0 ∧
        (Submodule.Quotient.mk x : R ⧸ I₂) = 0 := Prod.mk_eq_zero.mp hq
    exact (Submodule.Quotient.mk_eq_zero (I₁ ⊓ I₂)).mpr
      ⟨(Submodule.Quotient.mk_eq_zero I₁).mp hprod.1,
        (Submodule.Quotient.mk_eq_zero I₂).mp hprod.2⟩
  have hsurj : Function.Surjective second := fun q ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨(Submodule.Quotient.mk z, Submodule.Quotient.mk 0), ?_⟩
    change (Submodule.Quotient.mk z : R ⧸ (I₁ ⊔ I₂)) - Submodule.Quotient.mk 0 =
      Submodule.Quotient.mk z
    rw [Submodule.Quotient.mk_zero, sub_zero]
  have hexact : Function.Exact first second := fun ⟨q₁, q₂⟩ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    change (Submodule.Quotient.mk x : R ⧸ (I₁ ⊔ I₂)) - Submodule.Quotient.mk y = 0 ↔
      (Submodule.Quotient.mk x, Submodule.Quotient.mk y) ∈ LinearMap.range first
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxy
      refine ⟨Submodule.Quotient.mk (x - a), Prod.ext ?_ ?_⟩
      · change (Submodule.Quotient.mk (x - a) : R ⧸ I₁) = Submodule.Quotient.mk x
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        simpa using I₁.neg_mem ha
      · change (Submodule.Quotient.mk (x - a) : R ⧸ I₂) = Submodule.Quotient.mk y
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        have hsub : x - a - y = b := by linear_combination -hab
        rw [hsub]
        exact hb
    · rintro ⟨q, hq⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨hx, hy⟩ := Prod.mk.inj hq
      have hzx : z - x ∈ I₁ := (Submodule.Quotient.eq I₁).mp hx
      have hzy : z - y ∈ I₂ := (Submodule.Quotient.eq I₂).mp hy
      have hsplit : x - y = -(z - x) + (z - y) := by ring
      rw [hsplit]
      exact Submodule.add_mem_sup (I₁.neg_mem hzx) hzy
  have hbound := IsLocalRing.depth_min_snd_trd_add_one_le_fst_of_exact
    first second hexact hinj hsurj
  rwa [IsLocalRing.depth_prod] at hbound

private lemma isCohenMacaulay_quotient_of_forall_localization {R : Type*} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) :
    TauCeti.Ring.IsCohenMacaulay (R ⧸ I) ↔
      ∀ (Q : Ideal R) [Q.IsPrime],
        Module.IsCohenMacaulay (Localization.AtPrime Q)
          (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))) := by
  rw [← Module.isGloballyCohenMacaulay_self_iff,
    ← Module.isGloballyCohenMacaulay_restrictScalars_iff_of_surjective
      (R := R) (T := R ⧸ I) Ideal.Quotient.mk_surjective,
    Module.isGloballyCohenMacaulay_iff]
  have hfin : Module.Finite R (R ⧸ I) :=
    .of_surjective (Submodule.mkQ I) Ideal.Quotient.mk_surjective
  simp only [‹IsNoetherianRing R›, hfin, true_and]
  refine forall_congr' fun Q ↦ forall_congr' fun _ ↦ ?_
  let R_Q := Localization.AtPrime Q
  let e : LocalizedModule Q.primeCompl (R ⧸ I) ≃ₗ[R_Q] R_Q ⧸ I.map (algebraMap R R_Q) :=
    ((IsLocalizedModule.iso Q.primeCompl
      (I.toLocalizedQuotient' R_Q Q.primeCompl (Algebra.linearMap R R_Q))
      ).extendScalarsOfIsLocalization Q.primeCompl R_Q).trans
      (Submodule.quotEquivOfEq _ _ (Ideal.localized'_eq_map R_Q Q.primeCompl I))
  exact e.isCohenMacaulay_iff

/-- **Villarreal's pure shellability theorem for graphs**: if all maximal independent sets of a
finite simple graph `G` have the same cardinality (`hUnm`) and the facets of `G.indepLowerSet`
admit a shelling order (`hShell`), then `G` is Cohen–Macaulay over every field `K`. -/
theorem isCohenMacaulayGraph_of_pure_facets (K : Type*) [Field K] {V : Type*} [Finite V]
    {G : SimpleGraph V}
    (hUnm : ∀ ⦃S T : Set V⦄, Maximal G.IsIndepSet S → Maximal G.IsIndepSet T →
      S.ncard = T.ncard)
    (hShell : ∃ (m : ℕ) (F : Fin m → Finset V),
      (∀ i : Fin m, G.indepLowerSet.IsFacet (F i)) ∧
      Function.Injective F ∧
      (∀ A : Finset V, G.indepLowerSet.IsFacet A → ∃ i : Fin m, F i = A) ∧
      ∀ ⦃i j : Fin m⦄, i < j →
        ∃ v ∈ (F j : Set V) \ (F i : Set V), ∃ l : Fin m, l < j ∧
          (F j : Set V) \ (F l : Set V) = {v}) :
    IsCohenMacaulayGraph K G := by
  obtain ⟨m, F, hFacet, hInj, hSurj, hExch⟩ := hShell
  obtain ⟨M₀, -, hM₀fac⟩ := LowerSet.exists_subset_isFacet G.empty_mem_indepLowerSet
  let A₀ : Finset V := M₀.toFinite.toFinset
  have hA₀fac : G.indepLowerSet.IsFacet (A₀ : Set V) := by
    rwa [Set.Finite.coe_toFinset]
  obtain ⟨i₀, -⟩ := hSurj A₀ hA₀fac
  have hm : 1 ≤ m := Nat.succ_le_of_lt i₀.pos
  let d : ℕ := (F ⟨0, hm⟩).card
  have hcard : ∀ j : Fin m, (F j).card = d := fun j ↦ by
    have heq := hUnm (isFacet_indepLowerSet_iff.mp (hFacet j))
      (isFacet_indepLowerSet_iff.mp (hFacet ⟨0, hm⟩))
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at heq
  let P := MvPolynomial V K
  let I : ℕ → Ideal P := fun r ↦
    ⨅ (j : Fin m) (_ : j.val < r), MvPolynomial.coordVarIdeal K (F j : Set V)ᶜ
  have hIm : I m = G.edgeIdeal K := by
    rw [G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet K,
      MvPolynomial.stanleyReisnerIdeal_eq_iInf_isFacet_coordVarIdeal_compl K G.indepLowerSet]
    refine le_antisymm (le_iInf₂ fun S hS ↦ ?_)
      (le_iInf₂ fun j _ ↦ iInf₂_le (F j : Set V) (hFacet j))
    let A : Finset V := S.toFinite.toFinset
    have hAS : (A : Set V) = S := Set.Finite.coe_toFinset _
    obtain ⟨j, hj⟩ := hSurj A (hAS.symm ▸ hS)
    rw [← hAS, ← hj]
    exact iInf₂_le j j.isLt
  have hind : ∀ r : ℕ, 1 ≤ r → r ≤ m → TauCeti.Ring.IsCohenMacaulay (P ⧸ I r) := by
    intro r hr1
    induction r, hr1 using Nat.le_induction with
    | base =>
      intro _
      have hI1 : I 1 = MvPolynomial.coordVarIdeal K (F ⟨0, hm⟩ : Set V)ᶜ := by
        dsimp only [I]
        refine le_antisymm (iInf₂_le (⟨0, hm⟩ : Fin m) Nat.zero_lt_one) ?_
        refine le_iInf₂ fun j hj ↦ ?_
        have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
        rw [hj0]
      exact (Ideal.quotEquivOfEq hI1).isCohenMacaulay_iff.mpr
        (isCohenMacaulay_quotient_coordVarIdeal_compl K _)
    | succ r hr1 ih =>
      intro hrm
      let rFin : Fin m := ⟨r, by omega⟩
      let A : Ideal P := I r
      let B : Ideal P := MvPolynomial.coordVarIdeal K (F rFin : Set V)ᶜ
      have hIr_succ : I (r + 1) = A ⊓ B := by
        refine le_antisymm ?_ ?_
        · exact le_inf
            (le_iInf₂ fun j hj ↦ iInf₂_le j (by omega))
            (iInf₂_le rFin (by change r < r + 1; omega))
        · refine le_iInf₂ fun j hj ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact inf_le_left.trans (iInf₂_le j hlt)
          · have hjr : j = rFin := Fin.ext heq
            rw [hjr]
            exact inf_le_right
      have hd1 : 1 ≤ d := by
        by_contra! hd0
        have hr0 : F rFin = ∅ := Finset.card_eq_zero.mp (by have := hcard rFin; omega)
        have h00 : F ⟨0, hm⟩ = ∅ := Finset.card_eq_zero.mp (by have := hcard ⟨0, hm⟩; omega)
        have hne : rFin ≠ ⟨0, hm⟩ := fun h ↦ by
          have hval := congrArg Fin.val h; dsimp [rFin] at hval; omega
        exact hne (hInj (hr0.trans h00.symm))
      have hd_le_n : d ≤ Nat.card V := by
        rw [← hcard rFin, ← Set.ncard_coe_finset, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ _)
      obtain ⟨S, hSne, hSsub, hAB_iInf, hAB_span⟩ :=
        shelling_sup_eq_biInf (K := K) hr1 hrm hExch
      have hCMA : TauCeti.Ring.IsCohenMacaulay (P ⧸ A) := ih (by omega)
      have hCMB : TauCeti.Ring.IsCohenMacaulay (P ⧸ B) :=
        isCohenMacaulay_quotient_coordVarIdeal_compl K (F rFin : Set V)
      have hCMAB : TauCeti.Ring.IsCohenMacaulay (P ⧸ (A ⊔ B)) :=
        (Ideal.quotEquivOfEq hAB_span).isCohenMacaulay_iff.mpr
          (isCohenMacaulay_quotient_coordVarIdeal_compl_sup_span_squarefree K hSne hSsub)
      rw [hIr_succ, isCohenMacaulay_quotient_of_forall_localization]
      intro Q hQ
      let R_Q := Localization.AtPrime Q
      let loc : Ideal P → Ideal R_Q := fun J ↦ J.map (algebraMap P R_Q)
      have hCMA_Q : Module.IsCohenMacaulay R_Q (R_Q ⧸ loc A) :=
        (isCohenMacaulay_quotient_of_forall_localization A).mp hCMA Q
      have hCMB_Q : Module.IsCohenMacaulay R_Q (R_Q ⧸ loc B) :=
        (isCohenMacaulay_quotient_of_forall_localization B).mp hCMB Q
      have hCMAB_Q : Module.IsCohenMacaulay R_Q (R_Q ⧸ loc (A ⊔ B)) :=
        (isCohenMacaulay_quotient_of_forall_localization (A ⊔ B)).mp hCMAB Q
      have hloc_inf : loc (A ⊓ B) = loc A ⊓ loc B := map_localization_inf_eq Q.primeCompl R_Q A B
      have hloc_sup : loc (A ⊔ B) = loc A ⊔ loc B := Ideal.map_sup (algebraMap P R_Q) A B
      by_cases hAQ : A ≤ Q
      · by_cases hBQ : B ≤ Q
        · have hABQ : A ⊔ B ≤ Q := sup_le hAQ hBQ
          have hInfQ : A ⊓ B ≤ Q := inf_le_left.trans hAQ
          have hne_top_of_le : ∀ {J : Ideal P}, J ≤ Q → loc J ≠ ⊤ := fun {J} hJQ htop ↦ by
            have hle_max : loc J ≤ IsLocalRing.maximalIdeal R_Q := by
              rw [Ideal.map_le_iff_le_comap]
              exact fun x hx ↦
                (IsLocalization.AtPrime.to_map_mem_maximal_iff R_Q Q x).mpr (hJQ hx)
            exact (IsLocalRing.maximalIdeal.isMaximal R_Q).ne_top
              (top_le_iff.mp (htop ▸ hle_max))
          have hlocA_ne : loc A ≠ ⊤ := hne_top_of_le hAQ
          have hlocB_ne : loc B ≠ ⊤ := hne_top_of_le hBQ
          have hlocAB_ne : loc (A ⊔ B) ≠ ⊤ := hne_top_of_le hABQ
          have hlocInf_ne : loc (A ⊓ B) ≠ ⊤ := hne_top_of_le hInfQ
          have hntA : Nontrivial (R_Q ⧸ loc A) := Ideal.Quotient.nontrivial_iff.mpr hlocA_ne
          have hntB : Nontrivial (R_Q ⧸ loc B) := Ideal.Quotient.nontrivial_iff.mpr hlocB_ne
          have hntAB : Nontrivial (R_Q ⧸ loc (A ⊔ B)) :=
            Ideal.Quotient.nontrivial_iff.mpr hlocAB_ne
          have hntInf : Nontrivial (R_Q ⧸ loc (A ⊓ B)) :=
            Ideal.Quotient.nontrivial_iff.mpr hlocInf_ne
          have hhtI : ∀ {t : ℕ}, I t ≤ Q → (loc (I t)).height = (Nat.card V - d : ℕ) :=
            fun {t} htQ ↦ by
              have hIt : I t = ⨅ s : {j : Fin m // j.val < t},
                  MvPolynomial.coordVarIdeal K (F s.1 : Set V)ᶜ := iInf_subtype'
              change ((I t).map (algebraMap P R_Q)).height = _
              rw [hIt]
              refine height_map_localization_of_iInf_isPrime _
                (fun s ↦ MvPolynomial.isPrime_coordVarIdeal K _) (fun s ↦ ?_) Q (hIt ▸ htQ)
              rw [height_coordVarIdeal_compl, Set.ncard_coe_finset, hcard s.1]
          have hhtA : (loc A).height = (Nat.card V - d : ℕ) := hhtI hAQ
          have hhtInf : (loc (A ⊓ B)).height = (Nat.card V - d : ℕ) := by
            rw [← hIr_succ]; exact hhtI (hIr_succ.symm ▸ hInfQ)
          have hhtB : (loc B).height = (Nat.card V - d : ℕ) := by
            have hB_sub : B = ⨅ (_ : Unit), MvPolynomial.coordVarIdeal K (F rFin : Set V)ᶜ := by
              simp [B]
            change (B.map (algebraMap P R_Q)).height = _
            rw [hB_sub]
            refine height_map_localization_of_iInf_isPrime _
              (fun _ ↦ MvPolynomial.isPrime_coordVarIdeal K _) (fun _ ↦ ?_) Q (hB_sub ▸ hBQ)
            rw [height_coordVarIdeal_compl, Set.ncard_coe_finset, hcard rFin]
          have hhtAB : (loc (A ⊔ B)).height = (Nat.card V - d + 1 : ℕ) := by
            have hAB_sub : A ⊔ B = ⨅ s : ↥S,
                MvPolynomial.coordVarIdeal K ((F rFin : Set V) \ {s.1})ᶜ := by
              rw [hAB_iInf]; exact iInf_subtype'
            change ((A ⊔ B).map (algebraMap P R_Q)).height = _
            rw [hAB_sub]
            refine height_map_localization_of_iInf_isPrime _
              (fun s ↦ MvPolynomial.isPrime_coordVarIdeal K _) (fun s ↦ ?_) Q (hAB_sub ▸ hABQ)
            have hsF : s.1 ∈ (F rFin : Set V) := Finset.mem_coe.mpr (hSsub s.2)
            have hncard : ((F rFin : Set V) \ {s.1}).ncard = d - 1 := by
              rw [Set.ncard_sdiff_singleton_of_mem hsF, Set.ncard_coe_finset, hcard rFin]
            rw [height_coordVarIdeal_compl, hncard]
            exact_mod_cast (by omega : Nat.card V - (d - 1) = Nat.card V - d + 1)
          have hCM_RQ : Module.IsCohenMacaulay R_Q R_Q :=
            TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization Q
          obtain ⟨q_ht, hq_ht⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hQ.ne_top)
          have hdim_RQ : ringKrullDim R_Q = (q_ht : WithBot ℕ∞) := by
            rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q R_Q, ← hq_ht]
            rfl
          have hexists_nat_dim : ∀ {J' : Ideal R_Q}, J' ≠ ⊤ →
              ∃ k : ℕ, ringKrullDim (R_Q ⧸ J') = (k : WithBot ℕ∞) := fun {J'} hJ' ↦ by
            have : Nontrivial (R_Q ⧸ J') := Ideal.Quotient.nontrivial_iff.mpr hJ'
            have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (R_Q ⧸ J') :=
              ringKrullDim_nonneg_of_nontrivial
            have hle : ringKrullDim (R_Q ⧸ J') ≤ (q_ht : WithBot ℕ∞) :=
              (ringKrullDim_quotient_le J').trans hdim_RQ.le
            obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
              (ne_bot_of_le_ne_bot WithBot.zero_ne_bot h0)
            rw [← he] at hle ⊢
            have he_lt : e < ⊤ := (WithBot.coe_le_coe.mp hle).trans_lt (ENat.natCast_lt_top q_ht)
            obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp he_lt.ne
            exact ⟨k, by rw [← hk]; rfl⟩
          obtain ⟨k, hkAB⟩ := hexists_nat_dim hlocAB_ne
          obtain ⟨kA, hkA⟩ := hexists_nat_dim hlocA_ne
          obtain ⟨kB, hkB⟩ := hexists_nat_dim hlocB_ne
          obtain ⟨kInf, hkInf⟩ := hexists_nat_dim hlocInf_ne
          have hcatAB := hCM_RQ.height_add_ringKrullDim_quotient_of_ne_top hlocAB_ne
          rw [hhtAB, hkAB, hdim_RQ] at hcatAB
          have hnatAB : (Nat.card V - d + 1) + k = q_ht := by exact_mod_cast hcatAB
          have hk_eq : ∀ {J' : Ideal R_Q} (hJ' : J' ≠ ⊤) {kJ : ℕ},
              J'.height = (Nat.card V - d : ℕ) → ringKrullDim (R_Q ⧸ J') = (kJ : WithBot ℕ∞) →
              kJ = k + 1 := fun {J'} hJ' {kJ} hhtJ hdimJ ↦ by
            have hcat := hCM_RQ.height_add_ringKrullDim_quotient_of_ne_top hJ'
            rw [hhtJ, hdimJ, hdim_RQ] at hcat
            have hnat : (Nat.card V - d) + kJ = q_ht := by exact_mod_cast hcat
            omega
          have hkA : ringKrullDim (R_Q ⧸ loc A) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
            have hkA' := hkA
            rwa [hk_eq hlocA_ne hhtA hkA] at hkA'
          have hkB : ringKrullDim (R_Q ⧸ loc B) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
            have hkB' := hkB
            rwa [hk_eq hlocB_ne hhtB hkB] at hkB'
          have hkInf : ringKrullDim (R_Q ⧸ loc (A ⊓ B)) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
            have hkInf' := hkInf
            rwa [hk_eq hlocInf_ne hhtInf hkInf] at hkInf'
          have hdepth_eq : ∀ {J' : Ideal R_Q} [Nontrivial (R_Q ⧸ J')]
              (hcm : Module.IsCohenMacaulay R_Q (R_Q ⧸ J')) {d₀ : ℕ},
              ringKrullDim (R_Q ⧸ J') = (d₀ : WithBot ℕ∞) →
              IsLocalRing.depth (ModuleCat.of R_Q (R_Q ⧸ J')) = d₀ := by
            intro J' _ hcm d₀ hdim₀
            have hd := hcm.depth_eq
            rw [Module.supportDim_quotient_eq_ringKrullDim, hdim₀] at hd
            exact WithBot.coe_inj.mp hd
          have hdA := hdepth_eq hCMA_Q hkA
          have hdB := hdepth_eq hCMB_Q hkB
          have hdAB := hdepth_eq hCMAB_Q hkAB
          have hses := depth_inf_bound_of_ideals (loc A) (loc B)
          rw [← hloc_sup, ← hloc_inf, hdA, hdB, hdAB, inf_idem, ← Nat.cast_add_one,
            inf_idem] at hses
          rw [Module.isCohenMacaulay_iff_supportDim_le_depth,
            Module.supportDim_quotient_eq_ringKrullDim, hkInf]
          exact WithBot.coe_le_coe.mpr hses
        · obtain ⟨b, hbB, hbQ⟩ := Set.not_subset.mp hBQ
          have hlocB_top : loc B = ⊤ := Ideal.eq_top_of_isUnit_mem (loc B)
            (Ideal.mem_map_of_mem _ hbB) (IsLocalization.map_units R_Q (⟨b, hbQ⟩ : Q.primeCompl))
          have heq : loc (A ⊓ B) = loc A := by rw [hloc_inf, hlocB_top, inf_top_eq]
          exact (Submodule.quotEquivOfEq _ _ heq).isCohenMacaulay_iff.mpr hCMA_Q
      · obtain ⟨a, haA, haQ⟩ := Set.not_subset.mp hAQ
        have hlocA_top : loc A = ⊤ := Ideal.eq_top_of_isUnit_mem (loc A)
          (Ideal.mem_map_of_mem _ haA) (IsLocalization.map_units R_Q (⟨a, haQ⟩ : Q.primeCompl))
        have heq : loc (A ⊓ B) = loc B := by rw [hloc_inf, hlocA_top, top_inf_eq]
        exact (Submodule.quotEquivOfEq _ _ heq).isCohenMacaulay_iff.mpr hCMB_Q
  rw [isCohenMacaulayGraph_iff]
  exact (Ideal.quotEquivOfEq hIm).isCohenMacaulay_iff.mp (hind m hm le_rfl)

/-- Over any field `K` and finite vertex type `V`, the complete graph `⊤ : SimpleGraph V` is
Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_top (K : Type*) [Field K] {V : Type*} [Finite V] :
    IsCohenMacaulayGraph K (⊤ : SimpleGraph V) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have htop_eq_bot : (⊤ : SimpleGraph V) = (⊥ : SimpleGraph V) := Subsingleton.elim _ _
    rw [htop_eq_bot]
    exact isCohenMacaulayGraph_bot K
  · classical
    have hisFacet_iff : ∀ S : Set V,
        (⊤ : SimpleGraph V).indepLowerSet.IsFacet S ↔ ∃ v : V, S = {v} := by
      intro S
      rw [LowerSet.isFacet_iff_eq]
      refine ⟨fun ⟨hS, hmax⟩ ↦ ?_, ?_⟩
      · obtain ⟨v₀⟩ := hNonempty
        by_cases hSe : S = ∅
        · subst hSe
          have heq := hmax ((⊤ : SimpleGraph V).singleton_mem_indepLowerSet v₀)
            (Set.empty_subset _)
          exact (Set.singleton_ne_empty v₀ heq).elim
        · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hSe
          refine ⟨v, Set.Subset.antisymm (fun u hu ↦ ?_) (Set.singleton_subset_iff.mpr hv)⟩
          by_contra huv
          exact (SimpleGraph.mem_indepLowerSet_iff.mp hS) hu hv huv
            ((SimpleGraph.top_adj u v).mpr huv)
      · rintro ⟨v, rfl⟩
        refine ⟨(⊤ : SimpleGraph V).singleton_mem_indepLowerSet v, fun T hT hvT ↦ ?_⟩
        refine Set.Subset.antisymm (fun u hu ↦ ?_) hvT
        by_contra huv
        exact (SimpleGraph.mem_indepLowerSet_iff.mp hT) hu (hvT (Set.mem_singleton v)) huv
          ((SimpleGraph.top_adj u v).mpr huv)
    let e : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
    refine isCohenMacaulayGraph_of_pure_facets K ?_ ⟨Nat.card V, fun i ↦ {e i}, ?_, ?_, ?_, ?_⟩
    · intro S T hS hT
      obtain ⟨u, rfl⟩ := (hisFacet_iff S).mp (isFacet_indepLowerSet_iff.mpr hS)
      obtain ⟨v, rfl⟩ := (hisFacet_iff T).mp (isFacet_indepLowerSet_iff.mpr hT)
      rw [Set.ncard_singleton, Set.ncard_singleton]
    · intro i
      rw [Finset.coe_singleton, hisFacet_iff]
      exact ⟨e i, rfl⟩
    · intro i j hij
      exact e.injective (Finset.singleton_injective hij)
    · intro A hA
      obtain ⟨v, hv⟩ := (hisFacet_iff (A : Set V)).mp hA
      refine ⟨e.symm v, Finset.coe_inj.mp ?_⟩
      rw [Finset.coe_singleton, e.apply_symm_apply, hv]
    · intro i j hij
      have hne : e j ≠ e i := fun h ↦ hij.ne (e.injective h).symm
      have hdiff : (({e j} : Finset V) : Set V) \ (({e i} : Finset V) : Set V) = {e j} := by
        ext x
        simp only [Finset.coe_singleton, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hne⟩⟩
      exact ⟨e j, by rw [hdiff]; exact Set.mem_singleton _, i, hij, hdiff⟩

end PureShellable

end Papers.arxiv_2306_07354

end
