module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kwaśny and Marcin Stawiski,
   "Breaking small automorphisms by list colourings", arXiv:2306.12178 (v1),
   https://arxiv.org/abs/2306.12178, DOI: https://doi.org/10.1002/jgt.23181.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_12178.Defs

import Mathlib.Tactic.FinCases

/-!
# Symmetry-Breaking APIs and Universe-Polymorphic List Compression (`arXiv:2306.12178v1`)

Basic API lemmas for small automorphisms, rooted automorphisms, edge and total symmetry-breaking,
isomorphism invariance of $D'_s(G)$ and $D'_{l,s}(G)$, the bound $D'_s(G) \le D'(G)$, and the
universe-polymorphic list compression machinery for edge and total colourings.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph
open scoped Cardinal

universe u

/-! ### 1. Automorphism and Edge-Preservation Lemmas -/

section SmallAutAndEdge

variable {V W K K' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The identity automorphism of `G` is never small because `G` is irreflexive. -/
theorem not_isSmallAut_refl : ¬ IsSmallAut G Iso.refl := by
  rintro ⟨v, hv⟩
  exact G.loopless.irrefl v hv

/-- The inverse of a small automorphism is also a small automorphism. -/
theorem IsSmallAut.symm {φ : G ≃g G} (hφ : IsSmallAut G φ) : IsSmallAut G φ.symm := by
  obtain ⟨v, hv⟩ := hφ
  refine ⟨φ v, ?_⟩
  have h1 : G.Adj (φ.symm (φ v)) (φ v) := by simpa using hv
  exact h1.symm

/-- An automorphism is small if and only if its inverse is small. -/
theorem isSmallAut_symm_iff {φ : G ≃g G} : IsSmallAut G φ.symm ↔ IsSmallAut G φ :=
  ⟨fun h ↦ by simpa using h.symm, IsSmallAut.symm⟩

/-- Conjugating an automorphism along a graph isomorphism `e : G ≃g H` preserves smallness. -/
theorem IsSmallAut.conj {φ : G ≃g G} (hφ : IsSmallAut G φ) (e : G ≃g H) :
    IsSmallAut H ((e.symm.trans φ).trans e) := by
  obtain ⟨v, hv⟩ := hφ
  refine ⟨e v, ?_⟩
  simp only [RelIso.trans_apply, RelIso.symm_apply_apply]
  exact e.map_adj_iff.mpr hv

/-- Equivalence of `IsSmallAut` under conjugation by a graph isomorphism. -/
theorem IsSmallAut.conj_iff (e : G ≃g H) {φ : G ≃g G} :
    IsSmallAut H ((e.symm.trans φ).trans e) ↔ IsSmallAut G φ := by
  constructor
  · intro h
    have h' := h.conj e.symm
    convert h' using 1
    ext x
    simp
  · exact fun h ↦ h.conj e

/-- The identity automorphism fixes every vertex `r`. -/
theorem fixesRoot_refl (r : V) : FixesRoot G Iso.refl r := rfl

/-- Symmetry of `FixesRoot` under inverse automorphisms. -/
theorem FixesRoot.symm {φ : G ≃g G} {r : V} (h : FixesRoot G φ r) : FixesRoot G φ.symm r := by
  rw [fixesRoot_iff] at h ⊢
  exact φ.injective (by simp [h])

/-- Closure of `FixesRoot` under composition of automorphisms. -/
theorem FixesRoot.trans {φ ψ : G ≃g G} {r : V}
    (hφ : FixesRoot G φ r) (hψ : FixesRoot G ψ r) : FixesRoot G (φ.trans ψ) r := by
  simp only [fixesRoot_iff, RelIso.trans_apply] at *
  rw [hφ, hψ]

/-- Every automorphism fixing `r` preserves graph extended distance from `r`. -/
theorem FixesRoot.edist_eq {φ : G ≃g G} {r : V} (hφ : FixesRoot G φ r) (x : V) :
    G.edist r (φ x) = G.edist r x := by
  have h := φ.edist_eq r x
  rwa [show φ r = r from hφ] at h

/-- Characterization of `EdgePreserves` on adjacent vertex pairs. -/
theorem edgePreserves_iff_get {c : G.EdgeLabeling K} {φ : G ≃g G} :
    EdgePreserves c φ ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v),
      c.get (φ u) (φ v) (φ.map_adj_iff.mpr h) = c.get u v h :=
  edgePreserves_iff_preservedBy.trans PaperLib.SimpleGraph.EdgeLabeling.preservedBy_iff_get

/-- Every edge colouring preserves the identity automorphism. -/
theorem edgePreserves_refl (c : G.EdgeLabeling K) : EdgePreserves c Iso.refl :=
  edgePreserves_iff_preservedBy.mpr (PaperLib.SimpleGraph.EdgeLabeling.PreservedBy.one c)

/-- Symmetry of `EdgePreserves` under inverse automorphisms. -/
theorem EdgePreserves.symm {c : G.EdgeLabeling K} {φ : G ≃g G} (h : EdgePreserves c φ) :
    EdgePreserves c φ.symm :=
  edgePreserves_iff_preservedBy.mpr (edgePreserves_iff_preservedBy.mp h).symm

/-- Closure of `EdgePreserves` under composition of automorphisms. -/
theorem EdgePreserves.trans {c : G.EdgeLabeling K} {φ ψ : G ≃g G}
    (hφ : EdgePreserves c φ) (hψ : EdgePreserves c ψ) : EdgePreserves c (φ.trans ψ) := by
  rw [edgePreserves_iff_get] at hφ hψ ⊢
  intro u v huv
  exact (hψ (φ.map_adj_iff.mpr huv)).trans (hφ huv)

/-- Existential edge characterization of `EdgeBreaks`. -/
theorem edgeBreaks_iff_exists_edge {c : G.EdgeLabeling K} {φ : G ≃g G} :
    EdgeBreaks c φ ↔ ∃ e : G.edgeSet, c (φ.mapEdgeSet e) ≠ c e := by
  rw [edgeBreaks_iff, edgePreserves_iff]
  push Not
  rfl

/-- Existential adjacent-pair characterization of `EdgeBreaks`. -/
theorem edgeBreaks_iff_exists_adj {c : G.EdgeLabeling K} {φ : G ≃g G} :
    EdgeBreaks c φ ↔ ∃ (u v : V) (h : G.Adj u v),
      c.get (φ u) (φ v) (φ.map_adj_iff.mpr h) ≠ c.get u v h := by
  rw [edgeBreaks_iff, edgePreserves_iff_get]
  push Not
  rfl

/-- Breaking all small automorphisms implies breaking all rooted small automorphisms at any root. -/
theorem BreaksSmallAuts.breaksRootedSmallAuts {c : G.EdgeLabeling K}
    (hc : BreaksSmallAuts c) (r : V) : BreaksRootedSmallAuts c r :=
  fun φ _ hsmall ↦ hc φ hsmall

/-- If `c` breaks all rooted small automorphisms at `r` and every `c`-preserving automorphism of
`G` fixes `r`, then `c` breaks all small automorphisms of `G`. -/
theorem BreaksRootedSmallAuts.breaksSmallAuts_of_fixesRoot {c : G.EdgeLabeling K} {r : V}
    (hroot : BreaksRootedSmallAuts c r)
    (hfix : ∀ φ : G ≃g G, EdgePreserves c φ → FixesRoot G φ r) :
    BreaksSmallAuts c :=
  fun φ hsmall hpres ↦ hroot φ (hfix φ hpres) hsmall hpres

/-- Transport of `BreaksSmallAuts` along a graph isomorphism `e : G ≃g H`. -/
theorem BreaksSmallAuts.pullback_iso {c : H.EdgeLabeling K} (hc : BreaksSmallAuts c)
    (e : G ≃g H) : BreaksSmallAuts (c.pullback e.toEmbedding.toHom) := by
  intro φ hsmall hpres
  let ψ : H ≃g H := (e.symm.trans φ).trans e
  have hψsmall : IsSmallAut H ψ := hsmall.conj e
  apply hc ψ hψsmall
  rw [edgePreserves_iff_get] at hpres ⊢
  intro u v huv
  have h1 := hpres (e.symm.map_adj_iff.mpr huv)
  change (c.pullback e.toEmbedding.toHom).get (φ (e.symm u)) (φ (e.symm v)) _ =
    (c.pullback e.toEmbedding.toHom).get (e.symm u) (e.symm v) _ at h1
  rw [EdgeLabeling.get_pullback, EdgeLabeling.get_pullback] at h1
  convert h1 using 2 <;> simp [ψ]

/-- Transport of `BreaksRootedSmallAuts` along a graph isomorphism `e : G ≃g H`. -/
theorem BreaksRootedSmallAuts.pullback_iso {c : H.EdgeLabeling K} {r : V}
    (e : G ≃g H) (hc : BreaksRootedSmallAuts c (e r)) :
    BreaksRootedSmallAuts (c.pullback e.toEmbedding.toHom) r := by
  intro φ hfix hsmall hpres
  let ψ : H ≃g H := (e.symm.trans φ).trans e
  have hψfix : FixesRoot H ψ (e r) := by
    change e (φ (e.symm (e r))) = e r
    rw [e.symm_apply_apply, show φ r = r from hfix]
  have hψsmall : IsSmallAut H ψ := hsmall.conj e
  apply hc ψ hψfix hψsmall
  rw [edgePreserves_iff_get] at hpres ⊢
  intro u v huv
  have h1 := hpres (e.symm.map_adj_iff.mpr huv)
  change (c.pullback e.toEmbedding.toHom).get (φ (e.symm u)) (φ (e.symm v)) _ =
    (c.pullback e.toEmbedding.toHom).get (e.symm u) (e.symm v) _ at h1
  rw [EdgeLabeling.get_pullback, EdgeLabeling.get_pullback] at h1
  convert h1 using 2 <;> simp [ψ]

/-- Injectively relabelling colours preserves `BreaksSmallAuts`. -/
theorem BreaksSmallAuts.compRight_of_injective {c : G.EdgeLabeling K}
    (hc : BreaksSmallAuts c) {f : K → K'} (hf : Function.Injective f) :
    BreaksSmallAuts (c.compRight f) :=
  fun φ hsmall hpres ↦ hc φ hsmall fun e ↦ hf (hpres e)

/-- Injectively relabelling colours preserves `BreaksRootedSmallAuts`. -/
theorem BreaksRootedSmallAuts.compRight_of_injective {c : G.EdgeLabeling K} {r : V}
    (hc : BreaksRootedSmallAuts c r) {f : K → K'} (hf : Function.Injective f) :
    BreaksRootedSmallAuts (c.compRight f) r :=
  fun φ hfix hsmall hpres ↦ hc φ hfix hsmall fun e ↦ hf (hpres e)

/-- Monotonicity of `EdgeFromLists` in the assigned lists. -/
theorem EdgeFromLists.mono {c : G.EdgeLabeling K} {L L' : G.edgeSet → Set K}
    (hc : EdgeFromLists c L) (hsub : ∀ e, L e ⊆ L' e) : EdgeFromLists c L' :=
  fun e ↦ hsub e (hc e)

/-- Every distinguishing edge colouring breaks all small automorphisms of `G`. -/
theorem BreaksSmallAuts.of_isDistinguishing {V K : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : c.IsDistinguishing) : BreaksSmallAuts c := by
  rintro φ ⟨v, hv⟩ hpres
  have h1 : φ = 1 := hc φ (edgePreserves_iff_preservedBy.mp hpres)
  exact hv.ne' (DFunLike.congr_fun h1 v)

end SmallAutAndEdge

/-! ### 2. Edge Distinguishing Index and Universe-Polymorphic List Compression -/

section DistinguishingIndices

variable {V : Type u} {W : Type*}

/-- Monotonicity of `AdmitsSmallDistinguishingEdgeLabeling` in the palette size `k`. -/
theorem AdmitsSmallDistinguishingEdgeLabeling.mono {G : SimpleGraph V} {k m : ℕ}
    (hk : AdmitsSmallDistinguishingEdgeLabeling G k) (hkm : k ≤ m) :
    AdmitsSmallDistinguishingEdgeLabeling G m := by
  obtain ⟨c, hc⟩ := hk
  exact ⟨c.compRight (Fin.castLE hkm), hc.compRight_of_injective (Fin.castLE_injective hkm)⟩

private lemma sInf_image_natCast_le_iff {P : ℕ → Prop}
    (hmono : ∀ ⦃k m : ℕ⦄, P k → k ≤ m → P m) {k : ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | P m}) ≤ k ↔ P k := by
  constructor
  · intro hle
    have hne : ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | P m}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sInf_empty] at hle
      exact ENat.natCast_ne_top k (top_le_iff.mp hle)
    rcases csInf_mem hne with ⟨m, hm, hm_eq⟩
    exact hmono hm (Nat.cast_le.mp (hm_eq.le.trans hle))
  · exact fun hk ↦ sInf_le ⟨k, hk, rfl⟩

private lemma le_sInf_image_natCast_iff {P : ℕ → Prop} {k : ℕ} :
    (k : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | P m}) ↔ ∀ m : ℕ, m < k → ¬ P m := by
  rw [le_sInf_iff]
  constructor
  · intro h m hm hadm
    exact not_lt_of_ge (Nat.cast_le.mp (h m ⟨m, hadm, rfl⟩)) hm
  · rintro h _ ⟨m, hadm, rfl⟩
    by_contra hlt
    exact h m (Nat.cast_lt.mp (lt_of_not_ge hlt)) hadm

/-- Upper-bound characterization of `smallDistinguishingIndex` ($D'_s(G)$). -/
@[simp]
theorem smallDistinguishingIndex_le_iff {G : SimpleGraph V} {k : ℕ} :
    smallDistinguishingIndex G ≤ k ↔ AdmitsSmallDistinguishingEdgeLabeling G k :=
  sInf_image_natCast_le_iff fun _ _ hk ↦ hk.mono

/-- Lower-bound characterization of `smallDistinguishingIndex` ($D'_s(G)$). -/
theorem le_smallDistinguishingIndex_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ smallDistinguishingIndex G ↔
      ∀ m : ℕ, m < k → ¬ AdmitsSmallDistinguishingEdgeLabeling G m :=
  le_sInf_image_natCast_iff

/-- Any set `S : Set K` with `(k : ℕ∞) ≤ S.encard` admits an injective map `Fin k ↪ K` whose range
lies in `S`. -/
theorem exists_embedding_fin_of_le_encard {K : Type*} {S : Set K} {k : ℕ}
    (hk : (k : ℕ∞) ≤ S.encard) :
    ∃ f : Fin k ↪ K, ∀ i : Fin k, f i ∈ S := by
  obtain ⟨T, hTS, hcard⟩ := Set.exists_subset_encard_eq hk
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hcard
  let ft := hfin.toFinset
  have hft_card : ft.card = k := by
    have h1 : (ft : Set K).encard = (k : ℕ∞) := by simpa [ft] using hcard
    simpa [Set.encard_coe_eq_coe_finsetCard] using h1
  let eqv : Fin k ≃ ft := (Fintype.equivFinOfCardEq (by simp [hft_card])).symm
  refine ⟨⟨fun i ↦ (eqv i).1, fun a b hab ↦ eqv.injective (Subtype.ext hab)⟩, fun i ↦ ?_⟩
  exact hTS (hfin.mem_toFinset.mp (eqv i).2)

/-- Universe-polymorphic elimination for `AdmitsSmallListDistinguishingEdgeLabeling`: works for any
colour type `K : Type*` in any universe by compressing `k`-element sublists into `Type u`. -/
theorem AdmitsSmallListDistinguishingEdgeLabeling.exists_fromLists
    {G : SimpleGraph V} {k : ℕ} (hG : AdmitsSmallListDistinguishingEdgeLabeling G k)
    {K : Type*} (L : G.edgeSet → Set K) (hL : ∀ e : G.edgeSet, (k : ℕ∞) ≤ (L e).encard) :
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧ BreaksSmallAuts c := by
  classical
  choose emb hemb using fun e : G.edgeSet ↦ exists_embedding_fin_of_le_encard (hL e)
  let Raw : Type u := G.edgeSet × ULift.{u} (Fin k)
  let eval : Raw → K := fun p ↦ emb p.1 p.2.down
  let s : Setoid Raw := Setoid.ker eval
  let Pal : Type u := Quotient s
  let liftEval : Pal → K := Quotient.lift eval fun _ _ h ↦ h
  have hlift_inj : Function.Injective liftEval := by
    intro a b hab
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        exact Quotient.sound hab
  let Lpal : G.edgeSet → Set Pal := fun e ↦
    Set.range (fun i : Fin k ↦ Quotient.mk s (e, ULift.up i))
  have hLpal : ∀ e : G.edgeSet, (k : ℕ∞) ≤ (Lpal e).encard := by
    intro e
    have hinj : Function.Injective (fun i : Fin k ↦ Quotient.mk s (e, ULift.up i)) := by
      intro i j hij
      have heq : eval (e, ULift.up i) = eval (e, ULift.up j) := Quotient.exact hij
      exact (emb e).injective heq
    rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  obtain ⟨cpal, hfrom, hbreak⟩ := hG Lpal hLpal
  refine ⟨cpal.compRight liftEval, fun e ↦ ?_, hbreak.compRight_of_injective hlift_inj⟩
  obtain ⟨i, hi⟩ := hfrom e
  rw [EdgeLabeling.compRight_apply, ← hi]
  exact hemb e i

/-- Specialization of `AdmitsSmallListDistinguishingEdgeLabeling` to finite lists (`Finset K`) of
cardinality at least `k`. -/
theorem AdmitsSmallListDistinguishingEdgeLabeling.exists_finset_le_card
    {G : SimpleGraph V} {k : ℕ} (hG : AdmitsSmallListDistinguishingEdgeLabeling G k)
    {K : Type*} (L : G.edgeSet → Finset K) (hL : ∀ e : G.edgeSet, k ≤ (L e).card) :
    ∃ c : G.EdgeLabeling K, (∀ e : G.edgeSet, c e ∈ L e) ∧ BreaksSmallAuts c := by
  refine hG.exists_fromLists (fun e ↦ (L e : Set K)) fun e ↦ ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr (hL e)

/-- Specialization of `AdmitsSmallListDistinguishingEdgeLabeling` to finite lists (`Finset K`) of
exact cardinality `k`. -/
theorem AdmitsSmallListDistinguishingEdgeLabeling.exists_finset_card_eq
    {G : SimpleGraph V} {k : ℕ} (hG : AdmitsSmallListDistinguishingEdgeLabeling G k)
    {K : Type*} (L : G.edgeSet → Finset K) (hL : ∀ e : G.edgeSet, (L e).card = k) :
    ∃ c : G.EdgeLabeling K, (∀ e : G.edgeSet, c e ∈ L e) ∧ BreaksSmallAuts c :=
  hG.exists_finset_le_card L fun e ↦ (hL e).symm.le

/-- Equivalence between lists of size at least `k` (`Set K`) and finite lists (`Finset K`) of exact
cardinality `k` in defining `AdmitsSmallListDistinguishingEdgeLabeling`. -/
theorem admitsSmallListDistinguishingEdgeLabeling_iff_forall_finset_card_eq
    {G : SimpleGraph V} {k : ℕ} :
    AdmitsSmallListDistinguishingEdgeLabeling G k ↔
      ∀ ⦃K : Type u⦄ (L : G.edgeSet → Finset K),
        (∀ e : G.edgeSet, (L e).card = k) →
        ∃ c : G.EdgeLabeling K, (∀ e : G.edgeSet, c e ∈ L e) ∧ BreaksSmallAuts c := by
  constructor
  · intro hG K L hL
    exact hG.exists_finset_card_eq L hL
  · intro hfin K L hL
    classical
    choose emb hemb using fun e : G.edgeSet ↦ exists_embedding_fin_of_le_encard (hL e)
    let Lf : G.edgeSet → Finset K := fun e ↦ Finset.univ.map (emb e)
    have hLf_card : ∀ e : G.edgeSet, (Lf e).card = k := by
      intro e
      simp [Lf]
    obtain ⟨c, hc, hbreak⟩ := hfin Lf hLf_card
    refine ⟨c, fun e ↦ ?_, hbreak⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (hc e)
    rw [← hi]
    exact hemb e i

/-- Monotonicity of `AdmitsSmallListDistinguishingEdgeLabeling` in the list length `k`. -/
theorem AdmitsSmallListDistinguishingEdgeLabeling.mono {G : SimpleGraph V} {k m : ℕ}
    (hk : AdmitsSmallListDistinguishingEdgeLabeling G k) (hkm : k ≤ m) :
    AdmitsSmallListDistinguishingEdgeLabeling G m :=
  fun _ L hL ↦ hk L fun e ↦ le_trans (Nat.cast_le.mpr hkm) (hL e)

/-- List small-distinguishability at length `k` implies ordinary `k`-colour small-distinguishability
by taking the constant list `Set.univ : Set (Fin k)`. -/
theorem AdmitsSmallListDistinguishingEdgeLabeling.admitsSmallDistinguishingEdgeLabeling
    {G : SimpleGraph V} {k : ℕ} (hk : AdmitsSmallListDistinguishingEdgeLabeling G k) :
    AdmitsSmallDistinguishingEdgeLabeling G k := by
  obtain ⟨c, -, hbreak⟩ := hk.exists_fromLists (K := Fin k) (fun _ ↦ Set.univ) fun _ ↦ by
    simp
  exact ⟨c, hbreak⟩

/-- Upper-bound characterization of `smallListDistinguishingIndex` ($D'_{l,s}(G)$). -/
@[simp]
theorem smallListDistinguishingIndex_le_iff {G : SimpleGraph V} {k : ℕ} :
    smallListDistinguishingIndex G ≤ k ↔ AdmitsSmallListDistinguishingEdgeLabeling G k :=
  sInf_image_natCast_le_iff fun _ _ hk ↦ hk.mono

/-- Lower-bound characterization of `smallListDistinguishingIndex` ($D'_{l,s}(G)$). -/
theorem le_smallListDistinguishingIndex_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ smallListDistinguishingIndex G ↔
      ∀ m : ℕ, m < k → ¬ AdmitsSmallListDistinguishingEdgeLabeling G m :=
  le_sInf_image_natCast_iff

/-- Fundamental comparison $D'_s(G) \le D'_{l,s}(G)$ between the non-list and list invariants. -/
theorem smallDistinguishingIndex_le_smallListDistinguishingIndex (G : SimpleGraph V) :
    smallDistinguishingIndex G ≤ smallListDistinguishingIndex G := by
  rw [smallListDistinguishingIndex_def, le_sInf_iff]
  rintro _ ⟨k, hk, rfl⟩
  exact smallDistinguishingIndex_le_iff.mpr hk.admitsSmallDistinguishingEdgeLabeling

/-- Isomorphism invariance of `AdmitsSmallDistinguishingEdgeLabeling`. -/
theorem admitsSmallDistinguishingEdgeLabeling_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} :
    AdmitsSmallDistinguishingEdgeLabeling G k ↔ AdmitsSmallDistinguishingEdgeLabeling H k := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.pullback e.symm.toEmbedding.toHom, hc.pullback_iso e.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.pullback e.toEmbedding.toHom, hc.pullback_iso e⟩

/-- Isomorphism invariance of `smallDistinguishingIndex` ($D'_s$). -/
theorem smallDistinguishingIndex_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    smallDistinguishingIndex G = smallDistinguishingIndex H := by
  simp_rw [smallDistinguishingIndex_def, admitsSmallDistinguishingEdgeLabeling_iff_of_iso e]

/-- Isomorphism invariance of `AdmitsSmallListDistinguishingEdgeLabeling`. -/
theorem admitsSmallListDistinguishingEdgeLabeling_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} :
    AdmitsSmallListDistinguishingEdgeLabeling G k ↔
      AdmitsSmallListDistinguishingEdgeLabeling H k := by
  constructor
  · intro hG K L hL
    let LG : G.edgeSet → Set K := fun eg ↦ L (e.toEmbedding.toHom.mapEdgeSet eg)
    obtain ⟨c, hcL, hcb⟩ := hG.exists_fromLists LG
      (fun eg ↦ hL (e.toEmbedding.toHom.mapEdgeSet eg))
    refine ⟨c.pullback e.symm.toEmbedding.toHom, fun eh ↦ ?_, hcb.pullback_iso e.symm⟩
    have h1 := hcL (e.symm.toEmbedding.toHom.mapEdgeSet eh)
    have heq : e.toEmbedding.toHom.mapEdgeSet
        (e.symm.toEmbedding.toHom.mapEdgeSet eh) = eh := by
      ext1
      rcases eh with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => simp [Hom.mapEdgeSet]
    change c (e.symm.toEmbedding.toHom.mapEdgeSet eh) ∈ L eh
    simpa only [LG, heq] using h1
  · intro hH K L hL
    let LH : H.edgeSet → Set K := fun eh ↦ L (e.symm.toEmbedding.toHom.mapEdgeSet eh)
    obtain ⟨c, hcL, hcb⟩ := hH.exists_fromLists LH
      (fun eh ↦ hL (e.symm.toEmbedding.toHom.mapEdgeSet eh))
    refine ⟨c.pullback e.toEmbedding.toHom, fun eg ↦ ?_, hcb.pullback_iso e⟩
    have h1 := hcL (e.toEmbedding.toHom.mapEdgeSet eg)
    have heq : e.symm.toEmbedding.toHom.mapEdgeSet
        (e.toEmbedding.toHom.mapEdgeSet eg) = eg := by
      ext1
      rcases eg with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => simp [Hom.mapEdgeSet]
    change c (e.toEmbedding.toHom.mapEdgeSet eg) ∈ L eg
    simpa only [LH, heq] using h1

/-- Isomorphism invariance of `smallListDistinguishingIndex` ($D'_{l,s}$). -/
theorem smallListDistinguishingIndex_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    smallListDistinguishingIndex G = smallListDistinguishingIndex H := by
  simp_rw [smallListDistinguishingIndex_def, admitsSmallListDistinguishingEdgeLabeling_iff_of_iso e]

/-- Every distinguishing edge colouring with at most `n` colours also breaks all small
automorphisms, giving $D'_s(G) \le D'(G)$ for finite bounds `n`. -/
theorem smallDistinguishingIndex_le_of_distinguishingIndex_le
    {V : Type u} {G : SimpleGraph V} {n : ℕ} (h : G.distinguishingIndex ≤ n) :
    smallDistinguishingIndex G ≤ n := by
  obtain ⟨K, c, hcard, hc⟩ := (PaperLib.SimpleGraph.distinguishingIndex_le_ofNat_iff n).mp h
  have hmk : #K = #(ULift.{u} (Fin n)) :=
    hcard.trans (by simp)
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  let eqv : K ≃ Fin n := e.trans Equiv.ulift
  exact smallDistinguishingIndex_le_iff.mpr
    ⟨c.compRight eqv, BreaksSmallAuts.of_isDistinguishing (hc.compRight_of_injective eqv.injective)⟩

end DistinguishingIndices

/-! ### 3. Total Distinguishing Index and Universe-Polymorphic List Compression -/

section TotalSymmetryBreaking

variable {V : Type u} {K K' : Type*} {G : SimpleGraph V}

namespace TotalLabeling

/-- Splitting characterization of `TotalLabeling.Preserves` into vertex preservation and
`EdgePreserves`. -/
theorem preserves_iff_vert_and_edge {c : TotalLabeling G K} {φ : G ≃g G} :
    c.Preserves φ ↔ (∀ v : V, c.vertColoring (φ v) = c.vertColoring v) ∧
      EdgePreserves c.edgeLabeling φ := by
  constructor
  · intro h
    exact ⟨fun v ↦ h (Sum.inl v), fun e ↦ h (Sum.inr e)⟩
  · rintro ⟨hv, he⟩ (v | e)
    · exact hv v
    · exact he e

/-- Injectively relabelling colours preserves `TotalLabeling.BreaksSmallAuts`. -/
theorem BreaksSmallAuts.compRight_of_injective {c : TotalLabeling G K}
    (hc : c.BreaksSmallAuts) {f : K → K'} (hf : Function.Injective f) :
    (c.compRight f).BreaksSmallAuts :=
  fun φ hsmall hpres ↦ hc φ hsmall fun x ↦ hf (hpres x)

end TotalLabeling

/-- Monotonicity of `AdmitsSmallDistinguishingTotalLabeling` in `k`. -/
theorem AdmitsSmallDistinguishingTotalLabeling.mono {G : SimpleGraph V} {k m : ℕ}
    (hk : AdmitsSmallDistinguishingTotalLabeling G k) (hkm : k ≤ m) :
    AdmitsSmallDistinguishingTotalLabeling G m := by
  obtain ⟨c, hc⟩ := hk
  exact ⟨c.compRight (Fin.castLE hkm), hc.compRight_of_injective (Fin.castLE_injective hkm)⟩

/-- Upper-bound characterization of `smallDistinguishingTotalIndex`. -/
@[simp]
theorem smallDistinguishingTotalIndex_le_iff {G : SimpleGraph V} {k : ℕ} :
    smallDistinguishingTotalIndex G ≤ k ↔ AdmitsSmallDistinguishingTotalLabeling G k :=
  sInf_image_natCast_le_iff fun _ _ hk ↦ hk.mono

/-- Lower-bound characterization of `smallDistinguishingTotalIndex`. -/
theorem le_smallDistinguishingTotalIndex_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ smallDistinguishingTotalIndex G ↔
      ∀ m : ℕ, m < k → ¬ AdmitsSmallDistinguishingTotalLabeling G m :=
  le_sInf_image_natCast_iff

/-- Universe-polymorphic elimination for `AdmitsSmallListDistinguishingTotalLabeling` over any
colour type `K : Type*`. -/
theorem AdmitsSmallListDistinguishingTotalLabeling.exists_fromLists
    {G : SimpleGraph V} {k : ℕ} (hG : AdmitsSmallListDistinguishingTotalLabeling G k)
    {K : Type*} (L : (V ⊕ G.edgeSet) → Set K)
    (hL : ∀ x : V ⊕ G.edgeSet, (k : ℕ∞) ≤ (L x).encard) :
    ∃ c : TotalLabeling G K, c.FromLists L ∧ c.BreaksSmallAuts := by
  classical
  choose emb hemb using fun x : V ⊕ G.edgeSet ↦ exists_embedding_fin_of_le_encard (hL x)
  let Raw : Type u := (V ⊕ G.edgeSet) × ULift.{u} (Fin k)
  let eval : Raw → K := fun p ↦ emb p.1 p.2.down
  let s : Setoid Raw := Setoid.ker eval
  let Pal : Type u := Quotient s
  let liftEval : Pal → K := Quotient.lift eval fun _ _ h ↦ h
  have hlift_inj : Function.Injective liftEval := by
    intro a b hab
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        exact Quotient.sound hab
  let Lpal : (V ⊕ G.edgeSet) → Set Pal := fun x ↦
    Set.range (fun i : Fin k ↦ Quotient.mk s (x, ULift.up i))
  have hLpal : ∀ x : V ⊕ G.edgeSet, (k : ℕ∞) ≤ (Lpal x).encard := by
    intro x
    have hinj : Function.Injective (fun i : Fin k ↦ Quotient.mk s (x, ULift.up i)) := by
      intro i j hij
      exact (emb x).injective (Quotient.exact hij)
    rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  obtain ⟨cpal, hfrom, hbreak⟩ := hG Lpal hLpal
  refine ⟨cpal.compRight liftEval, fun x ↦ ?_, hbreak.compRight_of_injective hlift_inj⟩
  obtain ⟨i, hi⟩ := hfrom x
  rw [TotalLabeling.compRight_apply, ← hi]
  exact hemb x i

/-- Specialization of `AdmitsSmallListDistinguishingTotalLabeling` to finite lists (`Finset K`) of
cardinality at least `k`. -/
theorem AdmitsSmallListDistinguishingTotalLabeling.exists_finset_le_card
    {G : SimpleGraph V} {k : ℕ} (hG : AdmitsSmallListDistinguishingTotalLabeling G k)
    {K : Type*} (L : (V ⊕ G.edgeSet) → Finset K)
    (hL : ∀ x : V ⊕ G.edgeSet, k ≤ (L x).card) :
    ∃ c : TotalLabeling G K, (∀ x : V ⊕ G.edgeSet, c x ∈ L x) ∧ c.BreaksSmallAuts := by
  refine hG.exists_fromLists (fun x ↦ (L x : Set K)) fun x ↦ ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr (hL x)

/-- Specialization of `AdmitsSmallListDistinguishingTotalLabeling` to finite lists (`Finset K`) of
exact cardinality `k`. -/
theorem AdmitsSmallListDistinguishingTotalLabeling.exists_finset_card_eq
    {G : SimpleGraph V} {k : ℕ} (hG : AdmitsSmallListDistinguishingTotalLabeling G k)
    {K : Type*} (L : (V ⊕ G.edgeSet) → Finset K)
    (hL : ∀ x : V ⊕ G.edgeSet, (L x).card = k) :
    ∃ c : TotalLabeling G K, (∀ x : V ⊕ G.edgeSet, c x ∈ L x) ∧ c.BreaksSmallAuts :=
  hG.exists_finset_le_card L fun x ↦ (hL x).symm.le

/-- Equivalence between lists of size at least `k` (`Set K`) and finite lists (`Finset K`) of exact
cardinality `k` in defining `AdmitsSmallListDistinguishingTotalLabeling`. -/
theorem admitsSmallListDistinguishingTotalLabeling_iff_forall_finset_card_eq
    {G : SimpleGraph V} {k : ℕ} :
    AdmitsSmallListDistinguishingTotalLabeling G k ↔
      ∀ ⦃K : Type u⦄ (L : (V ⊕ G.edgeSet) → Finset K),
        (∀ x : V ⊕ G.edgeSet, (L x).card = k) →
        ∃ c : TotalLabeling G K, (∀ x : V ⊕ G.edgeSet, c x ∈ L x) ∧ c.BreaksSmallAuts := by
  constructor
  · intro hG K L hL
    exact hG.exists_finset_card_eq L hL
  · intro hfin K L hL
    classical
    choose emb hemb using fun x : V ⊕ G.edgeSet ↦ exists_embedding_fin_of_le_encard (hL x)
    let Lf : (V ⊕ G.edgeSet) → Finset K := fun x ↦ Finset.univ.map (emb x)
    have hLf_card : ∀ x : V ⊕ G.edgeSet, (Lf x).card = k := fun _ ↦ by simp [Lf]
    obtain ⟨c, hc, hbreak⟩ := hfin Lf hLf_card
    refine ⟨c, fun x ↦ ?_, hbreak⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (hc x)
    rw [← hi]
    exact hemb x i

/-- Monotonicity of `AdmitsSmallListDistinguishingTotalLabeling` in `k`. -/
theorem AdmitsSmallListDistinguishingTotalLabeling.mono {G : SimpleGraph V} {k m : ℕ}
    (hk : AdmitsSmallListDistinguishingTotalLabeling G k) (hkm : k ≤ m) :
    AdmitsSmallListDistinguishingTotalLabeling G m :=
  fun _ L hL ↦ hk L fun x ↦ le_trans (Nat.cast_le.mpr hkm) (hL x)

/-- List total small-distinguishability at length `k` implies ordinary `k`-colour total
small-distinguishability. -/
theorem AdmitsSmallListDistinguishingTotalLabeling.admitsSmallDistinguishingTotalLabeling
    {G : SimpleGraph V} {k : ℕ} (hk : AdmitsSmallListDistinguishingTotalLabeling G k) :
    AdmitsSmallDistinguishingTotalLabeling G k := by
  obtain ⟨c, -, hbreak⟩ := hk.exists_fromLists (K := Fin k) (fun _ ↦ Set.univ) fun _ ↦ by simp
  exact ⟨c, hbreak⟩

/-- Upper-bound characterization of `smallListDistinguishingTotalIndex`. -/
@[simp]
theorem smallListDistinguishingTotalIndex_le_iff {G : SimpleGraph V} {k : ℕ} :
    smallListDistinguishingTotalIndex G ≤ k ↔
      AdmitsSmallListDistinguishingTotalLabeling G k :=
  sInf_image_natCast_le_iff fun _ _ hk ↦ hk.mono

/-- Lower-bound characterization of `smallListDistinguishingTotalIndex`. -/
theorem le_smallListDistinguishingTotalIndex_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ smallListDistinguishingTotalIndex G ↔
      ∀ m : ℕ, m < k → ¬ AdmitsSmallListDistinguishingTotalLabeling G m :=
  le_sInf_image_natCast_iff

/-- Fundamental comparison between non-list and list total distinguishing indices. -/
theorem smallDistinguishingTotalIndex_le_smallListDistinguishingTotalIndex (G : SimpleGraph V) :
    smallDistinguishingTotalIndex G ≤ smallListDistinguishingTotalIndex G := by
  rw [smallListDistinguishingTotalIndex_def, le_sInf_iff]
  rintro _ ⟨k, hk, rfl⟩
  exact smallDistinguishingTotalIndex_le_iff.mpr hk.admitsSmallDistinguishingTotalLabeling

end TotalSymmetryBreaking

end Papers.arxiv_2306_12178
