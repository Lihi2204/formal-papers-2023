module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Rauzy, "Multi-representation
   associated to the numbering of a subbasis and formal inclusion relations", arXiv:2311.15861,
   https://arxiv.org/abs/2311.15861, DOI: https://doi.org/10.46298/lmcs-21(3:29)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Separation.Basic
public import Papers.arxiv_2311_15861.Defs

import Mathlib.Logic.Equiv.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List

/-!
# Final Topologies, Admissibility, Kolmogorov Quotients, and Subspace Restrictions

This module formalizes the topological and computability theory of subbasis multi-representations
from Sections 1, 3, and 4.1 of Emmanuel Rauzy, *Multi-representation associated to the numbering
of a subbasis and formal inclusion relations* (`arXiv:2311.15861`, Logical Methods in Computer
Science 21(3):29, 2025), proved under standard Lean axioms.

## Main declarations

- `NumberedSubbasis.finalTopology_rhoMin`, `NumberedSubbasis.finalTopology_rhoMax`,
  `NumberedSubbasis.finalTopology_rhoStrong`, `NumberedSubbasis.finalTopology_rhoSubStrong`:
  identification of the final topologies of `rhoMin`, `rhoMax`, `rhoStrong`, and `rhoSubStrong`
  with `S.generatedTopology`.
- `not_surjective_rhoMinRaw_rhoMaxRaw` and `surjective_rhoSubStrong_empty_subbasis`: sharpness
  of the subbasis covering condition `CoversUniv` for `rhoMinRaw`/`rhoMaxRaw` vs. unconditional
  surjectivity of `rhoSubStrong`.
- `NumberedSubbasis.rhoMax_computablyTranslates_rhoStrong`,
  `NumberedSubbasis.rhoStrong_computablyTranslates_rhoMin`,
  `NumberedSubbasis.rhoMax_computablyTranslates_rhoSubStrong`,
  `NumberedSubbasis.rhoSubStrong_computablyTranslates_rhoMin`,
  `NumberedSubbasis.rhoMin_continuouslyTranslates_rhoMax`: computable translation chain and
  continuous equivalences (Proposition 3.1), plus `not_hasStrongNhdsBases_isStrongInclusion_empty`
  (sharpness of the standing `HasStrongNhdsBases` assumption from L348).
- `NumberedSubbasis.isAdmissible_rhoMin`, `NumberedSubbasis.isAdmissible_rhoMax`,
  `NumberedSubbasis.isAdmissible_rhoStrong`, `NumberedSubbasis.isAdmissible_rhoSubStrong`:
  Schröder's admissibility theorem (`Theorem 3.2`).
- `MultiRepresentation.quotientRep`, `MultiRepresentation.IsAdmissible.quotientRep`,
  `IsInseparableSaturated`, `isAdmissible_quotientRep_iff_of_isInseparableSaturated`,
  `not_isAdmissible_of_quotientRep_isAdmissible`: Kolmogorov quotient admissibility transfer, sharp
  equivalence, and disproof of the unrestricted converse on `Bool` (`Lemma 3.3`, `Erratum 1`).
- `subtypeVal_isMultiRealizer_id_restrict`, `subtypeVal_isMultiComputable_restrict`,
  `NumberedSubbasis.restrict_rhoMax_computablyEquiv`,
  `NumberedSubbasis.restrict_rhoStrong_computablyEquiv`,
  `NumberedSubbasis.restrict_rhoSubStrong_computablyEquiv`: subspace restriction compatibility
  (`Section 4.1`).

## Source correspondence

- `NoteRPZ.tex` Section 1 (L258–375), Section 3 (Proposition 3.1 L842–861, Theorem 3.2 L862–878,
  Lemma 3.3 L894–925), and Section 4.1 (Proposition 4.1 L940–949, Proposition 4.2 L979–986,
  Corollary 4.3 L987–994).

## Formalization Notes

- **Erratum 1** (`NoteRPZ.tex` L894–925, Lemma 3.3): line 915 assumes every multi-representation is
  saturated under `finalTopology`-inseparability; refuted on `Bool` and repaired under
  `IsInseparableSaturated`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability

/-! ## Baire-space cylinder and induced-basis helpers -/

private theorem continuousOn_of_locally_cylinder {D : Set (ℕ → ℕ)} {G : (ℕ → ℕ) → (ℕ → ℕ)}
    (hG : ∀ f ∈ D, ∀ k : ℕ, ∃ N : ℕ, ∀ g ∈ D, g ∈ PiNat.cylinder f N → G g k = G f k) :
    ContinuousOn G D := by
  classical
  rw [continuousOn_iff_continuous_domRestrict, continuous_pi_iff]
  intro k
  rw [continuous_discrete_rng]
  intro n
  rw [isOpen_induced_iff]
  let S : Set {f : ℕ → ℕ // f ∈ D} := {u | G u.1 k = n}
  have hN : ∀ u : S, ∃ N : ℕ, ∀ g ∈ D, g ∈ PiNat.cylinder u.1.1 N → G g k = G u.1.1 k :=
    fun u ↦ hG u.1.1 u.1.2 k
  refine ⟨⋃ u : S, PiNat.cylinder u.1.1 (hN u).choose,
    isOpen_iUnion fun u ↦ PiNat.isOpen_cylinder (fun _ ↦ ℕ) u.1.1 (hN u).choose, ?_⟩
  ext v
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.domRestrict, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hv ↦ ⟨⟨v, hv⟩, PiNat.self_mem_cylinder v.1 _⟩⟩
  rw [(hN u).choose_spec v.1 v.2 hu]
  exact u.2

private theorem continuous_of_locally_cylinder {G : (ℕ → ℕ) → (ℕ → ℕ)}
    (hG : ∀ f : ℕ → ℕ, ∀ k : ℕ, ∃ N : ℕ, ∀ g ∈ PiNat.cylinder f N, G g k = G f k) :
    Continuous G := by
  rw [← continuousOn_univ]
  exact continuousOn_of_locally_cylinder fun f _ k ↦ by
    obtain ⟨N, hN⟩ := hG f k
    exact ⟨N, fun g _ hg ↦ hN g hg⟩

private theorem setAt_eq_of_eq {X : Type*} (S : NumberedSubbasis X) {n m : ℕ} (h : n = m)
    (hn : n ∈ S.dom) (hm : m ∈ S.dom) : S.setAt n hn = S.setAt m hm := by
  subst h; rfl

private theorem prependWord_prefixWord_lt (f g₀ : ℕ → ℕ) {N i : ℕ} (hi : i < N) :
    PiNat.prependWord (prefixWord f N) g₀ i = f i := by
  have hi' : i < (prefixWord f N).length := by simpa using hi
  rw [PiNat.prependWord_apply_of_lt hi', getElem_prefixWord]

private theorem prependWord_prefixWord_add (f g₀ : ℕ → ℕ) (N i : ℕ) :
    PiNat.prependWord (prefixWord f N) g₀ (N + i) = g₀ i := by
  have h := PiNat.prependWord_apply_length_add (prefixWord f N) g₀ i
  rwa [length_prefixWord] at h

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (a : α) :
    l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem singleton_mem_dom_inducedBasis {X : Type*} (S : NumberedSubbasis X) {m : ℕ}
    (hm : m ∈ S.dom) : Finset.equivBitIndices.symm {m} ∈ S.inducedBasis.dom := by
  rw [S.mem_dom_inducedBasis_iff]
  intro k hk
  rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_singleton] at hk
  exact hk ▸ hm

private theorem setAt_inducedBasis_singleton {X : Type*} (S : NumberedSubbasis X) {m : ℕ}
    (hm : m ∈ S.dom) :
    S.inducedBasis.setAt (Finset.equivBitIndices.symm {m})
      (singleton_mem_dom_inducedBasis S hm) = S.setAt m hm := by
  ext z
  rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
  refine ⟨fun hz ↦ setAt_eq_of_eq S rfl _ hm ▸ hz ⟨m, by simp⟩, fun hz ⟨k, hk⟩ ↦ ?_⟩
  have hkm : k = m := by simpa using hk
  subst hkm; exact hz

/-! ## Final topologies and subbasis covering condition -/

/-- A continuous translation `ρ₁ ≤_t ρ₂` implies that `ρ₁.finalTopology` is finer than
`ρ₂.finalTopology` (`ρ₁.finalTopology ≤ ρ₂.finalTopology`). -/
theorem ContinuouslyTranslates.finalTopology_le {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ContinuouslyTranslates ρ₁ ρ₂) :
    ρ₁.finalTopology ≤ ρ₂.finalTopology := by
  obtain ⟨G, hG_cont, hsub⟩ := continuouslyTranslates_iff_continuousOn.mp h
  intro A hA
  rw [MultiRepresentation.isOpen_finalTopology_iff] at hA ⊢
  have hsat₂ : ∀ g ∈ ρ₂.preimage A, ρ₂ g ⊆ A := fun g hg y hy ↦
    hA.1.symm ▸ Set.mem_biUnion hg hy
  have hpre_iff : ∀ f : ρ₁.dom, f.1 ∈ ρ₁.preimage A ↔ G f.1 ∈ ρ₂.preimage A := fun f ↦ by
    rw [ρ₁.mem_preimage_iff, ρ₂.mem_preimage_iff]
    refine ⟨fun ⟨x, hxf, hxA⟩ ↦ ⟨x, hsub f.1 f.2 hxf, hxA⟩, fun hfG ↦ ?_⟩
    obtain ⟨x, hxf⟩ := ρ₁.mem_dom_iff.mp f.2
    exact ⟨x, hxf, hsat₂ (G f.1) (ρ₂.mem_preimage_iff.mpr hfG) (hsub f.1 f.2 hxf)⟩
  refine ⟨Set.Subset.antisymm (fun x hxA ↦ ?_) (Set.iUnion₂_subset fun f hf ↦ ?_), ?_⟩
  · obtain ⟨f, hxf⟩ := ρ₁.exists_mem x
    exact Set.mem_biUnion (ρ₁.mem_preimage_iff.mpr ⟨x, hxf, hxA⟩) hxf
  · obtain ⟨x, hxf, hxA⟩ := ρ₁.mem_preimage_iff.mp hf
    have hdom := ρ₁.mem_dom_iff.mpr ⟨x, hxf⟩
    exact (hsub f hdom).trans (hsat₂ (G f) (ρ₂.mem_preimage_iff.mpr ⟨x, hsub f hdom hxf, hxA⟩))
  · have hG_dom : ∀ f : ρ₁.dom, G f.1 ∈ ρ₂.dom := fun f ↦ by
      obtain ⟨x, hxf⟩ := ρ₁.mem_dom_iff.mp f.2
      exact ρ₂.mem_dom_iff.mpr ⟨x, hsub f.1 f.2 hxf⟩
    let G_dom : ρ₁.dom → ρ₂.dom := fun f ↦ ⟨G f.1, hG_dom f⟩
    have hset : {f : ρ₁.dom | f.1 ∈ ρ₁.preimage A} =
        G_dom ⁻¹' {g : ρ₂.dom | g.1 ∈ ρ₂.preimage A} := Set.ext hpre_iff
    rw [hset]
    exact hA.2.preimage ((continuousOn_iff_continuous_domRestrict.mp hG_cont).subtype_mk hG_dom)

/-- Continuously equivalent multi-representations induce the exact same final topology. -/
theorem ContinuouslyEquiv.finalTopology_eq {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ContinuouslyEquiv ρ₁ ρ₂) :
    ρ₁.finalTopology = ρ₂.finalTopology :=
  le_antisymm (continuouslyEquiv_iff.mp h).1.finalTopology_le
    (continuouslyEquiv_iff.mp h).2.finalTopology_le

namespace NumberedSubbasis

variable {X : Type*}

/-- `ρ_β^max` computably translates to `ρ_β^min` via the identity on Baire space. -/
theorem rhoMax_computablyTranslates_rhoMin (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    ComputablyTranslates (S.rhoMax hcov) (S.rhoMin hcov) := by
  refine computablyTranslates_of_subset fun f _ x hx ↦ ?_
  rw [mem_rhoMax_iff] at hx
  rw [mem_rhoMin_iff]
  refine ⟨fun k ↦ (Set.ext_iff.mp hx (f k)).mp (Set.mem_range_self k), fun U hU hxU ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
  obtain ⟨i₀, hi₀⟩ := (Set.ext_iff.mp hx n).mpr ⟨hn, hxU⟩
  refine ⟨[i₀], fun i hi ↦ List.mem_singleton.mp hi ▸ hi₀ ▸ hn, fun y hy ↦ ?_⟩
  have hy₀ := Set.mem_iInter.mp hy ⟨i₀, List.mem_singleton_self i₀⟩
  rwa [← setAt_eq_of_eq S hi₀ (hi₀ ▸ hn) hn]

/-- `ρ_β^min` continuously translates to `ρ_β^max` (`NoteRPZ.tex` Proposition 3.1). -/
theorem rhoMin_continuouslyTranslates_rhoMax (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    ContinuouslyTranslates (S.rhoMin hcov) (S.rhoMax hcov) := by
  classical
  let Valid : (ℕ → ℕ) → ℕ → List ℕ → Prop := fun f m L ↦
    ∃ hm : m ∈ S.dom, ∃ hL : ∀ i ∈ L, f i ∈ S.dom,
      (⋂ i : {i // i ∈ L}, S.setAt (f i.1) (hL i.1 i.2)) ⊆ S.setAt m hm
  let G : (ℕ → ℕ) → (ℕ → ℕ) := fun f k ↦
    let p := Denumerable.ofNat (ℕ × List ℕ) k
    if Valid f p.1 p.2 then p.1 else f 0
  have hfold : ∀ (l : List ℕ) (i : ℕ), i ∈ l → i ≤ l.foldr max 0 := fun l ↦ by
    induction l with
    | nil => intro i hi; simp at hi
    | cons a l ih =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hl
      · exact le_max_left _ _
      · exact le_trans (ih i hl) (le_max_right _ _)
  have hG_cont : Continuous G := by
    refine continuous_of_locally_cylinder fun f k ↦ ?_
    let p := Denumerable.ofNat (ℕ × List ℕ) k
    refine ⟨p.2.foldr max 0 + 1, fun g hg ↦ ?_⟩
    have hg0 : g 0 = f 0 := hg 0 (Nat.zero_lt_succ _)
    have hgL : ∀ i ∈ p.2, g i = f i := fun i hi ↦ hg i (Nat.lt_succ_of_le (hfold p.2 i hi))
    have hval_iff : Valid g p.1 p.2 ↔ Valid f p.1 p.2 := by
      refine ⟨fun ⟨hm, hL, hsub⟩ ↦ ⟨hm, fun i hi ↦ hgL i hi ▸ hL i hi, fun y hy ↦ hsub ?_⟩,
        fun ⟨hm, hL, hsub⟩ ↦ ⟨hm, fun i hi ↦ (hgL i hi).symm ▸ hL i hi, fun y hy ↦ hsub ?_⟩⟩
      · rw [Set.mem_iInter] at hy ⊢; rintro ⟨i, hi⟩
        exact setAt_eq_of_eq S (hgL i hi) _ _ ▸ hy ⟨i, hi⟩
      · rw [Set.mem_iInter] at hy ⊢; rintro ⟨i, hi⟩
        exact setAt_eq_of_eq S (hgL i hi).symm _ _ ▸ hy ⟨i, hi⟩
    dsimp only [G]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hval_iff.mp h1) h2
    · exact absurd (hval_iff.mpr h2) h1
    · exact hg0
  refine continuouslyTranslates_iff_continuousOn.mpr ⟨G, hG_cont.continuousOn, fun f _ x hx ↦ ?_⟩
  obtain ⟨hfx_all, hfx_sub⟩ := (S.mem_rhoMin_iff hcov).mp hx
  rw [mem_rhoMax_iff]
  ext m
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hm, hxm⟩ ↦ ?_⟩
  · subst hk
    dsimp only [G]
    set p := Denumerable.ofNat (ℕ × List ℕ) k
    split_ifs with hval
    · obtain ⟨hm, hL, hsub⟩ := hval
      refine ⟨hm, hsub (Set.mem_iInter.mpr fun ⟨i, hi⟩ ↦ ?_)⟩
      exact setAt_eq_of_eq S rfl (hfx_all i).choose (hL i hi) ▸ (hfx_all i).choose_spec
    · exact hfx_all 0
  · obtain ⟨L, hL, hsub⟩ := hfx_sub (S.setAt m hm) (S.setAt_mem_sets hm) hxm
    have hval : Valid f m L := ⟨hm, hL, hsub⟩
    refine ⟨Encodable.encode (m, L), ?_⟩
    dsimp only [G]
    rw [Denumerable.ofNat_encode]
    split_ifs with h1
    · rfl
    · exact absurd hval h1

private theorem finalTopology_rhoMin_and_rhoMax (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    (S.rhoMin hcov).finalTopology = S.generatedTopology ∧
      (S.rhoMax hcov).finalTopology = S.generatedTopology := by
  let ρ_min := S.rhoMin hcov
  let ρ_max := S.rhoMax hcov
  have h_le_min : S.generatedTopology ≤ ρ_min.finalTopology := by
    intro A hA
    rw [MultiRepresentation.isOpen_finalTopology_iff] at hA
    have hsat : ∀ f ∈ ρ_min.preimage A, ρ_min f ⊆ A := fun f hf y hy ↦
      hA.1.symm ▸ Set.mem_biUnion hf hy
    have hopen : ∀ x ∈ A, ∃ B : Set X,
        @IsOpen X S.generatedTopology B ∧ x ∈ B ∧ B ⊆ A := fun x hxA ↦ by
      obtain ⟨f, hxf⟩ := ρ_min.exists_mem x
      obtain ⟨V, hV, hV_eq⟩ := isOpen_induced_iff.mp hA.2
      have hfV : f ∈ V := by
        change ⟨f, ρ_min.mem_dom_iff.mpr ⟨x, hxf⟩⟩ ∈ Subtype.val ⁻¹' V
        rw [hV_eq]; exact ρ_min.mem_preimage_iff.mpr ⟨x, hxf, hxA⟩
      obtain ⟨_, ⟨g₀, N, rfl⟩, hfg₀, hcylV⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ ↦ ℕ)).exists_subset_of_mem_open hfV hV
      rw [← PiNat.mem_cylinder_iff_eq.mp hfg₀] at hcylV
      have hxf_all := ((S.mem_rhoMin_iff hcov).mp hxf).1
      let B : Set X := ⋂ i : Fin N, S.setAt (f i.1) (hxf_all i.1).choose
      refine ⟨B, ?_, Set.mem_iInter.mpr fun i ↦ (hxf_all i.1).choose_spec, fun y hyB ↦ ?_⟩
      · let _ : TopologicalSpace X := S.generatedTopology
        exact isOpen_iInter_of_finite fun i ↦ S.isOpen_setAt_generatedTopology _
      · obtain ⟨g₀, hy_g₀⟩ := ρ_min.exists_mem y
        let g : ℕ → ℕ := PiNat.prependWord (prefixWord f N) g₀
        have hy_g : y ∈ ρ_min g := by
          obtain ⟨hy_all, hy_sub⟩ := (S.mem_rhoMin_iff hcov).mp hy_g₀
          rw [mem_rhoMin_iff]
          refine ⟨fun k ↦ ?_, fun U hU hyU ↦ ?_⟩
          · by_cases hk : k < N
            · have hgk : g k = f k := prependWord_prefixWord_lt f g₀ hk
              exact ⟨hgk ▸ (hxf_all k).choose,
                setAt_eq_of_eq S hgk _ _ ▸ Set.mem_iInter.mp hyB ⟨k, hk⟩⟩
            · have hgk : g k = g₀ (k - N) := by
                dsimp only [g]
                have h := prependWord_prefixWord_add f g₀ N (k - N)
                rwa [Nat.add_sub_of_le (not_lt.mp hk)] at h
              exact ⟨hgk ▸ (hy_all (k - N)).choose,
                setAt_eq_of_eq S hgk _ _ ▸ (hy_all (k - N)).choose_spec⟩
          · obtain ⟨L₀, hL₀, hsub₀⟩ := hy_sub U hU hyU
            let L : List ℕ := L₀.map (fun i ↦ N + i)
            have hL : ∀ j ∈ L, g j ∈ S.dom := fun j hj ↦ by
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
              have hgi : g (N + i) = g₀ i := prependWord_prefixWord_add f g₀ N i
              rw [hgi]; exact hL₀ i hi
            refine ⟨L, hL, fun z hz ↦ hsub₀ (Set.mem_iInter.mpr fun ⟨i, hi⟩ ↦ ?_)⟩
            have hz_i := Set.mem_iInter.mp hz ⟨N + i, List.mem_map_of_mem hi⟩
            rwa [setAt_eq_of_eq S (prependWord_prefixWord_add f g₀ N i) _ (hL₀ i hi)] at hz_i
        have hgV : (⟨g, ρ_min.mem_dom_iff.mpr ⟨y, hy_g⟩⟩ : ρ_min.dom) ∈ Subtype.val ⁻¹' V :=
          hcylV (PiNat.mem_cylinder_iff.mpr fun i hi ↦ prependWord_prefixWord_lt f g₀ hi)
        rw [hV_eq] at hgV
        exact hsat g hgV hy_g
    let _ : TopologicalSpace X := S.generatedTopology
    have hA_eq : A = ⋃ x : {x // x ∈ A}, (hopen x.1 x.2).choose := by
      ext z; simp only [Set.mem_iUnion]
      exact ⟨fun hz ↦ ⟨⟨z, hz⟩, (hopen z hz).choose_spec.2.1⟩,
        fun ⟨x, hx⟩ ↦ (hopen x.1 x.2).choose_spec.2.2 hx⟩
    rw [hA_eq]
    exact isOpen_iUnion fun x ↦ (hopen x.1 x.2).choose_spec.1
  have h_max_le : ρ_max.finalTopology ≤ S.generatedTopology := by
    rw [S.generatedTopology_def]
    refine le_generateFrom fun U hU ↦ ?_
    obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
    rw [MultiRepresentation.isOpen_finalTopology_iff]
    refine ⟨Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun f hf x hxf ↦ ?_), ?_⟩
    · obtain ⟨f, hxf⟩ := ρ_max.exists_mem x
      exact Set.mem_biUnion (ρ_max.mem_preimage_iff.mpr ⟨x, hxf, hx⟩) hxf
    · obtain ⟨y, hyf, hy⟩ := ρ_max.mem_preimage_iff.mp hf
      have hn_mem : n ∈ Set.range f :=
        (Set.ext_iff.mp ((S.mem_rhoMax_iff hcov).mp hyf) n).mpr ⟨hn, hy⟩
      exact ((Set.ext_iff.mp ((S.mem_rhoMax_iff hcov).mp hxf) n).mp hn_mem).choose_spec
    · have hset : {f : ρ_max.dom | f.1 ∈ ρ_max.preimage (S.setAt n hn)} =
          ⋃ k : ℕ, (fun f : ρ_max.dom ↦ f.1 k) ⁻¹' {n} := by
        ext f
        simp only [Set.mem_ofPred_eq, MultiRepresentation.mem_preimage_iff, Set.Nonempty,
          Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
        obtain ⟨x, hxf⟩ := ρ_max.mem_dom_iff.mp f.2
        have hrf := (S.mem_rhoMax_iff hcov).mp hxf
        refine ⟨fun ⟨y, hyf, hy⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨x, hxf, ?_⟩⟩
        · obtain ⟨k, hk⟩ := (Set.ext_iff.mp ((S.mem_rhoMax_iff hcov).mp hyf) n).mpr ⟨hn, hy⟩
          exact ⟨k, hk⟩
        · exact ((Set.ext_iff.mp hrf n).mp ⟨k, hk⟩).choose_spec
      rw [hset]
      exact isOpen_iUnion fun k ↦
        (isOpen_discrete {n}).preimage ((continuous_apply k).comp continuous_subtype_val)
  have h_min_le_max : ρ_min.finalTopology ≤ ρ_max.finalTopology :=
    (S.rhoMin_continuouslyTranslates_rhoMax hcov).finalTopology_le
  exact ⟨le_antisymm (h_min_le_max.trans h_max_le) h_le_min,
    le_antisymm h_max_le (h_le_min.trans h_min_le_max)⟩

/-- The final topology of `S.rhoMin hcov` coincides with `S.generatedTopology`. -/
theorem finalTopology_rhoMin (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    (S.rhoMin hcov).finalTopology = S.generatedTopology :=
  (S.finalTopology_rhoMin_and_rhoMax hcov).1

/-- The final topology of `S.rhoMax hcov` coincides with `S.generatedTopology`. -/
theorem finalTopology_rhoMax (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    (S.rhoMax hcov).finalTopology = S.generatedTopology :=
  (S.finalTopology_rhoMin_and_rhoMax hcov).2

end NumberedSubbasis

/-- Without the subbasis covering hypothesis `CoversUniv`, neither `rhoMinRaw` nor `rhoMaxRaw`
is surjective onto `X`. -/
theorem not_surjective_rhoMinRaw_rhoMaxRaw :
    ∃ S : NumberedSubbasis Unit,
      (∃ x : Unit, ∀ f : ℕ → ℕ, x ∉ S.rhoMinRaw f) ∧
        (∃ x : Unit, ∀ f : ℕ → ℕ, x ∉ S.rhoMaxRaw f) := by
  let S : NumberedSubbasis Unit := NumberedSubbasis.ofTotal (fun _ ↦ ∅)
  refine ⟨S, ⟨(), fun f hf ↦ ?_⟩, ⟨(), fun f hf ↦ ?_⟩⟩
  · obtain ⟨_, hmem⟩ := ((S.mem_rhoMinRaw_iff).mp hf).1 0
    simp only [S, NumberedSubbasis.setAt_ofTotal, Set.mem_empty_iff_false] at hmem
  · have hmem : f 0 ∈ Set.range f := Set.mem_range_self 0
    rw [(S.mem_rhoMaxRaw_iff).mp hf] at hmem
    obtain ⟨_, hmem'⟩ := hmem
    simp only [S, NumberedSubbasis.setAt_ofTotal, Set.mem_empty_iff_false] at hmem'

/-- By contrast, `rhoSubStrong` on the induced basis `(B̂, β̂)` is surjective unconditionally even
when `S.sets = {∅}`, because `0 ∈ S.inducedBasis.dom` with `S.inducedBasis.setAt 0 _ = Set.univ`.
-/
theorem surjective_rhoSubStrong_empty_subbasis :
    let S : NumberedSubbasis Unit := NumberedSubbasis.ofTotal (fun _ ↦ ∅)
    let r : ℕ → ℕ → Prop := S.inducedStrongInclusion (fun _ _ ↦ False)
    ∃ hstrong : S.inducedBasis.HasStrongNhdsBases r,
      S.inducedBasis.IsStrongInclusion r ∧
        ∀ x : Unit, ∃ f : ℕ → ℕ, x ∈ S.rhoSubStrong r hstrong f := by
  let S : NumberedSubbasis Unit := NumberedSubbasis.ofTotal (fun _ ↦ ∅)
  let r : ℕ → ℕ → Prop := S.inducedStrongInclusion (fun _ _ ↦ False)
  have hstrong : S.inducedBasis.HasStrongNhdsBases r :=
    S.inducedBasis.hasStrongNhdsBases_iff.mpr fun x ↦ by
      refine ⟨{0}, S.inducedBasis.isStrongNhdsBasis_iff.mpr ⟨⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩,
        fun m₁ hm₁ hxm₁ ↦ ?_⟩⟩
      · rw [Set.mem_singleton_iff.mp hm]; exact S.zero_mem_dom_inducedBasis
      · subst hm; simp only [NumberedSubbasis.setAt_inducedBasis_zero, Set.mem_univ]
      · by_cases hm0 : m₁ = 0
        · subst hm0
          refine ⟨0, Set.mem_singleton 0, ?_⟩
          dsimp only [r]; rw [S.inducedStrongInclusion_iff]
          intro k hk; simp at hk
        · have hne : (Finset.equivBitIndices m₁).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
              hm0 (Finset.equivBitIndices.injective (by simp [hemp]))
          obtain ⟨k, hk⟩ := hne
          rw [NumberedSubbasis.setAt_inducedBasis_eq, Set.mem_iInter] at hxm₁
          have hfalse := hxm₁ ⟨k, hk⟩
          simp only [S, NumberedSubbasis.setAt_ofTotal, Set.mem_empty_iff_false] at hfalse
  have hr : S.inducedBasis.IsStrongInclusion r :=
    (S.isStrongInclusion_iff.mpr
      ⟨fun _ _ _ _ _ _ h _ ↦ False.elim h, fun _ _ _ _ h ↦ False.elim h⟩).inducedStrongInclusion
  exact ⟨hstrong, hr, fun x ↦ (S.rhoSubStrong r hstrong).exists_mem x⟩

/-! ## Proposition 3.1: Translations between subbasis multi-representations -/

namespace NumberedSubbasis

variable {X : Type*}

/-- `ρ_β^max` computably translates to `ρ_β^⊆̊` directly on `S`. -/
theorem rhoMax_computablyTranslates_rhoStrong (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    ComputablyTranslates (S.rhoMax hcov) (S.rhoStrong r hcov hstrong) := by
  refine computablyTranslates_of_subset fun f _ x hx ↦ ?_
  rw [mem_rhoMax_iff] at hx
  rw [mem_rhoStrong_iff, isStrongNhdsBasis_iff]
  have hsub : Set.range f ⊆ S.dom := fun b hb ↦ by rw [hx] at hb; exact hb.choose
  refine ⟨⟨hsub, fun b hb ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
  · have hb' : b ∈ {n : ℕ | ∃ hn : n ∈ S.dom, x ∈ S.setAt n hn} := hx ▸ hb
    exact setAt_eq_of_eq S rfl hb'.choose (hsub hb) ▸ hb'.choose_spec
  · obtain ⟨A, hA⟩ := S.hasStrongNhdsBases_iff.mp hstrong x
    obtain ⟨⟨hA_dom, hA_mem⟩, hA_ref⟩ := S.isStrongNhdsBasis_iff.mp hA
    obtain ⟨b₂, hb₂A, hr₂₁⟩ := hA_ref b₁ hb₁ hxb₁
    refine ⟨b₂, ?_, hr₂₁⟩
    rw [hx]; exact ⟨hA_dom hb₂A, hA_mem b₂ hb₂A⟩

/-- When `r` is a strong inclusion on `S`, `ρ_β^⊆̊` directly on `S` computably translates to
`ρ_β^min`. -/
theorem rhoStrong_computablyTranslates_rhoMin (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    ComputablyTranslates (S.rhoStrong r hcov hstrong) (S.rhoMin hcov) := by
  refine computablyTranslates_of_subset fun f _ x hx ↦ ?_
  obtain ⟨⟨hA_dom, hA_mem⟩, hA_ref⟩ :=
    S.isStrongNhdsBasis_iff.mp ((S.mem_rhoStrong_iff r hcov hstrong).mp hx)
  rw [mem_rhoMin_iff]
  refine ⟨fun k ↦ ⟨hA_dom (Set.mem_range_self k), hA_mem (f k) (Set.mem_range_self k)⟩,
    fun U hU hxU ↦ ?_⟩
  obtain ⟨b₁, hb₁, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
  obtain ⟨b₂, ⟨i₀, rfl⟩, hr₂₁⟩ := hA_ref b₁ hb₁ hxU
  refine ⟨[i₀], fun i hi ↦ List.mem_singleton.mp hi ▸ hA_dom (Set.mem_range_self i₀), fun y hy ↦ ?_⟩
  have hy₀ := Set.mem_iInter.mp hy ⟨i₀, List.mem_singleton_self i₀⟩
  exact (S.isStrongInclusion_iff.mp hr).2 (hA_dom (Set.mem_range_self i₀)) hb₁ hr₂₁ hy₀

private theorem rhoMax_computablyTranslates_inducedBasis_rhoMax (S : NumberedSubbasis X)
    (hcov : S.CoversUniv) :
    ComputablyTranslates (S.rhoMax hcov) (S.inducedBasis.rhoMax S.coversUniv_inducedBasis) := by
  classical
  let G : (ℕ → ℕ) → (ℕ → ℕ) :=
    fun f k ↦ Finset.equivBitIndices.symm ((Finset.equivBitIndices k).image f)
  let req : List ℕ → ℕ → ℕ := fun _ k ↦ k
  let out : List ℕ → ℕ → ℕ := fun w k ↦
    Finset.equivBitIndices.symm (k.bitIndices.map fun i ↦ w.getD i 0).toFinset
  have hout_comp : Computable₂ out :=
    (Primrec.equivBitIndices_symm_toFinset.comp
      (Primrec.list_map (Primrec.nat_bitIndices.comp Primrec.snd)
        (((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂))).to_comp.to₂
  have hout_pref : ∀ ⦃u v : List ℕ⦄ ⦃k : ℕ⦄,
      u <+: v → req u k ≤ u.length → out v k = out u k := fun u v k huv hlen ↦ by
    dsimp only [out, req] at hlen ⊢
    obtain ⟨t, rfl⟩ := huv
    congr 2
    refine List.map_congr_left fun i hi ↦ ?_
    have hi_lt : i < u.length :=
      lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices hi)) hlen
    have hiv : i < (u ++ t).length := by simp; omega
    rw [list_getD_eq_getElem hiv 0, list_getD_eq_getElem hi_lt 0, List.getElem_append_left hi_lt]
  have heval : ∀ (f : ℕ → ℕ) (k : ℕ),
      ∃ n : ℕ, req (prefixWord f n) k ≤ n ∧ out (prefixWord f n) k = G f k := fun f k ↦ by
    refine ⟨k, by simp [req], ?_⟩
    dsimp only [out, G]
    congr 1; ext m
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.equivBitIndices_apply]
    refine ⟨fun ⟨i, hi, him⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, him⟩ ↦ ⟨i, hi, ?_⟩⟩
    · have hi_lt : i < k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices hi)
      rwa [getD_prefixWord f hi_lt 0] at him
    · have hi_lt : i < k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices hi)
      rwa [getD_prefixWord f hi_lt 0]
  have hcomp : IsType2Computable (fun f : ℕ → ℕ ↦ Part.some (G f)) :=
    IsType2Computable.of_req_out Primrec₂.right.to_comp hout_comp
      (fun _ _ _ _ _ ↦ rfl) hout_pref heval
  refine computablyTranslates_iff_subset.mpr
    ⟨fun f ↦ Part.some (G f), hcomp, fun f _ ↦ ⟨G f, Part.mem_some _, fun x hx ↦ ?_⟩⟩
  have hrf := (S.mem_rhoMax_iff hcov).mp hx
  rw [S.inducedBasis.mem_rhoMax_iff S.coversUniv_inducedBasis]
  ext m
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hm, hxm⟩ ↦ ?_⟩
  · subst hk
    have hdom : G f k ∈ S.inducedBasis.dom := by
      rw [S.mem_dom_inducedBasis_iff]; intro n hn
      rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_image] at hn
      obtain ⟨i, _, rfl⟩ := hn
      exact ((Set.ext_iff.mp hrf (f i)).mp (Set.mem_range_self i)).choose
    refine ⟨hdom, ?_⟩
    rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
    rintro ⟨n, hn⟩
    have hn' := hn
    rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_image] at hn'
    obtain ⟨i, _, rfl⟩ := hn'
    have hfi := (Set.ext_iff.mp hrf (f i)).mp (Set.mem_range_self i)
    exact setAt_eq_of_eq S rfl hfi.choose _ ▸ hfi.choose_spec
  · rw [S.setAt_inducedBasis_eq, Set.mem_iInter] at hxm
    have hchoose : ∀ n : {n // n ∈ Finset.equivBitIndices m}, ∃ i : ℕ, f i = n.1 := fun n ↦
      (Set.ext_iff.mp hrf n.1).mpr ⟨S.mem_dom_inducedBasis_iff.mp hm n.1 n.2, hxm n⟩
    let s₀ : Finset ℕ := (Finset.equivBitIndices m).attach.image fun n ↦ (hchoose n).choose
    refine ⟨Finset.equivBitIndices.symm s₀, ?_⟩
    dsimp only [G]
    rw [Finset.equivBitIndices.apply_symm_apply]
    have himg : s₀.image f = Finset.equivBitIndices m := by
      ext n
      simp only [s₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨fun ⟨b, ⟨a, ha, hba⟩, hfa⟩ ↦ by
          rw [← hfa, ← hba, (hchoose ⟨a, ha⟩).choose_spec]
          exact ha,
        fun hn ↦ ⟨(hchoose ⟨n, hn⟩).choose, ⟨n, hn, rfl⟩, (hchoose ⟨n, hn⟩).choose_spec⟩⟩
    rw [himg, Finset.equivBitIndices.symm_apply_apply]

/-- `ρ_β^max` computably translates to `ρ_β^⊆̊` on the induced basis `S.inducedBasis`. -/
theorem rhoMax_computablyTranslates_rhoSubStrong (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hcov : S.CoversUniv) (hstrong : S.inducedBasis.HasStrongNhdsBases r) :
    ComputablyTranslates (S.rhoMax hcov) (S.rhoSubStrong r hstrong) := by
  rw [rhoSubStrong_def]
  exact (S.rhoMax_computablyTranslates_inducedBasis_rhoMax hcov).trans
    (S.inducedBasis.rhoMax_computablyTranslates_rhoStrong r S.coversUniv_inducedBasis hstrong)

private theorem mem_rhoMin_of_unpair_bitIndices {S : NumberedSubbasis X} {hcov : S.CoversUniv}
    {r : ℕ → ℕ → Prop} (hr : S.inducedBasis.IsStrongInclusion r)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) {g : ℕ → ℕ} {x : X}
    (hx : x ∈ S.rhoSubStrong r hstrong g) {m₀ : ℕ} (hm₀ : m₀ ∈ S.dom) (hxm₀ : x ∈ S.setAt m₀ hm₀) :
    x ∈ S.rhoMin hcov (fun k ↦ (g k.unpair.1).bitIndices[k.unpair.2]?.getD m₀) := by
  obtain ⟨⟨hA_dom, hA_mem⟩, hA_ref⟩ :=
    S.inducedBasis.isStrongNhdsBasis_iff.mp ((S.mem_rhoSubStrong_iff r hstrong).mp hx)
  rw [mem_rhoMin_iff]
  refine ⟨fun k ↦ ?_, fun U hU hxU ↦ ?_⟩
  · cases hget : (g k.unpair.1).bitIndices[k.unpair.2]? with
    | none => exact ⟨hm₀, hxm₀⟩
    | some m =>
      have hm_bit : m ∈ Finset.equivBitIndices (g k.unpair.1) := by
        rw [Finset.equivBitIndices_apply, List.mem_toFinset]
        exact List.mem_of_getElem? hget
      have hga : g k.unpair.1 ∈ S.inducedBasis.dom := hA_dom (Set.mem_range_self k.unpair.1)
      have hx_ga := hA_mem (g k.unpair.1) (Set.mem_range_self k.unpair.1)
      rw [S.setAt_inducedBasis_eq, Set.mem_iInter] at hx_ga
      exact ⟨S.mem_dom_inducedBasis_iff.mp hga m hm_bit,
        setAt_eq_of_eq S rfl _ _ ▸ hx_ga ⟨m, hm_bit⟩⟩
  · obtain ⟨m₁, hm₁, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
    let M₁ := Finset.equivBitIndices.symm {m₁}
    have hM₁_dom := singleton_mem_dom_inducedBasis S hm₁
    have hM₁_set := setAt_inducedBasis_singleton S hm₁
    obtain ⟨m₂, ⟨a, rfl⟩, hr₂₁⟩ := hA_ref M₁ hM₁_dom (hM₁_set.symm ▸ hxU)
    refine ⟨List.ofFn fun b : Fin (g a).bitIndices.length ↦ Nat.pair a b.1,
      fun k hk ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hk
      have hget_b :
          (g (Nat.pair a b.1).unpair.1).bitIndices[(Nat.pair a b.1).unpair.2]?.getD m₀ =
            (g a).bitIndices[b.1] := by simp [b.2]
      rw [hget_b]
      exact S.mem_dom_inducedBasis_iff.mp (hA_dom (Set.mem_range_self a)) _
        (by rw [Finset.equivBitIndices_apply, List.mem_toFinset]; exact List.getElem_mem b.2)
    · refine hM₁_set ▸ (S.inducedBasis.isStrongInclusion_iff.mp hr).2
        (hA_dom (Set.mem_range_self a)) hM₁_dom hr₂₁ ?_
      rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
      rintro ⟨m, hm⟩
      simp only [Finset.equivBitIndices_apply, List.mem_toFinset] at hm
      obtain ⟨b, hb, hbm⟩ := List.getElem_of_mem hm
      subst hbm
      have hk_mem : Nat.pair a b ∈
          List.ofFn fun j : Fin (g a).bitIndices.length ↦ Nat.pair a j.1 :=
        List.mem_ofFn.mpr ⟨⟨b, hb⟩, rfl⟩
      have hy_k := Set.mem_iInter.mp hy ⟨Nat.pair a b, hk_mem⟩
      have hval :
          (g (Nat.pair a b).unpair.1).bitIndices[(Nat.pair a b).unpair.2]?.getD m₀ =
            (g a).bitIndices[b] := by simp [hb]
      exact setAt_eq_of_eq S hval _ _ ▸ hy_k

private theorem find?_prefixWord_ne_zero {g : ℕ → ℕ} {a₀ n : ℕ}
    (ha₀ : g a₀ ≠ 0) (hmin : ∀ j < a₀, g j = 0) (hn : a₀ + 1 ≤ n) :
    (prefixWord g n).find? (fun x ↦ decide (x ≠ 0)) = some (g a₀) := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp [ha₀], prefixWord g a₀,
    List.ofFn fun i : Fin (n - (a₀ + 1)) ↦ g (a₀ + 1 + i.1), ?_, fun y hy ↦ ?_⟩
  · refine List.ext_getElem (by simp [length_prefixWord]; omega) fun idx h1 h2 ↦ ?_
    rw [getElem_prefixWord]
    simp only [List.getElem_append, length_prefixWord, List.getElem_cons, List.getElem_ofFn]
    split_ifs with hlt1 hlt2
    · rw [getElem_prefixWord]
    · have heq : idx = a₀ := by omega
      subst heq; rfl
    · have heq : a₀ + 1 + (idx - a₀ - 1) = idx := by omega
      rw [heq]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [length_prefixWord] at hi
    rw [getElem_prefixWord]
    simp [hmin i hi]

/-- When `r` is a strong inclusion on `S.inducedBasis`, `ρ_β^⊆̊` computably translates to `ρ_β^min`.
-/
theorem rhoSubStrong_computablyTranslates_rhoMin (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.inducedBasis.IsStrongInclusion r) (hcov : S.CoversUniv)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) :
    ComputablyTranslates (S.rhoSubStrong r hstrong) (S.rhoMin hcov) := by
  classical
  have ha : Primrec₂ fun (_ : List ℕ) (k : ℕ) ↦ k.unpair.1 :=
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂
  have hb : Primrec₂ fun (_ : List ℕ) (k : ℕ) ↦ k.unpair.2 :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to₂
  have hget : Primrec₂ fun (w : List ℕ) (k : ℕ) ↦
      (w.getD k.unpair.1 0).bitIndices[k.unpair.2]? :=
    Primrec.list_getElem?.comp
      (Primrec.nat_bitIndices.comp ((Primrec.list_getD 0).comp Primrec.fst ha)) hb
  by_cases h_univ : ∃ n₀ : ℕ, ∃ hn₀ : n₀ ∈ S.dom, S.setAt n₀ hn₀ = Set.univ
  · obtain ⟨n₀, hn₀, hset_univ⟩ := h_univ
    let G : (ℕ → ℕ) → (ℕ → ℕ) := fun g k ↦ (g k.unpair.1).bitIndices[k.unpair.2]?.getD n₀
    let req : List ℕ → ℕ → ℕ := fun _ k ↦ k.unpair.1 + 1
    let out : List ℕ → ℕ → ℕ := fun w k ↦ (w.getD k.unpair.1 0).bitIndices[k.unpair.2]?.getD n₀
    have hout_pref : ∀ ⦃u v : List ℕ⦄ ⦃k : ℕ⦄,
        u <+: v → req u k ≤ u.length → out v k = out u k := fun u v k huv hlen ↦ by
      dsimp only [out, req] at hlen ⊢
      obtain ⟨t, rfl⟩ := huv
      have ha_lt : k.unpair.1 < u.length := Nat.lt_of_succ_le hlen
      have hav : k.unpair.1 < (u ++ t).length := by simp; omega
      rw [list_getD_eq_getElem hav 0, list_getD_eq_getElem ha_lt 0, List.getElem_append_left ha_lt]
    have heval : ∀ (g : ℕ → ℕ) (k : ℕ),
        ∃ n : ℕ, req (prefixWord g n) k ≤ n ∧ out (prefixWord g n) k = G g k := fun g k ↦ by
      refine ⟨k.unpair.1 + 1, by simp [req], ?_⟩
      dsimp only [out, G]
      rw [getD_prefixWord g (Nat.lt_succ_self k.unpair.1) 0]
    have hcomp : IsType2Computable (fun g : ℕ → ℕ ↦ Part.some (G g)) :=
      IsType2Computable.of_req_out (Primrec.succ.comp ha).to_comp.to₂
        (Primrec.option_getD.comp hget (Primrec.const n₀)).to_comp.to₂
        (fun _ _ _ _ _ ↦ rfl) hout_pref heval
    refine computablyTranslates_iff_subset.mpr
      ⟨fun g ↦ Part.some (G g), hcomp, fun g _ ↦ ⟨G g, Part.mem_some _, fun x hx ↦ ?_⟩⟩
    exact mem_rhoMin_of_unpair_bitIndices hr hstrong hx hn₀ (hset_univ ▸ Set.mem_univ x)
  · push Not at h_univ
    let step : List ℕ → ℕ → Option ℕ := fun w k ↦
      if k.unpair.1 < w.length then
        match (w.getD k.unpair.1 0).bitIndices[k.unpair.2]? with
        | some m => some m
        | none => (w.find? (fun x ↦ decide (x ≠ 0))).bind fun x₀ ↦ x₀.bitIndices[0]?
      else none
    have hcomp : Computable₂ step := by
      have hfind : Primrec fun w : List ℕ ↦ w.find? (fun x ↦ decide (x ≠ 0)) :=
        Primrec.list_find? Primrec.id
          (Primrec.not.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0))).to₂
      have hfb : Primrec fun w : List ℕ ↦
          (w.find? (fun x ↦ decide (x ≠ 0))).bind fun x₀ ↦ x₀.bitIndices[0]? :=
        Primrec.option_bind hfind
          (Primrec.list_getElem?.comp (Primrec.nat_bitIndices.comp Primrec.snd) (Primrec.const 0))
      have hbody : Primrec₂ fun (w : List ℕ) (k : ℕ) ↦
          match (w.getD k.unpair.1 0).bitIndices[k.unpair.2]? with
          | some m => some m
          | none => (w.find? (fun x ↦ decide (x ≠ 0))).bind fun x₀ ↦ x₀.bitIndices[0]? :=
        (Primrec.option_casesOn hget (hfb.comp Primrec.fst)
          (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun ⟨w, k⟩ ↦ by
            dsimp only
            cases (w.getD k.unpair.1 0).bitIndices[k.unpair.2]? <;> simp
      exact (Primrec.ite (Primrec.nat_lt.comp ha (Primrec.list_length.comp Primrec.fst))
        hbody (Primrec.const none)).to_comp.to₂
    have hcons : IsPrefixConsistent step := by
      rw [isPrefixConsistent_iff]
      intro u v huv k m hm
      dsimp only [step] at hm ⊢
      split_ifs at hm with ha_lt
      · have ha_v : k.unpair.1 < v.length := lt_of_lt_of_le ha_lt huv.length_le
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_v h)]
        obtain ⟨t, rfl⟩ := huv
        have hau : k.unpair.1 < (u ++ t).length := ha_v
        have hget_eq : (u ++ t).getD k.unpair.1 0 = u.getD k.unpair.1 0 := by
          rw [list_getD_eq_getElem hau 0, list_getD_eq_getElem ha_lt 0,
            List.getElem_append_left ha_lt]
        rw [hget_eq]
        cases hopt : (u.getD k.unpair.1 0).bitIndices[k.unpair.2]? with
        | some m' => rw [hopt] at hm; exact hm
        | none =>
          rw [hopt] at hm
          dsimp only at hm ⊢
          rw [List.find?_append]
          cases hf : u.find? (fun x ↦ decide (x ≠ 0)) with
          | none => rw [hf] at hm; simp at hm
          | some x₀ => rw [hf] at hm; simpa using hm
    let F : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep step)
    have hF_comp : IsType2Computable F :=
      isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp,
        hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩
    refine computablyTranslates_iff_subset.mpr ⟨F, hF_comp, fun g hg_dom ↦ ?_⟩
    by_cases hex_ne : ∃ a : ℕ, g a ≠ 0
    · let a₀ := Nat.find hex_ne
      have ha₀_ne : g a₀ ≠ 0 := Nat.find_spec hex_ne
      obtain ⟨m₀, hm₀_cons⟩ : ∃ m₀, (g a₀).bitIndices[0]? = some m₀ := by
        cases hbits : (g a₀).bitIndices with
        | nil =>
          have hsum := Nat.sum_map_two_pow_bitIndices (g a₀)
          rw [hbits] at hsum; exact absurd hsum.symm ha₀_ne
        | cons head _ => exact ⟨head, rfl⟩
      let G_out : ℕ → ℕ := fun k ↦ (g k.unpair.1).bitIndices[k.unpair.2]?.getD m₀
      have hG_mem : G_out ∈ F g := by
        rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]
        intro k
        let n := max (k.unpair.1 + 1) (a₀ + 1)
        refine ⟨n, ?_⟩
        have ha_lt : k.unpair.1 < (prefixWord g n).length := by
          rw [length_prefixWord]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
        have hget_a : (prefixWord g n).getD k.unpair.1 0 = g k.unpair.1 :=
          getD_prefixWord g (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) 0
        have hfind_w := find?_prefixWord_ne_zero (n := n) ha₀_ne
          (fun j hj ↦ not_ne_iff.mp (Nat.find_min hex_ne hj)) (le_max_right _ _)
        dsimp only [step, G_out]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_lt h), hget_a]
        cases hopt : (g k.unpair.1).bitIndices[k.unpair.2]? with
        | some m => simp
        | none => rw [hfind_w]; simp [hm₀_cons]
      refine ⟨G_out, hG_mem, fun x hx ↦ ?_⟩
      obtain ⟨⟨hA_dom, hA_mem⟩, _⟩ :=
        S.inducedBasis.isStrongNhdsBasis_iff.mp ((S.mem_rhoSubStrong_iff r hstrong).mp hx)
      have hm₀_bit : m₀ ∈ Finset.equivBitIndices (g a₀) := by
        rw [Finset.equivBitIndices_apply, List.mem_toFinset]
        exact List.mem_of_getElem? hm₀_cons
      have hm₀_dom : m₀ ∈ S.dom :=
        S.mem_dom_inducedBasis_iff.mp (hA_dom (Set.mem_range_self a₀)) m₀ hm₀_bit
      have hxm₀ : x ∈ S.setAt m₀ hm₀_dom := by
        have hx_ga₀ := hA_mem (g a₀) (Set.mem_range_self a₀)
        rw [S.setAt_inducedBasis_eq, Set.mem_iInter] at hx_ga₀
        exact setAt_eq_of_eq S rfl _ hm₀_dom ▸ hx_ga₀ ⟨m₀, hm₀_bit⟩
      exact mem_rhoMin_of_unpair_bitIndices hr hstrong hx hm₀_dom hxm₀
    · push Not at hex_ne
      exfalso
      obtain ⟨x, hx⟩ := (S.rhoSubStrong r hstrong).mem_dom_iff.mp hg_dom
      obtain ⟨⟨hA_dom, _⟩, hA_ref⟩ :=
        S.inducedBasis.isStrongNhdsBasis_iff.mp ((S.mem_rhoSubStrong_iff r hstrong).mp hx)
      obtain ⟨m₁, hm₁, hxm₁⟩ := S.coversUniv_iff.mp hcov x
      let M₁ := Finset.equivBitIndices.symm {m₁}
      have hM₁_dom := singleton_mem_dom_inducedBasis S hm₁
      have hM₁_set := setAt_inducedBasis_singleton S hm₁
      obtain ⟨m₂, ⟨a₁, rfl⟩, hr₂₁⟩ := hA_ref M₁ hM₁_dom (hM₁_set.symm ▸ hxm₁)
      have hsub_univ : Set.univ ⊆ S.setAt m₁ hm₁ := by
        calc Set.univ = S.inducedBasis.setAt 0 S.zero_mem_dom_inducedBasis :=
              (S.setAt_inducedBasis_zero S.zero_mem_dom_inducedBasis).symm
          _ = S.inducedBasis.setAt (g a₁) (hA_dom (Set.mem_range_self a₁)) :=
              setAt_eq_of_eq S.inducedBasis (hex_ne a₁).symm
                S.zero_mem_dom_inducedBasis (hA_dom (Set.mem_range_self a₁))
          _ ⊆ S.inducedBasis.setAt M₁ hM₁_dom :=
              (S.inducedBasis.isStrongInclusion_iff.mp hr).2
                (hA_dom (Set.mem_range_self a₁)) hM₁_dom hr₂₁
          _ = S.setAt m₁ hm₁ := hM₁_set
      exact h_univ m₁ hm₁ (Set.eq_univ_of_univ_subset hsub_univ)

private theorem continuouslyEquiv_of_cycle {ρ₁ ρ₂ ρ₃ : MultiRepresentation X}
    (h₁₂ : ComputablyTranslates ρ₁ ρ₂) (h₂₃ : ComputablyTranslates ρ₂ ρ₃)
    (h₃₁ : ContinuouslyTranslates ρ₃ ρ₁) :
    ContinuouslyEquiv ρ₁ ρ₂ ∧ ContinuouslyEquiv ρ₂ ρ₃ ∧ ContinuouslyEquiv ρ₁ ρ₃ :=
  have h₁ := continuouslyEquiv_iff.mpr
    ⟨h₁₂.continuouslyTranslates, h₂₃.continuouslyTranslates.trans h₃₁⟩
  have h₂ := continuouslyEquiv_iff.mpr
    ⟨h₂₃.continuouslyTranslates, h₃₁.trans h₁₂.continuouslyTranslates⟩
  ⟨h₁, h₂, h₁.trans h₂⟩

/-- `ρ_β^max` and `ρ_β^min` are continuously equivalent. -/
theorem rhoMax_continuouslyEquiv_rhoMin (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    ContinuouslyEquiv (S.rhoMax hcov) (S.rhoMin hcov) :=
  continuouslyEquiv_iff.mpr ⟨(S.rhoMax_computablyTranslates_rhoMin hcov).continuouslyTranslates,
    S.rhoMin_continuouslyTranslates_rhoMax hcov⟩

/-- `ρ_β^max` and `ρ_β^⊆̊` directly on `S` are continuously equivalent. -/
theorem rhoMax_continuouslyEquiv_rhoStrong (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    ContinuouslyEquiv (S.rhoMax hcov) (S.rhoStrong r hcov hstrong) :=
  (continuouslyEquiv_of_cycle (S.rhoMax_computablyTranslates_rhoStrong r hcov hstrong)
    (S.rhoStrong_computablyTranslates_rhoMin hr hcov hstrong)
    (S.rhoMin_continuouslyTranslates_rhoMax hcov)).1

/-- `ρ_β^⊆̊` directly on `S` and `ρ_β^min` are continuously equivalent. -/
theorem rhoStrong_continuouslyEquiv_rhoMin (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    ContinuouslyEquiv (S.rhoStrong r hcov hstrong) (S.rhoMin hcov) :=
  (continuouslyEquiv_of_cycle (S.rhoMax_computablyTranslates_rhoStrong r hcov hstrong)
    (S.rhoStrong_computablyTranslates_rhoMin hr hcov hstrong)
    (S.rhoMin_continuouslyTranslates_rhoMax hcov)).2.1

/-- `ρ_β^max` and `ρ_β^⊆̊` on `S.inducedBasis` are continuously equivalent. -/
theorem rhoMax_continuouslyEquiv_rhoSubStrong (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.inducedBasis.IsStrongInclusion r) (hcov : S.CoversUniv)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) :
    ContinuouslyEquiv (S.rhoMax hcov) (S.rhoSubStrong r hstrong) :=
  (continuouslyEquiv_of_cycle (S.rhoMax_computablyTranslates_rhoSubStrong r hcov hstrong)
    (S.rhoSubStrong_computablyTranslates_rhoMin hr hcov hstrong)
    (S.rhoMin_continuouslyTranslates_rhoMax hcov)).1

/-- `ρ_β^⊆̊` on `S.inducedBasis` and `ρ_β^min` are continuously equivalent. -/
theorem rhoSubStrong_continuouslyEquiv_rhoMin (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.inducedBasis.IsStrongInclusion r) (hcov : S.CoversUniv)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) :
    ContinuouslyEquiv (S.rhoSubStrong r hstrong) (S.rhoMin hcov) :=
  (continuouslyEquiv_of_cycle (S.rhoMax_computablyTranslates_rhoSubStrong r hcov hstrong)
    (S.rhoSubStrong_computablyTranslates_rhoMin hr hcov hstrong)
    (S.rhoMin_continuouslyTranslates_rhoMax hcov)).2.1

/-- `ρ_β^⊆̊` directly on `S` and `ρ_β^⊆̊` on `S.inducedBasis` are continuously equivalent. -/
theorem rhoStrong_continuouslyEquiv_rhoSubStrong (S : NumberedSubbasis X)
    {r₁ r₂ : ℕ → ℕ → Prop} (hr₁ : S.IsStrongInclusion r₁)
    (hr₂ : S.inducedBasis.IsStrongInclusion r₂) (hcov : S.CoversUniv)
    (hstrong₁ : S.HasStrongNhdsBases r₁) (hstrong₂ : S.inducedBasis.HasStrongNhdsBases r₂) :
    ContinuouslyEquiv (S.rhoStrong r₁ hcov hstrong₁) (S.rhoSubStrong r₂ hstrong₂) :=
  (S.rhoStrong_continuouslyEquiv_rhoMin hr₁ hcov hstrong₁).trans
    (S.rhoSubStrong_continuouslyEquiv_rhoMin hr₂ hcov hstrong₂).symm

/-- The final topology of `S.rhoStrong r hcov hstrong` coincides with `S.generatedTopology` when
`r` is a strong inclusion for `S`. -/
theorem finalTopology_rhoStrong (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    (S.rhoStrong r hcov hstrong).finalTopology = S.generatedTopology :=
  (S.rhoStrong_continuouslyEquiv_rhoMin hr hcov hstrong).finalTopology_eq.trans
    (S.finalTopology_rhoMin hcov)

/-- The final topology of `S.rhoSubStrong r hstrong` coincides with `S.generatedTopology` when
`r` is a strong inclusion for `S.inducedBasis`. -/
theorem finalTopology_rhoSubStrong (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.inducedBasis.IsStrongInclusion r)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) :
    (S.rhoSubStrong r hstrong).finalTopology = S.generatedTopology := by
  rw [rhoSubStrong_def, S.inducedBasis.finalTopology_rhoStrong hr S.coversUniv_inducedBasis hstrong,
    S.generatedTopology_inducedBasis_eq]

end NumberedSubbasis

/-- Sharpness of the standing strong-neighborhood-basis assumption (`NoteRPZ.tex` L348): even when
`S.CoversUniv` and `S.IsStrongInclusion r` hold, omitting `HasStrongNhdsBases` allows
`S.rhoStrongRaw r` to be empty everywhere. -/
theorem not_hasStrongNhdsBases_isStrongInclusion_empty :
    let S : NumberedSubbasis Unit := NumberedSubbasis.ofTotal (fun _ ↦ Set.univ)
    let r : ℕ → ℕ → Prop := fun _ _ ↦ False
    S.CoversUniv ∧ S.IsStrongInclusion r ∧ ¬ S.HasStrongNhdsBases r ∧
      ∀ f : ℕ → ℕ, S.rhoStrongRaw r f = ∅ := by
  let S : NumberedSubbasis Unit := NumberedSubbasis.ofTotal (fun _ ↦ Set.univ)
  let r : ℕ → ℕ → Prop := fun _ _ ↦ False
  refine ⟨S.coversUniv_iff.mpr fun _ ↦ ⟨0, by simp [S], by simp [S]⟩,
    S.isStrongInclusion_iff.mpr ⟨fun _ _ _ _ _ _ h _ ↦ False.elim h, fun _ _ _ _ h ↦ False.elim h⟩,
    fun h ↦ ?_, fun f ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · obtain ⟨A, hA⟩ := S.hasStrongNhdsBases_iff.mp h ()
    obtain ⟨_, _, hb⟩ := (S.isStrongNhdsBasis_iff.mp hA).2 0 (by simp [S]) (by simp [S])
    exact hb
  · obtain ⟨_, _, hb⟩ :=
      (S.isStrongNhdsBasis_iff.mp ((S.mem_rhoStrongRaw_iff r).mp hx)).2 0
        (by simp [S]) (by simp [S])
    exact hb

/-! ## Theorem 3.2: Schröder's Admissibility Theorem -/

namespace NumberedSubbasis

variable {X : Type*}

/-- `ρ_β^min` is sequentially continuous with respect to `S.generatedTopology`. -/
theorem isSeqContinuous_rhoMin (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    @IsSeqContinuous (ℕ → ℕ) X _ S.generatedTopology (S.rhoMin hcov).toMultifunction := by
  rw [@isSeqContinuous_iff (ℕ → ℕ) X _ S.generatedTopology]
  intro f f_inf y y_inf hf hy hy_inf
  rw [generatedTopology_def, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  intro U hU hyU
  obtain ⟨L, hL, hsub⟩ := ((S.mem_rhoMin_iff hcov).mp hy_inf).2 U hU hyU
  have hev : ∀ i : ℕ, ∀ᶠ n in Filter.atTop, f n i = f_inf i := fun i ↦
    (tendsto_pi_nhds.mp hf i).eventually (IsOpen.mem_nhds (isOpen_discrete {f_inf i}) rfl)
  have hall : ∀ᶠ n in Filter.atTop, ∀ i ∈ L, f n i = f_inf i := by
    clear hL hsub
    induction L with
    | nil => exact Filter.Eventually.of_forall fun _ _ h ↦ False.elim (List.not_mem_nil h)
    | cons a l ih =>
      filter_upwards [hev a, ih] with n ha hl i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact ha
      · exact hl i hi'
  filter_upwards [hall] with n hn
  refine hsub (Set.mem_iInter.mpr fun ⟨i, hi⟩ ↦ ?_)
  have hyn_all := ((S.mem_rhoMin_iff hcov).mp (hy n)).1 i
  exact setAt_eq_of_eq S (hn i hi) hyn_all.choose (hL i hi) ▸ hyn_all.choose_spec

private def admWitnessPred (S : NumberedSubbasis X) (φ : MultiRepresentation X)
    (p : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ hm : k.unpair.2 ∈ S.dom, ∀ q : ℕ → ℕ, q ∈ PiNat.cylinder p k.unpair.1 →
    φ q ⊆ S.setAt k.unpair.2 hm

private theorem exists_admWitnessPred_of_mem_setAt {S : NumberedSubbasis X}
    {φ : MultiRepresentation X}
    (hφ : @IsSeqContinuous (ℕ → ℕ) X _ S.generatedTopology φ.toMultifunction)
    {p : ℕ → ℕ} {x : X} (hxp : x ∈ φ p) {m : ℕ} (hm : m ∈ S.dom) (hxm : x ∈ S.setAt m hm) :
    ∃ N : ℕ, admWitnessPred S φ p (Nat.pair N m) := by
  classical
  by_contra hnot
  push Not at hnot
  have hfail : ∀ N : ℕ, ∃ q : ℕ → ℕ, ∃ y : X,
      q ∈ PiNat.cylinder p N ∧ y ∈ φ q ∧ y ∉ S.setAt m hm := fun N ↦ by
    have hN := hnot N
    dsimp only [admWitnessPred] at hN
    rw [Nat.unpair_pair] at hN
    push Not at hN
    obtain ⟨q, hqcyl, hsub⟩ := hN hm
    obtain ⟨y, hyq, hym⟩ := Set.not_subset.mp hsub
    exact ⟨q, y, hqcyl, hyq, hym⟩
  choose q y hqcyl hyq hym using hfail
  have hq_tendsto : Filter.Tendsto q Filter.atTop (nhds p) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (i + 1)] with N hN
    exact (hqcyl N i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hN)).symm
  have hy_tendsto := (@isSeqContinuous_iff (ℕ → ℕ) X _ S.generatedTopology _).mp hφ
    hq_tendsto hyq hxp
  have hopen := S.isOpen_setAt_generatedTopology hm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hy_tendsto.eventually (@IsOpen.mem_nhds X S.generatedTopology _ _ hopen hxm))
  exact hym N (hN N le_rfl)

/-- **Theorem 3.2 (Schröder's Admissibility Theorem)**: `ρ_β^min` is an admissible
multi-representation of `(X, 𝓣_S)`. -/
theorem isAdmissible_rhoMin (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    @MultiRepresentation.IsAdmissible X S.generatedTopology (S.rhoMin hcov) := by
  classical
  rw [@MultiRepresentation.isAdmissible_iff X S.generatedTopology]
  refine ⟨S.isSeqContinuous_rhoMin hcov, fun φ hφ ↦ ?_⟩
  have hex : ∀ p ∈ φ.dom, ∃ k : ℕ, admWitnessPred S φ p k := fun p hp ↦ by
    obtain ⟨x, hxp⟩ := φ.mem_dom_iff.mp hp
    obtain ⟨m, hm, hxm⟩ := S.coversUniv_iff.mp hcov x
    obtain ⟨N, hN⟩ := exists_admWitnessPred_of_mem_setAt hφ hxp hm hxm
    exact ⟨Nat.pair N m, hN⟩
  let G : (ℕ → ℕ) → (ℕ → ℕ) := fun p k ↦
    if hp : ∃ j : ℕ, admWitnessPred S φ p j then
      if admWitnessPred S φ p k then k.unpair.2 else (Nat.find hp).unpair.2
    else 0
  have hpred_cyl : ∀ (p p' : ℕ → ℕ) (j : ℕ),
      p' ∈ PiNat.cylinder p j.unpair.1 →
        (admWitnessPred S φ p' j ↔ admWitnessPred S φ p j) := fun p p' j hp' ↦ by
    have hcyl_eq : PiNat.cylinder p' j.unpair.1 = PiNat.cylinder p j.unpair.1 :=
      PiNat.mem_cylinder_iff_eq.mp hp'
    simp only [admWitnessPred, hcyl_eq]
  have hG_cont : ContinuousOn G φ.dom := by
    refine continuousOn_of_locally_cylinder fun p hp k ↦ ?_
    have hex_p := hex p hp
    let j₀ := Nat.find hex_p
    let B := (Finset.range (j₀ + 1)).sup (fun j ↦ j.unpair.1)
    refine ⟨max k.unpair.1 B, fun p' hp' hcyl ↦ ?_⟩
    have hex_p' := hex p' hp'
    have hcyl_k : p' ∈ PiNat.cylinder p k.unpair.1 :=
      PiNat.cylinder_anti p (le_max_left _ _) hcyl
    have hcyl_le : ∀ j ≤ j₀, p' ∈ PiNat.cylinder p j.unpair.1 := fun j hj ↦ by
      have hjB : j.unpair.1 ≤ B :=
        Finset.le_sup (f := fun j ↦ j.unpair.1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact PiNat.cylinder_anti p (le_trans hjB (le_max_right _ _)) hcyl
    have hfind_eq : Nat.find hex_p' = j₀ := by
      refine le_antisymm ?_ ?_
      · exact Nat.find_min' hex_p'
          ((hpred_cyl p p' j₀ (hcyl_le j₀ le_rfl)).mpr (Nat.find_spec hex_p))
      · by_contra hlt
        have hlt' : Nat.find hex_p' < j₀ := Nat.lt_of_not_le hlt
        exact Nat.find_min hex_p hlt'
          ((hpred_cyl p p' _ (hcyl_le _ hlt'.le)).mp (Nat.find_spec hex_p'))
    dsimp only [G]
    by_cases hp'j : ∃ j : ℕ, admWitnessPred S φ p' j
    · by_cases hpj : ∃ j : ℕ, admWitnessPred S φ p j
      · simp only [hp'j, hpj, ↓reduceDIte]
        by_cases hk : admWitnessPred S φ p k
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hpred_cyl p p' k hcyl_k).mpr hk) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hpred_cyl p p' k hcyl_k).mp h) hk),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
          exact congrArg (fun j ↦ j.unpair.2) hfind_eq
      · exact absurd hex_p hpj
    · exact absurd hex_p' hp'j
  refine continuouslyTranslates_iff_continuousOn.mpr ⟨G, hG_cont, fun p hp x hxp ↦ ?_⟩
  have hex_p := hex p hp
  rw [mem_rhoMin_iff]
  refine ⟨fun k ↦ ?_, fun U hU hxU ↦ ?_⟩
  · by_cases hk : admWitnessPred S φ p k
    · have hG_eq : G p k = k.unpair.2 := by
        dsimp only [G]
        simp only [hex_p, ↓reduceDIte, hk, ↓reduceIte]
      obtain ⟨hm, hsub⟩ := hk
      refine ⟨hG_eq.symm ▸ hm, ?_⟩
      rw [setAt_eq_of_eq S hG_eq (hG_eq.symm ▸ hm) hm]
      exact hsub p (PiNat.self_mem_cylinder p _) hxp
    · have hG_eq : G p k = (Nat.find hex_p).unpair.2 := by
        dsimp only [G]
        simp only [hex_p, ↓reduceDIte, hk, ↓reduceIte]
      obtain ⟨hm, hsub⟩ := Nat.find_spec hex_p
      refine ⟨hG_eq.symm ▸ hm, ?_⟩
      rw [setAt_eq_of_eq S hG_eq (hG_eq.symm ▸ hm) hm]
      exact hsub p (PiNat.self_mem_cylinder p _) hxp
  · obtain ⟨m, hm, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
    obtain ⟨N, hN⟩ := exists_admWitnessPred_of_mem_setAt hφ hxp hm hxU
    let k₀ := Nat.pair N m
    have hGk₀ : G p k₀ = m := by
      dsimp only [G]
      simp only [hex_p, ↓reduceDIte]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hN h)]
      simp [k₀]
    have hmk₀ : G p k₀ ∈ S.dom := hGk₀.symm ▸ hm
    refine ⟨[k₀], fun i hi ↦ List.mem_singleton.mp hi ▸ hmk₀, fun y hy ↦ ?_⟩
    have hy₀ := Set.mem_iInter.mp hy ⟨k₀, List.mem_singleton_self k₀⟩
    rwa [setAt_eq_of_eq S hGk₀ _ hm] at hy₀

/-- `ρ_β^max` is an admissible multi-representation of `(X, 𝓣_S)`. -/
theorem isAdmissible_rhoMax (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    @MultiRepresentation.IsAdmissible X S.generatedTopology (S.rhoMax hcov) :=
  (@ContinuouslyEquiv.isAdmissible_iff X S.generatedTopology _ _
    (S.rhoMax_continuouslyEquiv_rhoMin hcov)).mpr (S.isAdmissible_rhoMin hcov)

/-- `ρ_β^⊆̊` directly on `S` is an admissible multi-representation of `(X, 𝓣_S)` whenever `r` is a
strong inclusion for `S`. -/
theorem isAdmissible_rhoStrong (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    @MultiRepresentation.IsAdmissible X S.generatedTopology (S.rhoStrong r hcov hstrong) :=
  (@ContinuouslyEquiv.isAdmissible_iff X S.generatedTopology _ _
    (S.rhoStrong_continuouslyEquiv_rhoMin hr hcov hstrong)).mpr (S.isAdmissible_rhoMin hcov)

/-- `ρ_β^⊆̊` on `S.inducedBasis` is an admissible multi-representation of `(X, 𝓣_S)` whenever `r`
is a strong inclusion for `S.inducedBasis` (without requiring `S.CoversUniv`). -/
theorem isAdmissible_rhoSubStrong (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.inducedBasis.IsStrongInclusion r)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) :
    @MultiRepresentation.IsAdmissible X S.generatedTopology (S.rhoSubStrong r hstrong) := by
  rw [← S.generatedTopology_inducedBasis_eq, rhoSubStrong_def]
  exact S.inducedBasis.isAdmissible_rhoStrong hr S.coversUniv_inducedBasis hstrong

end NumberedSubbasis

/-! ## Lemma 3.3 and Erratum 1: Kolmogorov quotient and inseparability saturation -/

/-- Quotient representation `ρ̃` of the Kolmogorov quotient `@SeparationQuotient X ρ.finalTopology`
induced by a multi-representation `ρ` of `X`. -/
def MultiRepresentation.quotientRep {X : Type*} (ρ : MultiRepresentation X) :
    MultiRepresentation (@SeparationQuotient X ρ.finalTopology) where
  toMultifunction := ⟨fun f ↦ (@SeparationQuotient.mk X ρ.finalTopology) '' ρ f⟩
  surjective q := by
    let _ : TopologicalSpace X := ρ.finalTopology
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    obtain ⟨f, hxf⟩ := ρ.exists_mem x
    exact ⟨f, x, hxf, rfl⟩

theorem MultiRepresentation.quotientRep_def {X : Type*} (ρ : MultiRepresentation X) :
    ρ.quotientRep =
      ⟨⟨fun f ↦ (@SeparationQuotient.mk X ρ.finalTopology) '' ρ f⟩, fun q ↦ by
        let _ : TopologicalSpace X := ρ.finalTopology
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
        obtain ⟨f, hxf⟩ := ρ.exists_mem x
        exact ⟨f, x, hxf, rfl⟩⟩ :=
  MultiRepresentation.ext fun _ _ ↦ Iff.rfl

@[simp]
theorem MultiRepresentation.quotientRep_apply {X : Type*} (ρ : MultiRepresentation X)
    (f : ℕ → ℕ) :
    ρ.quotientRep f = (@SeparationQuotient.mk X ρ.finalTopology) '' ρ f := by rfl

@[grind =]
theorem MultiRepresentation.mem_quotientRep_iff {X : Type*} (ρ : MultiRepresentation X)
    {f : ℕ → ℕ} {q : @SeparationQuotient X ρ.finalTopology} :
    q ∈ ρ.quotientRep f ↔ ∃ x ∈ ρ f, @SeparationQuotient.mk X ρ.finalTopology x = q := Iff.rfl

theorem MultiRepresentation.mk_mem_quotientRep_iff {X : Type*} (ρ : MultiRepresentation X)
    {f : ℕ → ℕ} {x : X} :
    @SeparationQuotient.mk X ρ.finalTopology x ∈ ρ.quotientRep f ↔
      ∃ y ∈ ρ f, @Inseparable X ρ.finalTopology y x := by
  let _ : TopologicalSpace X := ρ.finalTopology
  simp only [mem_quotientRep_iff, SeparationQuotient.mk_eq_mk]

@[simp, grind =]
theorem MultiRepresentation.dom_quotientRep {X : Type*} (ρ : MultiRepresentation X) :
    ρ.quotientRep.dom = ρ.dom := by
  ext f
  simp only [mem_dom_iff, quotientRep_apply, Set.image_nonempty]

/-- Unconditional forward direction of Lemma 3.3: if `ρ` is admissible with respect to its final
topology, then `ρ.quotientRep` is admissible on the Kolmogorov quotient. -/
theorem MultiRepresentation.IsAdmissible.quotientRep {X : Type*} {ρ : MultiRepresentation X}
    (hadm : @MultiRepresentation.IsAdmissible X ρ.finalTopology ρ) :
    @MultiRepresentation.IsAdmissible (@SeparationQuotient X ρ.finalTopology) _ ρ.quotientRep := by
  let _ : TopologicalSpace X := ρ.finalTopology
  rw [MultiRepresentation.isAdmissible_iff] at hadm ⊢
  refine ⟨?_, fun ψ hψ ↦ ?_⟩
  · rw [isSeqContinuous_iff]
    intro f f_inf q q_inf hf hq hq_inf
    choose y hy hyq using hq
    obtain ⟨y_inf, hy_inf, hyq_inf⟩ := hq_inf
    have htend := (isSeqContinuous_iff.mp hadm.1) hf hy hy_inf
    rw [← hyq_inf]
    exact ((SeparationQuotient.continuous_mk.tendsto y_inf).comp htend).congr fun n ↦ hyq n
  · let φ : MultiRepresentation X :=
      { toMultifunction := ⟨fun f ↦ (SeparationQuotient.mk : X → SeparationQuotient X) ⁻¹' ψ f⟩
        surjective := fun x ↦ by
          obtain ⟨f, hf⟩ := ψ.exists_mem (SeparationQuotient.mk x)
          exact ⟨f, hf⟩ }
    have hφ_seq : IsSeqContinuous φ.toMultifunction := by
      rw [isSeqContinuous_iff]
      intro f f_inf y y_inf hf hy hy_inf
      exact SeparationQuotient.isInducing_mk.tendsto_nhds_iff.mpr
        ((isSeqContinuous_iff.mp hψ) hf hy hy_inf)
    obtain ⟨G, hG_cont, hsub⟩ := continuouslyTranslates_iff_continuousOn.mp (hadm.2 φ hφ_seq)
    have hdom : φ.dom = ψ.dom := by
      ext f
      simp only [MultiRepresentation.mem_dom_iff, Set.Nonempty, φ, Set.mem_preimage]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨SeparationQuotient.mk x, hx⟩, fun ⟨q, hq⟩ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
      exact ⟨x, hq⟩
    refine continuouslyTranslates_iff_continuousOn.mpr
      ⟨G, hdom ▸ hG_cont, fun f hf q hq ↦ ?_⟩
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    exact ⟨x, hsub f (hdom ▸ hf) hq, rfl⟩

/-- A multi-representation `ρ` is saturated under `finalTopology`-inseparability if every fiber
`ρ f` is closed under `@Inseparable X ρ.finalTopology`. -/
def IsInseparableSaturated {X : Type*} (ρ : MultiRepresentation X) : Prop :=
  ∀ ⦃f : ℕ → ℕ⦄ ⦃y z : X⦄, @Inseparable X ρ.finalTopology y z → z ∈ ρ f → y ∈ ρ f

theorem isInseparableSaturated_def {X : Type*} (ρ : MultiRepresentation X) :
    IsInseparableSaturated ρ =
      ∀ ⦃f : ℕ → ℕ⦄ ⦃y z : X⦄, @Inseparable X ρ.finalTopology y z → z ∈ ρ f → y ∈ ρ f := by rfl

@[grind =]
theorem isInseparableSaturated_iff {X : Type*} {ρ : MultiRepresentation X} :
    IsInseparableSaturated ρ ↔
      ∀ ⦃f : ℕ → ℕ⦄ ⦃y z : X⦄, @Inseparable X ρ.finalTopology y z → z ∈ ρ f → y ∈ ρ f := Iff.rfl

/-- Positive non-vacuity witness: `S.rhoMax hcov` is always `IsInseparableSaturated`. -/
theorem NumberedSubbasis.isInseparableSaturated_rhoMax {X : Type*} (S : NumberedSubbasis X)
    (hcov : S.CoversUniv) :
    IsInseparableSaturated (S.rhoMax hcov) := by
  rw [isInseparableSaturated_iff]
  intro f y z hyz hz
  rw [S.finalTopology_rhoMax hcov] at hyz
  rw [S.mem_rhoMax_iff hcov] at hz ⊢
  rw [hz]
  ext n
  refine ⟨fun ⟨hn, hyn⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hzn⟩ ↦ ⟨hn, ?_⟩⟩
  · exact ((@inseparable_iff_forall_isOpen X S.generatedTopology y z).mp hyz _
      (S.isOpen_setAt_generatedTopology hn)).mpr hyn
  · exact ((@inseparable_iff_forall_isOpen X S.generatedTopology y z).mp hyz _
      (S.isOpen_setAt_generatedTopology hn)).mp hzn

/-- **Sharp equivalence for Lemma 3.3 (Erratum 1)**: when `ρ` is `IsInseparableSaturated`,
admissibility of `ρ.quotientRep` on the Kolmogorov quotient is equivalent to admissibility of `ρ`.
-/
theorem isAdmissible_quotientRep_iff_of_isInseparableSaturated {X : Type*}
    {ρ : MultiRepresentation X} (hsat : IsInseparableSaturated ρ) :
    @MultiRepresentation.IsAdmissible (@SeparationQuotient X ρ.finalTopology) _ ρ.quotientRep ↔
      @MultiRepresentation.IsAdmissible X ρ.finalTopology ρ := by
  refine ⟨fun hq_adm ↦ ?_, MultiRepresentation.IsAdmissible.quotientRep⟩
  let _ : TopologicalSpace X := ρ.finalTopology
  rw [MultiRepresentation.isAdmissible_iff] at hq_adm ⊢
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · rw [isSeqContinuous_iff]
    intro f f_inf y y_inf hf hy hy_inf
    have htend := (isSeqContinuous_iff.mp hq_adm.1) hf
      (fun n ↦ ⟨y n, hy n, rfl⟩) ⟨y_inf, hy_inf, rfl⟩
    exact SeparationQuotient.isInducing_mk.tendsto_nhds_iff.mpr htend
  · let ψ : MultiRepresentation (SeparationQuotient X) :=
      { toMultifunction := ⟨fun f ↦ (SeparationQuotient.mk : X → SeparationQuotient X) '' φ f⟩
        surjective := fun q ↦ by
          obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
          obtain ⟨f, hxf⟩ := φ.exists_mem x
          exact ⟨f, x, hxf, rfl⟩ }
    have hψ_seq : IsSeqContinuous ψ.toMultifunction := by
      rw [isSeqContinuous_iff]
      intro f f_inf q q_inf hf hq hq_inf
      choose y hy hyq using hq
      obtain ⟨y_inf, hy_inf, hyq_inf⟩ := hq_inf
      rw [← hyq_inf]
      exact ((SeparationQuotient.continuous_mk.tendsto y_inf).comp
        ((isSeqContinuous_iff.mp hφ) hf hy hy_inf)).congr fun n ↦ hyq n
    obtain ⟨G, hG_cont, hsub⟩ := continuouslyTranslates_iff_continuousOn.mp (hq_adm.2 ψ hψ_seq)
    have hdom : ψ.dom = φ.dom := by
      ext f
      simp only [MultiRepresentation.mem_dom_iff, ψ, Set.image_nonempty]
    refine continuouslyTranslates_iff_continuousOn.mpr
      ⟨G, hdom ▸ hG_cont, fun f hf y hyf ↦ ?_⟩
    obtain ⟨z, hzG, hzy⟩ := hsub f (hdom ▸ hf) ⟨y, hyf, rfl⟩
    exact (isInseparableSaturated_iff.mp hsat) (SeparationQuotient.mk_eq_mk.mp hzy).symm hzG

/-- Counterexample multi-representation on `Bool` separating eventually-zero streams from their
complement (`Erratum 1`). -/
noncomputable def boolCounterexampleRep : MultiRepresentation Bool where
  toMultifunction :=
    ⟨fun f ↦ by classical exact if ∃ N : ℕ, ∀ n ≥ N, f n = 0 then {false} else {true}⟩
  surjective b := by
    classical
    cases b
    · refine ⟨fun _ ↦ 0, ?_⟩
      change false ∈ if ∃ N : ℕ, ∀ n ≥ N, (0 : ℕ) = 0 then ({false} : Set Bool) else {true}
      have h0 : ∃ N : ℕ, ∀ n ≥ N, (0 : ℕ) = 0 := ⟨0, fun _ _ ↦ rfl⟩
      exact (ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn).symm ▸ Set.mem_singleton false
    · refine ⟨fun _ ↦ 1, ?_⟩
      change true ∈ if ∃ N : ℕ, ∀ n ≥ N, (1 : ℕ) = 0 then ({false} : Set Bool) else {true}
      have h1 : ¬ ∃ N : ℕ, ∀ n ≥ N, (1 : ℕ) = 0 :=
        fun ⟨N, hN⟩ ↦ absurd (hN N le_rfl) Nat.one_ne_zero
      exact (ite_eq_right_iff.mpr fun hy ↦ absurd hy h1).symm ▸ Set.mem_singleton true

theorem boolCounterexampleRep_def :
    boolCounterexampleRep =
      ⟨⟨fun f ↦ by classical exact if ∃ N : ℕ, ∀ n ≥ N, f n = 0 then {false} else {true}⟩,
        fun b ↦ by
          classical
          cases b
          · refine ⟨fun _ ↦ 0, ?_⟩
            change false ∈ if ∃ N : ℕ, ∀ n ≥ N, (0 : ℕ) = 0 then ({false} : Set Bool) else {true}
            have h0 : ∃ N : ℕ, ∀ n ≥ N, (0 : ℕ) = 0 := ⟨0, fun _ _ ↦ rfl⟩
            exact (ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn).symm ▸ Set.mem_singleton false
          · refine ⟨fun _ ↦ 1, ?_⟩
            change true ∈ if ∃ N : ℕ, ∀ n ≥ N, (1 : ℕ) = 0 then ({false} : Set Bool) else {true}
            have h1 : ¬ ∃ N : ℕ, ∀ n ≥ N, (1 : ℕ) = 0 :=
              fun ⟨N, hN⟩ ↦ absurd (hN N le_rfl) Nat.one_ne_zero
            exact (ite_eq_right_iff.mpr fun hy ↦ absurd hy h1).symm ▸ Set.mem_singleton true⟩ :=
  MultiRepresentation.ext fun _ _ ↦ Iff.rfl

@[simp]
theorem boolCounterexampleRep_apply (f : ℕ → ℕ) :
    boolCounterexampleRep f =
      by classical exact if ∃ N : ℕ, ∀ n ≥ N, f n = 0 then {false} else {true} := by rfl

@[simp, grind =]
theorem dom_boolCounterexampleRep : boolCounterexampleRep.dom = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun f ↦ ?_
  rw [MultiRepresentation.mem_dom_iff, boolCounterexampleRep_apply]
  split_ifs <;> simp

/-- The final topology of `boolCounterexampleRep` is the indiscrete topology `⊤` on `Bool`. -/
theorem finalTopology_boolCounterexampleRep : boolCounterexampleRep.finalTopology = ⊤ := by
  classical
  refine TopologicalSpace.ext_iff.mpr fun A ↦ ?_
  rw [@TopologicalSpace.isOpen_top_iff Bool A]
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨b, hbA⟩
    · exact Or.inl rfl
    · right
      obtain ⟨f₀, hbf₀⟩ := boolCounterexampleRep.exists_mem b
      obtain ⟨V, hV, hV_eq⟩ :=
        isOpen_induced_iff.mp ((boolCounterexampleRep.isOpen_finalTopology_iff A).mp hA).2
      have hf₀V : f₀ ∈ V := by
        have hmem : (⟨f₀, boolCounterexampleRep.mem_dom_iff.mpr ⟨b, hbf₀⟩⟩ :
            boolCounterexampleRep.dom) ∈ Subtype.val ⁻¹' V := by
          rw [hV_eq]; exact boolCounterexampleRep.mem_preimage_iff.mpr ⟨b, hbf₀, hbA⟩
        exact hmem
      obtain ⟨_, ⟨g₀, N, rfl⟩, hfg₀, hcylV⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ ↦ ℕ)).exists_subset_of_mem_open hf₀V hV
      rw [← PiNat.mem_cylinder_iff_eq.mp hfg₀] at hcylV
      have hconst : ∀ c : ℕ,
          ∃ y ∈ boolCounterexampleRep (fun n ↦ if n < N then f₀ n else c), y ∈ A := fun c ↦ by
        let g : ℕ → ℕ := fun n ↦ if n < N then f₀ n else c
        have hgV : (⟨g, by simp⟩ : boolCounterexampleRep.dom) ∈ Subtype.val ⁻¹' V :=
          hcylV fun i hi ↦ by simp [g, hi]
        rw [hV_eq] at hgV
        exact boolCounterexampleRep.mem_preimage_iff.mp hgV
      have hfalse : false ∈ A := by
        obtain ⟨y, hyg, hyA⟩ := hconst 0
        rw [boolCounterexampleRep_apply] at hyg
        have h0 : ∃ M : ℕ, ∀ n ≥ M, (if n < N then f₀ n else 0) = 0 :=
          ⟨N, fun n hn ↦ by simp [not_lt.mpr hn]⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), Set.mem_singleton_iff] at hyg
        rwa [← hyg]
      have htrue : true ∈ A := by
        obtain ⟨y, hyg, hyA⟩ := hconst 1
        rw [boolCounterexampleRep_apply] at hyg
        have h1 : ¬ ∃ M : ℕ, ∀ n ≥ M, (if n < N then f₀ n else 1) = 0 := by
          rintro ⟨M, hM⟩
          have hbad := hM (max N M) (le_max_right N M)
          simp [not_lt.mpr (le_max_left N M)] at hbad
        rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h1), Set.mem_singleton_iff] at hyg
        rwa [← hyg]
      exact Set.eq_univ_of_forall fun c ↦ by cases c <;> assumption
  · rintro (rfl | rfl)
    · exact @isOpen_empty Bool boolCounterexampleRep.finalTopology
    · exact @isOpen_univ Bool boolCounterexampleRep.finalTopology

/-- `boolCounterexampleRep.quotientRep` is admissible on `SeparationQuotient Bool`. -/
theorem isAdmissible_boolCounterexampleRep_quotientRep :
    @MultiRepresentation.IsAdmissible (@SeparationQuotient Bool boolCounterexampleRep.finalTopology)
      _ boolCounterexampleRep.quotientRep := by
  let _ : TopologicalSpace Bool := boolCounterexampleRep.finalTopology
  have hind : IndiscreteTopology Bool := ⟨finalTopology_boolCounterexampleRep⟩
  have hsub : Subsingleton (SeparationQuotient Bool) := SeparationQuotient.subsingleton_iff.mpr hind
  rw [MultiRepresentation.isAdmissible_iff, isSeqContinuous_iff]
  refine ⟨fun f f_inf q q_inf _ _ _ ↦ ?_, fun φ _ ↦ ?_⟩
  · exact tendsto_const_nhds.congr fun n ↦ Subsingleton.elim q_inf (q n)
  · obtain ⟨g₀, hg₀⟩ := boolCounterexampleRep.quotientRep.exists_mem (SeparationQuotient.mk false)
    refine continuouslyTranslates_iff_continuousOn.mpr
      ⟨fun _ ↦ g₀, continuous_const.continuousOn, fun f _ q _ ↦ ?_⟩
    exact Subsingleton.elim (SeparationQuotient.mk false) q ▸ hg₀

/-- `boolCounterexampleRep` itself is NOT admissible with respect to its final topology. -/
theorem not_isAdmissible_boolCounterexampleRep :
    ¬ @MultiRepresentation.IsAdmissible Bool boolCounterexampleRep.finalTopology
      boolCounterexampleRep := by
  classical
  intro hadm
  rw [@MultiRepresentation.isAdmissible_iff Bool boolCounterexampleRep.finalTopology] at hadm
  let φ₀ : MultiRepresentation Bool :=
    { toMultifunction := ⟨fun _ ↦ Set.univ⟩
      surjective := fun _ ↦ ⟨fun _ ↦ 0, Set.mem_univ _⟩ }
  have hφ₀_seq :
      @IsSeqContinuous (ℕ → ℕ) Bool _ boolCounterexampleRep.finalTopology φ₀.toMultifunction := by
    rw [@isSeqContinuous_iff (ℕ → ℕ) Bool _ boolCounterexampleRep.finalTopology]
    intro _ _ y y_inf _ _ _
    have hnhds : @nhds Bool boolCounterexampleRep.finalTopology y_inf = ⊤ := by
      rw [finalTopology_boolCounterexampleRep, nhds_top]
    rw [Filter.Tendsto, hnhds]
    exact le_top
  obtain ⟨G, _, hsub⟩ := continuouslyTranslates_iff_continuousOn.mp (hadm.2 φ₀ hφ₀_seq)
  have h0_dom : (fun _ : ℕ ↦ 0) ∈ φ₀.dom := φ₀.mem_dom_iff.mpr ⟨false, Set.mem_univ _⟩
  have hsub0 := hsub (fun _ ↦ 0) h0_dom
  have hfalse : false ∈ boolCounterexampleRep (G (fun _ ↦ 0)) := hsub0 (Set.mem_univ false)
  have htrue : true ∈ boolCounterexampleRep (G (fun _ ↦ 0)) := hsub0 (Set.mem_univ true)
  rw [boolCounterexampleRep_apply] at hfalse htrue
  by_cases h0 : ∃ N : ℕ, ∀ n ≥ N, G (fun _ ↦ 0) n = 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)] at htrue; simp at htrue
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h0)] at hfalse; simp at hfalse

/-- **Erratum 1 (Public Disproof)**: Admissibility of the Kolmogorov quotient representation
`ρ.quotientRep` does NOT in general imply admissibility of `ρ`. -/
theorem not_isAdmissible_of_quotientRep_isAdmissible :
    ∃ (X : Type) (ρ : MultiRepresentation X),
      @MultiRepresentation.IsAdmissible (@SeparationQuotient X ρ.finalTopology) _ ρ.quotientRep ∧
        ¬ @MultiRepresentation.IsAdmissible X ρ.finalTopology ρ :=
  ⟨Bool, boolCounterexampleRep, isAdmissible_boolCounterexampleRep_quotientRep,
    not_isAdmissible_boolCounterexampleRep⟩

/-- Literal universal negation of the converse direction of `NoteRPZ.tex` Lemma 3.3. -/
theorem not_forall_isAdmissible_quotientRep_imp_isAdmissible :
    ¬ ∀ (X : Type) (ρ : MultiRepresentation X),
      @MultiRepresentation.IsAdmissible (@SeparationQuotient X ρ.finalTopology) _ ρ.quotientRep →
        @MultiRepresentation.IsAdmissible X ρ.finalTopology ρ :=
  fun h ↦ not_isAdmissible_boolCounterexampleRep
    (h Bool boolCounterexampleRep isAdmissible_boolCounterexampleRep_quotientRep)

/-! ## Section 4.1: Subspace restrictions of subbasis multi-representations -/

/-- Precomposing a multi-computable partial map with a computable translation yields a
multi-computable partial map. -/
theorem ComputablyTranslates.isMultiComputable_comp {X Y : Type*}
    {ρ₁ ρ₂ : MultiRepresentation X} {ρ₃ : MultiRepresentation Y}
    {H : X →. Y} (h₁₂ : ComputablyTranslates ρ₁ ρ₂) (hH : IsMultiComputable ρ₂ ρ₃ H) :
    IsMultiComputable ρ₁ ρ₃ H := by
  rw [computablyTranslates_iff] at h₁₂
  have h := hH.comp h₁₂
  rwa [PFun.comp_id] at h

/-- **Proposition 4.1 (identity realizer)**: For any subset `A ⊆ X` and multi-representation `ρ` of
`X`, `PFun.id (ℕ → ℕ)` on Baire space is a `(ρ.restrict A, ρ)`-realizer of `Subtype.val : A →. X`.
-/
theorem subtypeVal_isMultiRealizer_id_restrict {X : Type*} (ρ : MultiRepresentation X)
    (A : Set X) :
    IsMultiRealizer (ρ.restrict A) ρ ((Subtype.val : A → X) : A →. X) (PFun.id (ℕ → ℕ)) := by
  rw [isMultiRealizer_iff]
  intro f a x ha hx
  rw [PFun.coe_val, Part.mem_some_iff] at hx
  rw [MultiRepresentation.mem_restrict_iff] at ha
  exact hx ▸ ⟨f, Part.mem_some f, ha⟩

/-- **Proposition 4.1**: For any subset `A ⊆ X` and multi-representation `ρ` of `X`, the subtype
inclusion `Subtype.val : A →. X` is `(ρ.restrict A, ρ)`-computable, realized by `PFun.id (ℕ → ℕ)`.
-/
theorem subtypeVal_isMultiComputable_restrict {X : Type*} (ρ : MultiRepresentation X) (A : Set X) :
    IsMultiComputable (ρ.restrict A) ρ ((Subtype.val : A → X) : A →. X) :=
  isMultiComputable_iff.mpr
    ⟨PFun.id (ℕ → ℕ), IsType2Computable.id, subtypeVal_isMultiRealizer_id_restrict ρ A⟩

namespace NumberedSubbasis

variable {X : Type*}

/-- **Proposition 4.2 (`rhoMax`)**: Restricting `S` to `A` commutes with `rhoMax`. -/
theorem restrict_rhoMax_computablyEquiv (S : NumberedSubbasis X) (hcov : S.CoversUniv)
    (A : Set X) :
    ComputablyEquiv ((S.restrict A).rhoMax (hcov.restrict A)) ((S.rhoMax hcov).restrict A) := by
  have heq : (S.restrict A).rhoMax (hcov.restrict A) = (S.rhoMax hcov).restrict A := by
    refine MultiRepresentation.ext fun f a ↦ ?_
    rw [MultiRepresentation.mem_restrict_iff, mem_rhoMax_iff, mem_rhoMax_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · rw [h]
      ext n
      simp only [Set.mem_ofPred_eq, S.dom_restrict A, S.setAt_restrict A, Set.mem_preimage]
  exact heq ▸ ComputablyEquiv.refl _

/-- **Proposition 4.2 (`rhoStrong`)**: Restricting `S` to `A` commutes with `rhoStrong`. -/
theorem restrict_rhoStrong_computablyEquiv (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) (A : Set X) :
    ComputablyEquiv
      ((S.restrict A).rhoStrong r (hcov.restrict A) (hstrong.restrict A))
      ((S.rhoStrong r hcov hstrong).restrict A) := by
  have heq : (S.restrict A).rhoStrong r (hcov.restrict A) (hstrong.restrict A) =
      (S.rhoStrong r hcov hstrong).restrict A := by
    refine MultiRepresentation.ext fun f a ↦ ?_
    rw [MultiRepresentation.mem_restrict_iff, mem_rhoStrong_iff, mem_rhoStrong_iff,
      isStrongNhdsBasis_iff, isStrongNhdsBasis_iff]
    simp only [S.dom_restrict A, S.setAt_restrict A, Set.mem_preimage]
  exact heq ▸ ComputablyEquiv.refl _

/-- **Proposition 4.2 (`rhoSubStrong` on induced strong inclusion)**: Restricting `S` to `A`
commutes with `rhoSubStrong`. -/
theorem restrict_rhoSubStrong_computablyEquiv (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hstrong : S.HasStrongNhdsBases r) (A : Set X) :
    ComputablyEquiv
      ((S.restrict A).rhoSubStrong ((S.restrict A).inducedStrongInclusion r)
        (hstrong.restrict A).inducedStrongInclusion)
      ((S.rhoSubStrong (S.inducedStrongInclusion r)
        hstrong.inducedStrongInclusion).restrict A) := by
  have heq :
      (S.restrict A).rhoSubStrong ((S.restrict A).inducedStrongInclusion r)
          (hstrong.restrict A).inducedStrongInclusion =
        (S.rhoSubStrong (S.inducedStrongInclusion r)
          hstrong.inducedStrongInclusion).restrict A := by
    refine MultiRepresentation.ext fun f a ↦ ?_
    rw [MultiRepresentation.mem_restrict_iff, mem_rhoSubStrong_iff, mem_rhoSubStrong_iff,
      S.inducedBasis_restrict A, isStrongNhdsBasis_iff, isStrongNhdsBasis_iff,
      inducedStrongInclusion_def, inducedStrongInclusion_def]
    simp only [S.inducedBasis.dom_restrict A, S.inducedBasis.setAt_restrict A, Set.mem_preimage]
  exact heq ▸ ComputablyEquiv.refl _

/-- **Proposition 4.2 (`rhoSubStrong` on arbitrary induced-basis strong inclusion)**: Restricting
`S` to `A` commutes with `rhoSubStrong` for any relation `r'` on `S.inducedBasis`. -/
theorem restrict_rhoSubStrong_basis_computablyEquiv (S : NumberedSubbasis X) (r' : ℕ → ℕ → Prop)
    (hstrong' : S.inducedBasis.HasStrongNhdsBases r') (A : Set X) :
    ComputablyEquiv
      ((S.restrict A).rhoSubStrong r' (S.inducedBasis_restrict A ▸ hstrong'.restrict A))
      ((S.rhoSubStrong r' hstrong').restrict A) := by
  have heq :
      (S.restrict A).rhoSubStrong r' (S.inducedBasis_restrict A ▸ hstrong'.restrict A) =
        (S.rhoSubStrong r' hstrong').restrict A := by
    refine MultiRepresentation.ext fun f a ↦ ?_
    rw [rhoSubStrong_def, rhoSubStrong_def, MultiRepresentation.mem_restrict_iff,
      mem_rhoStrong_iff, mem_rhoStrong_iff, S.inducedBasis_restrict A,
      isStrongNhdsBasis_iff, isStrongNhdsBasis_iff]
    simp only [S.inducedBasis.dom_restrict A, S.inducedBasis.setAt_restrict A, Set.mem_preimage]
  exact heq ▸ ComputablyEquiv.refl _

/-- **Corollary 4.3 (`rhoMax`)**: The subtype inclusion `Subtype.val : A →. X` is multi-computable
with respect to `(S.restrict A).rhoMax` and `S.rhoMax`. -/
theorem subtypeVal_isMultiComputable_rhoMax (S : NumberedSubbasis X) (hcov : S.CoversUniv)
    (A : Set X) :
    IsMultiComputable ((S.restrict A).rhoMax (hcov.restrict A)) (S.rhoMax hcov)
      ((Subtype.val : A → X) : A →. X) :=
  (computablyEquiv_iff.mp (S.restrict_rhoMax_computablyEquiv hcov A)).1.isMultiComputable_comp
    (subtypeVal_isMultiComputable_restrict (S.rhoMax hcov) A)

/-- **Corollary 4.3 (`rhoStrong`)**: The subtype inclusion `Subtype.val : A →. X` is
multi-computable with respect to `(S.restrict A).rhoStrong` and `S.rhoStrong`. -/
theorem subtypeVal_isMultiComputable_rhoStrong (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) (A : Set X) :
    IsMultiComputable
      ((S.restrict A).rhoStrong r (hcov.restrict A) (hstrong.restrict A))
      (S.rhoStrong r hcov hstrong) ((Subtype.val : A → X) : A →. X) :=
  (computablyEquiv_iff.mp
    (S.restrict_rhoStrong_computablyEquiv r hcov hstrong A)).1.isMultiComputable_comp
    (subtypeVal_isMultiComputable_restrict (S.rhoStrong r hcov hstrong) A)

/-- **Corollary 4.3 (`rhoSubStrong`)**: The subtype inclusion `Subtype.val : A →. X` is
multi-computable with respect to `(S.restrict A).rhoSubStrong` and `S.rhoSubStrong`. -/
theorem subtypeVal_isMultiComputable_rhoSubStrong (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hstrong : S.HasStrongNhdsBases r) (A : Set X) :
    IsMultiComputable
      ((S.restrict A).rhoSubStrong ((S.restrict A).inducedStrongInclusion r)
        (hstrong.restrict A).inducedStrongInclusion)
      (S.rhoSubStrong (S.inducedStrongInclusion r) hstrong.inducedStrongInclusion)
      ((Subtype.val : A → X) : A →. X) :=
  (computablyEquiv_iff.mp
    (S.restrict_rhoSubStrong_computablyEquiv r hstrong A)).1.isMultiComputable_comp
    (subtypeVal_isMultiComputable_restrict
      (S.rhoSubStrong (S.inducedStrongInclusion r) hstrong.inducedStrongInclusion) A)

end NumberedSubbasis

end Papers.arxiv_2311_15861
