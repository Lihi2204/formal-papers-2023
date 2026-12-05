module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann-Kathrin Elm, Hendrik Heine,
   "Limit-closed Profiles", arXiv:2309.06954, https://arxiv.org/abs/2309.06954. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SeparationSystem.SubmodularUniverse
public import Papers.arxiv_2309_06954.Regularization
public import Papers.arxiv_2309_06954.EquivalenceClasses
import Mathlib.Order.Zorn

/-!
# Representative Tree Sets and the Abstract Tangle-Tree Theorem

Under standard Lean axioms, this module formalizes the greatest-preimage and representative-lift
constructions (`\label{biggestequivalent}`, `m_o`, `\hat{T}`), the abstract tangle-tree theorem,
the Section 4 non-regular corollary (`limitclosedprofiles.tex`,
L337--348), and concrete `Set (Fin 3)` non-vacuity witnesses of Ann-Kathrin Elm and Hendrik Heine,
*Limit-closed Profiles*, `arXiv:2309.06954` (`v1`).

## Main declarations

* `Papers.arxiv_2309_06954.lem_biggest_equivalent`,
  `Papers.arxiv_2309_06954.greatestPreimage`, `Papers.arxiv_2309_06954.repMap`,
  `Papers.arxiv_2309_06954.repTreeSet`, `Papers.arxiv_2309_06954.cor_repTreeSet_iso`:
  greatest preimages, consistent representative selection `m_o`, and isomorphic lifted tree set
  `\hat{T}` (`\label{biggestequivalent}`, L181--199).
* `Papers.arxiv_2309_06954.thm_abstract_cornerMap_of_isRegularProfile`,
  `Papers.arxiv_2309_06954.thm_abstract_cornerMap`,
  `Papers.arxiv_2309_06954.lem_biggest_equivalent_universe`,
  `Papers.arxiv_2309_06954.cor_repTreeSet_iso_universe`,
  `Papers.arxiv_2309_06954.thm_abstract`: regular abstract tangle-tree theorems.
* `Papers.arxiv_2309_06954.cor_nonregular_abstract`,
  `Papers.arxiv_2309_06954.cor_nonregular_abstract_universe`: non-regular abstract tangle-tree
  corollaries (`limitclosedprofiles.tex`, L337--348).
* `Papers.arxiv_2309_06954.concrete_abstract_theorem_nonvacuous`: concrete `Set (Fin 3)`
  non-vacuity benchmarks for both `thm_abstract` and `cor_nonregular_abstract`.

## Source correspondence

Corresponds to the second half of Section 3 and the concluding
corollary of Section 4 in `limitclosedprofiles.tex`
(`arXiv:2309.06954v1`):
* Lemma `\label{biggestequivalent}` (`limitclosedprofiles.tex`, L181--189):
  `Papers.arxiv_2309_06954.lem_biggest_equivalent`,
  `Papers.arxiv_2309_06954.lem_biggest_equivalent_universe`.
* Representative map `m_o`, `\hat{T}`, and Corollary (`limitclosedprofiles.tex`, L190--199):
  `Papers.arxiv_2309_06954.repMap`, `Papers.arxiv_2309_06954.repTreeSet`,
  `Papers.arxiv_2309_06954.cor_repTreeSet_iso`,
  `Papers.arxiv_2309_06954.cor_repTreeSet_iso_universe`.
* Theorem `\label{abstracttheorem}` (`limitclosedprofiles.tex`, L201--208, L332--333):
  `Papers.arxiv_2309_06954.thm_abstract_cornerMap_of_isRegularProfile`,
  `Papers.arxiv_2309_06954.thm_abstract_cornerMap`,
  `Papers.arxiv_2309_06954.thm_abstract`.
* Section 4 non-regular Corollary (`limitclosedprofiles.tex`, L337--348):
  `Papers.arxiv_2309_06954.cor_nonregular_abstract`,
  `Papers.arxiv_2309_06954.cor_nonregular_abstract_universe`.
-/

public section

namespace Papers.arxiv_2309_06954

open Combinatorics Combinatorics.SeparationOrder
open scoped Combinatorics.SeparationOrder

private lemma exists_notMem_of_ne_univ {α : Type*} {A : Set α} (h : A ≠ Set.univ) :
    ∃ x, x ∉ A := by
  by_contra! hall
  exact h (Set.eq_univ_iff_forall.mpr hall)

private lemma ne_univ_of_notMem {α : Type*} {A : Set α} {x : α} (hx : x ∉ A) : A ≠ Set.univ :=
  fun heq ↦ hx (heq ▸ Set.mem_univ x)

section RepresentativeTreeSet

variable {S : Type*} [SeparationOrder S]

/-- Lemma `\label{biggestequivalent}` (`limitclosedprofiles.tex`, L181--189): under orderliness
and closedness, every nonempty proper equivalence class `profileMap Ps ⁻¹' {t}` has a
greatest element in `S`. -/
theorem lem_biggest_equivalent (C : CornerMap S) {Ps : Set (Set S)}
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {t : Set ↥Ps} (ht_ran : t ∈ Set.range (profileMap Ps))
    (ht_ne : t ≠ ∅) (ht_univ : t ≠ Set.univ) :
    ∃ m : S, IsGreatest (profileMap Ps ⁻¹' {t}) m := by
  let X : Set S := profileMap Ps ⁻¹' {t}
  obtain ⟨x₀, hx₀⟩ := ht_ran
  obtain ⟨P₀, hP₀⟩ := exists_notMem_of_ne_univ ht_univ
  obtain ⟨Q₀, hQ₀⟩ := Set.nonempty_iff_ne_empty.mpr ht_ne
  have hxP₀ : ∀ x ∈ X, x ∈ (P₀ : Set S) := fun x hx ↦
    ((hreg P₀.1 P₀.2).isProfile.mem_or_rev_mem x).resolve_right
      (fun h ↦ hP₀ (by rw [← (hx : profileMap Ps x = t)]; exact mem_profileMap_iff.mpr h))
  have hchain : ∀ c ⊆ X, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ X, ∀ z ∈ c, z ≤ ub := by
    intro c hcX hc y hy
    obtain ⟨s, _, hlub⟩ :=
      (hcl P₀.1 P₀.2).exists_isLUB (fun z hz ↦ hxP₀ z (hcX hz)) ⟨y, hy⟩ hc
    have hps : profileMap Ps s = t := by
      ext R
      refine ⟨fun hsR ↦ ?_, fun hRt ↦ ?_⟩
      · by_contra hRn
        have hcR : c ⊆ (R : Set S) := fun z hz ↦
          ((hreg R.1 R.2).isProfile.mem_or_rev_mem z).resolve_right
            (fun h ↦ hRn (by
              rw [← (hcX hz : profileMap Ps z = t)]
              exact mem_profileMap_iff.mpr h))
        obtain ⟨sR, hsRR, hlubR⟩ := (hcl R.1 R.2).exists_isLUB hcR ⟨y, hy⟩ hc
        exact (hreg R.1 R.2).isProfile.rev_notMem ((hlub.unique hlubR) ▸ hsRR)
          (mem_profileMap_iff.mp hsR)
      · refine mem_profileMap_iff.mpr ((hreg R.1 R.2).isProfile.rev_mem_iff.mpr fun hsR ↦ ?_)
        exact (hreg R.1 R.2).isProfile.rev_notMem ((hreg R.1 R.2).mem_of_le hsR (hlub.1 hy))
          (mem_profileMap_iff.mp ((hcX hy : profileMap Ps y = t).symm ▸ hRt))
    exact ⟨s, hps, fun _ hz ↦ hlub.1 hz⟩
  obtain ⟨m, _, hmmax⟩ := zorn_le_nonempty₀ X hchain x₀ hx₀
  refine ⟨m, hmmax.prop, fun a ha ↦ ?_⟩
  have hdef : C.Defined m a := hord.defined ⟨P₀.1, P₀.2, hxP₀ m hmmax.prop, hxP₀ a ha⟩
    ⟨Q₀.1, Q₀.2, mem_profileMap_iff.mp ((hmmax.prop : profileMap Ps m = t).symm ▸ hQ₀),
      mem_profileMap_iff.mp ((ha : profileMap Ps a = t).symm ▸ hQ₀)⟩
  have hjoinX : C.join m a ∈ X := by
    change profileMap Ps (C.join m a) = t
    rw [profileMap_join hreg hdef, (hmmax.prop : profileMap Ps m = t), (ha : profileMap Ps a = t),
      Set.union_self]
  exact (C.le_join_right hdef).trans (hmmax.le_of_ge hjoinX (C.le_join_left hdef))

/-- Chosen greatest preimage `m(t)` of a nonempty proper equivalence class `t`. -/
noncomputable def greatestPreimage (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {t : Set ↥Ps}
    (ht : t ∈ Set.range (profileMap Ps) ∧ t ≠ ∅ ∧ t ≠ Set.univ) : S :=
  Classical.choose (lem_biggest_equivalent C hreg hord hcl ht.1 ht.2.1 ht.2.2)

theorem greatestPreimage_spec (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {t : Set ↥Ps}
    (ht : t ∈ Set.range (profileMap Ps) ∧ t ≠ ∅ ∧ t ≠ Set.univ) :
    IsGreatest (profileMap Ps ⁻¹' {t}) (greatestPreimage C Ps hreg hord hcl ht) :=
  Classical.choose_spec (lem_biggest_equivalent C hreg hord hcl ht.1 ht.2.1 ht.2.2)

private lemma greatestPreimage_congr (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {t₁ t₂ : Set ↥Ps} (heq : t₁ = t₂)
    (ht₁ : t₁ ∈ Set.range (profileMap Ps) ∧ t₁ ≠ ∅ ∧ t₁ ≠ Set.univ)
    (ht₂ : t₂ ∈ Set.range (profileMap Ps) ∧ t₂ ≠ ∅ ∧ t₂ ≠ Set.univ) :
    greatestPreimage C Ps hreg hord hcl ht₁ = greatestPreimage C Ps hreg hord hcl ht₂ := by
  subst heq
  rfl

private lemma mem_repData {Ps : Set (Set S)} {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    {t : Set ↥Ps} (ht : t ∈ T) :
    t ∈ Set.range (profileMap Ps) ∧ t ≠ ∅ ∧ t ≠ Set.univ := by
  have hreg := (isRegularTreeSet_iff.mp hTreg).2.2 ht
  exact ⟨hTsub ht, (isSmall_set_iff t).not.mp hreg.1, (isCoSmall_set_iff t).not.mp hreg.2⟩

/-- Representative selection map `m_o : ↥T → S` (`limitclosedprofiles.tex`, L193): sends
`t ∈ o` to `rev (m(tᶜ))` and `t ∉ o` to `m(t)`. -/
noncomputable def repMap (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    (o : Set (Set ↥Ps)) (t : ↥T) : S := by
  classical
  exact if t.1 ∈ o then
    rev (greatestPreimage C Ps hreg hord hcl
      (mem_repData hTsub hTreg ((isRegularTreeSet_iff.mp hTreg).1.rev_mem t.2)))
  else greatestPreimage C Ps hreg hord hcl (mem_repData hTsub hTreg t.2)

/-- Every representative `repMap ... t` lies in the equivalence class `t`. -/
@[simp]
theorem profileMap_repMap (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    (o : Set (Set ↥Ps)) (t : ↥T) :
    profileMap Ps (repMap C Ps hreg hord hcl hTsub hTreg o t) = t.1 := by
  have hO : ∀ P ∈ Ps, IsOrientation Set.univ P := fun P hP ↦ (hreg P hP).isProfile.isOrientation
  dsimp [repMap]
  split_ifs with hto
  · rw [profileMap_rev hO, (greatestPreimage_spec C Ps hreg hord hcl _).1]
    exact compl_compl t.1
  · exact (greatestPreimage_spec C Ps hreg hord hcl _).1

/-- Whenever `o` is an orientation of `T`, `repMap` commutes with `rev`. -/
theorem repMap_rev (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    {o : Set (Set ↥Ps)} (ho : IsOrientation T o) (t : ↥T) :
    repMap C Ps hreg hord hcl hTsub hTreg o
        ⟨rev t.1, (isRegularTreeSet_iff.mp hTreg).1.rev_mem t.2⟩ =
      rev (repMap C Ps hreg hord hcl hTsub hTreg o t) := by
  have hrevo : (t.1)ᶜ ∈ o ↔ t.1 ∉ o := by
    rw [← SeparationOrder.rev_ofBooleanAlgebra]
    exact ho.rev_mem_iff t.2
  dsimp [repMap]
  by_cases hto : t.1 ∈ o
  · have hn : (t.1)ᶜ ∉ o := fun h ↦ hrevo.mp h hto
    simp only [hto, hn, ↓reduceIte, SeparationOrder.rev_ofBooleanAlgebra, rev_rev]
  · simp only [hto, hrevo.mpr hto, ↓reduceIte, SeparationOrder.rev_ofBooleanAlgebra]
    exact congrArg rev (greatestPreimage_congr _ _ _ _ _ (compl_compl t.1) _ _)

/-- Monotonicity of `repMap` when `o` is a consistent orientation of `T`
(`limitclosedprofiles.tex`, L198--199). -/
theorem repMap_mono (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    {o : Set (Set ↥Ps)} (hoO : IsOrientation T o) (ho : IsConsistentOrientation o) :
    Monotone (repMap C Ps hreg hord hcl hTsub hTreg o) := by
  let hTinv := (isRegularTreeSet_iff.mp hTreg).1
  let r := repMap C Ps hreg hord hcl hTsub hTreg o
  have hstep : ∀ a b : ↥T, a ≤ b → b.1 ∉ o → r a ≤ r b := by
    intro a b hab hbo
    let m := greatestPreimage C Ps hreg hord hcl (mem_repData hTsub hTreg b.2)
    have hbm : r b = m := by dsimp [r, repMap]; simp [hbo, m]
    have hm_pm : profileMap Ps m = b.1 := (greatestPreimage_spec C Ps hreg hord hcl _).1
    have hu_pm : profileMap Ps (r a) = a.1 :=
      profileMap_repMap C Ps hreg hord hcl hTsub hTreg o a
    obtain ⟨P₀, hP₀b⟩ := exists_notMem_of_ne_univ (mem_repData hTsub hTreg b.2).2.2
    obtain ⟨Q₀, hQ₀a⟩ := Set.nonempty_iff_ne_empty.mpr (mem_repData hTsub hTreg a.2).2.1
    have hdef : C.Defined m (r a) := hord.defined
      ⟨P₀.1, P₀.2,
        ((hreg P₀.1 P₀.2).isProfile.mem_or_rev_mem m).resolve_right
          (fun h ↦ hP₀b (by rw [← hm_pm]; exact mem_profileMap_iff.mpr h)),
        ((hreg P₀.1 P₀.2).isProfile.mem_or_rev_mem (r a)).resolve_right
          (fun h ↦ hP₀b (hab (by rw [← hu_pm]; exact mem_profileMap_iff.mpr h)))⟩
      ⟨Q₀.1, Q₀.2, mem_profileMap_iff.mp (hm_pm.symm ▸ hab hQ₀a),
        mem_profileMap_iff.mp (hu_pm.symm ▸ hQ₀a)⟩
    rw [hbm]
    exact (C.le_join_right hdef).trans ((greatestPreimage_spec C Ps hreg hord hcl _).2 (by
      change profileMap Ps (C.join m (r a)) = b.1
      rw [profileMap_join hreg hdef, hm_pm, hu_pm]
      exact Set.union_eq_self_of_subset_right hab))
  intro s t hst
  by_cases hto : t.1 ∈ o
  · have hso : s.1 ∈ o := ho.mem_of_le_of_not_isCoSmall hTinv hoO s.2 hto hst
      ((isRegularTreeSet_iff.mp hTreg).2.2 t.2).2
    have hle := hstep ⟨rev t.1, hTinv.rev_mem t.2⟩ ⟨rev s.1, hTinv.rev_mem s.2⟩
      (antitone_rev (show s.1 ≤ t.1 from hst)) (hoO.toIsPartialOrientation hso)
    dsimp only [r] at hle
    rwa [repMap_rev C Ps hreg hord hcl hTsub hTreg hoO t,
      repMap_rev C Ps hreg hord hcl hTsub hTreg hoO s, rev_le_rev_iff] at hle
  · exact hstep s t hst hto

/-- The lifted tree set `T̂ := Set.range (repMap ...)` in `S` (`limitclosedprofiles.tex`,
L193). -/
noncomputable def repTreeSet (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    (o : Set (Set ↥Ps)) : Set S :=
  Set.range (repMap C Ps hreg hord hcl hTsub hTreg o)

lemma repTreeSet_def (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    (o : Set (Set ↥Ps)) :
    repTreeSet C Ps hreg hord hcl hTsub hTreg o =
      Set.range (repMap C Ps hreg hord hcl hTsub hTreg o) := by rfl

/-- Whenever `o` is an orientation of `T`, `repTreeSet` is closed under `rev`. -/
theorem isRevClosed_repTreeSet (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    {o : Set (Set ↥Ps)} (ho : IsOrientation T o) :
    IsRevClosed (repTreeSet C Ps hreg hord hcl hTsub hTreg o) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨⟨rev t.1, (isRegularTreeSet_iff.mp hTreg).1.rev_mem t.2⟩,
    repMap_rev C Ps hreg hord hcl hTsub hTreg ho t⟩

/-- Corollary (`limitclosedprofiles.tex`, L194--199): `profileMap Ps` restricts to a separation
order isomorphism between `repTreeSet` and `T`. -/
noncomputable def cor_repTreeSet_iso (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    {o : Set (Set ↥Ps)} (hoO : IsOrientation T o) (ho : IsConsistentOrientation o) :
    SeparationOrder.Iso
      (Subsep.ofIsRevClosed (isRevClosed_repTreeSet C Ps hreg hord hcl hTsub hTreg hoO))
      (Subsep.ofIsRevClosed (isRegularTreeSet_iff.mp hTreg).1) :=
  let hTinv := (isRegularTreeSet_iff.mp hTreg).1
  let hRinv := isRevClosed_repTreeSet C Ps hreg hord hcl hTsub hTreg hoO
  let S₁ := Subsep.ofIsRevClosed hRinv
  let S₂ := Subsep.ofIsRevClosed hTinv
  let r := repMap C Ps hreg hord hcl hTsub hTreg o
  let toS₂ : S₁ → S₂ := fun x ↦ ⟨profileMap Ps x.1, (Subsep.mem_ofIsRevClosed hTinv).mpr (by
    obtain ⟨t, ht⟩ := (Subsep.mem_ofIsRevClosed hRinv).mp x.2
    rw [← ht, profileMap_repMap]
    exact t.2)⟩
  let toS₁ : S₂ → S₁ := fun t ↦ ⟨r ⟨t.1, (Subsep.mem_ofIsRevClosed hTinv).mp t.2⟩,
    (Subsep.mem_ofIsRevClosed hRinv).mpr ⟨_, rfl⟩⟩
  let f : SeparationOrder.Hom S₁ S₂ :=
    { toFun := toS₂
      map_rev' x := Subtype.ext (by
        change profileMap Ps ((rev x : S₁) : S) = ((rev (toS₂ x) : S₂) : Set ↥Ps)
        rw [Subsep.coe_rev, Subsep.coe_rev, SeparationOrder.rev_ofBooleanAlgebra]
        exact profileMap_rev (fun P hP ↦ (hreg P hP).isProfile.isOrientation) x.1)
      monotone' _ _ h := profileMap_mono C hreg (show _ ≤ _ from h) }
  let g : SeparationOrder.Hom S₂ S₁ :=
    { toFun := toS₁
      map_rev' t := Subtype.ext (by
        let t' : ↥T := ⟨t.1, (Subsep.mem_ofIsRevClosed hTinv).mp t.2⟩
        have hit : (⟨(rev t : S₂).1, (Subsep.mem_ofIsRevClosed hTinv).mp (rev t).2⟩ : ↥T) =
            ⟨rev t'.1, hTinv.rev_mem t'.2⟩ := Subtype.ext (Subsep.coe_rev S₂ t)
        exact (congrArg r hit).trans ((repMap_rev C Ps hreg hord hcl hTsub hTreg hoO t').trans
          (Subsep.coe_rev S₁ (toS₁ t)).symm))
      monotone' _ _ h := repMap_mono C Ps hreg hord hcl hTsub hTreg hoO ho (show _ ≤ _ from h) }
  Iso.ofHomInv f g
    (fun x ↦ Subtype.ext (by
      obtain ⟨t, ht⟩ := (Subsep.mem_ofIsRevClosed hRinv).mp x.2
      have hteq : (⟨(toS₂ x).1, (Subsep.mem_ofIsRevClosed hTinv).mp (toS₂ x).2⟩ : ↥T) = t :=
        Subtype.ext (by change profileMap Ps x.1 = t.1; rw [← ht, profileMap_repMap])
      exact (congrArg r hteq).trans ht))
    (fun t ↦ Subtype.ext (profileMap_repMap C Ps hreg hord hcl hTsub hTreg o _))

/-- `repTreeSet` is a regular tree set in `S`. -/
theorem isRegularTreeSet_repTreeSet (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {T : Set (Set ↥Ps)}
    (hTsub : T ⊆ Set.range (profileMap Ps)) (hTreg : IsRegularTreeSet T)
    {o : Set (Set ↥Ps)} (hoO : IsOrientation T o) (ho : IsConsistentOrientation o) :
    IsRegularTreeSet (repTreeSet C Ps hreg hord hcl hTsub hTreg o) := by
  have hmono := repMap_mono C Ps hreg hord hcl hTsub hTreg hoO ho
  have hinv := repMap_rev C Ps hreg hord hcl hTsub hTreg hoO
  let invT (u : ↥T) : ↥T := ⟨rev u.1, (isRegularTreeSet_iff.mp hTreg).1.rev_mem u.2⟩
  refine isRegularTreeSet_iff.mpr
    ⟨isRevClosed_repTreeSet C Ps hreg hord hcl hTsub hTreg hoO, isNested_iff.mpr ?_, ?_⟩
  · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine isNestedPair_iff.mpr ?_
    rcases isNestedPair_iff.mp
        (isNested_iff.mp (isRegularTreeSet_iff.mp hTreg).2.1 s.2 t.2) with h | h | h | h
    · exact .inl (hmono h)
    · exact .inr (.inl ((hmono (show s ≤ invT t from h)).trans_eq (hinv t)))
    · exact .inr (.inr (.inl ((hinv s).symm.trans_le (hmono (show invT s ≤ t from h)))))
    · refine .inr (.inr (.inr ?_))
      rw [← hinv s, ← hinv t]
      exact hmono (show invT s ≤ invT t from h)
  · rintro _ ⟨t, rfl⟩
    have htreg := (isRegularTreeSet_iff.mp hTreg).2.2 t.2
    have hO : ∀ P ∈ Ps, IsOrientation Set.univ P := fun P hP ↦ (hreg P hP).isProfile.isOrientation
    refine ⟨fun hsm ↦ htreg.1 (isSmall_iff.mpr ?_), fun hcs ↦ htreg.2 (isCoSmall_iff.mpr ?_)⟩
    · have hm := profileMap_mono C hreg (isSmall_iff.mp hsm)
      rwa [profileMap_repMap, profileMap_rev hO, profileMap_repMap] at hm
    · have hm := profileMap_mono C hreg (isCoSmall_iff.mp hcs)
      rwa [profileMap_repMap, profileMap_rev hO, profileMap_repMap] at hm

end RepresentativeTreeSet

section AbstractTheorem

variable {S : Type*} [SeparationOrder S]

/-- Abstract tangle-tree theorem for any family `Ps` of closed regular profiles of `(S, C)`. -/
theorem thm_abstract_cornerMap_of_isRegularProfile (C : CornerMap S) {Ps : Set (Set S)}
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) :
    ∃ T : Set S,
      IsRegularTreeSet T ∧ DistinguishesAll T Ps ∧
        (∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, Distinguishes t P Q) ∧
        (∀ P ∈ Ps, ∀ s ∈ P ∩ T, ∃ m, Maximal (· ∈ P ∩ T) m ∧ s ≤ m) := by
  have hO : ∀ P ∈ Ps, IsOrientation Set.univ P := fun P hP ↦ (hreg P hP).isProfile.isOrientation
  let T₀ := goodTreeSet Ps
  have hT₀reg := isRegularTreeSet_goodTreeSet hO
  have hT₀sub : T₀ ⊆ Set.range (profileMap Ps) := fun _ hA ↦ (mem_goodTreeSet_iff.mp hA).1.mem
  obtain ⟨o, hoO, ho⟩ := hT₀reg.exists_isConsistentOrientation
  let r := repMap C Ps hreg hord hcl hT₀sub hT₀reg o
  have hr_pm : ∀ A : ↥T₀, profileMap Ps (r A) = A.1 :=
    profileMap_repMap C Ps hreg hord hcl hT₀sub hT₀reg o
  let T : Set S := repTreeSet C Ps hreg hord hcl hT₀sub hT₀reg o
  have he_le : ∀ {x y : S}, x ∈ T → y ∈ T → profileMap Ps x ⊆ profileMap Ps y → x ≤ y := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩ hsub
    rw [hr_pm, hr_pm] at hsub
    exact repMap_mono C Ps hreg hord hcl hT₀sub hT₀reg hoO ho hsub
  refine ⟨T, isRegularTreeSet_repTreeSet C Ps hreg hord hcl hT₀sub hT₀reg hoO ho,
    distinguishesAll_iff.mpr fun P Q hP hQ hne ↦ ?_, ?_, ?_⟩
  · obtain ⟨A, hA, _⟩ := lem_separated_by_good_seps C hreg hord hcl
      (fun h ↦ hne (congrArg Subtype.val h) : (⟨P, hP⟩ : ↥Ps) ≠ ⟨Q, hQ⟩)
    refine ⟨r ⟨A, hA⟩, ⟨⟨A, hA⟩, rfl⟩, ?_⟩
    rwa [← separates_profileMap_iff_distinguishes
      (P := (⟨P, hP⟩ : ↥Ps)) (Q := (⟨Q, hQ⟩ : ↥Ps)) (hO P hP) (hO Q hQ), hr_pm]
  · rintro _ ⟨A, rfl⟩
    rcases mem_goodTreeSet_iff.mp A.2 with ⟨_, hne, huniv⟩
    obtain ⟨Q, hQA⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨P, hPA⟩ := exists_notMem_of_ne_univ huniv
    refine ⟨P.1, P.2, Q.1, Q.2, ?_⟩
    rw [← separates_profileMap_iff_distinguishes (hO P.1 P.2) (hO Q.1 Q.2), hr_pm]
    exact separates_iff.mpr (.inr ⟨hQA, hPA⟩)
  · intro P hP s ⟨hsP, hsT⟩
    let P₀ : ↥Ps := ⟨P, hP⟩
    let 𝒢 : Set (Set ↥Ps) := {A ∈ T₀ | P₀ ∉ A}
    have hmem_𝒢 : ∀ {x : S}, x ∈ T → (profileMap Ps x ∈ 𝒢 ↔ x ∈ P) := by
      rintro x ⟨A, rfl⟩
      rw [hr_pm]
      refine ⟨fun ⟨_, hP₀A⟩ ↦ ((hreg P hP).isProfile.mem_or_rev_mem _).resolve_right
          (fun h ↦ hP₀A (by rw [← hr_pm A]; exact mem_profileMap_iff.mpr h)),
        fun hxP ↦ ⟨A.2, fun h ↦ (hreg P hP).isProfile.rev_notMem hxP
          (mem_profileMap_iff.mp (by rw [hr_pm]; exact h))⟩⟩
    have hchain_𝒢 : ∀ K ⊆ 𝒢, IsChain (· ⊆ ·) K → K.Nonempty →
        ∃ ub ∈ 𝒢, ∀ A ∈ K, A ⊆ ub := by
      intro K hK𝒢 hKchain ⟨A₁, hA₁K⟩
      let U₀ : Set ↥Ps := ⋃₀ K
      obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr (mem_goodTreeSet_iff.mp (hK𝒢 hA₁K).1).2.1
      have hU₀ne : U₀ ≠ ∅ := Set.Nonempty.ne_empty ⟨q, Set.mem_sUnion_of_mem hq hA₁K⟩
      have hP₀U₀ : P₀ ∉ U₀ := fun ⟨A, hAK, hP₀A⟩ ↦ (hK𝒢 hAK).2 hP₀A
      let D : Set S := {x ∈ T | profileMap Ps x ∈ K}
      have hDP : D ⊆ P := fun x ⟨hxT, hxK⟩ ↦ (hmem_𝒢 hxT).mp (hK𝒢 hxK)
      have hDne : D.Nonempty := ⟨r ⟨A₁, (hK𝒢 hA₁K).1⟩, ⟨⟨_, rfl⟩, by rw [hr_pm]; exact hA₁K⟩⟩
      have hDchain : IsChain (· ≤ ·) D := fun x ⟨hxT, hxK⟩ y ⟨hyT, hyK⟩ _ ↦
        (hKchain.total hxK hyK).elim (fun h ↦ .inl (he_le hxT hyT h))
          (fun h ↦ .inr (he_le hyT hxT h))
      obtain ⟨u, _, hulub⟩ := (hcl P hP).exists_isLUB hDP hDne hDchain
      have hpu : profileMap Ps u = U₀ := by
        ext R
        refine ⟨fun huR ↦ ?_, fun ⟨A, hAK, hRA⟩ ↦ ?_⟩
        · by_contra hRU₀
          have hDR : D ⊆ (R : Set S) := fun x ⟨_, hxK⟩ ↦
            ((hreg R.1 R.2).isProfile.mem_or_rev_mem x).resolve_right
              (fun h ↦ hRU₀ (Set.mem_sUnion_of_mem (mem_profileMap_iff.mpr h) hxK))
          obtain ⟨uR, huRR, hlubR⟩ := (hcl R.1 R.2).exists_isLUB hDR hDne hDchain
          exact (hreg R.1 R.2).isProfile.rev_notMem ((hulub.unique hlubR) ▸ huRR)
            (mem_profileMap_iff.mp huR)
        · have hxAD : r ⟨A, (hK𝒢 hAK).1⟩ ∈ D := ⟨⟨_, rfl⟩, by rw [hr_pm]; exact hAK⟩
          exact profileMap_mono C hreg (hulub.1 hxAD) (by rw [hr_pm]; exact hRA)
      exact ⟨U₀, ⟨mem_goodTreeSet_iff.mpr ⟨isGood_sUnion_of_isChain
          (fun A hA ↦ (mem_goodTreeSet_iff.mp (hK𝒢 hA).1).1) hKchain ⟨u, hpu⟩,
          hU₀ne, ne_univ_of_notMem hP₀U₀⟩, hP₀U₀⟩, fun _ hAK ↦ Set.subset_sUnion_of_mem hAK⟩
    obtain ⟨M, hA₀M, hMmax⟩ :=
      zorn_subset_nonempty 𝒢 hchain_𝒢 (profileMap Ps s) ((hmem_𝒢 hsT).mpr hsP)
    let m : S := r ⟨M, hMmax.prop.1⟩
    have hmT : m ∈ T := ⟨_, rfl⟩
    have hm_pm : profileMap Ps m = M := hr_pm _
    refine ⟨m, ⟨⟨(hmem_𝒢 hmT).mp (hm_pm.symm ▸ hMmax.prop), hmT⟩,
      fun y ⟨hyP, hyT⟩ hmy ↦ he_le hyT hmT (hm_pm.symm ▸ hMmax.le_of_ge ((hmem_𝒢 hyT).mpr hyP)
        (hm_pm ▸ profileMap_mono C hreg hmy))⟩, he_le hsT hmT (hm_pm.symm ▸ hA₀M)⟩

/-- Theorem `\label{abstracttheorem}` (`limitclosedprofiles.tex`, L201--208, L332--333) for a
regular separation order with corner map. -/
theorem thm_abstract_cornerMap (C : CornerMap S) (hS : SeparationOrder.IsRegular S)
    {Ps : Set (Set S)} (hord : C.IsOrderly Ps) (hcl : ∀ P ∈ Ps, C.IsClosed P) :
    ∃ T : Set S,
      IsTreeSet T ∧ DistinguishesAll T Ps ∧
        (∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, Distinguishes t P Q) ∧
        (∀ P ∈ Ps, ∀ s ∈ P ∩ T, ∃ m, Maximal (· ∈ P ∩ T) m ∧ s ≤ m) := by
  have hreg : ∀ P ∈ Ps, C.IsRegularProfile P :=
    fun P hP ↦ CornerMap.isRegularProfile_of_isRegular hS (hcl P hP).isProfile
  obtain ⟨T, hTreg, hdist, hmin, hmax⟩ :=
    thm_abstract_cornerMap_of_isRegularProfile C hreg hord hcl
  exact ⟨T, hTreg.isTreeSet, hdist, hmin, hmax⟩

end AbstractTheorem

section UniverseAbstractTheorem

variable {U : Type*} [SeparationLattice U]

private lemma equiv_image_eq_univ_iff' {α β : Type*} (e : α ≃ β) (A : Set α) :
    e '' A = Set.univ ↔ A = Set.univ :=
  ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun a ↦ e.injective.mem_set_image.mp (h ▸ Set.mem_univ _),
    fun h ↦ by simp [h]⟩

/-- Universe version of `\label{biggestequivalent}` (`limitclosedprofiles.tex`, L181--189). -/
theorem lem_biggest_equivalent_universe (S : Subsep U) {Ps : Set (Set U)}
    (hreg : ∀ P ∈ Ps, SeparationLattice.IsRegularProfile (S : Set U) P)
    (hord : IsUniverseOrderly (S : Set U) Ps)
    (hcl : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile (S : Set U) P)
    {t : Set ↥Ps} (ht_ran : t ∈ Set.range (profileMapSubsep S Ps))
    (ht_ne : t ≠ ∅) (ht_univ : t ≠ Set.univ) :
    ∃ m : S, IsGreatest (profileMapSubsep S Ps ⁻¹' {t}) m := by
  have hPs : ∀ R ∈ Ps, R ⊆ S := fun R hR ↦ (hreg R hR).isProfile.subset
  let e := subsepSetIso S hPs
  obtain ⟨s₀, rfl⟩ := ht_ran
  obtain ⟨m, hm⟩ := lem_biggest_equivalent (CornerMap.ofSubsep S)
    (isRegularProfile_image_subsepPull S hreg) ((isOrderly_ofSubsep_iff S Ps).mpr hord)
    (isClosed_image_subsepPull S hcl) ⟨s₀, (subsepSetIso_profileMapSubsep S hPs s₀).symm⟩
    (by simpa [e, subsepSetIso_apply, Set.image_eq_empty] using ht_ne)
    (by simpa [e, subsepSetIso_apply, equiv_image_eq_univ_iff'] using ht_univ)
  refine ⟨m, EquivLike.injective e (by rw [subsepSetIso_profileMapSubsep]; exact hm.1),
    fun a ha ↦ hm.2 (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha ⊢
      rw [← subsepSetIso_profileMapSubsep S hPs, ha])⟩

/-- Universe version of the representative-tree-set isomorphism (`limitclosedprofiles.tex`,
L194--199). -/
theorem cor_repTreeSet_iso_universe (S : Subsep U) {Ps : Set (Set U)}
    (hreg : ∀ P ∈ Ps, SeparationLattice.IsRegularProfile (S : Set U) P)
    (hord : IsUniverseOrderly (S : Set U) Ps)
    (hcl : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile (S : Set U) P)
    {T : Set (Set ↥Ps)} (hTsub : T ⊆ Set.range (profileMapSubsep S Ps))
    (hTreg : IsRegularTreeSet T) :
    ∃ T' : Set S, ∃ hT'inv : IsRevClosed T', IsRegularTreeSet T' ∧
      Nonempty (SeparationOrder.Iso (Subsep.ofIsRevClosed hT'inv)
        (Subsep.ofIsRevClosed (isRegularTreeSet_iff.mp hTreg).1)) := by
  have hPs : ∀ R ∈ Ps, R ⊆ S := fun R hR ↦ (hreg R hR).isProfile.subset
  have hreg' := isRegularProfile_image_subsepPull S hreg
  have hord' := (isOrderly_ofSubsep_iff S Ps).mpr hord
  have hcl' := isClosed_image_subsepPull S hcl
  let e := subsepSetIso S hPs
  let T₁ : Set (Set ↥(subsepPull S '' Ps)) := e '' T
  have hT₁sub : T₁ ⊆ Set.range (profileMap (subsepPull S '' Ps)) := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨s, hs⟩ := hTsub hA
    exact ⟨s, by rw [← hs, subsepSetIso_profileMapSubsep]⟩
  have hT₁reg : IsRegularTreeSet T₁ := by
    rcases isRegularTreeSet_iff.mp hTreg with ⟨hinv, hnest, hregT⟩
    refine isRegularTreeSet_iff.mpr ⟨?_, isNested_iff.mpr ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact ⟨rev A, hinv.rev_mem hA, e.map_rev A⟩
    · rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      simpa only [isNestedPair_iff, ← e.map_rev, e.map_le_map_iff] using
        isNested_iff.mp hnest hA hB
    · rintro _ ⟨A, hA, rfl⟩
      simpa only [isSmall_iff, isCoSmall_iff, ← e.map_rev, e.map_le_map_iff] using hregT hA
  obtain ⟨o, hoO, ho⟩ := hT₁reg.exists_isConsistentOrientation
  let iso₂ : SeparationOrder.Iso (Subsep.ofIsRevClosed (isRegularTreeSet_iff.mp hT₁reg).1)
      (Subsep.ofIsRevClosed (isRegularTreeSet_iff.mp hTreg).1) :=
    { toFun X := ⟨e.symm X.1, (Subsep.mem_ofIsRevClosed _).mpr (by
        obtain ⟨A, hA, hAX⟩ := (Subsep.mem_ofIsRevClosed _).mp X.2
        rw [← hAX, e.symm_apply_apply]
        exact hA)⟩
      invFun Y := ⟨e Y.1, (Subsep.mem_ofIsRevClosed _).mpr
        ⟨Y.1, (Subsep.mem_ofIsRevClosed _).mp Y.2, rfl⟩⟩
      left_inv X := Subtype.ext (e.apply_symm_apply X.1)
      right_inv Y := Subtype.ext (e.symm_apply_apply Y.1)
      map_rev' X := Subtype.ext (by
        change e.symm ((rev X : _) : _) = rev (e.symm X.1)
        rw [Subsep.coe_rev, e.symm.map_rev])
      map_le_map_iff' := e.symm.map_le_map_iff }
  exact ⟨repTreeSet (CornerMap.ofSubsep S) (subsepPull S '' Ps) hreg' hord' hcl' hT₁sub hT₁reg o,
    isRevClosed_repTreeSet _ _ hreg' hord' hcl' hT₁sub hT₁reg hoO,
    isRegularTreeSet_repTreeSet _ _ hreg' hord' hcl' hT₁sub hT₁reg hoO ho,
    ⟨(cor_repTreeSet_iso _ _ hreg' hord' hcl' hT₁sub hT₁reg hoO ho).trans iso₂⟩⟩

private lemma push_subsep_treeSet_props (S : Subsep U) {Ps : Set (Set U)}
    (hPs : ∀ P ∈ Ps, P ⊆ S) {T' : Set S} (hdist' : DistinguishesAll T' (subsepPull S '' Ps))
    (hmin' : ∀ t' ∈ T', ∃ P' ∈ subsepPull S '' Ps, ∃ Q' ∈ subsepPull S '' Ps,
      Distinguishes t' P' Q')
    (hmax' : ∀ P' ∈ subsepPull S '' Ps, ∀ x ∈ P' ∩ T',
      ∃ m, Maximal (· ∈ P' ∩ T') m ∧ x ≤ m) :
    subsepPush S T' ⊆ (S : Set U) ∧
      (∀ ⦃P Q : Set U⦄, P ∈ Ps → Q ∈ Ps → P ≠ Q →
        ∃ t ∈ subsepPush S T', SeparationLattice.Distinguishes t P Q) ∧
      (∀ t ∈ subsepPush S T',
        ∃ P ∈ Ps, ∃ Q ∈ Ps, SeparationLattice.Distinguishes t P Q) ∧
      (∀ P ∈ Ps, ∀ s ∈ P ∩ subsepPush S T',
        ∃ m, Maximal (· ∈ P ∩ subsepPush S T') m ∧ s ≤ m) := by
  refine ⟨subsepPush_subset S T', fun P Q hP hQ hne ↦ ?_, ?_, ?_⟩
  · have hne' := (subsepPull_eq_iff (hPs P hP) (hPs Q hQ)).not.mpr hne
    obtain ⟨t', ht', ht'dist⟩ := distinguishesAll_iff.mp hdist' ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩ hne'
    exact ⟨t'.1, mem_subsepPush_iff.mpr ⟨t', ht', rfl⟩,
      (distinguishes_subsepPull_iff S P Q t').mp ht'dist⟩
  · intro _ ht
    obtain ⟨t', ht', rfl⟩ := mem_subsepPush_iff.mp ht
    obtain ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, hdist⟩ := hmin' t' ht'
    exact ⟨P, hP, Q, hQ, (distinguishes_subsepPull_iff S P Q t').mp hdist⟩
  · intro P hP s ⟨hsP, hs⟩
    obtain ⟨t', ht', rfl⟩ := mem_subsepPush_iff.mp hs
    obtain ⟨m', ⟨⟨hm'P, hm'T'⟩, hm'max⟩, htm'⟩ :=
      hmax' _ ⟨P, hP, rfl⟩ t' ⟨mem_subsepPull_iff.mpr hsP, ht'⟩
    refine ⟨m'.1, ⟨⟨mem_subsepPull_iff.mp hm'P, mem_subsepPush_iff.mpr ⟨m', hm'T', rfl⟩⟩, ?_⟩,
      htm'⟩
    intro y ⟨hyP, hy⟩ hmy
    obtain ⟨y', hy'T', rfl⟩ := mem_subsepPush_iff.mp hy
    exact hm'max ⟨mem_subsepPull_iff.mpr hyP, hy'T'⟩ (show m' ≤ y' from hmy)

/-- Theorem `\label{abstracttheorem}` (`limitclosedprofiles.tex`, L201--208) for a regular
involution-closed subsystem `S ⊆ U` of a separation lattice `U`. -/
theorem thm_abstract {S : Set U}
    (hS_inv : IsRevClosed S) (hS_reg : ∀ ⦃s : U⦄, s ∈ S → ¬ IsSmall s)
    {Ps : Set (Set U)} (hPs_cl : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile S P)
    (hord : IsUniverseOrderly S Ps) :
    ∃ T : Set U, T ⊆ S ∧ IsTreeSet T ∧
      (∀ ⦃P Q : Set U⦄, P ∈ Ps → Q ∈ Ps → P ≠ Q →
        ∃ t ∈ T, SeparationLattice.Distinguishes t P Q) ∧
      (∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, SeparationLattice.Distinguishes t P Q) ∧
      (∀ P ∈ Ps, ∀ s ∈ P ∩ T, ∃ m, Maximal (· ∈ P ∩ T) m ∧ s ≤ m) := by
  let S' := Subsep.ofIsRevClosed hS_inv
  have hS'eq : (S' : Set U) = S := Subsep.coe_ofIsRevClosed hS_inv
  have hS_reg' : ∀ ⦃s : U⦄, s ∈ (S' : Set U) → ¬ IsSmall s := fun _ hs ↦ hS_reg (hS'eq ▸ hs)
  have hPs_cl' : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile (S' : Set U) P := hS'eq ▸ hPs_cl
  have hcl' := isClosed_image_subsepPull S' hPs_cl'
  obtain ⟨T', hT'reg, hdist', hmin', hmax'⟩ :=
    thm_abstract_cornerMap_of_isRegularProfile (CornerMap.ofSubsep S')
      (fun P' hP' ↦ CornerMap.isRegularProfile_of_isRegular
        ((isRegular_subsep_iff S').mpr hS_reg') (hcl' P' hP').isProfile)
      ((isOrderly_ofSubsep_iff S' Ps).mpr (hS'eq ▸ hord)) hcl'
  obtain ⟨hTsub, hdist, hmin, hmax⟩ := push_subsep_treeSet_props S'
    (fun P hP ↦ (hPs_cl' P hP).isProfile.subset) hdist' hmin' hmax'
  exact ⟨subsepPush S' T', hS'eq ▸ hTsub,
    isTreeSet_subsepPush_of_isRegularTreeSet hT'reg, hdist, hmin, hmax⟩

end UniverseAbstractTheorem

/-! ### Section 4 Corollary Without Regularity -/

section NonRegularCorollary

/-- Concluding corollary of Section 4 (`limitclosedprofiles.tex`, L337--348): dropping the
regularity assumption on `S` from `\label{abstracttheorem}` via regularization. -/
theorem cor_nonregular_abstract {S : Type*} [SeparationOrder S] (C : CornerMap S)
    {Ps : Set (Set S)} (hord : C.IsOrderly Ps) (hcl : ∀ P ∈ Ps, C.IsClosed P) :
    ∃ T : Set S, IsTreeSet T ∧ DistinguishesAll T Ps ∧
      (∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, Distinguishes t P Q) ∧
      (∀ P ∈ Ps, ∀ s ∈ P ∩ T, ∃ m, Maximal (· ∈ P ∩ T) m ∧ s ≤ m) := by
  have hPs : ∀ P ∈ Ps, C.IsProfile P := fun P hP ↦ (hcl P hP).isProfile
  obtain ⟨hreg', _, hord_imp, hcl_imp⟩ := lem_regularization C hPs
  obtain ⟨T', hT', hdist', hmin', hmax'⟩ :=
    thm_abstract_cornerMap C.regularization hreg' (hord_imp hord) (hcl_imp hcl)
  obtain ⟨hT, hdist⟩ := lem_treeSet_in_regularization hPs hT' hdist'
  refine ⟨Regularization.val '' T', hT, hdist,
    distinguishes_some_of_induceRegularizationSet hmin', fun P hP s hs ↦ ?_⟩
  obtain ⟨m, hsm, hm⟩ := exists_le_maximal_inter_image_val (hPs P hP) (fun x hx ↦ by
    obtain ⟨m, hm, hxm⟩ :=
      hmax' (induceRegularization P) (mem_induceRegularizationSet_iff.mpr ⟨P, hP, rfl⟩) x hx
    exact ⟨m, hxm, hm⟩) s hs
  exact ⟨m, hm, hsm⟩

/-- Universe-subsystem specialization of `cor_nonregular_abstract` (`limitclosedprofiles.tex`,
L337--348) for any (possibly non-regular) involution-closed subsystem `S ⊆ U`. -/
theorem cor_nonregular_abstract_universe {U : Type*} [SeparationLattice U] {S : Set U}
    (hS_inv : IsRevClosed S) {Ps : Set (Set U)}
    (hPs_cl : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile S P)
    (hord : IsUniverseOrderly S Ps) :
    ∃ T : Set U, T ⊆ S ∧ IsTreeSet (subsepPull (Subsep.ofIsRevClosed hS_inv) T) ∧
      (∀ ⦃P Q : Set U⦄, P ∈ Ps → Q ∈ Ps → P ≠ Q →
        ∃ t ∈ T, SeparationLattice.Distinguishes t P Q) ∧
      (∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, SeparationLattice.Distinguishes t P Q) ∧
      (∀ P ∈ Ps, ∀ s ∈ P ∩ T, ∃ m, Maximal (· ∈ P ∩ T) m ∧ s ≤ m) := by
  let S' := Subsep.ofIsRevClosed hS_inv
  have hS'eq : (S' : Set U) = S := Subsep.coe_ofIsRevClosed hS_inv
  have hPs_cl' : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile (S' : Set U) P := hS'eq ▸ hPs_cl
  obtain ⟨T', hT', hdist', hmin', hmax'⟩ := cor_nonregular_abstract (CornerMap.ofSubsep S')
    ((isOrderly_ofSubsep_iff S' Ps).mpr (hS'eq ▸ hord)) (isClosed_image_subsepPull S' hPs_cl')
  obtain ⟨hTsub, hdist, hmin, hmax⟩ := push_subsep_treeSet_props S'
    (fun P hP ↦ (hPs_cl' P hP).isProfile.subset) hdist' hmin' hmax'
  exact ⟨subsepPush S' T', hS'eq ▸ hTsub,
    by dsimp only [S']; rwa [subsepPull_subsepPush], hdist, hmin, hmax⟩

end NonRegularCorollary

/-! ### Concrete Non-Vacuity Benchmarks -/

section ConcreteBenchmark

open scoped Combinatorics.SeparationLattice

/-- Concrete non-vacuity check on `Set (Fin 3)` for both `thm_abstract` (on the regular
involution-closed subsystem `finThreeRegularTreeSet`) and `cor_nonregular_abstract` (on
`Set (Fin 3)` with `finThreePrincipalClosedProfile`). -/
theorem concrete_abstract_theorem_nonvacuous :
    (∃ T : Set (Set (Fin 3)),
      T ⊆ finThreeRegularTreeSet ∧ IsTreeSet T ∧
        (∀ ⦃P Q : Set (Set (Fin 3))⦄,
          P ∈ Set.range (fun i : Fin 3 ↦ {A ∈ finThreeRegularTreeSet | i ∉ A}) →
          Q ∈ Set.range (fun i : Fin 3 ↦ {A ∈ finThreeRegularTreeSet | i ∉ A}) →
          P ≠ Q → ∃ t ∈ T, SeparationLattice.Distinguishes t P Q)) ∧
    (∃ T : Set (Set (Fin 3)),
      IsTreeSet T ∧
        DistinguishesAll T (Set.range finThreePrincipalClosedProfile)) := by
  let S : Set (Set (Fin 3)) := finThreeRegularTreeSet
  have hS_inv : IsRevClosed S := (isRegularTreeSet_iff.mp finThreeRegularTreeSet_spec.1).1
  have hS_reg : ∀ ⦃A : Set (Fin 3)⦄, A ∈ S → ¬ IsSmall A :=
    fun _ hA ↦ ((isRegularTreeSet_iff.mp finThreeRegularTreeSet_spec.1).2.2 hA).1
  let Ps : Set (Set (Set (Fin 3))) := Set.range fun i : Fin 3 ↦ {A ∈ S | i ∉ A}
  have hPs_cl : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile S P := by
    rintro _ ⟨i, rfl⟩
    refine SeparationLattice.isClosedProfile_iff.mpr
      ⟨SeparationLattice.isProfile_iff.mpr ⟨⟨fun _ h ↦ h.1, fun A hA ↦ by
        rw [SeparationOrder.rev_ofBooleanAlgebra]
        have hc : Aᶜ ∈ S := hS_inv.rev_mem hA
        by_cases hi : i ∈ A <;> simp [hA, hc, hi]⟩,
      fun A B hle _ hA hB ↦ by
        change A ⊆ B at hle
        rw [Set.mem_ofPred_eq, SeparationOrder.rev_ofBooleanAlgebra] at hA
        have hiA : i ∈ A := Classical.not_not.mp hA.2
        exact hB.2 (hle hiA),
      fun A B hA hB hmem ↦ by
        rw [SeparationOrder.rev_ofBooleanAlgebra] at hmem
        exact hmem.2 fun hi ↦ hi.elim hA.2 hB.2⟩,
      fun C hCP ⟨A₀, hA₀C⟩ _ ↦ ⟨⋃₀ C, ⟨mem_finThreeRegularTreeSet_iff.mpr
        ⟨by obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
              (mem_finThreeRegularTreeSet_iff.mp (hCP hA₀C).1).1
            exact Set.Nonempty.ne_empty ⟨x, Set.mem_sUnion_of_mem hx hA₀C⟩,
         ne_univ_of_notMem fun ⟨A, hAC, hiA⟩ ↦ (hCP hAC).2 hiA⟩,
        fun ⟨A, hAC, hiA⟩ ↦ (hCP hAC).2 hiA⟩,
        ⟨fun _ hA ↦ Set.subset_sUnion_of_mem hA, fun _ hB ↦ Set.sUnion_subset hB⟩⟩⟩
  have hord : IsUniverseOrderly S Ps := by
    refine isUniverseOrderly_iff.mpr ?_
    intro A B hA hB ⟨_, ⟨i, rfl⟩, ⟨_, hiA⟩, ⟨_, hiB⟩⟩ ⟨_, ⟨j, rfl⟩, ⟨_, hjA⟩, ⟨_, hjB⟩⟩
    have hjA' : j ∈ A := by
      have h := hjA
      rw [SeparationOrder.rev_ofBooleanAlgebra] at h
      exact Classical.not_not.mp h
    have hjB' : j ∈ B := by
      have h := hjB
      rw [SeparationOrder.rev_ofBooleanAlgebra] at h
      exact Classical.not_not.mp h
    obtain ⟨x₁, hx₁⟩ := Set.nonempty_iff_ne_empty.mpr (mem_finThreeRegularTreeSet_iff.mp hA).1
    obtain ⟨x₂, hx₂⟩ := exists_notMem_of_ne_univ (mem_finThreeRegularTreeSet_iff.mp hA).2
    exact ⟨mem_finThreeRegularTreeSet_iff.mpr ⟨Set.Nonempty.ne_empty
        ⟨x₁, Set.mem_union_left B hx₁⟩, ne_univ_of_notMem fun h ↦ h.elim hiA hiB⟩,
      mem_finThreeRegularTreeSet_iff.mpr ⟨Set.Nonempty.ne_empty ⟨j, hjA', hjB'⟩,
        ne_univ_of_notMem fun h ↦ hx₂ h.1⟩⟩
  obtain ⟨T₁, hT₁S, hT₁tree, hT₁dist, _, _⟩ := thm_abstract hS_inv hS_reg hPs_cl hord
  obtain ⟨_, hcl₂, hord₂, _⟩ := finThreePrincipalClosedProfile_spec
  obtain ⟨T₂, hT₂tree, hT₂dist, _, _⟩ := cor_nonregular_abstract
    (CornerMap.ofExistsIsLUB (Set (Fin 3))) hord₂ (by rintro _ ⟨i, rfl⟩; exact hcl₂ i)
  exact ⟨⟨T₁, hT₁S, hT₁tree, hT₁dist⟩, ⟨T₂, hT₂tree, hT₂dist⟩⟩

end ConcreteBenchmark

end Papers.arxiv_2309_06954
