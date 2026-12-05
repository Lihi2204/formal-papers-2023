module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balder ten Cate, Maurice Funk, Jean
   Christoph Jung, Carsten Lutz, "Extremal Fitting CQs do not Generalize", arXiv:2312.03407,
   https://arxiv.org/abs/2312.03407. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03407.Defs
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Extremal Fitting Conjunctive Queries, Direct Products, and Relativized Homomorphism Dualities

Formalization of Section 2.2 ("Extremal Fittings") of Balder ten Cate, Maurice Funk, Jean
Christoph Jung, and Carsten Lutz, *"Extremal Fitting CQs do not Generalize"*
(`arXiv:2312.03407`), including the characterizations of most-specific and most-general fitting
CQs (Theorems 2 and 3, citing ten Cate et al. PODS 2023) and relativized homomorphism dualities
(Definition 2).

## Main definitions

- `IsMostSpecificFitting`, `IsStronglyMostGeneralFitting`, `IsWeaklyMostGeneralFitting`,
  `IsBasisMostGeneralFittings`: extremal fitting notions for conjunctive queries.
- `DatabaseInstance.directProduct`, `directProductInstance`, `directProductExample`: binary and
  finite-family direct products of database instances and data examples.
- `IsHomDualityRelativeTo`: relativized homomorphism duality (Definition 2).

## Main results

- `stronglyMostGeneral_singleton_basis`, `weaklyMostGeneral_of_minimal_basis`,
  `stronglyMostGeneral_equiv_weaklyMostGeneral`, `fits_iff_between_mostSpecific_and_basis`:
  structural relationships among extremal fittings.
- `most_specific_fitting_iff` (`thm:most-specific-fitting-chara`, Theorem 2): characterization
  of most-specific fitting CQs via the canonical CQ of the direct product of `E⁺`.
- `exists_mostSpecificFitting_of_exists_fitting`: a most-specific fitting CQ exists whenever
  any fitting CQ exists.
- `basis_most_general_fitting_iff` (`thm:most-general-fitting-chara`, Theorem 3) and
  `strongly_most_general_fitting_iff`: characterization of bases of most-general fitting CQs
  and strongly most-general fitting CQs via relativized homomorphism dualities.
-/

public section

namespace Papers.arxiv_2312_03407

universe u v w z

section ExtremalDefs

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z} {k : ℕ}

/-- A CQ `q` is a *most-specific fitting* CQ for `E` if `q` fits `E` and `q ⊆ q'` for every
CQ `q'` that fits `E`. -/
def IsMostSpecificFitting (q : ConjunctiveQuery S V k) (E : LabeledExamples S W k) : Prop :=
  q.Fits E ∧ ∀ q' : ConjunctiveQuery S ℕ k, q'.Fits E → q.Contained q'

/-- A CQ `q` is a *weakly most-specific fitting* CQ for `E` if `q` fits `E` and every fitting
CQ `q'` with `q' ⊆ q` satisfies `q' ≡ q`. -/
def IsWeaklyMostSpecificFitting (q : ConjunctiveQuery S V k) (E : LabeledExamples S W k) : Prop :=
  q.Fits E ∧ ∀ q' : ConjunctiveQuery S ℕ k, q'.Fits E → q'.Contained q → q'.Equiv q

/-- A CQ `q` is a *strongly most-general fitting* CQ for `E` if `q` fits `E` and `q' ⊆ q` for
every CQ `q'` that fits `E`. -/
def IsStronglyMostGeneralFitting (q : ConjunctiveQuery S V k) (E : LabeledExamples S W k) : Prop :=
  q.Fits E ∧ ∀ q' : ConjunctiveQuery S ℕ k, q'.Fits E → q'.Contained q

/-- A CQ `q` is a *weakly most-general fitting* CQ for `E` if `q` fits `E` and every fitting
CQ `q'` with `q ⊆ q'` satisfies `q ≡ q'`. -/
def IsWeaklyMostGeneralFitting (q : ConjunctiveQuery S V k) (E : LabeledExamples S W k) : Prop :=
  q.Fits E ∧ ∀ q' : ConjunctiveQuery S ℕ k, q'.Fits E → q.Contained q' → q.Equiv q'

/-- A finite set of CQs `qs` is a *basis of most-general fitting CQs* for `E` if every `q ∈ qs`
fits `E` and every fitting CQ `q'` is contained in some `q ∈ qs`. -/
def IsBasisMostGeneralFittings (qs : Finset (ConjunctiveQuery S V k))
    (E : LabeledExamples S W k) : Prop :=
  (∀ q ∈ qs, q.Fits E) ∧ ∀ q' : ConjunctiveQuery S ℕ k, q'.Fits E → ∃ q ∈ qs, q'.Contained q

theorem IsMostSpecificFitting.fits {q : ConjunctiveQuery S V k}
    {E : LabeledExamples S W k} (h : IsMostSpecificFitting q E) : q.Fits E := h.1

theorem IsMostSpecificFitting.contained_of_fits {q : ConjunctiveQuery S V k}
    {E : LabeledExamples S W k} (h : IsMostSpecificFitting q E)
    {q' : ConjunctiveQuery S Z k} (hq' : q'.Fits E) : q.Contained q' := by
  obtain ⟨qNat, _, heq⟩ := q'.exists_equiv_nat
  exact (h.2 qNat (hq'.of_equiv heq)).trans heq.mpr

theorem IsMostSpecificFitting.of_equiv {q₁ : ConjunctiveQuery S V k}
    {q₂ : ConjunctiveQuery S Z k} {E : LabeledExamples S W k}
    (heq : q₁.Equiv q₂) (h₁ : IsMostSpecificFitting q₁ E) : IsMostSpecificFitting q₂ E :=
  ⟨h₁.1.of_equiv heq, fun q' hq' ↦ heq.mpr.trans (h₁.2 q' hq')⟩

theorem IsMostSpecificFitting.equiv_of_isMostSpecific {q₁ : ConjunctiveQuery S V k}
    {q₂ : ConjunctiveQuery S Z k} {E : LabeledExamples S W k}
    (h₁ : IsMostSpecificFitting q₁ E) (h₂ : IsMostSpecificFitting q₂ E) : q₁.Equiv q₂ :=
  ConjunctiveQuery.Equiv.mk (h₁.contained_of_fits h₂.1) (h₂.contained_of_fits h₁.1)

theorem IsStronglyMostGeneralFitting.fits {q : ConjunctiveQuery S V k}
    {E : LabeledExamples S W k} (h : IsStronglyMostGeneralFitting q E) : q.Fits E := h.1

theorem IsStronglyMostGeneralFitting.fits_contained {q : ConjunctiveQuery S V k}
    {E : LabeledExamples S W k} (h : IsStronglyMostGeneralFitting q E)
    {q' : ConjunctiveQuery S Z k} (hq' : q'.Fits E) : q'.Contained q := by
  obtain ⟨qNat, _, heq⟩ := q'.exists_equiv_nat
  exact heq.mp.trans (h.2 qNat (hq'.of_equiv heq))

theorem IsStronglyMostGeneralFitting.of_equiv {q₁ : ConjunctiveQuery S V k}
    {q₂ : ConjunctiveQuery S Z k} {E : LabeledExamples S W k}
    (heq : q₁.Equiv q₂) (h₁ : IsStronglyMostGeneralFitting q₁ E) :
    IsStronglyMostGeneralFitting q₂ E :=
  ⟨h₁.1.of_equiv heq, fun q' hq' ↦ (h₁.2 q' hq').trans heq.mp⟩

theorem IsStronglyMostGeneralFitting.equiv_of_isStronglyMostGeneral {q₁ : ConjunctiveQuery S V k}
    {q₂ : ConjunctiveQuery S Z k} {E : LabeledExamples S W k}
    (h₁ : IsStronglyMostGeneralFitting q₁ E) (h₂ : IsStronglyMostGeneralFitting q₂ E) :
    q₁.Equiv q₂ :=
  ConjunctiveQuery.Equiv.mk (h₂.fits_contained h₁.1) (h₁.fits_contained h₂.1)

theorem IsWeaklyMostGeneralFitting.fits {q : ConjunctiveQuery S V k}
    {E : LabeledExamples S W k} (h : IsWeaklyMostGeneralFitting q E) : q.Fits E := h.1

theorem IsWeaklyMostGeneralFitting.of_isStronglyMostGeneral {q : ConjunctiveQuery S V k}
    {E : LabeledExamples S W k} (h : IsStronglyMostGeneralFitting q E) :
    IsWeaklyMostGeneralFitting q E :=
  ⟨h.1, fun q' hq' hsub ↦ ConjunctiveQuery.Equiv.mk hsub (h.2 q' hq')⟩

theorem IsWeaklyMostGeneralFitting.equiv_of_fits_contained {q : ConjunctiveQuery S V k}
    {E : LabeledExamples S W k} (h : IsWeaklyMostGeneralFitting q E)
    {q' : ConjunctiveQuery S Z k} (hq' : q'.Fits E) (hsub : q.Contained q') : q.Equiv q' := by
  obtain ⟨qNat, _, heq⟩ := q'.exists_equiv_nat
  exact (h.2 qNat (hq'.of_equiv heq) (hsub.trans heq.mp)).trans heq.symm

theorem IsBasisMostGeneralFittings.exists_contained {qs : Finset (ConjunctiveQuery S V k)}
    {E : LabeledExamples S W k} (h : IsBasisMostGeneralFittings qs E)
    {q' : ConjunctiveQuery S Z k} (hq' : q'.Fits E) : ∃ q ∈ qs, q'.Contained q := by
  obtain ⟨qNat, _, heq⟩ := q'.exists_equiv_nat
  obtain ⟨q, hq, hsub⟩ := h.2 qNat (hq'.of_equiv heq)
  exact ⟨q, hq, heq.mp.trans hsub⟩

/-- If `q` is a strongly most-general fitting CQ for `E`, then `{q}` is a basis of most-general
fitting CQs for `E`. -/
theorem stronglyMostGeneral_singleton_basis {q : ConjunctiveQuery S V k}
    {E : LabeledExamples S W k} (h : IsStronglyMostGeneralFitting q E) :
    IsBasisMostGeneralFittings {q} E := by
  refine ⟨fun q' hq' ↦ ?_, fun q' hq' ↦ ⟨q, Finset.mem_singleton_self q, h.2 q' hq'⟩⟩
  rw [Finset.mem_singleton.1 hq']
  exact h.1

/-- If a basis of most-general fitting CQs is subset-minimal, then every CQ in it is a weakly
most-general fitting CQ. -/
theorem weaklyMostGeneral_of_minimal_basis {qs : Finset (ConjunctiveQuery S V k)}
    {E : LabeledExamples S W k} (hbasis : IsBasisMostGeneralFittings qs E)
    (hmin : ∀ qs' ⊂ qs, ¬ IsBasisMostGeneralFittings qs' E)
    {q : ConjunctiveQuery S V k} (hq : q ∈ qs) :
    IsWeaklyMostGeneralFitting q E := by
  classical
  refine ⟨hbasis.1 q hq, fun q' hq' hqq' ↦ ?_⟩
  obtain ⟨q₂, hq₂, hq'q₂⟩ := hbasis.2 q' hq'
  by_cases heq : q₂ = q
  · subst heq
    exact ConjunctiveQuery.Equiv.mk hqq' hq'q₂
  · exfalso
    apply hmin (qs.erase q) (Finset.erase_ssubset hq)
    refine ⟨fun r hr ↦ hbasis.1 r (Finset.mem_of_mem_erase hr), fun r hr ↦ ?_⟩
    obtain ⟨r₀, hr₀, hrr₀⟩ := hbasis.2 r hr
    by_cases hrq : r₀ = q
    · subst hrq
      exact ⟨q₂, Finset.mem_erase.2 ⟨heq, hq₂⟩, hrr₀.trans (hqq'.trans hq'q₂)⟩
    · exact ⟨r₀, Finset.mem_erase.2 ⟨hrq, hr₀⟩, hrr₀⟩

/-- If a strongly most-general fitting CQ exists for `E`, then it is equivalent to every weakly
most-general fitting CQ for `E` (and hence every weakly most-general fitting CQ is strongly
most-general). -/
theorem stronglyMostGeneral_equiv_weaklyMostGeneral {q₀ : ConjunctiveQuery S V k}
    {q : ConjunctiveQuery S Z k} {E : LabeledExamples S W k}
    (h₀ : IsStronglyMostGeneralFitting q₀ E) (hw : IsWeaklyMostGeneralFitting q E) :
    q.Equiv q₀ :=
  hw.equiv_of_fits_contained h₀.1 (h₀.fits_contained hw.1)

theorem stronglyMostGeneral_of_weaklyMostGeneral_of_exists {q₀ : ConjunctiveQuery S V k}
    {q : ConjunctiveQuery S Z k} {E : LabeledExamples S W k}
    (h₀ : IsStronglyMostGeneralFitting q₀ E) (hw : IsWeaklyMostGeneralFitting q E) :
    IsStronglyMostGeneralFitting q E :=
  h₀.of_equiv (stronglyMostGeneral_equiv_weaklyMostGeneral h₀ hw).symm

/-- A most-specific fitting CQ `q` and a basis of most-general fitting CQs `qs` completely
describe the space of fitting CQs: `q'` fits `E` iff `q ⊆ q'` and `q' ⊆ qᵢ` for some `qᵢ ∈ qs`. -/
theorem fits_iff_between_mostSpecific_and_basis {q : ConjunctiveQuery S V k}
    {qs : Finset (ConjunctiveQuery S Z k)} {V' : Type*} {E : LabeledExamples S W k}
    (hms : IsMostSpecificFitting q E) (hmg : IsBasisMostGeneralFittings qs E)
    (q' : ConjunctiveQuery S V' k) :
    (q.Contained q' ∧ ∃ qᵢ ∈ qs, q'.Contained qᵢ) ↔ q'.Fits E := by
  constructor
  · rintro ⟨h1, qᵢ, hqᵢ, h2⟩
    exact ConjunctiveQuery.Fits.of_contained_between hms.1 (hmg.1 qᵢ hqᵢ) h1 h2
  · intro hq'
    exact ⟨hms.contained_of_fits hq', hmg.exists_contained hq'⟩

end ExtremalDefs

section DirectProducts

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z} {k : ℕ}

/-- Binary direct product `I × J` of two database instances over the same schema `S`. -/
noncomputable def DatabaseInstance.directProduct (I : DatabaseInstance S V)
    (J : DatabaseInstance S W) : DatabaseInstance S (V × W) := by
  classical
  exact ⟨(I.facts ×ˢ J.facts).biUnion fun p ↦
    if hrel : p.1.rel = p.2.rel then
      {⟨p.1.rel, fun i ↦ (p.1.args i, p.2.args (hrel ▸ i))⟩}
    else ∅⟩

theorem DatabaseInstance.mem_directProduct_facts_iff {I : DatabaseInstance S V}
    {J : DatabaseInstance S W} {f : Fact S (V × W)} :
    f ∈ (I.directProduct J).facts ↔
      f.map Prod.fst ∈ I.facts ∧ f.map Prod.snd ∈ J.facts := by
  classical
  constructor
  · intro hf
    simp only [directProduct, Finset.mem_biUnion, Finset.mem_product] at hf
    obtain ⟨⟨f₁, f₂⟩, ⟨hf₁, hf₂⟩, hfmem⟩ := hf
    split_ifs at hfmem with hrel
    · rw [Finset.mem_singleton] at hfmem
      subst hfmem
      refine ⟨?_, ?_⟩
      · have h1 : (⟨f₁.rel, fun i ↦ (f₁.args i, f₂.args (hrel ▸ i))⟩ : Fact S (V × W)).map
            Prod.fst = f₁ := by
          cases f₁
          rfl
        rwa [h1]
      · cases f₁ with
        | mk r₁ a₁ =>
          cases f₂ with
          | mk r₂ a₂ =>
            dsimp only at hrel
            subst hrel
            exact hf₂
    · exact (Finset.notMem_empty _ hfmem).elim
  · rintro ⟨hf₁, hf₂⟩
    simp only [directProduct, Finset.mem_biUnion, Finset.mem_product]
    refine ⟨(f.map Prod.fst, f.map Prod.snd), ⟨hf₁, hf₂⟩, ?_⟩
    simp only [Fact.map_rel, ↓reduceDIte, Finset.mem_singleton]
    cases f
    rfl

/-- Helper: finite set of all `R`-facts in a database instance `I`. -/
private noncomputable def relFacts (I : DatabaseInstance S V) (r : S.Rel) :
    Finset (Fin (S.arity r) → V) := by
  classical
  exact I.facts.biUnion fun f ↦
    if hrel : f.rel = r then {fun i ↦ f.args (hrel ▸ i)} else ∅

private theorem mem_relFacts_iff {I : DatabaseInstance S V} {r : S.Rel}
    {a : Fin (S.arity r) → V} :
    a ∈ relFacts I r ↔ (⟨r, a⟩ : Fact S V) ∈ I.facts := by
  classical
  constructor
  · intro ha
    simp only [relFacts, Finset.mem_biUnion] at ha
    obtain ⟨f, hf, hmem⟩ := ha
    split_ifs at hmem with hrel
    · rw [Finset.mem_singleton] at hmem
      subst hmem
      cases f with
      | mk rf af =>
        dsimp only at hrel
        subst hrel
        exact hf
    · exact (Finset.notMem_empty _ hmem).elim
  · intro hf
    simp only [relFacts, Finset.mem_biUnion]
    exact ⟨⟨r, a⟩, hf, by simp⟩

/-- Direct product `∏ j : ι, I j` of a finite family of database instances over a finite
schema `S`. When `ι` is empty, this yields the one-element terminal instance over `S`. -/
noncomputable def directProductFamily {ι : Type*} (I : ι → DatabaseInstance S V)
    [Fintype S.Rel] [Fintype ι] : DatabaseInstance S (ι → V) := by
  classical
  exact ⟨Finset.univ.biUnion fun r : S.Rel ↦
    (Fintype.piFinset fun j : ι ↦ relFacts (I j) r).image fun t ↦
      ⟨r, fun i j ↦ t j i⟩⟩

theorem mem_directProductFamily_facts_iff {ι : Type*} (I : ι → DatabaseInstance S V)
    [Fintype S.Rel] [Fintype ι] {f : Fact S (ι → V)} :
    f ∈ (directProductFamily I).facts ↔
      ∀ j : ι, f.map (fun x ↦ x j) ∈ (I j).facts := by
  classical
  constructor
  · intro hf j
    simp only [directProductFamily, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hf
    obtain ⟨r, t, ht, rfl⟩ := hf
    have htj : t j ∈ relFacts (I j) r := (Fintype.mem_piFinset.1 ht) j
    exact mem_relFacts_iff.1 htj
  · intro hf
    simp only [directProductFamily, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    refine ⟨f.rel, fun j i ↦ f.args i j, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      exact mem_relFacts_iff.2 (hf j)
    · cases f
      rfl

/-- Direct product instance of a finite set `Epos` of positive data examples over a finite
schema `S`. -/
noncomputable def directProductInstance (Epos : Finset (DataExample S V k)) [Fintype S.Rel] :
    DatabaseInstance S (Epos → V) :=
  directProductFamily (fun e : Epos ↦ e.1.inst)

theorem mem_directProductInstance_facts_iff (Epos : Finset (DataExample S V k)) [Fintype S.Rel]
    {f : Fact S (Epos → V)} :
    f ∈ (directProductInstance Epos).facts ↔
      ∀ e : Epos, f.map (fun x ↦ x e) ∈ e.1.inst.facts :=
  mem_directProductFamily_facts_iff _

/-- The distinguished tuple `⟨a_e⟩_{e ∈ E⁺}` of the direct product of `Epos`. -/
def directProductTuple (Epos : Finset (DataExample S V k)) : Fin k → (Epos → V) :=
  fun i e ↦ e.1.tuple i

/-- The direct product data example `∏_{e ∈ E⁺} e`, given well-definedness (every coordinate of
the distinguished tuple lies in the active domain of the product instance). -/
noncomputable def directProductExample (Epos : Finset (DataExample S V k)) [Fintype S.Rel]
    (hwell : ∀ i, directProductTuple Epos i ∈ (directProductInstance Epos).adom) :
    DataExample S (Epos → V) k where
  inst := directProductInstance Epos
  tuple := directProductTuple Epos
  tuple_mem_adom := hwell

/-- Projection homomorphism from the direct product `∏_{e ∈ E⁺} e` to any factor `e ∈ E⁺`. -/
noncomputable def directProductProj (Epos : Finset (DataExample S V k)) [Fintype S.Rel]
    (hwell : ∀ i, directProductTuple Epos i ∈ (directProductInstance Epos).adom)
    (e : Epos) : ExampleHom (directProductExample Epos hwell) e.1 :=
  ExampleHom.ofFun (fun x ↦ x e)
    (fun _ hf ↦ ((mem_directProductInstance_facts_iff Epos).1 hf) e)
    (fun _ ↦ rfl)

/-- Universal property of the direct product of data examples: `(J', b') → ∏_{e ∈ E⁺} e` iff
`(J', b') → e` for every `e ∈ E⁺`. -/
theorem hom_directProductExample_iff (Epos : Finset (DataExample S V k)) [Fintype S.Rel]
    (hwell : ∀ i, directProductTuple Epos i ∈ (directProductInstance Epos).adom)
    (e' : DataExample S W k) :
    e'.Hom (directProductExample Epos hwell) ↔ ∀ e ∈ Epos, e'.Hom e := by
  constructor
  · intro h e he
    exact h.trans (DataExample.Hom.of_hom (directProductProj Epos hwell ⟨e, he⟩))
  · intro hall
    classical
    have hs : ∀ e : Epos, ExampleHom e' e.1 := fun e ↦ (hall e.1 e.2).nonempty.some
    refine DataExample.Hom.of_hom ⟨⟨fun x ↦ ⟨fun e ↦ ((hs e).toFun x).1, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨f, hf, i, hfx⟩ := DatabaseInstance.mem_adom_iff.1 x.2
      have hprod : (⟨f.rel, fun j e ↦
          ((hs e).toFun ⟨f.args j, e'.inst.arg_mem_adom hf j⟩).1⟩ :
          Fact S (Epos → V)) ∈ (directProductInstance Epos).facts := by
        rw [mem_directProductInstance_facts_iff]
        intro e
        exact (hs e).map_fact f hf
      have hsub : (⟨f.args i, e'.inst.arg_mem_adom hf i⟩ : e'.inst.adom) = x := Subtype.ext hfx
      rw [← hsub]
      exact (directProductInstance Epos).arg_mem_adom hprod i
    · intro f hf
      change _ ∈ (directProductInstance Epos).facts
      rw [mem_directProductInstance_facts_iff]
      intro e
      exact (hs e).map_fact f hf
    · intro i
      funext e
      exact (hs e).map_tuple i

/-- Whenever some safe CQ `q` fits all examples in `E⁺`, the distinguished tuple of the direct
product lies in its active domain, so `∏_{e ∈ E⁺} e` is a well-defined data example. -/
theorem directProductTuple_mem_adom_of_forall_eval
    {Epos : Finset (DataExample S V k)} {q : ConjunctiveQuery S W k}
    (hpos : ∀ e ∈ Epos, q.Eval e.inst e.tuple) [Fintype S.Rel] :
    ∀ i, directProductTuple Epos i ∈ (directProductInstance Epos).adom := by
  classical
  have hs : ∀ e : Epos, ExampleHom q.canonicalExample e.1 :=
    fun e ↦ ((q.eval_iff_hom e.1).1 (hpos e.1 e.2)).nonempty.some
  intro i
  obtain ⟨f, hf, p, hfp⟩ := DatabaseInstance.mem_adom_iff.1 (q.canonicalExample.tuple_mem_adom i)
  let g : Fact S (Epos → V) :=
    ⟨f.rel, fun j e ↦ ((hs e).toFun ⟨f.args j, q.canonicalExample.inst.arg_mem_adom hf j⟩).1⟩
  have hg : g ∈ (directProductInstance Epos).facts := by
    rw [mem_directProductInstance_facts_iff]
    intro e
    exact (hs e).map_fact f hf
  refine DatabaseInstance.mem_adom_iff.2 ⟨g, hg, p, ?_⟩
  funext e
  have hsub : (⟨f.args p, q.canonicalExample.inst.arg_mem_adom hf p⟩ :
      q.canonicalExample.inst.adom) =
      ⟨q.canonicalExample.tuple i, q.canonicalExample.tuple_mem_adom i⟩ := Subtype.ext hfp
  change ((hs e).toFun ⟨f.args p, q.canonicalExample.inst.arg_mem_adom hf p⟩).1 = e.1.tuple i
  rw [hsub]
  exact (hs e).map_tuple i

/-- For a singleton `E⁺ = {e₀}`, the direct product is well-defined and homomorphically
equivalent to `e₀`. -/
theorem directProductExample_singleton_homEquiv (e₀ : DataExample S V k) [Fintype S.Rel]
    (hwell : ∀ i, directProductTuple ({e₀} : Finset _) i ∈ (directProductInstance {e₀}).adom) :
    (directProductExample {e₀} hwell).HomEquiv e₀ := by
  refine DataExample.HomEquiv.mk
    (DataExample.Hom.of_hom (directProductProj {e₀} hwell ⟨e₀, Finset.mem_singleton_self e₀⟩)) ?_
  rw [hom_directProductExample_iff]
  intro e he
  rw [Finset.mem_singleton.1 he]
  exact DataExample.Hom.refl e₀

end DirectProducts

section Characterizations

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z} {k : ℕ}

/-- **Theorem 2** (`thm:most-specific-fitting-chara`, ten Cate et al. PODS 2023):
For a finite schema `S`, a CQ `q` is a most-specific fitting CQ for `E = (E⁺, E⁻)` iff `q`
fits `E` and `q` is equivalent to the canonical CQ of the direct product `∏_{e ∈ E⁺} e`
(which is well-defined whenever `q` fits `E`). -/
theorem most_specific_fitting_iff (q : ConjunctiveQuery S V k) (E : LabeledExamples S W k)
    [Fintype S.Rel] :
    IsMostSpecificFitting q E ↔
      q.Fits E ∧ ∃ hwell, q.Equiv (directProductExample E.pos hwell).canonicalCQ := by
  constructor
  · intro hms
    have hwell := directProductTuple_mem_adom_of_forall_eval (fun e he ↦ hms.1.pos_eval he)
    let p := directProductExample E.pos hwell
    have hq_to_p : q.canonicalExample.Hom p :=
      (hom_directProductExample_iff E.pos hwell q.canonicalExample).2
        fun e he ↦ (q.eval_iff_hom e).1 (hms.1.pos_eval he)
    have hp_sub_q : p.canonicalCQ.Contained q :=
      (p.canonicalCQ_contained_iff_hom q).2 hq_to_p
    have hp_fits : p.canonicalCQ.Fits E :=
      ConjunctiveQuery.Fits.mk
        (fun e he ↦ (p.canonicalCQ_eval_iff_hom e).2
          (DataExample.Hom.of_hom (directProductProj E.pos hwell ⟨e, he⟩)))
        (fun e he hpe ↦ hms.1.neg_not_eval he (hp_sub_q.eval_of_eval hpe))
    have hq_sub_p : q.Contained p.canonicalCQ := hms.contained_of_fits hp_fits
    exact ⟨hms.1, hwell, ConjunctiveQuery.Equiv.mk hq_sub_p hp_sub_q⟩
  · rintro ⟨hqfits, hwell, heq⟩
    let p := directProductExample E.pos hwell
    refine ⟨hqfits, fun q' hq'fits ↦ ?_⟩
    have hq'_to_p : q'.canonicalExample.Hom p :=
      (hom_directProductExample_iff E.pos hwell q'.canonicalExample).2
        fun e he ↦ (q'.eval_iff_hom e).1 (hq'fits.pos_eval he)
    have hp_sub_q' : p.canonicalCQ.Contained q' :=
      (p.canonicalCQ_contained_iff_hom q').2 hq'_to_p
    exact heq.mp.trans hp_sub_q'

/-- Whenever a collection of labeled examples `E` over a finite schema admits some fitting CQ,
it admits a most-specific fitting CQ (with variables in `ℕ`). -/
theorem exists_mostSpecificFitting_of_exists_fitting (E : LabeledExamples S W k) [Finite S.Rel]
    (hex : ∃ q : ConjunctiveQuery S V k, q.Fits E) :
    ∃ q : ConjunctiveQuery S ℕ k, IsMostSpecificFitting q E := by
  have : Fintype S.Rel := Fintype.ofFinite S.Rel
  obtain ⟨q₀, hq₀⟩ := hex
  have hwell := directProductTuple_mem_adom_of_forall_eval (fun e he ↦ hq₀.pos_eval he)
  let p := directProductExample E.pos hwell
  have hq₀_to_p : q₀.canonicalExample.Hom p :=
    (hom_directProductExample_iff E.pos hwell q₀.canonicalExample).2
      fun e he ↦ (q₀.eval_iff_hom e).1 (hq₀.pos_eval he)
  have hp_sub_q₀ : p.canonicalCQ.Contained q₀ :=
    (p.canonicalCQ_contained_iff_hom q₀).2 hq₀_to_p
  have hp_fits : p.canonicalCQ.Fits E :=
    ConjunctiveQuery.Fits.mk
      (fun e he ↦ (p.canonicalCQ_eval_iff_hom e).2
        (DataExample.Hom.of_hom (directProductProj E.pos hwell ⟨e, he⟩)))
      (fun e he hpe ↦ hq₀.neg_not_eval he (hp_sub_q₀.eval_of_eval hpe))
  obtain ⟨qNat, _, heq⟩ := p.canonicalCQ.exists_equiv_nat
  refine ⟨qNat, (most_specific_fitting_iff qNat E).2 ⟨hp_fits.of_equiv heq, hwell, heq.symm⟩⟩

/-- Section 2.2 remark (PODS 2023): over a finite schema, weak most-specific fitting CQs coincide
with most-specific fitting CQs. -/
theorem weaklyMostSpecific_iff_mostSpecific (q : ConjunctiveQuery S V k)
    (E : LabeledExamples S W k) [Finite S.Rel] :
    IsWeaklyMostSpecificFitting q E ↔ IsMostSpecificFitting q E := by
  constructor
  · intro hw
    obtain ⟨qms, hms⟩ := exists_mostSpecificFitting_of_exists_fitting E ⟨q, hw.1⟩
    exact hms.of_equiv (hw.2 qms hms.fits (hms.contained_of_fits hw.1))
  · intro hms
    exact ⟨hms.fits, fun q' hq' hsub ↦ ConjunctiveQuery.Equiv.mk hsub (hms.contained_of_fits hq')⟩

/-- **Definition 2** (Homomorphism duality relative to `(J, b)`): a pair of finite sets of data
examples `(F, D)` such that for every example `(J', b')` with `(J', b') → (J, b)`, some element
of `F` maps homomorphically to `(J', b')` iff `(J', b')` maps homomorphically to no element of
`D`. -/
def IsHomDualityRelativeTo {V₁ : Type*} {V₂ : Type*}
    (eJ : DataExample S V k) (F : Finset (DataExample S V₁ k))
    (D : Finset (DataExample S V₂ k)) : Prop :=
  ∀ e' : DataExample S ℕ k, e'.Hom eJ →
    ((∃ f ∈ F, f.Hom e') ↔ ∀ d ∈ D, ¬ e'.Hom d)

theorem IsHomDualityRelativeTo.mk {V₁ : Type*} {V₂ : Type*}
    {eJ : DataExample S V k} {F : Finset (DataExample S V₁ k)}
    {D : Finset (DataExample S V₂ k)}
    (h : ∀ e' : DataExample S ℕ k, e'.Hom eJ → ((∃ f ∈ F, f.Hom e') ↔ ∀ d ∈ D, ¬ e'.Hom d)) :
    IsHomDualityRelativeTo eJ F D :=
  h

theorem IsHomDualityRelativeTo.iff_of_hom {V₁ V₂ : Type*} {eJ : DataExample S V k}
    {F : Finset (DataExample S V₁ k)} {D : Finset (DataExample S V₂ k)}
    (hdual : IsHomDualityRelativeTo eJ F D) {e' : DataExample S Z k} (he' : e'.Hom eJ) :
    (∃ f ∈ F, f.Hom e') ↔ ∀ d ∈ D, ¬ e'.Hom d := by
  obtain ⟨eNat, _, heq⟩ := e'.exists_iso_nat
  have hiff := hdual eNat (heq.mpr.trans he')
  constructor
  · rintro ⟨f, hf, hfe'⟩ d hd he'd
    exact (hiff.1 ⟨f, hf, hfe'.trans heq.mp⟩) d hd (heq.mpr.trans he'd)
  · intro hno
    have hnoNat : ∀ d ∈ D, ¬ eNat.Hom d := fun d hd hnd ↦ hno d hd (heq.mp.trans hnd)
    obtain ⟨f, hf, hfn⟩ := hiff.2 hnoNat
    exact ⟨f, hf, hfn.trans heq.mpr⟩

theorem IsHomDualityRelativeTo.of_homEquiv {V₁ V₂ : Type*} {eJ₁ : DataExample S V k}
    {eJ₂ : DataExample S W k} {F : Finset (DataExample S V₁ k)}
    {D : Finset (DataExample S V₂ k)} (heq : eJ₁.HomEquiv eJ₂)
    (hdual : IsHomDualityRelativeTo eJ₁ F D) : IsHomDualityRelativeTo eJ₂ F D :=
  fun e' he' ↦ hdual e' (he'.trans heq.mpr)

/-- Helper: finite set of canonical examples of a finite set of CQs. -/
noncomputable def canonicalExamples (qs : Finset (ConjunctiveQuery S V k)) :
    Finset (DataExample S V k) := by
  classical
  exact qs.image ConjunctiveQuery.canonicalExample

theorem mem_canonicalExamples_iff {qs : Finset (ConjunctiveQuery S V k)}
    {e : DataExample S V k} :
    e ∈ canonicalExamples qs ↔ ∃ q ∈ qs, q.canonicalExample = e := by
  classical
  simp only [canonicalExamples, Finset.mem_image]

/-- **Theorem 3** (`thm:most-general-fitting-chara`, ten Cate et al. PODS 2023):
For a finite schema `S`, a finite set of CQs `qs` is a basis of most-general fitting CQs for
`E = (E⁺, E⁻)` iff every `q ∈ qs` fits `E` and `({e_q | q ∈ qs}, E⁻)` is a homomorphism duality
relative to `∏_{e ∈ E⁺} e` (when `∏_{e ∈ E⁺} e` is well-defined). -/
theorem basis_most_general_fitting_iff (qs : Finset (ConjunctiveQuery S V k))
    (E : LabeledExamples S W k) [Fintype S.Rel]
    (hwell : ∀ i, directProductTuple E.pos i ∈ (directProductInstance E.pos).adom) :
    IsBasisMostGeneralFittings qs E ↔
      (∀ q ∈ qs, q.Fits E) ∧
        IsHomDualityRelativeTo (directProductExample E.pos hwell)
          (canonicalExamples qs) E.neg := by
  let p := directProductExample E.pos hwell
  constructor
  · rintro ⟨hallFits, hbasis⟩
    refine ⟨hallFits, fun e' he'p ↦ ?_⟩
    have he'_pos : ∀ e ∈ E.pos, e'.canonicalCQ.Eval e.inst e.tuple :=
      fun e he ↦ (e'.canonicalCQ_eval_iff_hom e).2
        ((hom_directProductExample_iff E.pos hwell e').1 he'p e he)
    constructor
    · rintro ⟨f, hf, hfe'⟩ d hd he'd
      obtain ⟨q, hq, rfl⟩ := mem_canonicalExamples_iff.1 hf
      exact (hallFits q hq).neg_not_eval hd ((q.eval_iff_hom d).2 (hfe'.trans he'd))
    · intro hno
      have he'_fits : e'.canonicalCQ.Fits E :=
        ConjunctiveQuery.Fits.mk he'_pos
          (fun d hd hdEval ↦ hno d hd ((e'.canonicalCQ_eval_iff_hom d).1 hdEval))
      obtain ⟨q, hq, hsub⟩ := hbasis e'.canonicalCQ he'_fits
      exact ⟨q.canonicalExample, mem_canonicalExamples_iff.2 ⟨q, hq, rfl⟩,
        (e'.canonicalCQ_contained_iff_hom q).1 hsub⟩
  · rintro ⟨hallFits, hdual⟩
    refine ⟨hallFits, fun q' hq'fits ↦ ?_⟩
    have hq'_to_p : q'.canonicalExample.Hom p :=
      (hom_directProductExample_iff E.pos hwell q'.canonicalExample).2
        fun e he ↦ (q'.eval_iff_hom e).1 (hq'fits.pos_eval he)
    have hno : ∀ d ∈ E.neg, ¬ q'.canonicalExample.Hom d :=
      fun d hd hhom ↦ hq'fits.neg_not_eval hd ((q'.eval_iff_hom d).2 hhom)
    obtain ⟨f, hf, hfq'⟩ := (hdual q'.canonicalExample hq'_to_p).2 hno
    obtain ⟨q, hq, rfl⟩ := mem_canonicalExamples_iff.1 hf
    exact ⟨q, hq, (ConjunctiveQuery.contained_iff_hom q' q).2 hfq'⟩

/-- Strongly most-general specialization of Theorem 3 (Section 2.2): `q` is a strongly
most-general fitting CQ for `E` iff `q` fits `E` and `({e_q}, E⁻)` is a homomorphism duality
relative to `∏_{e ∈ E⁺} e`. -/
theorem strongly_most_general_fitting_iff (q : ConjunctiveQuery S V k)
    (E : LabeledExamples S W k) [Fintype S.Rel] :
    IsStronglyMostGeneralFitting q E ↔
      q.Fits E ∧ ∃ hwell,
        IsHomDualityRelativeTo (directProductExample E.pos hwell)
          {q.canonicalExample} E.neg := by
  have hcan : canonicalExamples {q} = {q.canonicalExample} := by
    ext e
    simp only [mem_canonicalExamples_iff, Finset.mem_singleton, exists_eq_left]
    exact eq_comm
  constructor
  · intro hsmg
    have hwell := directProductTuple_mem_adom_of_forall_eval (fun e he ↦ hsmg.1.pos_eval he)
    have hbasis := (basis_most_general_fitting_iff {q} E hwell).1
      (stronglyMostGeneral_singleton_basis hsmg)
    rw [hcan] at hbasis
    exact ⟨hsmg.1, hwell, hbasis.2⟩
  · rintro ⟨hqfits, hwell, hdual⟩
    have hbasis := (basis_most_general_fitting_iff {q} E hwell).2
      ⟨fun r hr ↦ by rw [Finset.mem_singleton.1 hr]; exact hqfits, hcan.symm ▸ hdual⟩
    refine ⟨hqfits, fun q' hq' ↦ ?_⟩
    obtain ⟨r, hr, hsub⟩ := hbasis.2 q' hq'
    rw [Finset.mem_singleton.1 hr] at hsub
    exact hsub

/-- Singleton-positive specialization of Theorem 3 (used directly in Theorem 4): when
`E⁺ = {e₀}`, `q` is a strongly most-general fitting CQ for `E` iff `q` fits `E` and
`({e_q}, E⁻)` is a homomorphism duality relative to `e₀`. -/
theorem strongly_most_general_fitting_iff_of_pos_singleton (q : ConjunctiveQuery S V k)
    (e₀ : DataExample S W k) (Eneg : Finset (DataExample S W k)) :
    IsStronglyMostGeneralFitting q ⟨{e₀}, Eneg⟩ ↔
      q.Fits ⟨{e₀}, Eneg⟩ ∧ IsHomDualityRelativeTo e₀ {q.canonicalExample} Eneg := by
  constructor
  · intro hsmg
    refine ⟨hsmg.1, fun e' he'e₀ ↦ ?_⟩
    constructor
    · rintro ⟨f, hf, hfe'⟩ d hd he'd
      rw [Finset.mem_singleton.1 hf] at hfe'
      exact hsmg.1.neg_not_eval hd ((q.eval_iff_hom d).2 (hfe'.trans he'd))
    · intro hno
      have he'_fits : e'.canonicalCQ.Fits ⟨{e₀}, Eneg⟩ :=
        ConjunctiveQuery.Fits.mk
          (fun e he ↦ by
            rw [Finset.mem_singleton.1 he]
            exact (e'.canonicalCQ_eval_iff_hom e₀).2 he'e₀)
          (fun d hd hdEval ↦ hno d hd ((e'.canonicalCQ_eval_iff_hom d).1 hdEval))
      exact ⟨q.canonicalExample, Finset.mem_singleton_self _,
        (e'.canonicalCQ_contained_iff_hom q).1 (hsmg.2 e'.canonicalCQ he'_fits)⟩
  · rintro ⟨hqfits, hdual⟩
    refine ⟨hqfits, fun q' hq'fits ↦ ?_⟩
    have hq'_to_e₀ : q'.canonicalExample.Hom e₀ :=
      (q'.eval_iff_hom e₀).1 (hq'fits.pos_eval (Finset.mem_singleton_self e₀))
    have hno : ∀ d ∈ Eneg, ¬ q'.canonicalExample.Hom d :=
      fun d hd hhom ↦ hq'fits.neg_not_eval hd ((q'.eval_iff_hom d).2 hhom)
    obtain ⟨f, hf, hfq'⟩ := (hdual q'.canonicalExample hq'_to_e₀).2 hno
    rw [Finset.mem_singleton.1 hf] at hfq'
    exact (ConjunctiveQuery.contained_iff_hom q' q).2 hfq'

end Characterizations

end Papers.arxiv_2312_03407
