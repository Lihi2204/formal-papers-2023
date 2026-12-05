module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.ArrowTripos
public import Mathlib.Order.PFilter

/-!
# Subtriposes Induced by Nuclei and Locale Filters (`arXiv:2308.14096v5`)

Formalizes the locale separator-filter converse, nucleus laws, subtripos inclusion `P_j → P`,
equivalent presentations `P^j` and `\overline{P}^j`, explicit connectives, quantifiers, and
generic element `j`, and a non-vacuity witness on `diamondArrowAlgebra` for Benno van den Berg
and Marcus Briet, *"Arrow algebras"* (`arXiv:2308.14096v5`), verified under standard Lean axioms.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex`
(`arXiv:2308.14096v5`):
- Section 2.2.1 (line 175): locale separator-filter converse
  (`isImplicativeSeparator_ofFrame_iff`, `exists_pFilter_of_isImplicativeSeparator`).
- Section 6 (`{geometricmorphism}`–`{connectivesinPj}`, lines 1056–1162):
  - `{inclusionoftriposes}` (lines 1065–1066): full / preorder-reflecting direct image in
    `subalgebraTriposInclusion`.
  - `{subtriposfromnucleus}` (lines 1070–1072, 1093–1107): subtripos inclusion `P_j → P` avoiding
    the unproved full-separator claim on `S^X` at line 1093 (`subalgebraTriposInclusion`).
  - `{morenuclproperties}` (lines 1076–1081): meet and infimum nucleus laws.
  - `{nucltripagain}` (lines 1115–1124) and `{nucltripagainplus}` (lines 1128–1132, using
    `\overline{P}^j`): equivalent presentations `subtriposSetTripos` and
    `subtriposFixedSetTripos`.
  - `{connectivesinPj}` (lines 1135–1162): connectives, quantifiers, and generic element `j` in
    `P^j`.
-/

public section

namespace Papers.arxiv_2308_14096

universe u v w

/-! ### Locale Converse: Separators Coincide with Order Filters (Section 2.2.1) -/

section LocaleConverse

/-- On a locale (`Order.Frame`), `S` is an implicative separator iff it contains `⊤`, is closed
under binary meets `⊓`, and is upward closed. -/
theorem isImplicativeSeparator_ofFrame_iff (L : Type u) [Order.Frame L] (S : Set L) :
    (ImplicativeStructure.ofFrame L).IsImplicativeSeparator S ↔
      ⊤ ∈ S ∧ (∀ a b, a ∈ S → b ∈ S → a ⊓ b ∈ S) ∧ (∀ a b, a ∈ S → a ≤ b → b ∈ S) := by
  refine ((ImplicativeStructure.ofFrame L).isImplicativeSeparator_iff (S := S)).trans ?_
  constructor
  · rintro ⟨hup, hmp, hk, _⟩
    have htop : ⊤ ∈ S := hup hk ((ImplicativeStructure.ofFrame_le_iff L).mpr le_top)
    refine ⟨htop, fun a b ha hb ↦ ?_,
      fun a b ha hab ↦ hup ha ((ImplicativeStructure.ofFrame_le_iff L).mpr hab)⟩
    have hle : (⊤ : L) ≤ a ⇨ (b ⇨ (a ⊓ b)) := by rw [le_himp_iff, top_inf_eq, le_himp_iff]
    exact hmp (hmp (hup htop ((ImplicativeStructure.ofFrame_le_iff L).mpr hle)) ha) hb
  · rintro ⟨htop, hinf, hup⟩
    let hp : Order.IsPFilter S := Order.IsPFilter.of_def ⟨⊤, htop⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, hinf a b ha hb, inf_le_left, inf_le_right⟩)
      (fun {x y} hxy hx ↦ hup x y hx hxy)
    exact ((ImplicativeStructure.ofFrame L).isImplicativeSeparator_iff (S := S)).mp
      (ImplicativeAlgebra.ofFramePFilter L hp.toPFilter).isImplicativeSeparator

/-- Every implicative separator `S` on a locale `L` is the underlying set of an `Order.PFilter L`.
-/
theorem exists_pFilter_of_isImplicativeSeparator (L : Type u) [Order.Frame L] {S : Set L}
    (hS : (ImplicativeStructure.ofFrame L).IsImplicativeSeparator S) :
    ∃ F : Order.PFilter L, (F : Set L) = S := by
  obtain ⟨htop, hinf, hup⟩ := (isImplicativeSeparator_ofFrame_iff L S).mp hS
  exact ⟨(Order.IsPFilter.of_def ⟨⊤, htop⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, hinf a b ha hb, inf_le_left, inf_le_right⟩)
    (fun {x y} hxy hx ↦ hup x y hx hxy)).toPFilter, rfl⟩

end LocaleConverse

/-! ### Private Uniform Nucleus Helpers -/

private theorem piUniform_j_mono {A : ArrowAlgebra.{u}} {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I : Type w} {α β : I → A.carrier}
    (h : (A.piUniformPreHeyting I).le α β) :
    (A.piUniformPreHeyting I).le (j ∘ α) (j ∘ β) := by
  rw [ArrowAlgebra.piUniformPreHeyting_le_iff] at h ⊢
  exact sep_closed_under_limited_mp A (fun i ↦ A.himp (α i) (β i)) (fun i ↦ j (α i))
    (fun i ↦ j (β i)) (A.mem_sep_of_le hj.map_himp_himp_sep
      (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (α i)) (A.iInf_le _ (β i)))) h

private theorem piUniform_le_j_comp {A : ArrowAlgebra.{u}} {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I : Type w} (α : I → A.carrier) :
    (A.piUniformPreHeyting I).le α (j ∘ α) :=
  (A.piUniformPreHeyting_le_iff I).mpr
    (A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun i ↦ A.iInf_le _ (α i)))

private theorem piUniform_jj_le_j {A : ArrowAlgebra.{u}} {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I : Type w} (α : I → A.carrier) :
    (A.piUniformPreHeyting I).le (j ∘ (j ∘ α)) (j ∘ α) :=
  (A.piUniformPreHeyting_le_iff I).mpr
    (A.mem_sep_of_le hj.idem_sep (A.le_iInf fun i ↦ A.iInf_le _ (α i)))

/-! ### Further Nucleus Properties (`{morenuclproperties}`) -/

section MoreNucleusProperties

/-- Every nucleus satisfies `⨅ a b, j (a × b) → (j a × j b) ∈ A.sep`. -/
theorem ArrowAlgebra.IsNucleus.iInf_j_meet_himp_mem {A : ArrowAlgebra.{u}}
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) :
    (A.iInf fun a ↦ A.iInf fun b ↦ A.himp (j (A.meet a b)) (A.meet (j a) (j b))) ∈ A.sep := by
  let P := A.carrier × A.carrier
  have hj₁ := sep_closed_under_limited_mp A (fun p : P ↦ A.himp (A.meet p.1 p.2) p.1)
    (fun p ↦ j (A.meet p.1 p.2)) (fun p ↦ j p.1) (A.mem_sep_of_le hj.map_himp_himp_sep
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ (A.meet p.1 p.2)) (A.iInf_le _ p.1)))
    (A.mem_sep_of_le A.iInf_meet_proj₁_mem
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ p.2)))
  have hj₂ := sep_closed_under_limited_mp A (fun p : P ↦ A.himp (A.meet p.1 p.2) p.2)
    (fun p ↦ j (A.meet p.1 p.2)) (fun p ↦ j p.2) (A.mem_sep_of_le hj.map_himp_himp_sep
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ (A.meet p.1 p.2)) (A.iInf_le _ p.2)))
    (A.mem_sep_of_le A.iInf_meet_proj₂_mem
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ p.2)))
  have hpair : (A.iInf fun p : P ↦ A.himp (A.himp (j (A.meet p.1 p.2)) (j p.1))
      (A.himp (A.himp (j (A.meet p.1 p.2)) (j p.2))
        (A.himp (j (A.meet p.1 p.2)) (A.meet (j p.1) (j p.2))))) ∈ A.sep :=
    A.mem_sep_of_le A.iInf_meet_pair_mem (A.le_iInf fun p ↦ A.le_trans
      (A.iInf_le _ (j (A.meet p.1 p.2))) (A.le_trans (A.iInf_le _ (j p.1)) (A.iInf_le _ (j p.2))))
  have hres := sep_closed_under_limited_mp A (fun p : P ↦ A.himp (j (A.meet p.1 p.2)) (j p.2))
    (fun p ↦ j (A.meet p.1 p.2)) (fun p ↦ A.meet (j p.1) (j p.2))
    (sep_closed_under_limited_mp A (fun p : P ↦ A.himp (j (A.meet p.1 p.2)) (j p.1))
      (fun p ↦ A.himp (j (A.meet p.1 p.2)) (j p.2))
      (fun p ↦ A.himp (j (A.meet p.1 p.2)) (A.meet (j p.1) (j p.2))) hpair hj₁) hj₂
  exact A.mem_sep_of_le hres (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Every nucleus satisfies `⨅ a b, (j a × j b) → j (a × b) ∈ A.sep`. -/
theorem ArrowAlgebra.IsNucleus.iInf_meet_himp_j_mem {A : ArrowAlgebra.{u}}
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) :
    (A.iInf fun a ↦ A.iInf fun b ↦ A.himp (A.meet (j a) (j b)) (j (A.meet a b))) ∈ A.sep := by
  let P := A.carrier × A.carrier
  have hpair := sep_closed_under_limited_mp A
    (fun p : P ↦ A.himp (A.meet p.1 p.2) (A.meet p.1 p.2))
    (fun p ↦ p.1) (fun p ↦ A.himp p.2 (A.meet p.1 p.2))
    (A.mem_sep_of_le A.iInf_himp_curry_mem (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1)
      (A.le_trans (A.iInf_le _ p.2) (A.iInf_le _ (A.meet p.1 p.2)))))
    (A.mem_sep_of_le A.iComb_mem (A.le_iInf fun p ↦ A.toArrowStructure.iComb_le (A.meet p.1 p.2)))
  have h1 := sep_closed_under_limited_mp A
    (fun p : P ↦ A.himp p.1 (A.himp p.2 (A.meet p.1 p.2)))
    (fun p ↦ j p.1) (fun p ↦ j (A.himp p.2 (A.meet p.1 p.2)))
    (A.mem_sep_of_le hj.map_himp_himp_sep (A.le_iInf fun p ↦
      A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ (A.himp p.2 (A.meet p.1 p.2))))) hpair
  have h2 := A.bComb_mp (fun p : P ↦ j p.1) (fun p ↦ j (A.himp p.2 (A.meet p.1 p.2)))
    (fun p ↦ A.himp (j p.2) (j (A.meet p.1 p.2))) (A.mem_sep_of_le hj.j_himp_le_sep
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.2) (A.iInf_le _ (A.meet p.1 p.2)))) h1
  have hres := sep_closed_under_limited_mp A
    (fun p : P ↦ A.himp (j p.1) (A.himp (j p.2) (j (A.meet p.1 p.2))))
    (fun p ↦ A.meet (j p.1) (j p.2)) (fun p ↦ j (A.meet p.1 p.2))
    (A.mem_sep_of_le A.iInf_himp_uncurry_mem (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ (j p.1))
      (A.le_trans (A.iInf_le _ (j p.2)) (A.iInf_le _ (j (A.meet p.1 p.2)))))) h2
  exact A.mem_sep_of_le hres (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Every nucleus satisfies `j (⨅ X) ≤ ⨅ (j '' X)`. -/
theorem ArrowAlgebra.IsNucleus.j_sInf_le {A : ArrowAlgebra.{u}} {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) (X : Set A.carrier) : A.le (j (A.sInf X)) (A.sInf (j '' X)) := by
  refine A.le_sInf ?_; rintro _ ⟨x, hx, rfl⟩; exact hj.mono (A.sInf_le hx)

/-- Indexed form of `j_sInf_le`: `j (⨅ i, f i) ≤ ⨅ i, j (f i)`. -/
theorem ArrowAlgebra.IsNucleus.j_iInf_le {A : ArrowAlgebra.{u}} {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {ι : Sort*} (f : ι → A.carrier) :
    A.le (j (A.iInf f)) (A.iInf fun i ↦ j (f i)) :=
  A.le_iInf fun i ↦ hj.mono (A.iInf_le f i)

end MoreNucleusProperties

/-! ### Subtripos Induced by a Nucleus (`{subtriposfromnucleus}`) -/

section SubtriposInclusion

/-- Characterization of the fiber preorder in `(A.subalgebra j hj).piUniformPreHeyting I`
without assuming `piUniformSep` is a full separator. -/
theorem ArrowAlgebra.subalgebra_piUniformPreHeyting_le_iff (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) (I : Type w) {α β : I → A.carrier} :
    ((A.subalgebra j hj).piUniformPreHeyting I).le α β ↔
      (A.iInf fun i ↦ A.himp (α i) (j (β i))) ∈ A.sep := by
  refine ((A.subalgebra j hj).piUniformPreHeyting_le_iff I (φ := α) (ψ := β)).trans ?_
  rw [ArrowAlgebra.subalgebra_sep]
  refine (ArrowAlgebra.mem_nucleusSep_iff (A := A) (j := j)
    (a := (A.toArrowStructure.nucleusArrowStructure j hj.mono).iInf fun i ↦
      A.himp (α i) (j (β i)))).trans ?_
  rw [ArrowStructure.nucleusArrowStructure_iInf]
  constructor
  · intro h
    have h2 := sep_closed_under_limited_mp A (fun i ↦ j (A.himp (α i) (j (β i))))
      (fun i ↦ j (α i)) (fun i ↦ j (j (β i)))
      (A.mem_sep_of_le hj.j_himp_le_sep
        (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (α i)) (A.iInf_le _ (j (β i)))))
      (A.mem_sep_of_le h (hj.j_iInf_le fun i ↦ A.himp (α i) (j (β i))))
    have h3 := A.bComb_mp (fun i ↦ j (α i)) (fun i ↦ j (j (β i))) (fun i ↦ j (β i))
      (A.mem_sep_of_le hj.idem_sep (A.le_iInf fun i ↦ A.iInf_le _ (β i))) h2
    exact A.bComb_mp α (fun i ↦ j (α i)) (fun i ↦ j (β i)) h3
      ((A.piUniformPreHeyting_le_iff I).mp (piUniform_le_j_comp hj α))
  · intro h
    exact A.mp_mem (A.mem_sep_of_le hj.id_le_sep
      (A.iInf_le _ (A.iInf fun i ↦ A.himp (α i) (j (β i))))) h

/-- Direct-image reflection/preservation equivalence `α ≤_{P_j(I)} β ↔ j ∘ α ≤_{P(I)} j ∘ β`. -/
theorem ArrowAlgebra.subalgebra_piUniformPreHeyting_le_iff_le (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) (I : Type w) {α β : I → A.carrier} :
    ((A.subalgebra j hj).piUniformPreHeyting I).le α β ↔
      (A.piUniformPreHeyting I).le (j ∘ α) (j ∘ β) := by
  rw [A.subalgebra_piUniformPreHeyting_le_iff hj I, ArrowAlgebra.piUniformPreHeyting_le_iff]
  constructor
  · intro h
    exact sep_closed_under_limited_mp A (fun i ↦ A.himp (α i) (j (β i))) (fun i ↦ j (α i))
      (fun i ↦ j (β i)) (A.mem_sep_of_le hj.map_himp_sep
        (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (α i)) (A.iInf_le _ (β i)))) h
  · intro h
    exact A.bComb_mp α (fun i ↦ j (α i)) (fun i ↦ j (β i)) h
      ((A.piUniformPreHeyting_le_iff I).mp (piUniform_le_j_comp hj α))

/-- The tripos inclusion `(A.subalgebra j hj).arrowTripos → A.arrowTripos` induced by a
nucleus `j` (`{subtriposfromnucleus}`). -/
@[expose] def ArrowAlgebra.subalgebraTriposInclusion (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) :
    TriposInclusion (A.subalgebra j hj).arrowTripos A.arrowTripos where
  invImg :=
    { app := fun I ↦
        { toFun := fun α ↦ α
          monotone' := fun α β h ↦ by
            let α' : I → A.carrier := α; let β' : I → A.carrier := β
            exact (A.subalgebra_piUniformPreHeyting_le_iff hj I).mpr
              (A.bComb_mp α' β' (fun i ↦ j (β' i))
                ((A.piUniformPreHeyting_le_iff I).mp (piUniform_le_j_comp hj β'))
                ((A.piUniformPreHeyting_le_iff I).mp h)) }
      naturality := fun _ _ ↦ PreorderedSet.equiv_refl _ _ }
  dirImg :=
    { app := fun I ↦
        { toFun := fun α ↦ j ∘ α
          monotone' := fun α β h ↦ by
            let α' : I → A.carrier := α; let β' : I → A.carrier := β
            have h' : ((A.subalgebra j hj).piUniformPreHeyting I).le α' β' := h
            exact (A.subalgebra_piUniformPreHeyting_le_iff_le hj I).mp h' }
      naturality := fun _ _ ↦ PreorderedSet.equiv_refl _ _ }
  adj I α β := by
    let α' : I → A.carrier := α; let β' : I → A.carrier := β
    exact (A.subalgebra_piUniformPreHeyting_le_iff hj I (α := α') (β := β')).trans
      (A.piUniformPreHeyting_le_iff I (φ := α') (ψ := j ∘ β')).symm
  map_top I := by
    have htop : (fun _ : I ↦ A.top) = (fun _ : I ↦ (A.subalgebra j hj).top) := by
      funext _; rw [ArrowStructure.top_def, ArrowStructure.top_def]; rfl
    change ((A.subalgebra j hj).piUniformPreHeyting I).equiv
      (fun _ ↦ A.top) (fun _ ↦ (A.subalgebra j hj).top)
    rw [htop]; exact PreorderedSet.equiv_refl _ _
  map_inf I α₁ α₂ := by
    let f₁ : I → A.carrier := α₁; let f₂ : I → A.carrier := α₂
    let Pj := (A.subalgebra j hj).piUniformPreHeyting I; let P := A.piUniformPreHeyting I
    refine (PreorderedSet.equiv_iff _).mpr ⟨Pj.le_inf
      ((A.subalgebra_piUniformPreHeyting_le_iff hj I).mpr ((A.piUniformPreHeyting_le_iff I).mp
        (P.le_trans (P.inf_le_left f₁ f₂) (piUniform_le_j_comp hj f₁))))
      ((A.subalgebra_piUniformPreHeyting_le_iff hj I).mpr ((A.piUniformPreHeyting_le_iff I).mp
        (P.le_trans (P.inf_le_right f₁ f₂) (piUniform_le_j_comp hj f₂)))),
      (A.subalgebra_piUniformPreHeyting_le_iff hj I).mpr ((A.piUniformPreHeyting_le_iff I).mp
        (P.le_trans (P.le_inf
          ((A.piUniformPreHeyting_le_iff I).mpr
            ((A.subalgebra_piUniformPreHeyting_le_iff hj I).mp (Pj.inf_le_left f₁ f₂)))
          ((A.piUniformPreHeyting_le_iff I).mpr
            ((A.subalgebra_piUniformPreHeyting_le_iff hj I).mp (Pj.inf_le_right f₁ f₂))))
          ((A.piUniformPreHeyting_le_iff I).mpr (A.mem_sep_of_le hj.iInf_meet_himp_j_mem
            (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (f₁ i)) (A.iInf_le _ (f₂ i)))))))⟩
  dirImg_reflects_le I α β h := by
    let α' : I → A.carrier := α; let β' : I → A.carrier := β
    have h' : (A.piUniformPreHeyting I).le (j ∘ α') (j ∘ β') := h
    exact (A.subalgebra_piUniformPreHeyting_le_iff_le hj I).mpr h'

/-- Inverse-image component of `A.subalgebraTriposInclusion hj` is the identity. -/
@[simp, grind =] theorem ArrowAlgebra.subalgebraTriposInclusion_invImg_app (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) (I : Type u) (α : I → A.carrier) :
    (A.subalgebraTriposInclusion hj).invImg.app I α = α := by rfl

/-- Direct-image component of `A.subalgebraTriposInclusion hj` is postcomposition with `j`. -/
@[simp, grind =] theorem ArrowAlgebra.subalgebraTriposInclusion_dirImg_app (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) (I : Type u) (α : I → A.carrier) :
    (A.subalgebraTriposInclusion hj).dirImg.app I α = j ∘ α := by rfl

end SubtriposInclusion

/-! ### Equivalent Presentation `P^j` (`{nucltripagain}`, `{nucltripagainplus}`) -/

section EquivalentPresentation

/-- The indexed preorder `P^j : I ↦ { α : I → A | j ∘ α ≤ α }` induced by a nucleus `j`. -/
@[expose] def ArrowAlgebra.subtriposIndexedPreorder (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (_hj : A.IsNucleus j) : IndexedPreorder.{u, u} where
  obj I :=
    { carrier := { α : I → A.carrier // (A.piUniformPreHeyting I).le (j ∘ α) α }
      preorder := { le α β := (A.piUniformPreHeyting I).le α.1 β.1
                    le_refl α := (A.piUniformPreHeyting I).le_refl α.1
                    le_trans _ _ _ h1 h2 := (A.piUniformPreHeyting I).le_trans h1 h2 } }
  reindex {I J} f :=
    { toFun α := ⟨α.1 ∘ f, (A.arrowTripos.reindex f).monotone α.2⟩
      monotone' α β h := (PreorderedSet.le_def _ _ _).mpr
        ((A.arrowTripos.reindex f).monotone ((PreorderedSet.le_def _ α β).mp h)) }
  reindex_id I α := PreorderedSet.equiv_refl _ _
  reindex_comp _ _ _ := PreorderedSet.equiv_refl _ _

/-- Fiber preorder on `A.subtriposIndexedPreorder j hj` coincides with
`A.piUniformPreHeyting I`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposIndexedPreorder_le_iff (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) (I : Type u)
    {α β : ((A.subtriposIndexedPreorder j hj).obj I).carrier} :
    ((A.subtriposIndexedPreorder j hj).obj I).le α β ↔ (A.piUniformPreHeyting I).le α.1 β.1 :=
  iff_of_eq (((A.subtriposIndexedPreorder j hj).obj I).le_def α β)

/-- Underlying function of reindexing in `A.subtriposIndexedPreorder j hj` is `α.1 ∘ f`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposIndexedPreorder_reindex_coe
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j) {I J : Type u}
    (f : I → J) (α : ((A.subtriposIndexedPreorder j hj).obj J).carrier) :
    ((A.subtriposIndexedPreorder j hj).reindex f α).1 = α.1 ∘ f := by rfl

/-- Choice-free equivalence between `(A.subalgebra j hj).arrowTripos.toIndexedPreorder` and
`A.subtriposIndexedPreorder j hj` (`{nucltripagain}`). -/
@[expose] def ArrowAlgebra.subalgebraEquivSubtripos (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) :
    IndexedPreorderEquiv (A.subalgebra j hj).arrowTripos.toIndexedPreorder
      (A.subtriposIndexedPreorder j hj) where
  toTrans :=
    { app := fun I ↦
        { toFun α := ⟨j ∘ α, (A.piUniformPreHeyting_le_iff I).mpr
            (A.mem_sep_of_le hj.idem_sep (A.le_iInf fun i ↦ A.iInf_le _ (α i)))⟩
          monotone' α β h := by
            let α' : I → A.carrier := α; let β' : I → A.carrier := β
            have h' : ((A.subalgebra j hj).piUniformPreHeyting I).le α' β' := h
            exact (A.subtriposIndexedPreorder_le_iff j hj I).mpr
              ((A.subalgebra_piUniformPreHeyting_le_iff_le hj I).mp h') }
      naturality := fun _ _ ↦ PreorderedSet.equiv_refl _ _ }
  invTrans :=
    { app := fun I ↦
        { toFun α := α.1
          monotone' α β h := (A.subalgebra_piUniformPreHeyting_le_iff hj I).mpr
            ((A.piUniformPreHeyting_le_iff I).mp ((A.piUniformPreHeyting I).le_trans
              ((A.subtriposIndexedPreorder_le_iff j hj I).mp h)
              ((A.piUniformPreHeyting_le_iff I).mpr (A.mem_sep_of_le hj.id_le_sep
                (A.le_iInf fun i ↦ A.iInf_le _ (β.1 i)))))) }
      naturality := fun _ _ ↦ PreorderedSet.equiv_refl _ _ }
  left_inv I α := by
    let α' : I → A.carrier := α
    exact (PreorderedSet.equiv_iff _).mpr
      ⟨(A.subalgebra_piUniformPreHeyting_le_iff hj I).mpr
        ((A.piUniformPreHeyting_le_iff I).mp ((A.piUniformPreHeyting I).le_refl (j ∘ α'))),
       (A.subalgebra_piUniformPreHeyting_le_iff_le hj I).mpr ((A.piUniformPreHeyting_le_iff I).mpr
        (A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun i ↦ A.iInf_le _ (j (α' i)))))⟩
  right_inv I α := (PreorderedSet.equiv_iff _).mpr
    ⟨(A.subtriposIndexedPreorder_le_iff j hj I).mpr α.2,
     (A.subtriposIndexedPreorder_le_iff j hj I).mpr ((A.piUniformPreHeyting_le_iff I).mpr
       (A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun i ↦ A.iInf_le _ (α.1 i))))⟩

/-- Underlying function of forward map `subalgebraEquivSubtripos` is `j ∘ α`. -/
@[simp, grind =] theorem ArrowAlgebra.subalgebraEquivSubtripos_toTrans_app_coe
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j) (I : Type u)
    (α : I → A.carrier) : ((A.subalgebraEquivSubtripos j hj).toTrans.app I α).1 = j ∘ α := by rfl

/-- Backward map of `subalgebraEquivSubtripos` is inclusion `α.1`. -/
@[simp, grind =] theorem ArrowAlgebra.subalgebraEquivSubtripos_invTrans_app
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j) (I : Type u)
    (α : ((A.subtriposIndexedPreorder j hj).obj I).carrier) :
    (A.subalgebraEquivSubtripos j hj).invTrans.app I α = α.1 := by rfl

/-- The `SetTripos` structure on `A.subtriposIndexedPreorder j hj` transported from
`(A.subalgebra j hj).arrowTripos` (`{nucltripagain}`). -/
@[expose] def ArrowAlgebra.subtriposSetTripos (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) : SetTripos.{u, u} :=
  SetTripos.ofIndexedPreorderEquiv
    ⟨(A.subalgebraEquivSubtripos j hj).invTrans, (A.subalgebraEquivSubtripos j hj).toTrans,
     (A.subalgebraEquivSubtripos j hj).right_inv, (A.subalgebraEquivSubtripos j hj).left_inv⟩

/-- Underlying `IndexedPreorder` of `A.subtriposSetTripos j hj` is
`A.subtriposIndexedPreorder j hj`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposSetTripos_toIndexedPreorder
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j) :
    (A.subtriposSetTripos j hj).toIndexedPreorder = A.subtriposIndexedPreorder j hj := by rfl

/-- Fiber ordering on `A.subtriposSetTripos j hj` coincides with `A.piUniformPreHeyting I`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposSetTripos_le_iff (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) (I : Type u)
    {α β : ((A.subtriposSetTripos j hj).obj I).carrier} :
    ((A.subtriposSetTripos j hj).obj I).le α β ↔ (A.piUniformPreHeyting I).le α.1 β.1 :=
  (SetTripos.ofIndexedPreorderEquiv_le_iff _ I).trans (A.subtriposIndexedPreorder_le_iff j hj I)

/-- Strict fixed-point indexed preorder `\overline{P}^j : I ↦ { α : I → A | j ∘ α = α }` when
`∀ a, j (j a) = j a` (`{nucltripagainplus}`). -/
@[expose] def ArrowAlgebra.subtriposFixedIndexedPreorder (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (_hj : A.IsNucleus j) (_hidem : ∀ a, j (j a) = j a) :
    IndexedPreorder.{u, u} where
  obj I :=
    { carrier := { α : I → A.carrier // j ∘ α = α }
      preorder := { le α β := (A.piUniformPreHeyting I).le α.1 β.1
                    le_refl α := (A.piUniformPreHeyting I).le_refl α.1
                    le_trans _ _ _ h1 h2 := (A.piUniformPreHeyting I).le_trans h1 h2 } }
  reindex {I J} f :=
    { toFun α := ⟨α.1 ∘ f, funext fun i ↦ congrFun α.2 (f i)⟩
      monotone' α β h := (PreorderedSet.le_def _ _ _).mpr
        ((A.arrowTripos.reindex f).monotone ((PreorderedSet.le_def _ α β).mp h)) }
  reindex_id I α := PreorderedSet.equiv_refl _ _
  reindex_comp _ _ _ := PreorderedSet.equiv_refl _ _

/-- Fiber preorder on `A.subtriposFixedIndexedPreorder j hj hidem` coincides with
`A.piUniformPreHeyting I`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposFixedIndexedPreorder_le_iff
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j)
    (hidem : ∀ a, j (j a) = j a) (I : Type u)
    {α β : ((A.subtriposFixedIndexedPreorder j hj hidem).obj I).carrier} :
    ((A.subtriposFixedIndexedPreorder j hj hidem).obj I).le α β ↔
      (A.piUniformPreHeyting I).le α.1 β.1 :=
  iff_of_eq (((A.subtriposFixedIndexedPreorder j hj hidem).obj I).le_def α β)

/-- Underlying function of reindexing in `A.subtriposFixedIndexedPreorder j hj hidem` is
`α.1 ∘ f`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposFixedIndexedPreorder_reindex_coe
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j)
    (hidem : ∀ a, j (j a) = j a) {I J : Type u} (f : I → J)
    (α : ((A.subtriposFixedIndexedPreorder j hj hidem).obj J).carrier) :
    ((A.subtriposFixedIndexedPreorder j hj hidem).reindex f α).1 = α.1 ∘ f := by rfl

/-- Choice-free equivalence between `(A.subalgebra j hj).arrowTripos.toIndexedPreorder` and
`A.subtriposFixedIndexedPreorder j hj hidem` (`{nucltripagainplus}`). -/
@[expose] def ArrowAlgebra.subalgebraEquivSubtriposFixed (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) (hidem : ∀ a, j (j a) = j a) :
    IndexedPreorderEquiv (A.subalgebra j hj).arrowTripos.toIndexedPreorder
      (A.subtriposFixedIndexedPreorder j hj hidem) where
  toTrans :=
    { app := fun I ↦
        { toFun α := ⟨j ∘ α, funext fun i ↦ hidem (α i)⟩
          monotone' α β h := by
            let α' : I → A.carrier := α; let β' : I → A.carrier := β
            have h' : ((A.subalgebra j hj).piUniformPreHeyting I).le α' β' := h
            exact (A.subtriposFixedIndexedPreorder_le_iff j hj hidem I).mpr
              ((A.subalgebra_piUniformPreHeyting_le_iff_le hj I).mp h') }
      naturality := fun _ _ ↦ PreorderedSet.equiv_refl _ _ }
  invTrans :=
    { app := fun I ↦
        { toFun α := α.1
          monotone' α β h := (A.subalgebra_piUniformPreHeyting_le_iff hj I).mpr
            ((A.piUniformPreHeyting_le_iff I).mp ((A.piUniformPreHeyting I).le_trans
              ((A.subtriposFixedIndexedPreorder_le_iff j hj hidem I).mp h)
              ((A.piUniformPreHeyting_le_iff I).mpr
                (A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun i ↦ A.iInf_le _ (β.1 i)))))) }
      naturality := fun _ _ ↦ PreorderedSet.equiv_refl _ _ }
  left_inv I α := by
    let α' : I → A.carrier := α
    exact (PreorderedSet.equiv_iff _).mpr
      ⟨(A.subalgebra_piUniformPreHeyting_le_iff hj I).mpr
        ((A.piUniformPreHeyting_le_iff I).mp ((A.piUniformPreHeyting I).le_refl (j ∘ α'))),
       (A.subalgebra_piUniformPreHeyting_le_iff_le hj I).mpr ((A.piUniformPreHeyting_le_iff I).mpr
        (A.mem_sep_of_le hj.id_le_sep (A.le_iInf fun i ↦ A.iInf_le _ (j (α' i)))))⟩
  right_inv I α := (PreorderedSet.equiv_iff _).mpr
    ⟨(A.subtriposFixedIndexedPreorder_le_iff j hj hidem I).mpr (by
      change (A.piUniformPreHeyting I).le (j ∘ α.1) α.1
      rw [α.2]; exact (A.piUniformPreHeyting I).le_refl α.1),
     (A.subtriposFixedIndexedPreorder_le_iff j hj hidem I).mpr (by
      change (A.piUniformPreHeyting I).le α.1 (j ∘ α.1)
      rw [α.2]; exact (A.piUniformPreHeyting I).le_refl α.1)⟩

/-- Underlying function of forward map `subalgebraEquivSubtriposFixed` is `j ∘ α`. -/
@[simp, grind =] theorem ArrowAlgebra.subalgebraEquivSubtriposFixed_toTrans_app_coe
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j)
    (hidem : ∀ a, j (j a) = j a) (I : Type u) (α : I → A.carrier) :
    ((A.subalgebraEquivSubtriposFixed j hj hidem).toTrans.app I α).1 = j ∘ α := by rfl

/-- Backward map of `subalgebraEquivSubtriposFixed` is inclusion `α.1`. -/
@[simp, grind =] theorem ArrowAlgebra.subalgebraEquivSubtriposFixed_invTrans_app
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j)
    (hidem : ∀ a, j (j a) = j a) (I : Type u)
    (α : ((A.subtriposFixedIndexedPreorder j hj hidem).obj I).carrier) :
    (A.subalgebraEquivSubtriposFixed j hj hidem).invTrans.app I α = α.1 := by rfl

/-- The strict fixed-point `SetTripos` structure on `A.subtriposFixedIndexedPreorder j hj hidem`
(`{nucltripagainplus}`). -/
@[expose] def ArrowAlgebra.subtriposFixedSetTripos (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) (hidem : ∀ a, j (j a) = j a) :
    SetTripos.{u, u} :=
  SetTripos.ofIndexedPreorderEquiv
    ⟨(A.subalgebraEquivSubtriposFixed j hj hidem).invTrans,
     (A.subalgebraEquivSubtriposFixed j hj hidem).toTrans,
     (A.subalgebraEquivSubtriposFixed j hj hidem).right_inv,
     (A.subalgebraEquivSubtriposFixed j hj hidem).left_inv⟩

/-- Underlying `IndexedPreorder` of `A.subtriposFixedSetTripos j hj hidem` is
`A.subtriposFixedIndexedPreorder j hj hidem`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposFixedSetTripos_toIndexedPreorder
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j)
    (hidem : ∀ a, j (j a) = j a) :
    (A.subtriposFixedSetTripos j hj hidem).toIndexedPreorder =
      A.subtriposFixedIndexedPreorder j hj hidem := by rfl

/-- Fiber ordering on `A.subtriposFixedSetTripos j hj hidem` coincides with
`A.piUniformPreHeyting I`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposFixedSetTripos_le_iff (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) (hj : A.IsNucleus j) (hidem : ∀ a, j (j a) = j a) (I : Type u)
    {α β : ((A.subtriposFixedSetTripos j hj hidem).obj I).carrier} :
    ((A.subtriposFixedSetTripos j hj hidem).obj I).le α β ↔
      (A.piUniformPreHeyting I).le α.1 β.1 :=
  (SetTripos.ofIndexedPreorderEquiv_le_iff _ I).trans
    (A.subtriposFixedIndexedPreorder_le_iff j hj hidem I)

end EquivalentPresentation

/-! ### Explicit Connectives, Quantifiers, and Generic Element in `P^j` (`{connectivesinPj}`) -/

section ConnectivesInSubtripos

/-- Meets in `P^j` are calculated as in `P`: if `j ∘ α ≤ α` and `j ∘ β ≤ β`, then
`j ∘ (α × β) ≤ α × β`. -/
theorem ArrowAlgebra.subtripos_meet_mem (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I : Type w} {α β : I → A.carrier}
    (hα : (A.piUniformPreHeyting I).le (j ∘ α) α)
    (hβ : (A.piUniformPreHeyting I).le (j ∘ β) β) :
    (A.piUniformPreHeyting I).le (j ∘ fun i ↦ A.meet (α i) (β i))
      (fun i ↦ A.meet (α i) (β i)) := by
  let P := A.piUniformPreHeyting I
  exact P.le_trans ((A.piUniformPreHeyting_le_iff I).mpr (A.mem_sep_of_le hj.iInf_j_meet_himp_mem
    (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (α i)) (A.iInf_le _ (β i)))))
    (P.le_inf (P.le_trans (P.inf_le_left (j ∘ α) (j ∘ β)) hα)
      (P.le_trans (P.inf_le_right (j ∘ α) (j ∘ β)) hβ))

/-- Implications in `P^j` are calculated as in `P`: if `j ∘ β ≤ β`, then
`j ∘ (α → β) ≤ α → β`. -/
theorem ArrowAlgebra.subtripos_himp_mem (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I : Type w} (α : I → A.carrier) {β : I → A.carrier}
    (hβ : (A.piUniformPreHeyting I).le (j ∘ β) β) :
    (A.piUniformPreHeyting I).le (j ∘ fun i ↦ A.himp (α i) (β i))
      (fun i ↦ A.himp (α i) (β i)) := by
  let P := A.piUniformPreHeyting I
  exact P.le_trans ((A.piUniformPreHeyting_le_iff I).mpr (A.mem_sep_of_le hj.j_himp_le_sep
    (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (α i)) (A.iInf_le _ (β i)))))
    ((P.le_himp_iff _ α β).mpr (P.le_trans (P.le_inf (P.inf_le_left _ _)
      (P.le_trans (P.inf_le_right _ _) (piUniform_le_j_comp hj α)))
      (P.le_trans (P.himp_inf_le _ _) hβ)))

/-- Joins in `P^j` are `j ∘ (α + β)`: `j ∘ (j ∘ (α + β)) ≤ j ∘ (α + β)` in `P`. -/
theorem ArrowAlgebra.subtripos_join_mem (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I : Type w} (α β : I → A.carrier) :
    (A.piUniformPreHeyting I).le (j ∘ fun i ↦ j (A.join (α i) (β i)))
      (fun i ↦ j (A.join (α i) (β i))) :=
  piUniform_jj_le_j hj (fun i ↦ A.join (α i) (β i))

/-- Universal property of binary joins `j ∘ (α + β)` in `P^j`. -/
theorem ArrowAlgebra.subtripos_join_isLUB (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I : Type u}
    (α β γ : ((A.subtriposIndexedPreorder j hj).obj I).carrier) :
    ((A.subtriposIndexedPreorder j hj).obj I).le
        ⟨fun i ↦ j (A.join (α.1 i) (β.1 i)), A.subtripos_join_mem hj α.1 β.1⟩ γ ↔
      ((A.subtriposIndexedPreorder j hj).obj I).le α γ ∧
        ((A.subtriposIndexedPreorder j hj).obj I).le β γ := by
  constructor
  · intro h
    have hsup := ((A.piUniformPreHeyting I).sup_le_iff).mp ((A.piUniformPreHeyting I).le_trans
      (piUniform_le_j_comp hj fun i ↦ A.join (α.1 i) (β.1 i))
      ((A.subtriposIndexedPreorder_le_iff j hj I).mp h))
    exact ⟨(A.subtriposIndexedPreorder_le_iff j hj I).mpr hsup.1,
      (A.subtriposIndexedPreorder_le_iff j hj I).mpr hsup.2⟩
  · rintro ⟨hαγ, hβγ⟩
    exact (A.subtriposIndexedPreorder_le_iff j hj I).mpr ((A.piUniformPreHeyting I).le_trans
      (piUniform_j_mono hj ((A.piUniformPreHeyting I).sup_le
        ((A.subtriposIndexedPreorder_le_iff j hj I).mp hαγ)
        ((A.subtriposIndexedPreorder_le_iff j hj I).mp hβγ))) γ.2)

/-- Universal quantification in `P^j` agrees with `P`: if `j ∘ α ≤ α`, then
`j ∘ ∀_f α ≤ ∀_f α`. -/
theorem ArrowAlgebra.subtripos_forallQuant_mem (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I J : Type w} (f : I → J) {α : I → A.carrier}
    (hα : (A.piUniformPreHeyting I).le (j ∘ α) α) :
    (A.piUniformPreHeyting J).le (j ∘ A.forallQuant f α) (A.forallQuant f α) :=
  (A.forallQuant_adj f (j ∘ A.forallQuant f α) α).mpr ((A.piUniformPreHeyting I).le_trans
    (piUniform_j_mono hj ((A.forallQuant_adj f (A.forallQuant f α) α).mp
      ((A.piUniformPreHeyting J).le_refl _))) hα)

/-- Universal quantifier adjunction in `P^j`. -/
theorem ArrowAlgebra.subtripos_forallQuant_adj (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) {I J : Type u} (f : I → J)
    (β : ((A.subtriposIndexedPreorder j hj).obj J).carrier)
    (α : ((A.subtriposIndexedPreorder j hj).obj I).carrier) :
    ((A.subtriposIndexedPreorder j hj).obj J).le β
        ⟨A.forallQuant f α.1, A.subtripos_forallQuant_mem hj f α.2⟩ ↔
      ((A.subtriposIndexedPreorder j hj).obj I).le
        ((A.subtriposIndexedPreorder j hj).reindex f β) α :=
  (A.subtriposIndexedPreorder_le_iff j hj J).trans ((A.forallQuant_adj f β.1 α.1).trans
    (A.subtriposIndexedPreorder_le_iff j hj I
      (α := (A.subtriposIndexedPreorder j hj).reindex f β) (β := α)).symm)

/-- Existential quantification in `P^j` is `j ∘ ∃_f α`: `j ∘ (j ∘ ∃_f α) ≤ j ∘ ∃_f α`. -/
theorem ArrowAlgebra.subtripos_existsQuant_mem (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) {I J : Type w} (f : I → J) (α : I → A.carrier) :
    (A.piUniformPreHeyting J).le (j ∘ (j ∘ A.existsQuant f α)) (j ∘ A.existsQuant f α) :=
  piUniform_jj_le_j hj (A.existsQuant f α)

/-- Existential quantifier adjunction in `P^j`. -/
theorem ArrowAlgebra.subtripos_existsQuant_adj (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) {I J : Type u} (f : I → J)
    (α : ((A.subtriposIndexedPreorder j hj).obj I).carrier)
    (β : ((A.subtriposIndexedPreorder j hj).obj J).carrier) :
    ((A.subtriposIndexedPreorder j hj).obj J).le
        ⟨j ∘ A.existsQuant f α.1, A.subtripos_existsQuant_mem hj f α.1⟩ β ↔
      ((A.subtriposIndexedPreorder j hj).obj I).le α
        ((A.subtriposIndexedPreorder j hj).reindex f β) :=
  ⟨fun h ↦ (A.subtriposIndexedPreorder_le_iff j hj I).mpr ((A.existsQuant_adj f α.1 β.1).mp
    ((A.piUniformPreHeyting J).le_trans (piUniform_le_j_comp hj (A.existsQuant f α.1))
      ((A.subtriposIndexedPreorder_le_iff j hj J).mp h))),
   fun h ↦ (A.subtriposIndexedPreorder_le_iff j hj J).mpr ((A.piUniformPreHeyting J).le_trans
    (piUniform_j_mono hj ((A.existsQuant_adj f α.1 β.1).mpr
      ((A.subtriposIndexedPreorder_le_iff j hj I).mp h))) β.2)⟩

/-- The map `j : A → A` belongs to `P^j(A)`. -/
theorem ArrowAlgebra.subtripos_genericElem_mem (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) :
    (A.piUniformPreHeyting A.carrier).le (j ∘ j) j :=
  (A.piUniformPreHeyting_le_iff A.carrier).mpr
    (A.mem_sep_of_le hj.idem_sep (A.le_iInf fun a ↦ A.iInf_le _ a))

/-- `j : A → A` acts as a generic element for `P^j` (`{connectivesinPj}`). -/
theorem ArrowAlgebra.subtripos_generic_spec (A : ArrowAlgebra.{u}) {j : A.carrier → A.carrier}
    (hj : A.IsNucleus j) (I : Type u)
    (φ : ((A.subtriposIndexedPreorder j hj).obj I).carrier) :
    ((A.subtriposIndexedPreorder j hj).obj I).equiv φ
      ((A.subtriposIndexedPreorder j hj).reindex φ.1 ⟨j, A.subtripos_genericElem_mem hj⟩) :=
  (PreorderedSet.equiv_iff _).mpr
    ⟨(A.subtriposIndexedPreorder_le_iff j hj I).mpr (piUniform_le_j_comp hj φ.1),
     (A.subtriposIndexedPreorder_le_iff j hj I).mpr φ.2⟩

/-- Explicit meet in `A.subtriposSetTripos j hj` is equivalent to `A.meet`. -/
theorem ArrowAlgebra.subtriposSetTripos_inf_equiv (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) (I : Type u)
    (α β : ((A.subtriposSetTripos j hj).obj I).carrier) :
    ((A.subtriposSetTripos j hj).obj I).equiv (((A.subtriposSetTripos j hj).obj I).inf α β)
      ⟨fun i ↦ A.meet (α.1 i) (β.1 i), A.subtripos_meet_mem hj α.2 β.2⟩ := by
  let H := (A.subtriposSetTripos j hj).obj I
  exact (H.equiv_iff).mpr
    ⟨(A.subtriposSetTripos_le_iff j hj I).mpr ((A.piUniformPreHeyting I).le_inf
      ((A.subtriposSetTripos_le_iff j hj I).mp (H.inf_le_left α β))
      ((A.subtriposSetTripos_le_iff j hj I).mp (H.inf_le_right α β))),
     H.le_inf
      ((A.subtriposSetTripos_le_iff j hj I).mpr ((A.piUniformPreHeyting I).inf_le_left α.1 β.1))
      ((A.subtriposSetTripos_le_iff j hj I).mpr ((A.piUniformPreHeyting I).inf_le_right α.1 β.1))⟩

/-- Explicit join in `A.subtriposSetTripos j hj` is equivalent to `j ∘ (α + β)`. -/
theorem ArrowAlgebra.subtriposSetTripos_sup_equiv (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) (I : Type u)
    (α β : ((A.subtriposSetTripos j hj).obj I).carrier) :
    ((A.subtriposSetTripos j hj).obj I).equiv (((A.subtriposSetTripos j hj).obj I).sup α β)
      ⟨fun i ↦ j (A.join (α.1 i) (β.1 i)), A.subtripos_join_mem hj α.1 β.1⟩ := by
  let H := (A.subtriposSetTripos j hj).obj I
  let u : H.carrier := ⟨fun i ↦ j (A.join (α.1 i) (β.1 i)), A.subtripos_join_mem hj α.1 β.1⟩
  have hu := (A.subtripos_join_isLUB hj α β u).mp
    ((A.subtriposSetTripos_le_iff j hj I).mpr ((A.piUniformPreHeyting I).le_refl _))
  exact (H.equiv_iff).mpr ⟨H.sup_le hu.1 hu.2,
    (A.subtripos_join_isLUB hj α β (H.sup α β)).mpr ⟨H.le_sup_left α β, H.le_sup_right α β⟩⟩

/-- Explicit implication in `A.subtriposSetTripos j hj` is equivalent to `A.himp`. -/
theorem ArrowAlgebra.subtriposSetTripos_himp_equiv (A : ArrowAlgebra.{u})
    {j : A.carrier → A.carrier} (hj : A.IsNucleus j) (I : Type u)
    (α β : ((A.subtriposSetTripos j hj).obj I).carrier) :
    ((A.subtriposSetTripos j hj).obj I).equiv (((A.subtriposSetTripos j hj).obj I).himp α β)
      ⟨fun i ↦ A.himp (α.1 i) (β.1 i), A.subtripos_himp_mem hj α.1 β.2⟩ := by
  let H := (A.subtriposSetTripos j hj).obj I
  let e : H.carrier := ⟨fun i ↦ A.himp (α.1 i) (β.1 i), A.subtripos_himp_mem hj α.1 β.2⟩
  exact (H.equiv_iff).mpr
    ⟨(A.subtriposSetTripos_le_iff j hj I).mpr (((A.piUniformPreHeyting I).le_himp_iff _ α.1 β.1).mpr
      ((A.subtriposSetTripos_le_iff j hj I).mp (H.le_trans ((H.equiv_iff).mp
        (A.subtriposSetTripos_inf_equiv hj I (H.himp α β) α)).2 (H.himp_inf_le α β)))),
     (H.le_himp_iff e α β).mpr (H.le_trans
      ((H.equiv_iff).mp (A.subtriposSetTripos_inf_equiv hj I e α)).1
      ((A.subtriposSetTripos_le_iff j hj I).mpr ((A.piUniformPreHeyting I).himp_inf_le α.1 β.1)))⟩

/-- Generic element of `A.subtriposSetTripos j hj` has underlying function `j`. -/
@[simp, grind =] theorem ArrowAlgebra.subtriposSetTripos_genericElem_coe
    (A : ArrowAlgebra.{u}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j) :
    (A.subtriposSetTripos j hj).genericElem.1 = j := by rfl

end ConnectivesInSubtripos

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness on `diamondArrowAlgebra` with nucleus `j x := .bot → x`: the subtripos
inclusion exists, `P^j(PUnit)` is nontrivial, and `j` is strictly idempotent. -/
theorem exists_subtripos_nontrivial :
    ∃ (A : ArrowAlgebra.{0}) (j : A.carrier → A.carrier) (hj : A.IsNucleus j),
      Nonempty (TriposInclusion (A.subalgebra j hj).arrowTripos A.arrowTripos) ∧
        Nontrivial ((A.subtriposIndexedPreorder j hj).obj PUnit).carrier ∧
          ∀ a, j (j a) = j a := by
  let j := fun x : diamondArrowAlgebra.carrier ↦ diamondArrowStructure.himp .bot x
  have hj : diamondArrowAlgebra.IsNucleus j := isNucleus_const_himp diamondArrowAlgebra .bot
  have hmem : (diamondArrowAlgebra.iInf fun _ : PUnit ↦ Diamond4.left) ∈ diamondArrowAlgebra.sep :=
    diamondArrowAlgebra.mem_sep_of_le (show Diamond4.left ∈ diamondArrowAlgebra.sep from nofun)
      (diamondArrowStructure.le_iInf fun _ ↦ diamondArrowStructure.le_refl .left)
  exact ⟨diamondArrowAlgebra, j, hj, ⟨diamondArrowAlgebra.subalgebraTriposInclusion hj⟩,
    ⟨⟨⟨fun _ ↦ .left, (diamondArrowAlgebra.piUniformPreHeyting_le_iff PUnit).mpr hmem⟩,
      ⟨fun _ ↦ .top, (diamondArrowAlgebra.piUniformPreHeyting_le_iff PUnit).mpr hmem⟩,
      fun h ↦ absurd (congrFun (congrArg Subtype.val h) PUnit.unit) nofun⟩⟩, fun _ ↦ rfl⟩

end NonVacuity

end Papers.arxiv_2308_14096
