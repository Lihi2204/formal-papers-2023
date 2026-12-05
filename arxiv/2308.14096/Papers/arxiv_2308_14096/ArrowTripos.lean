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

public import Papers.arxiv_2308_14096.StrongArrowTripos
public import Mathlib.Order.CompleteLattice.Lemmas

import Mathlib.Data.Fin.VecNotation

/-!
# Arrow Triposes and PreHeyting Algebra Constructions (`arXiv:2308.14096v5`)

Formalizes the logical preHeyting algebra constructors, pointwise uniform power preHeyting
algebras, arrow triposes, implicative triposes, join-compatible existential quantifiers,
equivalence transport on `SetTripos`, and universe lifting of arrow algebras for Benno van den
Berg and Marcus Briet, *"Arrow algebras"* (`arXiv:2308.14096v5`), verified under standard Lean
axioms.

## Main declarations

- `ArrowStructure.meet`, `ArrowStructure.join`: binary meet `a × b` and binary join `a + b`
  defined via `A.functionalSub` (`{partialcanberemoved}`, `{Heytconstr}`).
- `ArrowAlgebra.iInf_meet_proj₁_mem`, `ArrowAlgebra.iInf_meet_proj₂_mem`,
  `ArrowAlgebra.iInf_meet_pair_mem`, `ArrowAlgebra.iInf_himp_uncurry_mem`,
  `ArrowAlgebra.iInf_himp_curry_mem`, `ArrowAlgebra.iInf_join_inl_mem`,
  `ArrowAlgebra.iInf_join_inr_mem`, `ArrowAlgebra.iInf_join_elim_mem`: uniform preHeyting
  combinators in `A.sep`, deduced from `A.functionalSub_isStrong` and `a ↔ ∂ a`.
- `ArrowAlgebra.preHeytingAlgebra`, `ImplicativeAlgebra.preHeytingAlgebra`: preHeyting algebras
  induced by arrow and implicative algebras (`{Heytconstr}`, `{preHeytingalgfromimpalg}`).
- `ArrowAlgebra.piUniformPreHeyting`, `ArrowAlgebra.forallQuant`, `ArrowAlgebra.existsQuant`,
  `ArrowAlgebra.beckChevalleyForall`, `ArrowAlgebra.arrowTripos`,
  `ImplicativeAlgebra.implicativeTripos`: the arrow tripos and implicative tripos
  (`{arrowtripos}`, `{imptripos}`).
- `ArrowAlgebra.existsQuantJoin_adj`, `ArrowAlgebra.existsQuantJoin_equiv_existsQuant`: join
  description of `∃_f` under join compatibility (`{CompExt}`).
- `SetTripos.ofIndexedPreorderEquiv`, `ArrowStructure.ulift`, `ArrowAlgebra.ulift`:
  equivalence transport for `SetTripos` and universe lifting for arrow algebras.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex` (`arXiv:2308.14096v5`):
Section 2.3 (`{preHeytingalgfromimpalg}` lines 293–297, `{imptripos}` lines 313–315), Section 5.2
(`{CompExt}` lines 969–977), and Section 5.3 (`{partialcanberemoved}` lines 1018–1028,
`{Heytconstr}` lines 1032–1036, `{arrowtripos}` lines 1038–1040). In `v5`, `A.meet`, `A.join`,
`A.existsQuant`, and the uniform preHeyting combinators are derived by reducing general arrow
algebras through the strong functional subalgebra `A.functionalSub` (`A_fun`) via `a ↔ ∂ a`
(`{partialcanberemoved}`), building on `ArrowAlgebra.vdash`, `preOrderedSet`,
`piUniformPreorderedSet`, and `existsQuantJoin` from `StrongArrowTripos.lean`.
Note on uniform powers `S^I` (lines 880–885, 1093): `piUniformPreHeyting` uses the uniform
preHeyting combinators and limited modus ponens (`piUniformSep_mp_himp`) without assuming
`piUniformSep` (`S^I`) is a full separator.
-/

public section

namespace Papers.arxiv_2308_14096

universe u v w v₁ v₂

/-! ### Private Separator Manipulation Helpers -/

section Helpers

private def toFunPart (A : ArrowStructure.{u}) (a : A.carrier) : A.functionalSub.carrier :=
  ⟨A.part a, A.isFunctional_part a⟩

private theorem sep_himp_post {ι : Sort*} (A : ArrowAlgebra.{u}) (x y z : ι → A.carrier)
    (hyz : (A.iInf fun i ↦ A.himp (y i) (z i)) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (A.himp (x i) (y i)) (A.himp (x i) (z i))) ∈ A.sep :=
  sep_closed_under_limited_mp A (fun i ↦ A.himp (y i) (z i)) (fun i ↦ A.himp (x i) (y i))
    (fun i ↦ A.himp (x i) (z i))
    (A.mem_sep_of_le A.bComb_mem (A.le_iInf fun i ↦ A.bComb_le (x i) (y i) (z i))) hyz

private theorem sep_swap_himp {ι : Sort*} (A : ArrowAlgebra.{u}) (x y z : ι → A.carrier)
    (h : (A.iInf fun i ↦ A.himp (x i) (A.himp (y i) (z i))) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (y i) (A.himp (x i) (z i))) ∈ A.sep := by
  have hswap_all := iInf_evalImpFormula_fin3_mem_sep A
    (((ImpFormula.var 0).imp ((ImpFormula.var 1).imp (ImpFormula.var 2))).imp
      ((ImpFormula.var 1).imp ((ImpFormula.var 0).imp (ImpFormula.var 2))))
    (ImpDerives.iff_heytingEntails.mpr
      (ImpFormula.heytingEntails_iff.mpr fun H _ v _ ↦ by
        simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
        rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
        have h12 : (v 0 ⇨ v 1 ⇨ v 2) ⊓ v 1 ⊓ v 0 ≤ v 1 ⇨ v 2 :=
          le_trans (le_inf inf_le_right (le_trans inf_le_left inf_le_left)) inf_himp_le
        exact le_trans (le_inf (le_trans inf_le_left inf_le_right) h12) inf_himp_le))
  simp only [evalImpFormula_imp, evalImpFormula_var] at hswap_all
  have hswap : (A.iInf fun i ↦
      A.himp (A.himp (x i) (A.himp (y i) (z i)))
        (A.himp (y i) (A.himp (x i) (z i)))) ∈ A.sep :=
    A.mem_sep_of_le hswap_all (A.le_iInf fun i ↦
      A.le_trans (A.iInf_le _ (x i)) (A.le_trans (A.iInf_le _ (y i)) (A.iInf_le _ (z i))))
  exact sep_closed_under_limited_mp A
    (fun i ↦ A.himp (x i) (A.himp (y i) (z i))) y (fun i ↦ A.himp (x i) (z i)) hswap h

private theorem sep_himp_pre {ι : Sort*} (A : ArrowAlgebra.{u}) (x y z : ι → A.carrier)
    (hxy : (A.iInf fun i ↦ A.himp (x i) (y i)) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (A.himp (y i) (z i)) (A.himp (x i) (z i))) ∈ A.sep := by
  have hswap := sep_swap_himp A (fun i ↦ A.himp (y i) (z i)) (fun i ↦ A.himp (x i) (y i))
    (fun i ↦ A.himp (x i) (z i))
    (A.mem_sep_of_le A.bComb_mem (A.le_iInf fun i ↦ A.bComb_le (x i) (y i) (z i)))
  exact sep_closed_under_limited_mp A
    (fun i ↦ A.himp (x i) (y i)) (fun i ↦ A.himp (y i) (z i)) (fun i ↦ A.himp (x i) (z i))
    hswap hxy

private theorem sep_strip_part_right {ι : Sort*} (A : ArrowAlgebra.{u}) (f g : ι → A.carrier)
    (h : (A.iInf fun i ↦ A.himp (f i) (A.part (g i))) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (f i) (g i)) ∈ A.sep :=
  A.bComb_mp f (fun i ↦ A.part (g i)) g
    (A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (g i))) h

private theorem sep_add_part_right {ι : Sort*} (A : ArrowAlgebra.{u}) (f g : ι → A.carrier)
    (h : (A.iInf fun i ↦ A.himp (f i) (g i)) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (f i) (A.part (g i))) ∈ A.sep :=
  A.bComb_mp f g (fun i ↦ A.part (g i))
    (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (g i))) h

private theorem sep_himp_to_part_himp_part {ι : Sort*} (A : ArrowAlgebra.{u})
    (x y : ι → A.carrier) :
    (A.iInf fun i ↦ A.himp (A.himp (x i) (y i)) (A.himp (A.part (x i)) (A.part (y i)))) ∈
      A.sep := by
  have hpre := sep_himp_pre A (fun i ↦ A.part (x i)) x y
    (A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (x i)))
  have hpost := sep_himp_post A (fun i ↦ A.part (x i)) y (fun i ↦ A.part (y i))
    (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (y i)))
  exact A.bComb_mp (fun i ↦ A.himp (x i) (y i)) (fun i ↦ A.himp (A.part (x i)) (y i))
    (fun i ↦ A.himp (A.part (x i)) (A.part (y i))) hpost hpre

private theorem sep_part_himp_part_to_himp {ι : Sort*} (A : ArrowAlgebra.{u})
    (x y : ι → A.carrier) :
    (A.iInf fun i ↦ A.himp (A.himp (A.part (x i)) (A.part (y i))) (A.himp (x i) (y i))) ∈
      A.sep := by
  have hpre := sep_himp_pre A x (fun i ↦ A.part (x i)) (fun i ↦ A.part (y i))
    (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (x i)))
  have hpost := sep_himp_post A x (fun i ↦ A.part (y i)) y
    (A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (y i)))
  exact A.bComb_mp (fun i ↦ A.himp (A.part (x i)) (A.part (y i)))
    (fun i ↦ A.himp (x i) (A.part (y i))) (fun i ↦ A.himp (x i) (y i)) hpost hpre

private theorem functionalSub_iInf2_mem_sep (A : ArrowAlgebra.{u})
    (g : A.functionalSub.carrier → A.functionalSub.carrier → A.functionalSub.carrier)
    (hg : (A.functionalSub.iInf fun x ↦ A.functionalSub.iInf fun y ↦ g x y) ∈
      A.functionalSub.sep) :
    (A.iInf fun p : A.carrier × A.carrier ↦
      (g (toFunPart A.toArrowStructure p.1) (toFunPart A.toArrowStructure p.2)).1) ∈ A.sep := by
  rw [A.mem_functionalSub_sep_iff] at hg
  simp_rw [A.functionalSub_iInf_coe] at hg
  exact A.mem_sep_of_le hg (A.le_iInf fun p ↦ A.le_trans
    (A.iInf_le _ (toFunPart A.toArrowStructure p.1))
    (A.iInf_le _ (toFunPart A.toArrowStructure p.2)))

private theorem functionalSub_iInf3_mem_sep (A : ArrowAlgebra.{u})
    (g : A.functionalSub.carrier → A.functionalSub.carrier →
      A.functionalSub.carrier → A.functionalSub.carrier)
    (hg : (A.functionalSub.iInf fun x ↦ A.functionalSub.iInf fun y ↦
      A.functionalSub.iInf fun z ↦ g x y z) ∈ A.functionalSub.sep) :
    (A.iInf fun p : A.carrier × A.carrier × A.carrier ↦
      (g (toFunPart A.toArrowStructure p.1) (toFunPart A.toArrowStructure p.2.1)
        (toFunPart A.toArrowStructure p.2.2)).1) ∈ A.sep := by
  rw [A.mem_functionalSub_sep_iff] at hg
  simp_rw [A.functionalSub_iInf_coe] at hg
  exact A.mem_sep_of_le hg (A.le_iInf fun p ↦ A.le_trans
    (A.iInf_le _ (toFunPart A.toArrowStructure p.1))
    (A.le_trans (A.iInf_le _ (toFunPart A.toArrowStructure p.2.1))
      (A.iInf_le _ (toFunPart A.toArrowStructure p.2.2))))

private theorem sep_precomp_bin_himp {ι : Sort*} (A : ArrowAlgebra.{u})
    (x₁ y₁ x₂ y₂ r : ι → A.carrier)
    (h : (A.iInf fun i ↦
      A.himp (A.himp (A.part (x₁ i)) (A.part (y₁ i)))
        (A.himp (A.himp (A.part (x₂ i)) (A.part (y₂ i))) (r i))) ∈ A.sep) :
    (A.iInf fun i ↦ A.himp (A.himp (x₁ i) (y₁ i)) (A.himp (A.himp (x₂ i) (y₂ i)) (r i))) ∈
      A.sep := by
  have h2 := A.bComb_mp (fun i ↦ A.himp (x₁ i) (y₁ i))
    (fun i ↦ A.himp (A.part (x₁ i)) (A.part (y₁ i))) _ h (sep_himp_to_part_himp_part A x₁ y₁)
  have h3 := sep_swap_himp A (fun i ↦ A.himp (x₁ i) (y₁ i))
    (fun i ↦ A.himp (A.part (x₂ i)) (A.part (y₂ i))) r h2
  have h4 := A.bComb_mp (fun i ↦ A.himp (x₂ i) (y₂ i))
    (fun i ↦ A.himp (A.part (x₂ i)) (A.part (y₂ i))) _ h3 (sep_himp_to_part_himp_part A x₂ y₂)
  exact sep_swap_himp A (fun i ↦ A.himp (x₂ i) (y₂ i)) (fun i ↦ A.himp (x₁ i) (y₁ i)) r h4

private theorem sep_himp2_to_part {ι : Sort*} (A : ArrowAlgebra.{u}) (c a b : ι → A.carrier) :
    (A.iInf fun i ↦ A.himp (A.himp (c i) (A.himp (a i) (b i)))
      (A.himp (A.part (c i)) (A.himp (A.part (a i)) (A.part (b i))))) ∈ A.sep := by
  have hant1 := sep_himp_post A c (fun i ↦ A.himp (a i) (b i))
    (fun i ↦ A.himp (A.part (a i)) (A.part (b i))) (sep_himp_to_part_himp_part A a b)
  have hant2 := sep_himp_pre A (fun i ↦ A.part (c i)) c
    (fun i ↦ A.himp (A.part (a i)) (A.part (b i)))
    (A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (c i)))
  exact A.bComb_mp (fun i ↦ A.himp (c i) (A.himp (a i) (b i)))
    (fun i ↦ A.himp (c i) (A.himp (A.part (a i)) (A.part (b i))))
    (fun i ↦ A.himp (A.part (c i)) (A.himp (A.part (a i)) (A.part (b i)))) hant2 hant1

private theorem sep_part2_to_himp {ι : Sort*} (A : ArrowAlgebra.{u}) (c a b : ι → A.carrier) :
    (A.iInf fun i ↦ A.himp (A.himp (A.part (c i)) (A.himp (A.part (a i)) (A.part (b i))))
      (A.himp (c i) (A.himp (a i) (b i)))) ∈ A.sep := by
  have hpost1 := sep_himp_post A (fun i ↦ A.part (c i))
    (fun i ↦ A.himp (A.part (a i)) (A.part (b i))) (fun i ↦ A.himp (a i) (b i))
    (sep_part_himp_part_to_himp A a b)
  have hpost2 := sep_himp_pre A c (fun i ↦ A.part (c i)) (fun i ↦ A.himp (a i) (b i))
    (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (c i)))
  exact A.bComb_mp (fun i ↦ A.himp (A.part (c i)) (A.himp (A.part (a i)) (A.part (b i))))
    (fun i ↦ A.himp (A.part (c i)) (A.himp (a i) (b i)))
    (fun i ↦ A.himp (c i) (A.himp (a i) (b i))) hpost2 hpost1

private abbrev Tri (A : ArrowAlgebra.{u}) : Type u := A.carrier × A.carrier × A.carrier
private def tri₁ {A : ArrowAlgebra.{u}} (p : Tri A) : A.carrier := p.1
private def tri₂ {A : ArrowAlgebra.{u}} (p : Tri A) : A.carrier := p.2.1
private def tri₃ {A : ArrowAlgebra.{u}} (p : Tri A) : A.carrier := p.2.2

end Helpers

/-! ### PreHeyting Meet and Join Constructors via `A_fun` (`{partialcanberemoved}`, `{Heytconstr}`)
-/

section Constructors

/-- Binary meet constructor `a × b := (meetStrong_{A_fun} (∂ a) (∂ b))` in an arrow structure. -/
def ArrowStructure.meet (A : ArrowStructure.{u}) (a b : A.carrier) : A.carrier :=
  (A.functionalSub.meetStrong
    ⟨A.part a, A.isFunctional_part a⟩ ⟨A.part b, A.isFunctional_part b⟩).1

/-- Definitional characterization of `ArrowStructure.meet`. -/
theorem ArrowStructure.meet_def (A : ArrowStructure.{u}) (a b : A.carrier) :
    A.meet a b = (A.functionalSub.meetStrong
      ⟨A.part a, A.isFunctional_part a⟩ ⟨A.part b, A.isFunctional_part b⟩).1 := by rfl

/-- Monotonicity of `ArrowStructure.meet` in both arguments. -/
theorem ArrowStructure.meet_mono (A : ArrowStructure.{u}) {a a' b b' : A.carrier}
    (ha : A.le a a') (hb : A.le b b') : A.le (A.meet a b) (A.meet a' b') :=
  (A.functionalSub_le_iff).mp (A.functionalSub.meetStrong_mono
    ((A.functionalSub_le_iff).mpr (A.part_mono ha))
    ((A.functionalSub_le_iff).mpr (A.part_mono hb)))

/-- Binary join constructor `a + b := (joinStrong_{A_fun} (∂ a) (∂ b))` in an arrow structure. -/
def ArrowStructure.join (A : ArrowStructure.{u}) (a b : A.carrier) : A.carrier :=
  (A.functionalSub.joinStrong
    ⟨A.part a, A.isFunctional_part a⟩ ⟨A.part b, A.isFunctional_part b⟩).1

/-- Definitional characterization of `ArrowStructure.join`. -/
theorem ArrowStructure.join_def (A : ArrowStructure.{u}) (a b : A.carrier) :
    A.join a b = (A.functionalSub.joinStrong
      ⟨A.part a, A.isFunctional_part a⟩ ⟨A.part b, A.isFunctional_part b⟩).1 := by rfl

/-- Monotonicity of `ArrowStructure.join` in both arguments. -/
theorem ArrowStructure.join_mono (A : ArrowStructure.{u}) {a a' b b' : A.carrier}
    (ha : A.le a a') (hb : A.le b b') : A.le (A.join a b) (A.join a' b') :=
  (A.functionalSub_le_iff).mp (A.functionalSub.joinStrong_mono
    ((A.functionalSub_le_iff).mpr (A.part_mono ha))
    ((A.functionalSub_le_iff).mpr (A.part_mono hb)))

end Constructors

/-! ### Uniform PreHeyting Combinators in `A.sep` -/

section UniformHeytingCombinators

/-- Uniform left meet-projection combinator `⨅ a b, (a × b) → a ∈ A.sep`. -/
theorem ArrowAlgebra.iInf_meet_proj₁_mem (A : ArrowAlgebra.{u}) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp (A.meet a b) a) ∈ A.sep := by
  have h1 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.meet p.1 p.2) (A.part p.1)) ∈ A.sep :=
    functionalSub_iInf2_mem_sep A _ A.functionalSub_isStrong.iInf_meetStrong_proj₁_mem
  have h2 := sep_strip_part_right A (fun p : A.carrier × A.carrier ↦ A.meet p.1 p.2) Prod.fst h1
  exact A.mem_sep_of_le h2 (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Uniform right meet-projection combinator `⨅ a b, (a × b) → b ∈ A.sep`. -/
theorem ArrowAlgebra.iInf_meet_proj₂_mem (A : ArrowAlgebra.{u}) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp (A.meet a b) b) ∈ A.sep := by
  have h1 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.meet p.1 p.2) (A.part p.2)) ∈ A.sep :=
    functionalSub_iInf2_mem_sep A _ A.functionalSub_isStrong.iInf_meetStrong_proj₂_mem
  have h2 := sep_strip_part_right A (fun p : A.carrier × A.carrier ↦ A.meet p.1 p.2) Prod.snd h1
  exact A.mem_sep_of_le h2 (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Uniform meet-pairing combinator `⨅ c a b, (c → a) → (c → b) → (c → a × b) ∈ A.sep`. -/
theorem ArrowAlgebra.iInf_meet_pair_mem (A : ArrowAlgebra.{u}) :
    (A.iInf fun c : A.carrier ↦ A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      A.himp (A.himp c a) (A.himp (A.himp c b) (A.himp c (A.meet a b)))) ∈ A.sep := by
  have h1 : (A.iInf fun p : Tri A ↦
      A.himp (A.himp (A.part (tri₁ p)) (A.part (tri₂ p)))
        (A.himp (A.himp (A.part (tri₁ p)) (A.part (tri₃ p)))
          (A.himp (A.part (tri₁ p)) (A.meet (tri₂ p) (tri₃ p))))) ∈ A.sep :=
    functionalSub_iInf3_mem_sep A _ A.functionalSub_isStrong.iInf_meetStrong_pair_mem
  have h2 := sep_precomp_bin_himp A tri₁ tri₂ tri₁ tri₃
    (fun p ↦ A.himp (A.part (tri₁ p)) (A.meet (tri₂ p) (tri₃ p))) h1
  have hc_pre : (A.iInf fun p : Tri A ↦
      A.himp (A.himp (A.part (tri₁ p)) (A.meet (tri₂ p) (tri₃ p)))
        (A.himp (tri₁ p) (A.meet (tri₂ p) (tri₃ p)))) ∈ A.sep :=
    sep_himp_pre A tri₁ (fun p ↦ A.part (tri₁ p)) (fun p ↦ A.meet (tri₂ p) (tri₃ p))
      (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun p ↦ A.iInf_le _ (tri₁ p)))
  have h3 := A.bComb_mp (fun p : Tri A ↦ A.himp (tri₁ p) (tri₂ p))
    (fun p ↦ A.himp (A.himp (tri₁ p) (tri₃ p))
      (A.himp (A.part (tri₁ p)) (A.meet (tri₂ p) (tri₃ p))))
    (fun p ↦ A.himp (A.himp (tri₁ p) (tri₃ p)) (A.himp (tri₁ p) (A.meet (tri₂ p) (tri₃ p))))
    (sep_himp_post A (fun p ↦ A.himp (tri₁ p) (tri₃ p)) _ _ hc_pre) h2
  exact A.mem_sep_of_le h3
    (A.le_iInf fun c₀ ↦ A.le_iInf fun a₀ ↦ A.le_iInf fun b₀ ↦ A.iInf_le _ (c₀, a₀, b₀))

/-- Uniform uncurrying combinator `⨅ c a b, (c → a → b) → (c × a → b) ∈ A.sep`. -/
theorem ArrowAlgebra.iInf_himp_uncurry_mem (A : ArrowAlgebra.{u}) :
    (A.iInf fun c : A.carrier ↦ A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      A.himp (A.himp c (A.himp a b)) (A.himp (A.meet c a) b)) ∈ A.sep := by
  have h1 : (A.iInf fun p : Tri A ↦
      A.himp (A.himp (A.part (tri₁ p)) (A.himp (A.part (tri₂ p)) (A.part (tri₃ p))))
        (A.himp (A.meet (tri₁ p) (tri₂ p)) (A.part (tri₃ p)))) ∈ A.sep :=
    functionalSub_iInf3_mem_sep A _ A.functionalSub_isStrong.iInf_himp_uncurryStrong_mem
  have h2 := A.bComb_mp (fun p : Tri A ↦ A.himp (tri₁ p) (A.himp (tri₂ p) (tri₃ p)))
    (fun p ↦ A.himp (A.part (tri₁ p)) (A.himp (A.part (tri₂ p)) (A.part (tri₃ p))))
    (fun p ↦ A.himp (A.meet (tri₁ p) (tri₂ p)) (A.part (tri₃ p)))
    h1 (sep_himp2_to_part A tri₁ tri₂ tri₃)
  have hpost := sep_himp_post A (fun p : Tri A ↦ A.meet (tri₁ p) (tri₂ p))
    (fun p ↦ A.part (tri₃ p)) tri₃
    (A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun p ↦ A.iInf_le _ (tri₃ p)))
  have h3 := A.bComb_mp (fun p : Tri A ↦ A.himp (tri₁ p) (A.himp (tri₂ p) (tri₃ p)))
    (fun p ↦ A.himp (A.meet (tri₁ p) (tri₂ p)) (A.part (tri₃ p)))
    (fun p ↦ A.himp (A.meet (tri₁ p) (tri₂ p)) (tri₃ p)) hpost h2
  exact A.mem_sep_of_le h3
    (A.le_iInf fun c₀ ↦ A.le_iInf fun a₀ ↦ A.le_iInf fun b₀ ↦ A.iInf_le _ (c₀, a₀, b₀))

/-- Uniform currying combinator `⨅ c a b, (c × a → b) → (c → a → b) ∈ A.sep`. -/
theorem ArrowAlgebra.iInf_himp_curry_mem (A : ArrowAlgebra.{u}) :
    (A.iInf fun c : A.carrier ↦ A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      A.himp (A.himp (A.meet c a) b) (A.himp c (A.himp a b))) ∈ A.sep := by
  have h1 : (A.iInf fun p : Tri A ↦
      A.himp (A.himp (A.meet (tri₁ p) (tri₂ p)) (A.part (tri₃ p)))
        (A.himp (A.part (tri₁ p)) (A.himp (A.part (tri₂ p)) (A.part (tri₃ p))))) ∈ A.sep :=
    functionalSub_iInf3_mem_sep A _ A.functionalSub_isStrong.iInf_himp_curryStrong_mem
  have hant := sep_himp_post A (fun p : Tri A ↦ A.meet (tri₁ p) (tri₂ p)) tri₃
    (fun p ↦ A.part (tri₃ p))
    (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun p ↦ A.iInf_le _ (tri₃ p)))
  have h2 := A.bComb_mp (fun p : Tri A ↦ A.himp (A.meet (tri₁ p) (tri₂ p)) (tri₃ p))
    (fun p ↦ A.himp (A.meet (tri₁ p) (tri₂ p)) (A.part (tri₃ p)))
    (fun p ↦ A.himp (A.part (tri₁ p)) (A.himp (A.part (tri₂ p)) (A.part (tri₃ p)))) h1 hant
  have h3 := A.bComb_mp (fun p : Tri A ↦ A.himp (A.meet (tri₁ p) (tri₂ p)) (tri₃ p))
    (fun p ↦ A.himp (A.part (tri₁ p)) (A.himp (A.part (tri₂ p)) (A.part (tri₃ p))))
    (fun p ↦ A.himp (tri₁ p) (A.himp (tri₂ p) (tri₃ p))) (sep_part2_to_himp A tri₁ tri₂ tri₃) h2
  exact A.mem_sep_of_le h3
    (A.le_iInf fun c₀ ↦ A.le_iInf fun a₀ ↦ A.le_iInf fun b₀ ↦ A.iInf_le _ (c₀, a₀, b₀))

/-- Uniform left join-injection combinator `⨅ a b, a → (a + b) ∈ A.sep`. -/
theorem ArrowAlgebra.iInf_join_inl_mem (A : ArrowAlgebra.{u}) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp a (A.join a b)) ∈ A.sep := by
  have h1 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.part p.1) (A.join p.1 p.2)) ∈ A.sep :=
    functionalSub_iInf2_mem_sep A _ A.functionalSub_isStrong.iInf_joinStrong_inl_mem
  have h2 := A.bComb_mp (fun p : A.carrier × A.carrier ↦ p.1)
    (fun p ↦ A.part p.1) (fun p ↦ A.join p.1 p.2) h1
    (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun p ↦ A.iInf_le _ p.1))
  exact A.mem_sep_of_le h2 (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Uniform right join-injection combinator `⨅ a b, b → (a + b) ∈ A.sep`. -/
theorem ArrowAlgebra.iInf_join_inr_mem (A : ArrowAlgebra.{u}) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp b (A.join a b)) ∈ A.sep := by
  have h1 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.part p.2) (A.join p.1 p.2)) ∈ A.sep :=
    functionalSub_iInf2_mem_sep A _ A.functionalSub_isStrong.iInf_joinStrong_inr_mem
  have h2 := A.bComb_mp (fun p : A.carrier × A.carrier ↦ p.2)
    (fun p ↦ A.part p.2) (fun p ↦ A.join p.1 p.2) h1
    (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun p ↦ A.iInf_le _ p.2))
  exact A.mem_sep_of_le h2 (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Uniform join-elimination combinator
`⨅ a b c, (a → c) → (b → c) → ((a + b) → c) ∈ A.sep`. -/
theorem ArrowAlgebra.iInf_join_elim_mem (A : ArrowAlgebra.{u}) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.iInf fun c : A.carrier ↦
      A.himp (A.himp a c) (A.himp (A.himp b c) (A.himp (A.join a b) c))) ∈ A.sep := by
  have h1 : (A.iInf fun p : Tri A ↦
      A.himp (A.himp (A.part (tri₁ p)) (A.part (tri₃ p)))
        (A.himp (A.himp (A.part (tri₂ p)) (A.part (tri₃ p)))
          (A.himp (A.join (tri₁ p) (tri₂ p)) (A.part (tri₃ p))))) ∈ A.sep :=
    functionalSub_iInf3_mem_sep A _ A.functionalSub_isStrong.iInf_joinStrong_elim_mem
  have h2 := sep_precomp_bin_himp A tri₁ tri₃ tri₂ tri₃
    (fun p ↦ A.himp (A.join (tri₁ p) (tri₂ p)) (A.part (tri₃ p))) h1
  have hc_post := sep_himp_post A (fun p : Tri A ↦ A.join (tri₁ p) (tri₂ p))
    (fun p ↦ A.part (tri₃ p)) tri₃
    (A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun p ↦ A.iInf_le _ (tri₃ p)))
  have h3 := A.bComb_mp (fun p : Tri A ↦ A.himp (tri₁ p) (tri₃ p))
    (fun p ↦ A.himp (A.himp (tri₂ p) (tri₃ p))
      (A.himp (A.join (tri₁ p) (tri₂ p)) (A.part (tri₃ p))))
    (fun p ↦ A.himp (A.himp (tri₂ p) (tri₃ p)) (A.himp (A.join (tri₁ p) (tri₂ p)) (tri₃ p)))
    (sep_himp_post A (fun p ↦ A.himp (tri₂ p) (tri₃ p)) _ _ hc_post) h2
  exact A.mem_sep_of_le h3
    (A.le_iInf fun a₀ ↦ A.le_iInf fun b₀ ↦ A.le_iInf fun c₀ ↦ A.iInf_le _ (a₀, b₀, c₀))

end UniformHeytingCombinators

/-! ### Point PreHeyting Algebras (`{Heytconstr}`, `{preHeytingalgfromimpalg}`) -/

section PointPreHeyting

variable (A : ArrowAlgebra.{u})

/-- Left meet projection `(a × b) → a ∈ A.sep`. -/
theorem ArrowAlgebra.meet_proj₁_mem (a b : A.carrier) : A.himp (A.meet a b) a ∈ A.sep :=
  A.mem_sep_of_le A.iInf_meet_proj₁_mem (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b))

/-- Right meet projection `(a × b) → b ∈ A.sep`. -/
theorem ArrowAlgebra.meet_proj₂_mem (a b : A.carrier) : A.himp (A.meet a b) b ∈ A.sep :=
  A.mem_sep_of_le A.iInf_meet_proj₂_mem (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b))

/-- Meet pairing rule: `c → a ∈ A.sep` and `c → b ∈ A.sep` imply `c → (a × b) ∈ A.sep`. -/
theorem ArrowAlgebra.meet_pair_mem {c a b : A.carrier} (ha : A.himp c a ∈ A.sep)
    (hb : A.himp c b ∈ A.sep) : A.himp c (A.meet a b) ∈ A.sep := by
  have hc := A.mem_sep_of_le A.iInf_meet_pair_mem
    (A.le_trans (A.iInf_le _ c) (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b)))
  exact A.mp_mem (A.mp_mem hc ha) hb

/-- Uncurrying rule: `c → (a → b) ∈ A.sep` implies `(c × a) → b ∈ A.sep`. -/
theorem ArrowAlgebra.himp_uncurry_mem {c a b : A.carrier} (h : A.himp c (A.himp a b) ∈ A.sep) :
    A.himp (A.meet c a) b ∈ A.sep :=
  A.mp_mem (A.mem_sep_of_le A.iInf_himp_uncurry_mem
    (A.le_trans (A.iInf_le _ c) (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b)))) h

/-- Currying rule: `(c × a) → b ∈ A.sep` implies `c → (a → b) ∈ A.sep`. -/
theorem ArrowAlgebra.himp_curry_mem {c a b : A.carrier} (h : A.himp (A.meet c a) b ∈ A.sep) :
    A.himp c (A.himp a b) ∈ A.sep :=
  A.mp_mem (A.mem_sep_of_le A.iInf_himp_curry_mem
    (A.le_trans (A.iInf_le _ c) (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b)))) h

/-- Left join injection `a → (a + b) ∈ A.sep`. -/
theorem ArrowAlgebra.join_inl_mem (a b : A.carrier) : A.himp a (A.join a b) ∈ A.sep :=
  A.mem_sep_of_le A.iInf_join_inl_mem (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b))

/-- Right join injection `b → (a + b) ∈ A.sep`. -/
theorem ArrowAlgebra.join_inr_mem (a b : A.carrier) : A.himp b (A.join a b) ∈ A.sep :=
  A.mem_sep_of_le A.iInf_join_inr_mem (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b))

/-- Join elimination rule: `a → c ∈ A.sep` and `b → c ∈ A.sep` imply `(a + b) → c ∈ A.sep`. -/
theorem ArrowAlgebra.join_elim_mem {a b c : A.carrier} (ha : A.himp a c ∈ A.sep)
    (hb : A.himp b c ∈ A.sep) : A.himp (A.join a b) c ∈ A.sep := by
  have hc := A.mem_sep_of_le A.iInf_join_elim_mem
    (A.le_trans (A.iInf_le _ a) (A.le_trans (A.iInf_le _ b) (A.iInf_le _ c)))
  exact A.mp_mem (A.mp_mem hc ha) hb

/-- The `PreHeytingAlgebra` `(A, ⊢)` induced by an arrow algebra `A` (`{Heytconstr}`). -/
@[expose] def ArrowAlgebra.preHeytingAlgebra (A : ArrowAlgebra.{u}) : PreHeytingAlgebra.{u} where
  toPreorderedSet := A.preOrderedSet
  top := A.top
  bot := A.bot
  inf := A.meet
  sup := A.join
  himp := A.himp
  le_top' a := (A.vdash_iff a A.top).mpr (A.himp_mem_of_le (A.le_top a))
  bot_le' a := (A.vdash_iff A.bot a).mpr (A.himp_mem_of_le (A.bot_le a))
  inf_le_left' a b := (A.vdash_iff _ _).mpr (A.meet_proj₁_mem a b)
  inf_le_right' a b := (A.vdash_iff _ _).mpr (A.meet_proj₂_mem a b)
  le_inf' _ _ _ ha hb :=
    (A.vdash_iff _ _).mpr (A.meet_pair_mem ((A.vdash_iff _ _).mp ha) ((A.vdash_iff _ _).mp hb))
  le_sup_left' a b := (A.vdash_iff _ _).mpr (A.join_inl_mem a b)
  le_sup_right' a b := (A.vdash_iff _ _).mpr (A.join_inr_mem a b)
  sup_le' _ _ _ ha hb :=
    (A.vdash_iff _ _).mpr (A.join_elim_mem ((A.vdash_iff _ _).mp ha) ((A.vdash_iff _ _).mp hb))
  le_himp_iff' _ _ _ :=
    ⟨fun h ↦ (A.vdash_iff _ _).mpr (A.himp_uncurry_mem ((A.vdash_iff _ _).mp h)),
     fun h ↦ (A.vdash_iff _ _).mpr (A.himp_curry_mem ((A.vdash_iff _ _).mp h))⟩

/-- Underlying preordered set of `A.preHeytingAlgebra` is `A.preOrderedSet`. -/
@[simp, grind =] theorem ArrowAlgebra.preHeytingAlgebra_toPreorderedSet :
    A.preHeytingAlgebra.toPreorderedSet = A.preOrderedSet := by rfl

/-- Ordering in `A.preHeytingAlgebra` is logical entailment `A.vdash`. -/
@[simp, grind =] theorem ArrowAlgebra.preHeytingAlgebra_le_iff {a b : A.carrier} :
    A.preHeytingAlgebra.le a b ↔ A.vdash a b :=
  iff_of_eq (A.preHeytingAlgebra.toPreorderedSet.le_def a b)

/-- Top element of `A.preHeytingAlgebra` is `A.top`. -/
@[simp, grind =] theorem ArrowAlgebra.preHeytingAlgebra_top :
    A.preHeytingAlgebra.top = A.top := by rfl

/-- Bottom element of `A.preHeytingAlgebra` is `A.bot`. -/
@[simp, grind =] theorem ArrowAlgebra.preHeytingAlgebra_bot :
    A.preHeytingAlgebra.bot = A.bot := by rfl

/-- Binary meet in `A.preHeytingAlgebra` is `A.meet`. -/
@[simp, grind =] theorem ArrowAlgebra.preHeytingAlgebra_inf (a b : A.carrier) :
    A.preHeytingAlgebra.inf a b = A.meet a b := by rfl

/-- Binary join in `A.preHeytingAlgebra` is `A.join`. -/
@[simp, grind =] theorem ArrowAlgebra.preHeytingAlgebra_sup (a b : A.carrier) :
    A.preHeytingAlgebra.sup a b = A.join a b := by rfl

/-- Heyting implication in `A.preHeytingAlgebra` is `A.himp`. -/
@[simp, grind =] theorem ArrowAlgebra.preHeytingAlgebra_himp (a b : A.carrier) :
    A.preHeytingAlgebra.himp a b = A.himp a b := by rfl

/-- The `PreHeytingAlgebra` `(I, ⊢)` induced by an implicative algebra `I`
(`{preHeytingalgfromimpalg}`). -/
@[expose] def ImplicativeAlgebra.preHeytingAlgebra (I : ImplicativeAlgebra.{u}) :
    PreHeytingAlgebra.{u} :=
  I.toArrowAlgebra.preHeytingAlgebra

/-- Ordering in `I.preHeytingAlgebra` is `I.himp a b ∈ I.sep`. -/
@[simp, grind =] theorem ImplicativeAlgebra.preHeytingAlgebra_le_iff (I : ImplicativeAlgebra.{u})
    {a b : I.carrier} : I.preHeytingAlgebra.le a b ↔ I.himp a b ∈ I.sep :=
  (iff_of_eq (I.preHeytingAlgebra.toPreorderedSet.le_def a b)).trans
    (I.toArrowAlgebra.vdash_iff a b)

/-- Top element of `I.preHeytingAlgebra` is `I.top`. -/
@[simp, grind =] theorem ImplicativeAlgebra.preHeytingAlgebra_top (I : ImplicativeAlgebra.{u}) :
    I.preHeytingAlgebra.top = I.top := by rfl

/-- Bottom element of `I.preHeytingAlgebra` is `I.bot`. -/
@[simp, grind =] theorem ImplicativeAlgebra.preHeytingAlgebra_bot (I : ImplicativeAlgebra.{u}) :
    I.preHeytingAlgebra.bot = I.bot := by rfl

/-- Binary meet in `I.preHeytingAlgebra` is `I.toArrowStructure.meet`. -/
@[simp, grind =] theorem ImplicativeAlgebra.preHeytingAlgebra_inf (I : ImplicativeAlgebra.{u})
    (a b : I.carrier) : I.preHeytingAlgebra.inf a b = I.toArrowStructure.meet a b := by rfl

/-- Binary join in `I.preHeytingAlgebra` is `I.toArrowStructure.join`. -/
@[simp, grind =] theorem ImplicativeAlgebra.preHeytingAlgebra_sup (I : ImplicativeAlgebra.{u})
    (a b : I.carrier) : I.preHeytingAlgebra.sup a b = I.toArrowStructure.join a b := by rfl

/-- Heyting implication in `I.preHeytingAlgebra` is `I.himp`. -/
@[simp, grind =] theorem ImplicativeAlgebra.preHeytingAlgebra_himp (I : ImplicativeAlgebra.{u})
    (a b : I.carrier) : I.preHeytingAlgebra.himp a b = I.himp a b := by rfl

end PointPreHeyting

/-! ### Pointwise Power PreHeyting Algebra and Arrow Tripos (`{arrowtripos}`, `{imptripos}`) -/

section ArrowTriposSection

/-- Pointwise uniform power `PreHeytingAlgebra` on `I → A.carrier`, proved directly from the
uniform preHeyting combinators and limited modus ponens without assuming `S^I` is a full
separator. -/
@[expose] def ArrowAlgebra.piUniformPreHeyting (A : ArrowAlgebra.{u}) (I : Type w) :
    PreHeytingAlgebra.{max u w} where
  toPreorderedSet := A.piUniformPreorderedSet I
  top _ := A.top
  bot _ := A.bot
  inf φ ψ i := A.meet (φ i) (ψ i)
  sup φ ψ i := A.join (φ i) (ψ i)
  himp φ ψ i := A.himp (φ i) (ψ i)
  le_top' φ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iComb_mem
    (A.le_iInf fun i ↦ A.le_trans (A.toArrowStructure.iComb_le (φ i))
      (A.himp_mono_right (A.le_top (φ i)))))
  bot_le' φ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iComb_mem
    (A.le_iInf fun i ↦ A.le_trans (A.toArrowStructure.iComb_le A.bot)
      (A.himp_mono_right (A.bot_le (φ i)))))
  inf_le_left' φ ψ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iInf_meet_proj₁_mem
    (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))))
  inf_le_right' φ ψ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iInf_meet_proj₂_mem
    (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))))
  le_inf' χ φ ψ h₁ h₂ := by
    have hcomb : (A.toArrowStructure.pi I).himp (fun i ↦ A.himp (χ i) (φ i))
        (fun i ↦ A.himp (A.himp (χ i) (ψ i)) (A.himp (χ i) (A.meet (φ i) (ψ i)))) ∈
        A.piUniformSep I :=
      (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iInf_meet_pair_mem (A.le_iInf fun i ↦
        A.le_trans (A.iInf_le _ (χ i)) (A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i)))))
    have hs1 := piUniformSep_mp_himp A (fun i ↦ A.himp (χ i) (ψ i))
      (fun i ↦ A.himp (χ i) (A.meet (φ i) (ψ i))) hcomb h₁
    exact piUniformSep_mp_himp A χ (fun i ↦ A.meet (φ i) (ψ i)) hs1 h₂
  le_sup_left' φ ψ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iInf_join_inl_mem
    (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))))
  le_sup_right' φ ψ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iInf_join_inr_mem
    (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))))
  sup_le' φ ψ χ h₁ h₂ := by
    have hcomb : (A.toArrowStructure.pi I).himp (fun i ↦ A.himp (φ i) (χ i))
        (fun i ↦ A.himp (A.himp (ψ i) (χ i)) (A.himp (A.join (φ i) (ψ i)) (χ i))) ∈
        A.piUniformSep I :=
      (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iInf_join_elim_mem (A.le_iInf fun i ↦
        A.le_trans (A.iInf_le _ (φ i)) (A.le_trans (A.iInf_le _ (ψ i)) (A.iInf_le _ (χ i)))))
    have hs1 := piUniformSep_mp_himp A (fun i ↦ A.himp (ψ i) (χ i))
      (fun i ↦ A.himp (A.join (φ i) (ψ i)) (χ i)) hcomb h₁
    exact piUniformSep_mp_himp A (fun i ↦ A.join (φ i) (ψ i)) χ hs1 h₂
  le_himp_iff' χ φ ψ := by
    constructor
    · intro h
      have hcomb : (A.toArrowStructure.pi I).himp (fun i ↦ A.himp (χ i) (A.himp (φ i) (ψ i)))
          (fun i ↦ A.himp (A.meet (χ i) (φ i)) (ψ i)) ∈ A.piUniformSep I :=
        (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iInf_himp_uncurry_mem (A.le_iInf fun i ↦
          A.le_trans (A.iInf_le _ (χ i)) (A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i)))))
      exact piUniformSep_mp_himp A (fun i ↦ A.meet (χ i) (φ i)) ψ hcomb h
    · intro h
      have hcomb : (A.toArrowStructure.pi I).himp (fun i ↦ A.himp (A.meet (χ i) (φ i)) (ψ i))
          (fun i ↦ A.himp (χ i) (A.himp (φ i) (ψ i))) ∈ A.piUniformSep I :=
        (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iInf_himp_curry_mem (A.le_iInf fun i ↦
          A.le_trans (A.iInf_le _ (χ i)) (A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i)))))
      exact piUniformSep_mp_himp A χ (fun i ↦ A.himp (φ i) (ψ i)) hcomb h

section PiUniformPreHeytingAPI
variable (A : ArrowAlgebra.{u}) (I : Type w)

/-- Underlying preordered set of `A.piUniformPreHeyting I` is `A.piUniformPreorderedSet I`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformPreHeyting_toPreorderedSet :
    (A.piUniformPreHeyting I).toPreorderedSet = A.piUniformPreorderedSet I := by rfl

/-- Ordering on `A.piUniformPreHeyting I` is `(⨅ i, φ i → ψ i) ∈ A.sep`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformPreHeyting_le_iff {φ ψ : I → A.carrier} :
    (A.piUniformPreHeyting I).le φ ψ ↔ (A.iInf fun i ↦ A.himp (φ i) (ψ i)) ∈ A.sep :=
  (iff_of_eq ((A.piUniformPreHeyting I).toPreorderedSet.le_def φ ψ)).trans A.mem_piUniformSep_iff

/-- Top element of `A.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformPreHeyting_top (i : I) :
    (A.piUniformPreHeyting I).top i = A.top := by rfl

/-- Bottom element of `A.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformPreHeyting_bot (i : I) :
    (A.piUniformPreHeyting I).bot i = A.bot := by rfl

/-- Binary meet in `A.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformPreHeyting_inf (φ ψ : I → A.carrier) (i : I) :
    (A.piUniformPreHeyting I).inf φ ψ i = A.meet (φ i) (ψ i) := by rfl

/-- Binary join in `A.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformPreHeyting_sup (φ ψ : I → A.carrier) (i : I) :
    (A.piUniformPreHeyting I).sup φ ψ i = A.join (φ i) (ψ i) := by rfl

/-- Heyting implication in `A.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformPreHeyting_himp (φ ψ : I → A.carrier) (i : I) :
    (A.piUniformPreHeyting I).himp φ ψ i = A.himp (φ i) (ψ i) := by rfl

end PiUniformPreHeytingAPI

/-- Universal quantifier `∀_f α j := ⨅ {i // f i = j}, ∂ (α i)` along `f : I → J`. -/
def ArrowAlgebra.forallQuant (A : ArrowAlgebra.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) (j : J) : A.carrier :=
  A.iInf fun i : { i : I // f i = j } ↦ A.part (α i.1)

/-- Definitional characterization of `ArrowAlgebra.forallQuant`. -/
theorem ArrowAlgebra.forallQuant_def (A : ArrowAlgebra.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) :
    A.forallQuant f α = fun j ↦ A.iInf fun i : { i : I // f i = j } ↦ A.part (α i.1) := by rfl

/-- Existential quantifier along `f : I → J`, defined via `existsQuantStrong` on the functional
subalgebra `A.functionalSub` (`{partialcanberemoved}`, `{arrowtripos}`). -/
def ArrowAlgebra.existsQuant (A : ArrowAlgebra.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) (j : J) : A.carrier :=
  (A.functionalSub.toArrowStructure.existsQuantStrong f
    (fun i ↦ ⟨A.part (α i), A.isFunctional_part (α i)⟩) j).1

/-- Definitional characterization of `ArrowAlgebra.existsQuant`. -/
theorem ArrowAlgebra.existsQuant_def (A : ArrowAlgebra.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) :
    A.existsQuant f α = fun j ↦
      (A.functionalSub.toArrowStructure.existsQuantStrong f
        (fun i ↦ ⟨A.part (α i), A.isFunctional_part (α i)⟩) j).1 := by rfl

/-- Universal quantifier adjunction `β ≤ ∀_f α ↔ β ∘ f ≤ α` in `piUniformPreHeyting`. -/
theorem ArrowAlgebra.forallQuant_adj (A : ArrowAlgebra.{u}) {I J : Type w} (f : I → J)
    (β : J → A.carrier) (α : I → A.carrier) :
    (A.piUniformPreHeyting J).le β (A.forallQuant f α) ↔
      (A.piUniformPreHeyting I).le (β ∘ f) α := by
  simp only [piUniformPreHeyting_le_iff]
  have heq : (A.iInf fun i : I ↦ A.himp (β (f i)) (A.part (α i))) =
      (A.iInf fun j : J ↦ A.iInf fun i : { i : I // f i = j } ↦
        A.himp (β j) (A.part (α i.1))) := by
    refine A.le_antisymm (A.le_iInf fun j ↦ A.le_iInf fun i ↦ ?_) (A.le_iInf fun i ↦ ?_)
    · exact A.le_trans (A.iInf_le _ i.1) (by rw [i.2])
    · refine A.le_trans (A.iInf_le _ (f i)) ?_
      exact A.iInf_le _ (⟨i, rfl⟩ : { i' : I // f i' = f i })
  constructor
  · intro h
    have h1 : (A.iInf fun j : J ↦ A.iInf fun i : { i : I // f i = j } ↦
        A.himp (β j) (A.part (α i.1))) ∈ A.sep :=
      A.mem_sep_of_le h (A.iInf_mono fun j ↦ A.himp_iInf_le (β j) _)
    rw [← heq] at h1
    exact sep_strip_part_right A (β ∘ f) α h1
  · intro h
    have h1 : (A.iInf fun i : I ↦ A.himp (β (f i)) (A.part (α i))) ∈ A.sep :=
      sep_add_part_right A (β ∘ f) α h
    rw [heq] at h1
    have ha : (A.iInf fun j : J ↦
        A.himp (A.iInf fun i : { i : I // f i = j } ↦ A.himp (β j) (A.part (α i.1)))
          (A.himp (β j) (A.forallQuant f α j))) ∈ A.sep := by
      refine A.mem_sep_of_le A.aComb_mem (A.le_iInf fun j ↦ ?_)
      rw [A.forallQuant_def]
      dsimp only
      simp_rw [A.toArrowStructure.part_def]
      exact A.aComb_le_iInf (β j) (fun _ : { i : I // f i = j } ↦ A.top) (fun i ↦ α i.1)
    exact sep_closed_under_limited_mp A _ β (A.forallQuant f α) ha h1

/-- Existential quantifier adjunction `∃_f α ≤ β ↔ α ≤ β ∘ f` in `piUniformPreHeyting`,
transferred from `A.functionalSub_isStrong.existsQuantStrong_adj` via `a ↔ ∂ a`
(`{partialcanberemoved}`). -/
theorem ArrowAlgebra.existsQuant_adj (A : ArrowAlgebra.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) (β : J → A.carrier) :
    (A.piUniformPreHeyting J).le (A.existsQuant f α) β ↔
      (A.piUniformPreHeyting I).le α (β ∘ f) := by
  let α' : I → A.functionalSub.carrier := fun i ↦ toFunPart A.toArrowStructure (α i)
  let β' : J → A.functionalSub.carrier := fun j ↦ toFunPart A.toArrowStructure (β j)
  have hadj := A.functionalSub_isStrong.existsQuantStrong_adj f α' β'
  simp only [ArrowAlgebra.IsStrong.piUniformPreHeyting_le_iff, A.mem_functionalSub_sep_iff,
    A.functionalSub_iInf_coe, A.functionalSub_himp_coe] at hadj
  have hlhs : (A.piUniformPreHeyting J).le (A.existsQuant f α) β ↔
      (A.iInf fun j : J ↦ A.himp (A.existsQuant f α j) (A.part (β j))) ∈ A.sep := by
    rw [piUniformPreHeyting_le_iff, ← A.mem_piUniformSep_iff, ← A.mem_piUniformSep_iff]
    exact ⟨fun h ↦ A.piUniformSep_himp_part_of_himp h, fun h ↦ A.piUniformSep_himp_of_himp_part h⟩
  have hrhs : (A.piUniformPreHeyting I).le α (β ∘ f) ↔
      (A.iInf fun i : I ↦ A.himp (A.part (α i)) (A.part (β (f i)))) ∈ A.sep := by
    rw [piUniformPreHeyting_le_iff, ← A.mem_piUniformSep_iff, ← A.mem_piUniformSep_iff]
    exact ⟨fun h ↦ A.piUniformSep_part_himp_of_himp (A.piUniformSep_himp_part_of_himp h),
      fun h ↦ A.piUniformSep_himp_of_himp_part (A.piUniformSep_himp_of_part_himp h)⟩
  exact hlhs.trans (hadj.trans hrhs.symm)

/-- Universal Beck–Chevalley equality in `ArrowAlgebra`: for any pullback square `IsTypePullback`
in `Type w`, reindexing commutes with `forallQuant` on the nose. -/
theorem ArrowAlgebra.beckChevalleyForall (A : ArrowAlgebra.{u}) {W X Y Z : Type w}
    {f₁ : W → X} {f₂ : W → Y} {g₁ : X → Z} {g₂ : Y → Z}
    (hpb : IsTypePullback f₁ f₂ g₁ g₂) (α : Y → A.carrier) :
    (fun x ↦ A.forallQuant g₂ α (g₁ x)) = A.forallQuant f₁ (α ∘ f₂) := by
  funext x
  simp only [ArrowAlgebra.forallQuant]
  have hpb' := (isTypePullback_iff f₁ f₂ g₁ g₂).mp hpb
  refine A.le_antisymm (A.le_iInf fun w ↦ ?_) (A.le_iInf fun y ↦ ?_)
  · exact A.iInf_le _ (⟨f₂ w.1, (congr_fun hpb'.1 w.1).symm.trans (congrArg g₁ w.2)⟩ :
      { y : Y // g₂ y = g₁ x })
  · obtain ⟨w, ⟨hw₁, hw₂⟩, _⟩ := hpb'.2 x y.1 y.2.symm
    have hle : A.le (A.iInf fun w' : { w' : W // f₁ w' = x } ↦ A.part (α (f₂ w'.1)))
        (A.part (α (f₂ w))) :=
      A.iInf_le _ (⟨w, hw₁⟩ : { w' : W // f₁ w' = x })
    simpa [hw₂] using hle

/-- The arrow tripos associated to an arrow algebra `A` (`{arrowtripos}`). -/
@[expose] def ArrowAlgebra.arrowTripos (A : ArrowAlgebra.{u}) : SetTripos.{u, u} where
  obj I := A.piUniformPreHeyting I
  reindex {I J} f :=
    { toFun := fun α ↦ α ∘ f
      monotone' α β h := (A.piUniformPreHeyting_le_iff I).mpr
        (A.mem_sep_of_le ((A.piUniformPreHeyting_le_iff J).mp h)
          (A.le_iInf fun i ↦ A.iInf_le _ (f i)))
      map_top' := PreorderedSet.equiv_refl _ _
      map_bot' := PreorderedSet.equiv_refl _ _
      map_inf' _ _ := PreorderedSet.equiv_refl _ _
      map_sup' _ _ := PreorderedSet.equiv_refl _ _
      map_himp' _ _ := PreorderedSet.equiv_refl _ _ }
  reindex_id _ α := PreorderedSet.equiv_refl _ α
  reindex_comp _ _ _ := PreorderedSet.equiv_refl _ _
  existsQuant f := A.existsQuant f
  exists_adj f := A.existsQuant_adj f
  forallQuant f := A.forallQuant f
  forall_adj f := A.forallQuant_adj f
  beckChevalleyForall {W X Y Z} {f₁ f₂ g₁ g₂} hpb α := by
    have heq : (fun x ↦ A.forallQuant g₂ α (g₁ x)) = A.forallQuant f₁ (α ∘ f₂) :=
      A.beckChevalleyForall hpb α
    change (A.piUniformPreHeyting X).equiv (fun x ↦ A.forallQuant g₂ α (g₁ x))
      (A.forallQuant f₁ (α ∘ f₂))
    rw [heq]
    exact PreorderedSet.equiv_refl _ _
  genericObj := A.carrier
  genericElem := id
  generic_spec _ φ := ⟨φ, PreorderedSet.equiv_refl _ _⟩

section ArrowTriposAPI
variable (A : ArrowAlgebra.{u})

/-- Fiber preHeyting algebra of `A.arrowTripos` over `I`. -/
@[simp, grind =] theorem ArrowAlgebra.arrowTripos_obj (I : Type u) :
    A.arrowTripos.obj I = A.piUniformPreHeyting I := by rfl

/-- Reindexing in `A.arrowTripos` is precomposition `α ∘ f`. -/
@[simp, grind =] theorem ArrowAlgebra.arrowTripos_reindex {I J : Type u} (f : I → J)
    (α : J → A.carrier) : A.arrowTripos.reindex f α = α ∘ f := by rfl

/-- Universal quantifier of `A.arrowTripos` is `A.forallQuant f α`. -/
@[simp, grind =] theorem ArrowAlgebra.arrowTripos_forallQuant {I J : Type u} (f : I → J)
    (α : I → A.carrier) : A.arrowTripos.forallQuant f α = A.forallQuant f α := by rfl

/-- Existential quantifier of `A.arrowTripos` is `A.existsQuant f α`. -/
@[simp, grind =] theorem ArrowAlgebra.arrowTripos_existsQuant {I J : Type u} (f : I → J)
    (α : I → A.carrier) : A.arrowTripos.existsQuant f α = A.existsQuant f α := by rfl

/-- Generic object of `A.arrowTripos` is `A.carrier`. -/
@[simp, grind =] theorem ArrowAlgebra.arrowTripos_genericObj :
    A.arrowTripos.genericObj = A.carrier := by rfl

/-- Generic element of `A.arrowTripos` is `id`. -/
@[simp, grind =] theorem ArrowAlgebra.arrowTripos_genericElem :
    A.arrowTripos.genericElem = id := by rfl

end ArrowTriposAPI

/-- The implicative tripos associated to an implicative algebra `I` (`{imptripos}`). -/
@[expose] def ImplicativeAlgebra.implicativeTripos (I : ImplicativeAlgebra.{u}) :
    SetTripos.{u, u} :=
  I.toArrowAlgebra.arrowTripos

/-- Definitional characterization of `ImplicativeAlgebra.implicativeTripos`. -/
theorem ImplicativeAlgebra.implicativeTripos_def (I : ImplicativeAlgebra.{u}) :
    I.implicativeTripos = I.toArrowAlgebra.arrowTripos := by rfl

/-- Fiber preHeyting algebra of `I.implicativeTripos` over `J`. -/
@[simp, grind =] theorem ImplicativeAlgebra.implicativeTripos_obj (I : ImplicativeAlgebra.{u})
    (J : Type u) : I.implicativeTripos.obj J = I.toArrowAlgebra.piUniformPreHeyting J := by rfl

/-- Reindexing in `I.implicativeTripos` is precomposition `α ∘ f`. -/
@[simp, grind =] theorem ImplicativeAlgebra.implicativeTripos_reindex (I : ImplicativeAlgebra.{u})
    {J K : Type u} (f : J → K) (α : K → I.carrier) :
    I.implicativeTripos.reindex f α = α ∘ f := by rfl

end ArrowTriposSection

/-! ### Existential Quantifier under Compatibility with Joins (`{CompExt}`) -/

section JoinCompatibleQuantifier

/-- When `A` is compatible with joins, `existsQuantJoin f` is left adjoint to reindexing along `f`
(`{CompExt}`). -/
theorem ArrowAlgebra.existsQuantJoin_adj (A : ArrowAlgebra.{u}) {I J : Type w}
    (hc : A.toArrowStructure.IsCompatibleWithJoins) (f : I → J)
    (α : I → A.carrier) (β : J → A.carrier) :
    (A.piUniformPreHeyting J).le (A.existsQuantJoin f α) β ↔
      (A.piUniformPreHeyting I).le α (β ∘ f) :=
  A.existsQuantJoin_adj_preorderedSet hc f α β

/-- Under join compatibility, `existsQuantJoin f α` is logically equivalent to `existsQuant f α`
in `A.piUniformPreHeyting J`. -/
theorem ArrowAlgebra.existsQuantJoin_equiv_existsQuant (A : ArrowAlgebra.{u}) {I J : Type w}
    (hc : A.toArrowStructure.IsCompatibleWithJoins) (f : I → J) (α : I → A.carrier) :
    (A.piUniformPreHeyting J).equiv (A.existsQuantJoin f α) (A.existsQuant f α) :=
  (A.piUniformPreHeyting J).equiv_iff.mpr
    ⟨(A.existsQuantJoin_adj hc f α (A.existsQuant f α)).mpr
        ((A.existsQuant_adj f α (A.existsQuant f α)).mp ((A.piUniformPreHeyting J).le_refl _)),
     (A.existsQuant_adj f α (A.existsQuantJoin f α)).mpr
        ((A.existsQuantJoin_adj hc f α (A.existsQuantJoin f α)).mp
          ((A.piUniformPreHeyting J).le_refl _))⟩

end JoinCompatibleQuantifier

/-! ### Equivalence Transport for `SetTripos` and Universe Lifting -/

section EquivalenceAndULift

/-- Transport a `SetTripos` structure along an `IndexedPreorderEquiv Q P.toIndexedPreorder`. -/
@[expose] def SetTripos.ofIndexedPreorderEquiv {Q : IndexedPreorder.{v₁, u}}
    {P : SetTripos.{v₂, u}} (e : IndexedPreorderEquiv Q P.toIndexedPreorder) :
    SetTripos.{v₁, u} where
  obj I :=
    { toPreorderedSet := Q.obj I
      top := e.invTrans.app I (P.obj I).top
      bot := e.invTrans.app I (P.obj I).bot
      inf a b := e.invTrans.app I ((P.obj I).inf (e.toTrans.app I a) (e.toTrans.app I b))
      sup a b := e.invTrans.app I ((P.obj I).sup (e.toTrans.app I a) (e.toTrans.app I b))
      himp a b := e.invTrans.app I ((P.obj I).himp (e.toTrans.app I a) (e.toTrans.app I b))
      le_top' a := by
        have hl := (Q.obj I).equiv_iff.mp (e.left_inv I a)
        exact ((Q.obj I).le_def _ _).mp
          ((Q.obj I).le_trans hl.2 ((e.invTrans.app I).monotone ((P.obj I).le_top _)))
      bot_le' a := by
        have hl := (Q.obj I).equiv_iff.mp (e.left_inv I a)
        exact ((Q.obj I).le_def _ _).mp
          ((Q.obj I).le_trans ((e.invTrans.app I).monotone ((P.obj I).bot_le _)) hl.1)
      inf_le_left' a b := by
        have hl := (Q.obj I).equiv_iff.mp (e.left_inv I a)
        exact ((Q.obj I).le_def _ _).mp
          ((Q.obj I).le_trans ((e.invTrans.app I).monotone ((P.obj I).inf_le_left _ _)) hl.1)
      inf_le_right' a b := by
        have hl := (Q.obj I).equiv_iff.mp (e.left_inv I b)
        exact ((Q.obj I).le_def _ _).mp
          ((Q.obj I).le_trans ((e.invTrans.app I).monotone ((P.obj I).inf_le_right _ _)) hl.1)
      le_inf' c a b hca hcb := by
        have hl := (Q.obj I).equiv_iff.mp (e.left_inv I c)
        have h1 := (e.toTrans.app I).monotone (((Q.obj I).le_def _ _).mpr hca)
        have h2 := (e.toTrans.app I).monotone (((Q.obj I).le_def _ _).mpr hcb)
        exact ((Q.obj I).le_def _ _).mp
          ((Q.obj I).le_trans hl.2 ((e.invTrans.app I).monotone ((P.obj I).le_inf h1 h2)))
      le_sup_left' a b := by
        have hl := (Q.obj I).equiv_iff.mp (e.left_inv I a)
        exact ((Q.obj I).le_def _ _).mp
          ((Q.obj I).le_trans hl.2 ((e.invTrans.app I).monotone ((P.obj I).le_sup_left _ _)))
      le_sup_right' a b := by
        have hl := (Q.obj I).equiv_iff.mp (e.left_inv I b)
        exact ((Q.obj I).le_def _ _).mp
          ((Q.obj I).le_trans hl.2 ((e.invTrans.app I).monotone ((P.obj I).le_sup_right _ _)))
      sup_le' a b c hac hbc := by
        have hl := (Q.obj I).equiv_iff.mp (e.left_inv I c)
        have h1 := (e.toTrans.app I).monotone (((Q.obj I).le_def _ _).mpr hac)
        have h2 := (e.toTrans.app I).monotone (((Q.obj I).le_def _ _).mpr hbc)
        exact ((Q.obj I).le_def _ _).mp
          ((Q.obj I).le_trans ((e.invTrans.app I).monotone ((P.obj I).sup_le h1 h2)) hl.1)
      le_himp_iff' c a b := by
        refine (iff_of_eq ((Q.obj I).le_def _ _)).symm.trans ?_
        refine Iff.trans ?_ (iff_of_eq ((Q.obj I).le_def _ _))
        have hrc := (P.obj I).equiv_iff.mp
          (e.right_inv I ((P.obj I).himp (e.toTrans.app I a) (e.toTrans.app I b)))
        have hlc := (Q.obj I).equiv_iff.mp (e.left_inv I c)
        have hri := (P.obj I).equiv_iff.mp
          (e.right_inv I ((P.obj I).inf (e.toTrans.app I c) (e.toTrans.app I a)))
        have hlb := (Q.obj I).equiv_iff.mp (e.left_inv I b)
        constructor
        · intro h
          have h1 := (P.obj I).le_trans ((e.toTrans.app I).monotone h) hrc.1
          have h2 := ((P.obj I).le_himp_iff _ _ _).mp h1
          exact (Q.obj I).le_trans ((e.invTrans.app I).monotone h2) hlb.1
        · intro h
          have h1 := (P.obj I).le_trans hri.2 ((e.toTrans.app I).monotone h)
          have h2 := ((P.obj I).le_himp_iff _ _ _).mpr h1
          exact (Q.obj I).le_trans hlc.2 ((e.invTrans.app I).monotone h2) }
  reindex {I J} f :=
    { toPreorderHom := Q.reindex f
      map_top' := (Q.obj I).equiv_trans ((Q.obj I).equiv_symm (e.invTrans.naturality f _))
        ((e.invTrans.app I).map_equiv (P.reindex f).map_top)
      map_bot' := (Q.obj I).equiv_trans ((Q.obj I).equiv_symm (e.invTrans.naturality f _))
        ((e.invTrans.app I).map_equiv (P.reindex f).map_bot)
      map_inf' a b := (Q.obj I).equiv_trans ((Q.obj I).equiv_symm (e.invTrans.naturality f _))
        ((e.invTrans.app I).map_equiv ((P.obj I).equiv_trans ((P.reindex f).map_inf _ _)
          ((P.obj I).inf_congr_equiv
            ((P.obj I).equiv_symm (e.toTrans.naturality f a))
            ((P.obj I).equiv_symm (e.toTrans.naturality f b)))))
      map_sup' a b := (Q.obj I).equiv_trans ((Q.obj I).equiv_symm (e.invTrans.naturality f _))
        ((e.invTrans.app I).map_equiv ((P.obj I).equiv_trans ((P.reindex f).map_sup _ _)
          ((P.obj I).sup_congr_equiv
            ((P.obj I).equiv_symm (e.toTrans.naturality f a))
            ((P.obj I).equiv_symm (e.toTrans.naturality f b)))))
      map_himp' a b := (Q.obj I).equiv_trans ((Q.obj I).equiv_symm (e.invTrans.naturality f _))
        ((e.invTrans.app I).map_equiv ((P.obj I).equiv_trans ((P.reindex f).map_himp _ _)
          ((P.obj I).himp_congr_equiv
            ((P.obj I).equiv_symm (e.toTrans.naturality f a))
            ((P.obj I).equiv_symm (e.toTrans.naturality f b))))) }
  reindex_id := Q.reindex_id
  reindex_comp := Q.reindex_comp
  existsQuant {I J} f α := e.invTrans.app J (P.existsQuant f (e.toTrans.app I α))
  exists_adj {I J} f α β := by
    change (Q.obj J).le _ β ↔ (Q.obj I).le α (Q.reindex f β)
    have hre := (P.obj J).equiv_iff.mp
      (e.right_inv J (P.existsQuant f (e.toTrans.app I α)))
    have hlb := (Q.obj J).equiv_iff.mp (e.left_inv J β)
    have hnat := (P.obj I).equiv_iff.mp (e.toTrans.naturality f β)
    have hla := (Q.obj I).equiv_iff.mp (e.left_inv I α)
    have hlr := (Q.obj I).equiv_iff.mp (e.left_inv I (Q.reindex f β))
    constructor
    · intro h
      have h1 := (P.obj J).le_trans hre.2 ((e.toTrans.app J).monotone h)
      have h2 := (P.exists_adj f _ _).mp h1
      have h3 := (P.obj I).le_trans h2 hnat.2
      exact (Q.obj I).le_trans hla.2 ((Q.obj I).le_trans ((e.invTrans.app I).monotone h3) hlr.1)
    · intro h
      have h1 := (P.obj I).le_trans ((e.toTrans.app I).monotone h) hnat.1
      have h2 := (P.exists_adj f _ _).mpr h1
      exact (Q.obj J).le_trans ((e.invTrans.app J).monotone h2) hlb.1
  forallQuant {I J} f α := e.invTrans.app J (P.forallQuant f (e.toTrans.app I α))
  forall_adj {I J} f β α := by
    change (Q.obj J).le β _ ↔ (Q.obj I).le (Q.reindex f β) α
    have hrf := (P.obj J).equiv_iff.mp
      (e.right_inv J (P.forallQuant f (e.toTrans.app I α)))
    have hlb := (Q.obj J).equiv_iff.mp (e.left_inv J β)
    have hnat := (P.obj I).equiv_iff.mp (e.toTrans.naturality f β)
    have hla := (Q.obj I).equiv_iff.mp (e.left_inv I α)
    have hlr := (Q.obj I).equiv_iff.mp (e.left_inv I (Q.reindex f β))
    constructor
    · intro h
      have h1 := (P.obj J).le_trans ((e.toTrans.app J).monotone h) hrf.1
      have h2 := (P.forall_adj f _ _).mp h1
      have h3 := (P.obj I).le_trans hnat.1 h2
      exact (Q.obj I).le_trans hlr.2 ((Q.obj I).le_trans ((e.invTrans.app I).monotone h3) hla.1)
    · intro h
      have h1 := (P.obj I).le_trans hnat.2 ((e.toTrans.app I).monotone h)
      have h2 := (P.forall_adj f _ _).mpr h1
      exact (Q.obj J).le_trans hlb.2 ((e.invTrans.app J).monotone h2)
  beckChevalleyForall {W X Y Z} {f₁ f₂ g₁ g₂} hpb α := by
    change (Q.obj X).equiv
      (Q.reindex g₁ (e.invTrans.app Z (P.forallQuant g₂ (e.toTrans.app Y α))))
      (e.invTrans.app X (P.forallQuant f₁ (e.toTrans.app W (Q.reindex f₂ α))))
    refine (Q.obj X).equiv_trans ((Q.obj X).equiv_symm (e.invTrans.naturality g₁ _))
      ((e.invTrans.app X).map_equiv ?_)
    refine (P.obj X).equiv_trans (P.beckChevalleyForall hpb (e.toTrans.app Y α)) ?_
    have hnat := (P.obj W).equiv_iff.mp ((P.obj W).equiv_symm (e.toTrans.naturality f₂ α))
    exact (P.obj X).equiv_iff.mpr
      ⟨P.monotone_forallQuant f₁ hnat.1, P.monotone_forallQuant f₁ hnat.2⟩
  genericObj := P.genericObj
  genericElem := e.invTrans.app P.genericObj P.genericElem
  generic_spec I φ := by
    obtain ⟨chi, hchi⟩ := P.generic_spec I (e.toTrans.app I φ)
    refine ⟨chi, ?_⟩
    change (Q.obj I).equiv φ (Q.reindex chi (e.invTrans.app P.genericObj P.genericElem))
    have h1 := (Q.obj I).equiv_symm (e.left_inv I φ)
    have h2 := (e.invTrans.app I).map_equiv hchi
    have hr := (P.obj P.genericObj).equiv_symm (e.right_inv P.genericObj P.genericElem)
    have h3 := (P.reindex chi).map_equiv hr
    have h4 := (P.obj I).equiv_symm
      (e.toTrans.naturality chi (e.invTrans.app P.genericObj P.genericElem))
    have hl := e.left_inv I (Q.reindex chi (e.invTrans.app P.genericObj P.genericElem))
    exact (Q.obj I).equiv_trans h1 ((Q.obj I).equiv_trans h2
      ((Q.obj I).equiv_trans ((e.invTrans.app I).map_equiv ((P.obj I).equiv_trans h3 h4)) hl))

/-- Underlying `IndexedPreorder` of `SetTripos.ofIndexedPreorderEquiv e` equals `Q`. -/
@[simp, grind =] theorem SetTripos.ofIndexedPreorderEquiv_toIndexedPreorder
    {Q : IndexedPreorder.{v₁, u}} {P : SetTripos.{v₂, u}}
    (e : IndexedPreorderEquiv Q P.toIndexedPreorder) :
    (SetTripos.ofIndexedPreorderEquiv e).toIndexedPreorder = Q := by rfl

/-- Fiber ordering on `SetTripos.ofIndexedPreorderEquiv e` coincides with `Q.obj I`. -/
@[simp, grind =] theorem SetTripos.ofIndexedPreorderEquiv_le_iff
    {Q : IndexedPreorder.{v₁, u}} {P : SetTripos.{v₂, u}}
    (e : IndexedPreorderEquiv Q P.toIndexedPreorder) (I : Type u)
    {α β : (Q.obj I).carrier} :
    ((SetTripos.ofIndexedPreorderEquiv e).obj I).le α β ↔ (Q.obj I).le α β :=
  (iff_of_eq (((SetTripos.ofIndexedPreorderEquiv e).obj I).le_def α β)).trans
    (iff_of_eq ((Q.obj I).le_def α β)).symm

/-- Generic object of `SetTripos.ofIndexedPreorderEquiv e` is `P.genericObj`. -/
@[simp, grind =] theorem SetTripos.ofIndexedPreorderEquiv_genericObj
    {Q : IndexedPreorder.{v₁, u}} {P : SetTripos.{v₂, u}}
    (e : IndexedPreorderEquiv Q P.toIndexedPreorder) :
    (SetTripos.ofIndexedPreorderEquiv e).genericObj = P.genericObj := by rfl

/-- Generic element of `SetTripos.ofIndexedPreorderEquiv e` is
`e.invTrans.app P.genericObj P.genericElem`. -/
@[simp, grind =] theorem SetTripos.ofIndexedPreorderEquiv_genericElem
    {Q : IndexedPreorder.{v₁, u}} {P : SetTripos.{v₂, u}}
    (e : IndexedPreorderEquiv Q P.toIndexedPreorder) :
    (SetTripos.ofIndexedPreorderEquiv e).genericElem =
      e.invTrans.app P.genericObj P.genericElem := by rfl

/-- Universe lift of an arrow structure `A : ArrowStructure.{u}` to `Type (max u v)`. -/
@[expose] def ArrowStructure.ulift.{v', u'} (A : ArrowStructure.{u'}) :
    ArrowStructure.{max u' v'} where
  carrier := ULift.{v', u'} A.carrier
  completeLattice := @ULift.instCompleteLattice A.carrier A.completeLattice
  himp x y := ULift.up (A.himp x.down y.down)
  himp_anti_left' {_ _ _} h := A.himp_anti_left' h
  himp_mono_right' {_ _ _} h := A.himp_mono_right' h

section ArrowStructureULiftAPI
variable (A : ArrowStructure.{u})

/-- Carrier of `A.ulift.{v}` is `ULift.{v, u} A.carrier`. -/
@[simp, grind =] theorem ArrowStructure.ulift_carrier :
    (A.ulift.{v}).carrier = ULift.{v, u} A.carrier := by rfl

/-- Ordering on `A.ulift.{v}` reduces to `A.le` on `.down`. -/
@[simp, grind =] theorem ArrowStructure.ulift_le_iff {x y : (A.ulift.{v}).carrier} :
    (A.ulift.{v}).le x y ↔ A.le x.down y.down :=
  (iff_of_eq ((A.ulift.{v}).le_def x y)).trans (iff_of_eq (A.le_def x.down y.down)).symm

/-- Implication in `A.ulift.{v}` is `ULift.up (A.himp x.down y.down)`. -/
@[simp, grind =] theorem ArrowStructure.ulift_himp (x y : (A.ulift.{v}).carrier) :
    (A.ulift.{v}).himp x y = ULift.up (A.himp x.down y.down) := by rfl

/-- Down-projection of `sInf` in `A.ulift.{v}`. -/
@[simp] theorem ArrowStructure.ulift_sInf_down (B : Set (A.ulift.{v}).carrier) :
    ((A.ulift.{v}).sInf B).down = A.sInf (ULift.down '' B) := by
  let _ := A.completeLattice
  let B' : Set (ULift.{v, u} A.carrier) := B
  have h1 : ((A.ulift.{v}).sInf B).down = (InfSet.sInf B').down :=
    congrArg ULift.down ((A.ulift.{v}).sInf_def B)
  have h2 : (InfSet.sInf B').down = InfSet.sInf (ULift.up ⁻¹' B') :=
    ULift.down_sInf B'
  have h3 : InfSet.sInf (ULift.up ⁻¹' B') = A.sInf (ULift.down '' B) := by
    rw [A.sInf_def]
    congr 1; ext x
    exact ⟨fun hx ↦ ⟨ULift.up x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by cases y; exact hyx ▸ hy⟩
  exact h1.trans (h2.trans h3)

/-- Down-projection of `iInf` in `A.ulift.{v}`. -/
@[simp] theorem ArrowStructure.ulift_iInf_down {ι : Sort*}
    (f : ι → (A.ulift.{v}).carrier) :
    ((A.ulift.{v}).iInf f).down = A.iInf fun i ↦ (f i).down := by
  rw [(A.ulift.{v}).iInf_eq_sInf, ulift_sInf_down, A.iInf_eq_sInf]
  congr 1; ext x
  exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩,
    by rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩⟩

end ArrowStructureULiftAPI

/-- Universe lift of an arrow algebra `A : ArrowAlgebra.{u}` to `Type (max u v)`. -/
@[expose] def ArrowAlgebra.ulift.{v', u'} (A : ArrowAlgebra.{u'}) :
    ArrowAlgebra.{max u' v'} where
  toArrowStructure := A.toArrowStructure.ulift.{v', u'}
  sep := { x : ULift.{v', u'} A.carrier | x.down ∈ A.sep }
  isSeparator' := by
    refine (ArrowStructure.isSeparator_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hle
      exact A.mem_sep_of_le hx ((ArrowStructure.ulift_le_iff A.toArrowStructure).mp hle)
    · intro x y hxy hx; exact A.mp_mem hxy hx
    · change (A.toArrowStructure.ulift.{v', u'}.kComb).down ∈ A.sep
      rw [ArrowStructure.kComb_def]
      simp_rw [ArrowStructure.ulift_iInf_down, ArrowStructure.ulift_himp]
      refine A.mem_sep_of_le A.kComb_mem (A.le_iInf fun x ↦ A.le_iInf fun y ↦ ?_)
      exact A.kComb_le x.down y.down
    · change (A.toArrowStructure.ulift.{v', u'}.sComb).down ∈ A.sep
      rw [ArrowStructure.sComb_def]
      simp_rw [ArrowStructure.ulift_iInf_down, ArrowStructure.ulift_himp]
      refine A.mem_sep_of_le A.sComb_mem (A.le_iInf fun x ↦ A.le_iInf fun y ↦ A.le_iInf fun z ↦ ?_)
      exact A.sComb_le x.down y.down z.down
    · change (A.toArrowStructure.ulift.{v', u'}.aComb).down ∈ A.sep
      rw [ArrowStructure.aComb_def]
      simp_rw [ArrowStructure.ulift_iInf_down, ArrowStructure.ulift_himp]
      refine A.mem_sep_of_le A.aComb_mem (A.le_iInf fun x ↦ A.le_iInf fun ⟨B, hB⟩ ↦ ?_)
      have hB' : ∀ b ∈ ULift.down '' B, ∃ y z : A.carrier, A.himp y z = b := by
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨y, z, rfl⟩ := hB b hb
        exact ⟨y.down, z.down, rfl⟩
      have hs1 : ((A.toArrowStructure.ulift.{v', u'}).sInf
          (((A.toArrowStructure.ulift.{v', u'}).himp x) '' B)).down =
          A.sInf ((A.himp x.down) '' (ULift.down '' B)) := by
        rw [ArrowStructure.ulift_sInf_down]
        congr 1; ext w
        exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b.down, ⟨b, hb, rfl⟩, rfl⟩,
          by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩⟩
      have hs2 : ((A.toArrowStructure.ulift.{v', u'}).sInf B).down =
          A.sInf (ULift.down '' B) :=
        ArrowStructure.ulift_sInf_down A.toArrowStructure B
      change A.le A.aComb (A.himp _ (A.himp x.down _))
      rw [hs1, hs2]
      exact A.aComb_le x.down (ULift.down '' B) hB'

/-- Membership in `(A.ulift.{v}).sep` reduces to `x.down ∈ A.sep`. -/
@[simp, grind =] theorem ArrowAlgebra.mem_ulift_sep_iff (A : ArrowAlgebra.{u})
    {x : (A.ulift.{v}).carrier} : x ∈ (A.ulift.{v}).sep ↔ x.down ∈ A.sep := by rfl

/-- Non-vacuity witness: the lifted four-element diamond arrow algebra gives a nontrivial
`SetTripos.{u, u}` for every universe `u`. -/
theorem exists_arrowTripos_nontrivial :
    ∃ (A : ArrowAlgebra.{u}), Nonempty (SetTripos.{u, u}) ∧ Nontrivial A.carrier :=
  ⟨diamondArrowAlgebra.ulift.{u, 0}, ⟨(diamondArrowAlgebra.ulift.{u, 0}).arrowTripos⟩,
    ⟨⟨ULift.up .bot, ULift.up .top, nofun⟩⟩⟩

end EquivalenceAndULift

end Papers.arxiv_2308_14096
