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

public import Papers.arxiv_2308_14096.ArrowCombinators
public import Mathlib.Data.Fin.VecNotation

/-!
# Interpretation of Lambda Terms in Strong Arrow Algebras (`arXiv:2308.14096v5`)

Properties of intrinsic application and abstraction in arrow structures, separator closure under
application in strong arrow algebras, combinators `E`, `K`, and `S`, the induced implicative
ordered combinatory algebra (`ImplicativeOCA`), syntax and semantics of `λ`-terms and combinatory
terms, bracket abstraction, translation from `λ`-terms to combinatory terms, the fundamental
theorem that every closed `λ`-term evaluates into every separator of a strong arrow algebra, and
logical equivalence of `a` and `∂ a` in Benno van den Berg and Marcus Briet, *"Arrow algebras"*
(`arXiv:2308.14096v5`), verified under standard Lean axioms.

## Main declarations

- `ArrowStructure.app_mono`, `ArrowStructure.app_himp_le`, `ArrowStructure.app_le_of_le_himp`,
  `ArrowStructure.app_himp_himp_le`, `ArrowStructure.app_himp_iInf_himp_le`,
  `ArrowStructure.app_himp_part_le`, `ArrowStructure.app_le_of_le_himp_himp`,
  `ArrowStructure.app_le_part_of_le_himp_part`, `ArrowStructure.lam_mono`,
  `ArrowStructure.app_lam_le`: properties of intrinsic application and abstraction (`{AppProp}`,
  `{abstraction}`).
- `ArrowAlgebra.IsStrong.app_mem`, `ArrowStructure.eComb`, `ArrowStructure.app_eComb_le`,
  `ArrowStructure.eComb_app_le_himp`, `ArrowAlgebra.IsStrong.iInf_himp_himp_app_mem`,
  `ArrowAlgebra.IsStrong.eComb_mem`: separator closure under application and the extraction
  combinator `E` in strong arrow algebras (`{SepApp}`, `{etainsep}`).
- `ArrowStructure.kCombTCA`, `ArrowStructure.app_app_kCombTCA_le`,
  `ArrowAlgebra.kCombTCA_mem`, `ArrowAlgebra.IsStrong.kCombTCA_mem`,
  `ArrowStructure.sCombTCA`, `ArrowStructure.app_app_app_sCombTCA_le`,
  `ArrowAlgebra.IsStrong.sCombTCA_mem`: total combinatory algebra combinators `K` and `S`
  (`{arrowalgebratca}`).
- `ImplicativeOCA`, `ArrowAlgebra.toImplicativeOCA`, `exists_nontrivial_implicativeOCA`:
  implicative ordered combinatory algebras and the canonical construction from any strong arrow
  algebra (`{implicativeoca}`, `{strongalgebrasareimplicativeocas}`).
- `LambdaTerm`, `LambdaTerm.freeVars`, `LambdaTerm.eval`, `LambdaTerm.eval_congr`,
  `LambdaTerm.eval_mono`, `LambdaTerm.tupleEnv`, `LambdaTerm.evalTuple`,
  `LambdaTerm.evalTuple_mono`: `λ`-terms and their monotone interpretation (`{lambdaterms}`,
  `{lambdainterpretation}`, `{monotonicityoflambdaterms}`).
- `CombTerm`, `CombTerm.freeVars`, `CombTerm.eval`, `CombTerm.eval_mem_sep`,
  `CombTerm.abstract`, `CombTerm.freeVars_abstract`, `CombTerm.app_eval_abstract_le`,
  `LambdaTerm.toCombTerm`, `LambdaTerm.freeVars_toCombTerm`, `LambdaTerm.toCombTerm_eval_le`,
  `LambdaTerm.eval_mem_sep`, `LambdaTerm.eval_closed_mem_sep`, `LambdaTerm.evalTuple_mem_sep`:
  combinatory terms, bracket abstraction, translation, and separator membership in strong arrow
  algebras (`{combinatoryterm}`, `{intofcombterms}`, `{combsep}`, `{lambdaforcombterms}`,
  `{combabs}`, `{translatinglambdatocomb}`, `{lambdacomb}`, `{lambda}`).
- `ArrowAlgebra.iInf_himp_part_mem_sep`, `ArrowAlgebra.iInf_part_himp_mem_sep`,
  `ArrowAlgebra.himp_part_mem`, `ArrowAlgebra.part_himp_mem`,
  `ArrowAlgebra.himp_mem_of_himp_part_mem`, `ArrowAlgebra.himp_part_mem_of_himp_mem`,
  `ArrowAlgebra.part_mem_of_mem`, `ArrowAlgebra.mem_of_part_mem`,
  `ArrowAlgebra.piUniformSep_himp_of_himp_part`, `ArrowAlgebra.piUniformSep_himp_part_of_himp`,
  `ArrowAlgebra.piUniformSep_himp_of_part_himp`, `ArrowAlgebra.piUniformSep_part_himp_of_himp`:
  logical equivalence `a ↔ ∂ a` and `piUniformSep` transfer lemmas (`{partialcanberemoved}`).

## Source correspondence

Corresponds to `arrow_algebra_revised.tex` (`v5`): Section 4
(lines 576–805: `{lambdaterms}`, `{AppProp}`, `{abstraction}`, `{lambdainterpretation}`,
`{monotonicityoflambdaterms}`, `{lambda}`, `{SepApp}`, `{etainsep}`, `{arrowalgebratca}`,
`{implicativeoca}`, `{strongalgebrasareimplicativeocas}`, `{combinatoryterm}`, `{intofcombterms}`,
`{combsep}`, `{lambdaforcombterms}`, `{combabs}`, `{translatinglambdatocomb}`, `{lambdacomb}`)
and `{partialcanberemoved}` (lines 1018–1028). Formalization notes: None.
-/

public section

namespace Papers.arxiv_2308_14096

universe u v w

/-! ### Intrinsic Application and Abstraction Properties -/

section AppAndLamProps
variable (A : ArrowStructure.{u})

/-- Monotonicity of intrinsic application in both arguments (`{AppProp}`(1)). -/
theorem ArrowStructure.app_mono {a a' b b' : A.carrier} (ha : A.le a a') (hb : A.le b b') :
    A.le (A.app a b) (A.app a' b') := by
  rw [A.app_def, A.app_def]
  refine A.sInf_le_sInf fun x hx ↦ ?_
  rw [A.mem_appSet_iff] at hx ⊢
  exact A.le_trans ha (A.le_trans hx (A.himp_anti_left hb))

/-- Application elimination law `(a → b) · a ≤ b` (`{AppProp}`(2)). -/
theorem ArrowStructure.app_himp_le (a b : A.carrier) :
    A.le (A.app (A.himp a b) a) b := by
  rw [A.app_def]
  exact A.sInf_le ((A.mem_appSet_iff).mpr (A.le_refl _))

/-- If `a ≤ b → c`, then `a · b ≤ c`. -/
theorem ArrowStructure.app_le_of_le_himp {a b c : A.carrier}
    (h : A.le a (A.himp b c)) : A.le (A.app a b) c := by
  rw [A.app_def]
  exact A.sInf_le ((A.mem_appSet_iff).mpr h)

/-- Application elimination law `(a → b → c) · a ≤ b → c`. -/
theorem ArrowStructure.app_himp_himp_le (a b c : A.carrier) :
    A.le (A.app (A.himp a (A.himp b c)) a) (A.himp b c) :=
  A.app_himp_le a (A.himp b c)

/-- Application elimination into an indexed infimum of implications:
`(a → ⨅ i, b i → c i) · a ≤ ⨅ i, b i → c i`. -/
theorem ArrowStructure.app_himp_iInf_himp_le {ι : Sort*} (a : A.carrier) (b c : ι → A.carrier) :
    A.le (A.app (A.himp a (A.iInf fun i ↦ A.himp (b i) (c i))) a)
      (A.iInf fun i ↦ A.himp (b i) (c i)) :=
  A.app_himp_le a (A.iInf fun i ↦ A.himp (b i) (c i))

/-- Application elimination into `part`: `(a → ∂ b) · a ≤ ∂ b`. -/
theorem ArrowStructure.app_himp_part_le (a b : A.carrier) :
    A.le (A.app (A.himp a (A.part b)) a) (A.part b) :=
  A.app_himp_le a (A.part b)

/-- If `a ≤ b → c → d`, then `a · b ≤ c → d`. -/
theorem ArrowStructure.app_le_of_le_himp_himp {a b c d : A.carrier}
    (h : A.le a (A.himp b (A.himp c d))) : A.le (A.app a b) (A.himp c d) :=
  A.app_le_of_le_himp h

/-- If `a ≤ b → ∂ c`, then `a · b ≤ ∂ c`. -/
theorem ArrowStructure.app_le_part_of_le_himp_part {a b c : A.carrier}
    (h : A.le a (A.himp b (A.part c))) : A.le (A.app a b) (A.part c) :=
  A.app_le_of_le_himp h

/-- Monotonicity of intrinsic abstraction `λ f` with respect to pointwise `A.le`
(`{abstraction}`(1)). -/
theorem ArrowStructure.lam_mono {f g : A.carrier → A.carrier} (h : ∀ a, A.le (f a) (g a)) :
    A.le (A.lam f) (A.lam g) := by
  rw [A.lam_def, A.lam_def]
  exact A.iInf_mono fun a ↦ A.himp_mono_right (h a)

/-- Reduction law `(λ f) · a ≤ f a` in an arrow structure (`{abstraction}`(2)). -/
theorem ArrowStructure.app_lam_le (f : A.carrier → A.carrier) (a : A.carrier) :
    A.le (A.app (A.lam f) a) (f a) :=
  A.app_le_of_le_himp (A.lam_le f a)

end AppAndLamProps

/-! ### Strong Arrow Algebras, Combinators `E`, `K`, `S`, and Implicative OCAs -/

section StrongSeparatorAndCombs

private theorem fin_heyting_mem_sep {n : ℕ} (A : ArrowAlgebra.{u}) (φ : ImpFormula (Fin n))
    (hφ : ∀ (H : Type) [HeytingAlgebra H] (v : Fin n → H), φ.eval v = ⊤) :
    (A.iInf fun v : Fin n → A.carrier ↦ evalImpFormula A.toArrowStructure v φ) ∈ A.sep :=
  iInf_evalImpFormula_mem_sep_of_heytingEntails A φ
    (ImpFormula.heytingEntails_iff.mpr fun H _ v _ ↦ hφ H v)

/-- Every separator in a strong arrow algebra is closed under intrinsic application
(`{SepApp}`). -/
theorem ArrowAlgebra.IsStrong.app_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    {a b : A.carrier} (ha : a ∈ A.sep) (hb : b ∈ A.sep) : A.app a b ∈ A.sep := by
  have ha_le : A.le a (A.sInf ((A.himp b) '' A.appSet a b)) := by
    refine A.le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (A.toArrowStructure.mem_appSet_iff).mp hx
  have h_ant : A.sInf ((A.himp b) '' A.appSet a b) ∈ A.sep :=
    A.mem_sep_of_le ha ha_le
  have h_imp : A.himp (A.sInf ((A.himp b) '' A.appSet a b))
      (A.himp b (A.sInf (A.appSet a b))) ∈ A.sep :=
    A.mem_sep_of_le ((A.isStrong_iff).mp hstrong)
      (A.toArrowStructure.unrestrictedAComb_le b (A.appSet a b))
  rw [A.toArrowStructure.app_def]
  exact A.mp_mem (A.mp_mem h_imp h_ant) hb

/-- The extraction combinator `E := ⨅ a, a → ⨅ b, b → a · b` in an arrow structure. -/
def ArrowStructure.eComb (A : ArrowStructure.{u}) : A.carrier :=
  A.iInf fun a ↦ A.himp a (A.iInf fun b ↦ A.himp b (A.app a b))

/-- Definitional unfolding of `ArrowStructure.eComb`. -/
theorem ArrowStructure.eComb_def (A : ArrowStructure.{u}) :
    A.eComb = A.iInf fun a ↦ A.himp a (A.iInf fun b ↦ A.himp b (A.app a b)) := by rfl

/-- Lower-bound projection `eComb ≤ a → ⨅ b, b → a · b`. -/
theorem ArrowStructure.eComb_le (A : ArrowStructure.{u}) (a : A.carrier) :
    A.le A.eComb (A.himp a (A.iInf fun b ↦ A.himp b (A.app a b))) :=
  A.iInf_le _ a

/-- Application elimination for `eComb`: `eComb · a ≤ ⨅ b, b → a · b`. -/
theorem ArrowStructure.app_eComb_le (A : ArrowStructure.{u}) (a : A.carrier) :
    A.le (A.app A.eComb a) (A.iInf fun b ↦ A.himp b (A.app a b)) :=
  A.app_le_of_le_himp (A.eComb_le a)

/-- Extraction law for `eComb`: `a · b ≤ c` implies `eComb · a ≤ b → c`. -/
theorem ArrowStructure.eComb_app_le_himp (A : ArrowStructure.{u}) {a b c : A.carrier}
    (h : A.le (A.app a b) c) : A.le (A.app A.eComb a) (A.himp b c) :=
  A.le_trans (A.app_eComb_le a) (A.le_trans (A.iInf_le _ b) (A.himp_mono_right h))

/-- In a strong arrow algebra, universal curried application `⨅ a b, a → b → a · b` belongs
to every separator. -/
theorem ArrowAlgebra.IsStrong.iInf_himp_himp_app_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun a ↦ A.iInf fun b ↦ A.himp a (A.himp b (A.app a b))) ∈ A.sep := by
  have h1 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp p.1 (A.sInf ((A.himp p.2) '' A.appSet p.1 p.2))) ∈ A.sep := by
    refine A.mem_sep_of_le A.iComb_mem (A.le_iInf fun p ↦ ?_)
    refine A.le_trans (A.toArrowStructure.iComb_le p.1) (A.himp_mono_right (A.le_sInf ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact (A.toArrowStructure.mem_appSet_iff).mp hx
  have h2 : (A.iInf fun p : A.carrier × A.carrier ↦
      A.himp (A.sInf ((A.himp p.2) '' A.appSet p.1 p.2))
        (A.himp p.2 (A.app p.1 p.2))) ∈ A.sep := by
    refine A.mem_sep_of_le ((A.isStrong_iff).mp hstrong) (A.le_iInf fun p ↦ ?_)
    rw [A.toArrowStructure.app_def]
    exact A.toArrowStructure.unrestrictedAComb_le p.2 (A.appSet p.1 p.2)
  have h12 := A.bComb_mp (fun p : A.carrier × A.carrier ↦ p.1)
    (fun p ↦ A.sInf ((A.himp p.2) '' A.appSet p.1 p.2))
    (fun p ↦ A.himp p.2 (A.app p.1 p.2)) h2 h1
  exact A.mem_sep_of_le h12 (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- In a strong arrow algebra, `eComb` belongs to every separator (`{etainsep}`). -/
theorem ArrowAlgebra.IsStrong.eComb_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) :
    A.eComb ∈ A.sep := by
  have ha : (A.iInf fun a : A.carrier ↦
      A.himp (A.iInf fun b ↦ A.himp a (A.himp b (A.app a b)))
        (A.himp a (A.iInf fun b ↦ A.himp b (A.app a b)))) ∈ A.sep :=
    A.mem_sep_of_le A.aComb_mem
      (A.le_iInf fun a ↦ A.aComb_le_iInf a (fun b ↦ b) (fun b ↦ A.app a b))
  have hpre := hstrong.iInf_himp_himp_app_mem
  rw [A.toArrowStructure.eComb_def]
  exact sep_closed_under_limited_mp A
    (fun a ↦ A.iInf fun b ↦ A.himp a (A.himp b (A.app a b)))
    (fun a ↦ a) (fun a ↦ A.iInf fun b ↦ A.himp b (A.app a b)) ha hpre

/-- The TCA combinator `K := ⨅ a, a → ⨅ b, b → a` in an arrow structure
(`{arrowalgebratca}`). -/
def ArrowStructure.kCombTCA (A : ArrowStructure.{u}) : A.carrier :=
  A.iInf fun a ↦ A.himp a (A.iInf fun b ↦ A.himp b a)

/-- Definitional unfolding of `ArrowStructure.kCombTCA`. -/
theorem ArrowStructure.kCombTCA_def (A : ArrowStructure.{u}) :
    A.kCombTCA = A.iInf fun a ↦ A.himp a (A.iInf fun b ↦ A.himp b a) := by rfl

/-- Lower-bound projection `kCombTCA ≤ a → ⨅ b, b → a`. -/
theorem ArrowStructure.kCombTCA_le (A : ArrowStructure.{u}) (a : A.carrier) :
    A.le A.kCombTCA (A.himp a (A.iInf fun b ↦ A.himp b a)) :=
  A.iInf_le _ a

/-- TCA reduction law `(K · a) · b ≤ a` (`{arrowalgebratca}`). -/
theorem ArrowStructure.app_app_kCombTCA_le (A : ArrowStructure.{u}) (a b : A.carrier) :
    A.le (A.app (A.app A.kCombTCA a) b) a :=
  A.app_le_of_le_himp (A.le_trans (A.app_le_of_le_himp (A.kCombTCA_le a)) (A.iInf_le _ b))

/-- The TCA combinator `kCombTCA` belongs to every separator of any arrow algebra. -/
theorem ArrowAlgebra.kCombTCA_mem (A : ArrowAlgebra.{u}) : A.kCombTCA ∈ A.sep := by
  have ha : (A.iInf fun a : A.carrier ↦
      A.himp (A.iInf fun b ↦ A.himp a (A.himp b a))
        (A.himp a (A.iInf fun b ↦ A.himp b a))) ∈ A.sep :=
    A.mem_sep_of_le A.aComb_mem
      (A.le_iInf fun a ↦ A.aComb_le_iInf a (fun b ↦ b) (fun _ ↦ a))
  have hpre : (A.iInf fun a : A.carrier ↦
      A.iInf fun b : A.carrier ↦ A.himp a (A.himp b a)) ∈ A.sep := by
    rw [← A.toArrowStructure.kComb_def]
    exact A.kComb_mem
  rw [A.toArrowStructure.kCombTCA_def]
  exact sep_closed_under_limited_mp A
    (fun a ↦ A.iInf fun b ↦ A.himp a (A.himp b a))
    (fun a ↦ a) (fun a ↦ A.iInf fun b ↦ A.himp b a) ha hpre

/-- In a strong arrow algebra, `kCombTCA` belongs to every separator (`{arrowalgebratca}`). -/
theorem ArrowAlgebra.IsStrong.kCombTCA_mem {A : ArrowAlgebra.{u}} (_ : A.IsStrong) :
    A.kCombTCA ∈ A.sep :=
  A.kCombTCA_mem

/-- The TCA combinator `S := ⨅ a, a → ⨅ b, b → ⨅ c, c → (a · c) · (b · c)` in an arrow structure
(`{arrowalgebratca}`). -/
def ArrowStructure.sCombTCA (A : ArrowStructure.{u}) : A.carrier :=
  A.iInf fun a ↦ A.himp a (A.iInf fun b ↦ A.himp b
    (A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c))))

/-- Definitional unfolding of `ArrowStructure.sCombTCA`. -/
theorem ArrowStructure.sCombTCA_def (A : ArrowStructure.{u}) :
    A.sCombTCA = A.iInf fun a ↦ A.himp a (A.iInf fun b ↦ A.himp b
      (A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c)))) := by rfl

/-- Lower-bound projection for `ArrowStructure.sCombTCA`. -/
theorem ArrowStructure.sCombTCA_le (A : ArrowStructure.{u}) (a : A.carrier) :
    A.le A.sCombTCA (A.himp a (A.iInf fun b ↦ A.himp b
      (A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c))))) :=
  A.iInf_le _ a

/-- TCA reduction law `((S · a) · b) · c ≤ (a · c) · (b · c)` (`{arrowalgebratca}`). -/
theorem ArrowStructure.app_app_app_sCombTCA_le (A : ArrowStructure.{u})
    (a b c : A.carrier) :
    A.le (A.app (A.app (A.app A.sCombTCA a) b) c) (A.app (A.app a c) (A.app b c)) :=
  A.app_le_of_le_himp (A.le_trans
    (A.app_le_of_le_himp (A.le_trans (A.app_le_of_le_himp (A.sCombTCA_le a))
      (A.iInf_le _ b)))
    (A.iInf_le _ c))

/-- In a strong arrow algebra, `sCombTCA` belongs to every separator (`{arrowalgebratca}`). -/
theorem ArrowAlgebra.IsStrong.sCombTCA_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) :
    A.sCombTCA ∈ A.sep := by
  let T := A.carrier × A.carrier × A.carrier
  let ac : T → A.carrier := fun p ↦ A.app p.1 p.2.2
  let bc : T → A.carrier := fun p ↦ A.app p.2.1 p.2.2
  let acbc : T → A.carrier := fun p ↦ A.app (ac p) (bc p)
  have hs_inst : (A.iInf fun p : T ↦
      A.himp (A.himp p.2.2 (A.himp (bc p) (acbc p)))
        (A.himp (A.himp p.2.2 (bc p)) (A.himp p.2.2 (acbc p)))) ∈ A.sep :=
    A.mem_sep_of_le A.sComb_mem (A.le_iInf fun p ↦ A.sComb_le p.2.2 (bc p) (acbc p))
  have h_app := hstrong.iInf_himp_himp_app_mem
  have h_bc : (A.iInf fun p : T ↦ A.himp p.2.1 (A.himp p.2.2 (bc p))) ∈ A.sep :=
    A.mem_sep_of_le h_app
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.2.1) (A.iInf_le _ p.2.2))
  have h_ac : (A.iInf fun p : T ↦ A.himp p.1 (A.himp p.2.2 (ac p))) ∈ A.sep :=
    A.mem_sep_of_le h_app
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ p.2.2))
  have h_acbc : (A.iInf fun p : T ↦ A.himp (ac p) (A.himp (bc p) (acbc p))) ∈ A.sep :=
    A.mem_sep_of_le h_app
      (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ (ac p)) (A.iInf_le _ (bc p)))
  have hb_lift : (A.iInf fun p : T ↦
      A.himp (A.himp (ac p) (A.himp (bc p) (acbc p)))
        (A.himp (A.himp p.2.2 (ac p)) (A.himp p.2.2 (A.himp (bc p) (acbc p))))) ∈ A.sep :=
    A.mem_sep_of_le A.bComb_mem
      (A.le_iInf fun p ↦ A.bComb_le p.2.2 (ac p) (A.himp (bc p) (acbc p)))
  have h_cacbc : (A.iInf fun p : T ↦
      A.himp (A.himp p.2.2 (ac p)) (A.himp p.2.2 (A.himp (bc p) (acbc p)))) ∈ A.sep :=
    sep_closed_under_limited_mp A _
      (fun p ↦ A.himp p.2.2 (ac p)) (fun p ↦ A.himp p.2.2 (A.himp (bc p) (acbc p)))
      hb_lift h_acbc
  have h_ac_imp := A.bComb_mp (fun p : T ↦ p.1)
    (fun p ↦ A.himp p.2.2 (ac p)) (fun p ↦ A.himp p.2.2 (A.himp (bc p) (acbc p)))
    h_cacbc h_ac
  have h_a_bc := A.bComb_mp (fun p : T ↦ p.1)
    (fun p ↦ A.himp p.2.2 (A.himp (bc p) (acbc p)))
    (fun p ↦ A.himp (A.himp p.2.2 (bc p)) (A.himp p.2.2 (acbc p)))
    hs_inst h_ac_imp
  have htaut := fin_heyting_mem_sep (n := 4) A
    (((ImpFormula.var 0).imp ((ImpFormula.var 1).imp (ImpFormula.var 2))).imp
      (((ImpFormula.var 3).imp (ImpFormula.var 1)).imp
        ((ImpFormula.var 0).imp ((ImpFormula.var 3).imp (ImpFormula.var 2)))))
    fun H _ v ↦ by
      simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
      rw [himp_eq_top_iff, le_himp_iff, le_himp_iff, le_himp_iff]
      have h1 : ((v 0 ⇨ v 1 ⇨ v 2) ⊓ (v 3 ⇨ v 1) ⊓ v 0) ⊓ v 3 ≤ v 1 :=
        le_trans (le_inf inf_le_right (le_trans inf_le_left (le_trans inf_le_left inf_le_right)))
          inf_himp_le
      have h12 : ((v 0 ⇨ v 1 ⇨ v 2) ⊓ (v 3 ⇨ v 1) ⊓ v 0) ⊓ v 3 ≤ v 1 ⇨ v 2 :=
        le_trans (le_inf (le_trans inf_le_left inf_le_right)
          (le_trans inf_le_left (le_trans inf_le_left inf_le_left))) inf_himp_le
      exact le_trans (le_inf h1 h12) inf_himp_le
  simp only [evalImpFormula_imp, evalImpFormula_var] at htaut
  have ht_inst : (A.iInf fun p : T ↦
      A.himp (A.himp p.1 (A.himp (A.himp p.2.2 (bc p)) (A.himp p.2.2 (acbc p))))
        (A.himp (A.himp p.2.1 (A.himp p.2.2 (bc p)))
          (A.himp p.1 (A.himp p.2.1 (A.himp p.2.2 (acbc p)))))) ∈ A.sep :=
    A.mem_sep_of_le htaut (A.le_iInf fun p ↦ A.iInf_le _
      ![p.1, A.himp p.2.2 (bc p), A.himp p.2.2 (acbc p), p.2.1])
  have h_step0 := sep_closed_under_limited_mp A _
    (fun p : T ↦ A.himp p.2.1 (A.himp p.2.2 (bc p)))
    (fun p ↦ A.himp p.1 (A.himp p.2.1 (A.himp p.2.2 (acbc p))))
    ht_inst h_a_bc
  have h_abc := sep_closed_under_limited_mp A _
    (fun p : T ↦ p.1) (fun p ↦ A.himp p.2.1 (A.himp p.2.2 (acbc p)))
    h_step0 h_bc
  let P := A.carrier × A.carrier
  have h_abc' : (A.iInf fun q : P ↦ A.iInf fun c : A.carrier ↦
      A.himp q.1 (A.himp q.2 (A.himp c (A.app (A.app q.1 c) (A.app q.2 c))))) ∈ A.sep :=
    A.mem_sep_of_le h_abc (A.le_iInf fun q ↦ A.le_iInf fun c ↦ A.iInf_le _ (q.1, q.2, c))
  have ha1 : (A.iInf fun q : P ↦
      A.himp (A.iInf fun c ↦
          A.himp q.1 (A.himp q.2 (A.himp c (A.app (A.app q.1 c) (A.app q.2 c)))))
        (A.himp q.1 (A.iInf fun c ↦
          A.himp q.2 (A.himp c (A.app (A.app q.1 c) (A.app q.2 c)))))) ∈ A.sep :=
    A.mem_sep_of_le A.aComb_mem (A.le_iInf fun q ↦ A.aComb_le_iInf q.1
      (fun _ ↦ q.2) (fun c ↦ A.himp c (A.app (A.app q.1 c) (A.app q.2 c))))
  have h_step1 := sep_closed_under_limited_mp A
    (fun q : P ↦ A.iInf fun c ↦
      A.himp q.1 (A.himp q.2 (A.himp c (A.app (A.app q.1 c) (A.app q.2 c)))))
    (fun q ↦ q.1)
    (fun q ↦ A.iInf fun c ↦ A.himp q.2 (A.himp c (A.app (A.app q.1 c) (A.app q.2 c))))
    ha1 h_abc'
  have ha2 : (A.iInf fun q : P ↦
      A.himp (A.iInf fun c ↦ A.himp q.2 (A.himp c (A.app (A.app q.1 c) (A.app q.2 c))))
        (A.himp q.2 (A.iInf fun c ↦ A.himp c (A.app (A.app q.1 c) (A.app q.2 c))))) ∈ A.sep :=
    A.mem_sep_of_le A.aComb_mem (A.le_iInf fun q ↦ A.aComb_le_iInf q.2
      (fun c ↦ c) (fun c ↦ A.app (A.app q.1 c) (A.app q.2 c)))
  have h_step2 := A.bComb_mp (fun q : P ↦ q.1)
    (fun q ↦ A.iInf fun c ↦ A.himp q.2 (A.himp c (A.app (A.app q.1 c) (A.app q.2 c))))
    (fun q ↦ A.himp q.2 (A.iInf fun c ↦ A.himp c (A.app (A.app q.1 c) (A.app q.2 c))))
    ha2 h_step1
  have h_step2' : (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      A.himp a (A.himp b (A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c))))) ∈ A.sep :=
    A.mem_sep_of_le h_step2 (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))
  have ha3 : (A.iInf fun a : A.carrier ↦
      A.himp (A.iInf fun b ↦
          A.himp a (A.himp b (A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c)))))
        (A.himp a (A.iInf fun b ↦
          A.himp b (A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c)))))) ∈ A.sep :=
    A.mem_sep_of_le A.aComb_mem (A.le_iInf fun a ↦ A.aComb_le_iInf a
      (fun b ↦ b) (fun b ↦ A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c))))
  rw [A.toArrowStructure.sCombTCA_def]
  exact sep_closed_under_limited_mp A
    (fun a ↦ A.iInf fun b ↦
      A.himp a (A.himp b (A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c)))))
    (fun a ↦ a)
    (fun a ↦ A.iInf fun b ↦
      A.himp b (A.iInf fun c ↦ A.himp c (A.app (A.app a c) (A.app b c))))
    ha3 h_step2'

/-- An implicative ordered combinatory algebra (`{implicativeoca}`): an arrow structure `(P, ≤, →)`
equipped with a monotone total application `app`, an upward-closed application-closed filter
`filter`, combinators `K` and `S`, and an extraction combinator `E`. -/
structure ImplicativeOCA : Type (u + 1) extends ArrowStructure.{u} where
  /-- Monotone total application operation. -/
  app : carrier → carrier → carrier
  /-- Monotonicity of `app` in both arguments. -/
  app_mono' : ∀ ⦃a a' b b' : carrier⦄,
    toArrowStructure.le a a' → toArrowStructure.le b b' →
      toArrowStructure.le (app a b) (app a' b')
  /-- Distinguished filter subset `P^#`. -/
  filter : Set carrier
  /-- Upward closure of `filter`. -/
  filter_upward' : ∀ ⦃a b : carrier⦄, a ∈ filter → toArrowStructure.le a b → b ∈ filter
  /-- Closure of `filter` under `app`. -/
  filter_app' : ∀ ⦃a b : carrier⦄, a ∈ filter → b ∈ filter → app a b ∈ filter
  /-- Combinator `K` in `P`. -/
  kComb : carrier
  /-- Combinator `S` in `P`. -/
  sComb : carrier
  /-- Membership `kComb ∈ filter`. -/
  kComb_mem : kComb ∈ filter
  /-- Membership `sComb ∈ filter`. -/
  sComb_mem : sComb ∈ filter
  /-- Combinator axiom `(K · a) · b ≤ a`. -/
  kComb_app_le : ∀ a b : carrier, toArrowStructure.le (app (app kComb a) b) a
  /-- Combinator axiom `((S · a) · b) · c ≤ (a · c) · (b · c)`. -/
  sComb_app_le : ∀ a b c : carrier,
    toArrowStructure.le (app (app (app sComb a) b) c) (app (app a c) (app b c))
  /-- Implicative OCA axiom: `a ≤ b → c` implies `a · b ≤ c`. -/
  app_le_of_le_himp : ∀ ⦃a b c : carrier⦄,
    toArrowStructure.le a (himp b c) → toArrowStructure.le (app a b) c
  /-- Extraction combinator `E` in `P`. -/
  eComb : carrier
  /-- Membership `eComb ∈ filter`. -/
  eComb_mem : eComb ∈ filter
  /-- Extraction axiom: `a · b ≤ c` implies `E · a ≤ b → c`. -/
  eComb_app_le_himp : ∀ ⦃a b c : carrier⦄,
    toArrowStructure.le (app a b) c → toArrowStructure.le (app eComb a) (himp b c)

namespace ImplicativeOCA

/-- Monotonicity of application in an `ImplicativeOCA`. -/
theorem app_mono (P : ImplicativeOCA.{u}) {a a' b b' : P.carrier} (ha : P.le a a')
    (hb : P.le b b') : P.le (P.app a b) (P.app a' b') :=
  P.app_mono' ha hb

/-- Upward closure of `P.filter` in an `ImplicativeOCA`. -/
theorem filter_upward (P : ImplicativeOCA.{u}) {a b : P.carrier} (ha : a ∈ P.filter)
    (hab : P.le a b) : b ∈ P.filter :=
  P.filter_upward' ha hab

/-- Closure of `P.filter` under application in an `ImplicativeOCA`. -/
theorem filter_app (P : ImplicativeOCA.{u}) {a b : P.carrier} (ha : a ∈ P.filter)
    (hb : b ∈ P.filter) : P.app a b ∈ P.filter :=
  P.filter_app' ha hb

end ImplicativeOCA

/-- Every strong arrow algebra can be equipped with the structure of an implicative ordered
combinatory algebra (`{strongalgebrasareimplicativeocas}`). -/
@[expose] def ArrowAlgebra.toImplicativeOCA (A : ArrowAlgebra.{u}) (hstrong : A.IsStrong) :
    ImplicativeOCA.{u} where
  toArrowStructure := A.toArrowStructure
  app := A.app
  app_mono' {_ _ _ _} ha hb := A.app_mono ha hb
  filter := A.sep
  filter_upward' {_ _} ha hab := A.mem_sep_of_le ha hab
  filter_app' {_ _} ha hb := hstrong.app_mem ha hb
  kComb := A.kCombTCA
  sComb := A.sCombTCA
  kComb_mem := A.kCombTCA_mem
  sComb_mem := hstrong.sCombTCA_mem
  kComb_app_le a b := A.app_app_kCombTCA_le a b
  sComb_app_le a b c := A.app_app_app_sCombTCA_le a b c
  app_le_of_le_himp {_ _ _} h := A.app_le_of_le_himp h
  eComb := A.eComb
  eComb_mem := hstrong.eComb_mem
  eComb_app_le_himp {_ _ _} h := A.toArrowStructure.eComb_app_le_himp h

/-- Carrier of `A.toImplicativeOCA hstrong` coincides with `A.carrier`. -/
@[simp, grind =] theorem ArrowAlgebra.toImplicativeOCA_carrier (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) : (A.toImplicativeOCA hstrong).carrier = A.carrier := by rfl

/-- Filter of `A.toImplicativeOCA hstrong` coincides with `A.sep`. -/
@[simp, grind =] theorem ArrowAlgebra.toImplicativeOCA_filter (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) : (A.toImplicativeOCA hstrong).filter = A.sep := by rfl

/-- Application in `A.toImplicativeOCA hstrong` coincides with `A.app`. -/
@[simp, grind =] theorem ArrowAlgebra.toImplicativeOCA_app (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) (a b : A.carrier) :
    (A.toImplicativeOCA hstrong).app a b = A.app a b := by rfl

/-- Combinator `kComb` in `A.toImplicativeOCA hstrong` is `A.kCombTCA`. -/
@[simp, grind =] theorem ArrowAlgebra.toImplicativeOCA_kComb (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) : (A.toImplicativeOCA hstrong).kComb = A.kCombTCA := by rfl

/-- Combinator `sComb` in `A.toImplicativeOCA hstrong` is `A.sCombTCA`. -/
@[simp, grind =] theorem ArrowAlgebra.toImplicativeOCA_sComb (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) : (A.toImplicativeOCA hstrong).sComb = A.sCombTCA := by rfl

/-- Combinator `eComb` in `A.toImplicativeOCA hstrong` is `A.eComb`. -/
@[simp, grind =] theorem ArrowAlgebra.toImplicativeOCA_eComb (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) : (A.toImplicativeOCA hstrong).eComb = A.eComb := by rfl

/-- Non-vacuity witness: `(ImplicativeAlgebra.ofFrameTop Prop).toArrowAlgebra` yields a nontrivial
`ImplicativeOCA`. -/
theorem exists_nontrivial_implicativeOCA :
    ∃ P : ImplicativeOCA.{0}, Nontrivial P.carrier :=
  ⟨(ImplicativeAlgebra.ofFrameTop Prop).toArrowAlgebra.toImplicativeOCA
      (ImplicativeAlgebra.ofFrameTop Prop).isStrong,
    show Nontrivial Prop from inferInstance⟩

end StrongSeparatorAndCombs

/-! ### Lambda Terms and Their Interpretation -/

/-- Untyped `λ`-terms over variable carrier `V` (`{lambdaterms}`). -/
inductive LambdaTerm (V : Type*) : Type _ where
  /-- Variable `x : V`. -/
  | var (x : V) : LambdaTerm V
  /-- Application `M N`. -/
  | app (M N : LambdaTerm V) : LambdaTerm V
  /-- Abstraction `λ x. M`. -/
  | abs (x : V) (M : LambdaTerm V) : LambdaTerm V
  deriving DecidableEq

namespace LambdaTerm

section FreeVars
variable {V : Type*}

/-- Set of free variables of a `λ`-term. -/
def freeVars : LambdaTerm V → Set V
  | .var x => {x}
  | .app M N => M.freeVars ∪ N.freeVars
  | .abs x M => M.freeVars \ {x}

/-- Free variables of a variable term `var x` are `{x}`. -/
@[simp, grind =] theorem freeVars_var (x : V) : (var x).freeVars = {x} := by rfl

/-- Free variables of an application `app M N` are `M.freeVars ∪ N.freeVars`. -/
@[simp, grind =] theorem freeVars_app (M N : LambdaTerm V) :
    (app M N).freeVars = M.freeVars ∪ N.freeVars := by rfl

/-- Free variables of an abstraction `abs x M` are `M.freeVars \ {x}`. -/
@[simp, grind =] theorem freeVars_abs (x : V) (M : LambdaTerm V) :
    (abs x M).freeVars = M.freeVars \ {x} := by rfl

end FreeVars

section Eval
variable {V : Type*} [DecidableEq V]

/-- Recursive interpretation of a `λ`-term in an arrow structure `A` under environment `ρ`. -/
def eval (A : ArrowStructure.{u}) (ρ : V → A.carrier) : LambdaTerm V → A.carrier
  | .var x => ρ x
  | .app M N => A.app (M.eval A ρ) (N.eval A ρ)
  | .abs x M => A.lam fun a ↦ M.eval A (Function.update ρ x a)

/-- Interpretation of a variable term `var x` returns `ρ x`. -/
@[simp] theorem eval_var (A : ArrowStructure.{u}) (ρ : V → A.carrier) (x : V) :
    (var x).eval A ρ = ρ x := by rfl

/-- Interpretation of `app M N` is intrinsic application `A.app`. -/
@[simp] theorem eval_app (A : ArrowStructure.{u}) (ρ : V → A.carrier) (M N : LambdaTerm V) :
    (app M N).eval A ρ = A.app (M.eval A ρ) (N.eval A ρ) := by rfl

/-- Interpretation of `abs x M` is intrinsic abstraction `A.lam`. -/
@[simp] theorem eval_abs (A : ArrowStructure.{u}) (ρ : V → A.carrier) (x : V)
    (M : LambdaTerm V) :
    (abs x M).eval A ρ = A.lam fun a ↦ M.eval A (Function.update ρ x a) := by rfl

/-- Evaluation of a `λ`-term depends only on the environment restricted to its free variables. -/
theorem eval_congr {A : ArrowStructure.{u}} {M : LambdaTerm V} {ρ₁ ρ₂ : V → A.carrier}
    (h : ∀ x ∈ M.freeVars, ρ₁ x = ρ₂ x) : M.eval A ρ₁ = M.eval A ρ₂ := by
  induction M generalizing ρ₁ ρ₂ with
  | var x => exact h x (by simp)
  | app M N ihM ihN =>
    simp only [eval_app]
    congr 1
    · exact ihM fun x hx ↦ h x (by simp [hx])
    · exact ihN fun x hx ↦ h x (by simp [hx])
  | abs x M ih =>
    simp only [eval_abs]
    congr 1
    ext a
    refine ih fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · dsimp only [Function.update]
      split_ifs
      exact h y (by simp [hy, hyx])

/-- Monotonicity of `λ`-term interpretation with respect to pointwise ordering on free variables
(`{monotonicityoflambdaterms}`). -/
theorem eval_mono {A : ArrowStructure.{u}} {M : LambdaTerm V} {ρ₁ ρ₂ : V → A.carrier}
    (h : ∀ x ∈ M.freeVars, A.le (ρ₁ x) (ρ₂ x)) : A.le (M.eval A ρ₁) (M.eval A ρ₂) := by
  induction M generalizing ρ₁ ρ₂ with
  | var x => exact h x (by simp)
  | app M N ihM ihN =>
    simp only [eval_app]
    exact A.app_mono (ihM fun x hx ↦ h x (by simp [hx])) (ihN fun x hx ↦ h x (by simp [hx]))
  | abs x M ih =>
    simp only [eval_abs]
    refine A.lam_mono fun a ↦ ih fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp [A.le_refl]
    · dsimp only [Function.update]
      split_ifs
      exact h y (by simp [hy, hyx])

/-- Variable environment determined by an indexed variable list `xs : Fin n → V` and tuple
`a : Fin n → A.carrier` (defaulting outside `xs` to `A.top`). -/
def tupleEnv (A : ArrowStructure.{u}) :
    ∀ {n : ℕ}, (Fin n → V) → (Fin n → A.carrier) → (V → A.carrier)
  | 0, _, _ => fun _ ↦ A.top
  | _ + 1, xs, a =>
    Function.update (tupleEnv A (Fin.tail xs) (Fin.tail a)) (xs 0) (a 0)

/-- On an empty variable tuple, `tupleEnv` constantly returns `A.top`. -/
@[simp] theorem tupleEnv_zero (A : ArrowStructure.{u}) (xs : Fin 0 → V)
    (a : Fin 0 → A.carrier) : tupleEnv A xs a = fun _ ↦ A.top := by rfl

/-- Prepending a bound variable `(x, val)` updates `tupleEnv` via `Function.update`. -/
@[simp] theorem tupleEnv_cons (A : ArrowStructure.{u}) {n : ℕ} (x : V) (xs : Fin n → V)
    (val : A.carrier) (a : Fin n → A.carrier) :
    tupleEnv A (Fin.cons x xs) (Fin.cons val a) = Function.update (tupleEnv A xs a) x val := by
  simp [tupleEnv]

/-- Prepending a bound variable `(x, val)` via `Matrix.vecCons` updates `tupleEnv` via
`Function.update`. -/
@[simp] theorem tupleEnv_vecCons (A : ArrowStructure.{u}) {n : ℕ} (x : V) (xs : Fin n → V)
    (val : A.carrier) (a : Fin n → A.carrier) :
    tupleEnv A (Matrix.vecCons x xs) (Matrix.vecCons val a) =
      Function.update (tupleEnv A xs a) x val :=
  tupleEnv_cons A x xs val a

/-- When `xs` is injective, `tupleEnv A xs a (xs i) = a i`. -/
@[simp] theorem tupleEnv_apply_of_injective (A : ArrowStructure.{u}) {n : ℕ}
    {xs : Fin n → V} (hxs : Function.Injective xs) (a : Fin n → A.carrier) (i : Fin n) :
    tupleEnv A xs a (xs i) = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [tupleEnv]
    | succ j =>
      dsimp only [tupleEnv, Function.update]
      split_ifs with h
      · exact absurd (hxs h) (Fin.succ_ne_zero j)
      · have htail : Function.Injective (Fin.tail xs) := fun u v huv ↦
          Fin.succ_inj.mp (hxs huv)
        exact ih htail (Fin.tail a) j

/-- Monotonicity of `tupleEnv` in the value tuple `a`. -/
theorem tupleEnv_mono {A : ArrowStructure.{u}} {n : ℕ} (xs : Fin n → V)
    {a b : Fin n → A.carrier} (h : ∀ i : Fin n, A.le (a i) (b i)) (v : V) :
    A.le (tupleEnv A xs a v) (tupleEnv A xs b v) := by
  induction n with
  | zero => exact A.le_refl _
  | succ n ih =>
    dsimp only [tupleEnv, Function.update]
    split_ifs with hv
    · subst hv; exact h 0
    · exact ih (Fin.tail xs) (fun j ↦ h j.succ)

/-- Interpretation `M^A : A^n → A` of a `λ`-term with respect to a variable tuple `xs`
(`{lambdainterpretation}`). -/
def evalTuple (A : ArrowStructure.{u}) {n : ℕ} (xs : Fin n → V) (M : LambdaTerm V)
    (a : Fin n → A.carrier) : A.carrier :=
  M.eval A (tupleEnv A xs a)

/-- Definitional unfolding of `LambdaTerm.evalTuple`. -/
theorem evalTuple_def (A : ArrowStructure.{u}) {n : ℕ} (xs : Fin n → V) (M : LambdaTerm V)
    (a : Fin n → A.carrier) :
    M.evalTuple A xs a = M.eval A (tupleEnv A xs a) := by rfl

/-- Tuple interpretation of a variable `var x` evaluates `tupleEnv A xs a x`. -/
@[simp] theorem evalTuple_var (A : ArrowStructure.{u}) {n : ℕ} (xs : Fin n → V) (x : V)
    (a : Fin n → A.carrier) :
    (var x).evalTuple A xs a = tupleEnv A xs a x := by rfl

/-- When `xs` is injective, `(var (xs i)).evalTuple A xs a = a i`. -/
theorem evalTuple_var_of_injective (A : ArrowStructure.{u}) {n : ℕ}
    {xs : Fin n → V} (hxs : Function.Injective xs) (i : Fin n) (a : Fin n → A.carrier) :
    (var (xs i)).evalTuple A xs a = a i := by
  simp [hxs]

/-- Tuple interpretation commutes with application. -/
@[simp] theorem evalTuple_app (A : ArrowStructure.{u}) {n : ℕ} (xs : Fin n → V)
    (M N : LambdaTerm V) (a : Fin n → A.carrier) :
    (app M N).evalTuple A xs a = A.app (M.evalTuple A xs a) (N.evalTuple A xs a) := by
  rfl

/-- Tuple interpretation of `abs x M` is `A.lam` over `Fin.cons` extensions. -/
@[simp] theorem evalTuple_abs (A : ArrowStructure.{u}) {n : ℕ} (xs : Fin n → V) (x : V)
    (M : LambdaTerm V) (a : Fin n → A.carrier) :
    (abs x M).evalTuple A xs a =
      A.lam fun val ↦ M.evalTuple A (Fin.cons x xs) (Fin.cons val a) := by
  simp [evalTuple_def]

/-- Monotonicity of tuple interpretation `M.evalTuple A xs` in the argument tuple
(`{monotonicityoflambdaterms}`). -/
theorem evalTuple_mono {A : ArrowStructure.{u}} {n : ℕ} (xs : Fin n → V) (M : LambdaTerm V)
    {a b : Fin n → A.carrier} (h : ∀ i : Fin n, A.le (a i) (b i)) :
    A.le (M.evalTuple A xs a) (M.evalTuple A xs b) :=
  eval_mono fun v _ ↦ tupleEnv_mono xs h v

end Eval
end LambdaTerm

/-! ### Combinatory Terms, Abstraction, and Translation -/

/-- Combinatory terms built from variables, `I`, `K`, `S`, `E`, and application
(`{combinatoryterm}`). -/
inductive CombTerm (V : Type*) : Type _ where
  /-- Variable `x : V`. -/
  | var (x : V) : CombTerm V
  /-- Identity combinator `I`. -/
  | iComb : CombTerm V
  /-- Constant combinator `K`. -/
  | kComb : CombTerm V
  /-- Substitution combinator `S`. -/
  | sComb : CombTerm V
  /-- Extraction combinator `E`. -/
  | eComb : CombTerm V
  /-- Application `M N`. -/
  | app (M N : CombTerm V) : CombTerm V
  deriving DecidableEq

namespace CombTerm

section FreeVarsAndEval
variable {V : Type*}

/-- Set of free variables occurring in a combinatory term. -/
def freeVars : CombTerm V → Set V
  | .var x => {x}
  | .iComb => ∅
  | .kComb => ∅
  | .sComb => ∅
  | .eComb => ∅
  | .app M N => M.freeVars ∪ N.freeVars

/-- Free variables of `var x` are `{x}`. -/
@[simp, grind =] theorem freeVars_var (x : V) : (var x).freeVars = {x} := by rfl

/-- Free variables of `iComb` are empty. -/
@[simp, grind =] theorem freeVars_iComb : (iComb : CombTerm V).freeVars = ∅ := by rfl

/-- Free variables of `kComb` are empty. -/
@[simp, grind =] theorem freeVars_kComb : (kComb : CombTerm V).freeVars = ∅ := by rfl

/-- Free variables of `sComb` are empty. -/
@[simp, grind =] theorem freeVars_sComb : (sComb : CombTerm V).freeVars = ∅ := by rfl

/-- Free variables of `eComb` are empty. -/
@[simp, grind =] theorem freeVars_eComb : (eComb : CombTerm V).freeVars = ∅ := by rfl

/-- Free variables of `app M N` are `M.freeVars ∪ N.freeVars`. -/
@[simp, grind =] theorem freeVars_app (M N : CombTerm V) :
    (app M N).freeVars = M.freeVars ∪ N.freeVars := by rfl

/-- Interpretation of a combinatory term in an arrow structure `A` under environment `ρ`
(`{intofcombterms}`). -/
def eval (A : ArrowStructure.{u}) (ρ : V → A.carrier) : CombTerm V → A.carrier
  | .var x => ρ x
  | .iComb => A.iComb
  | .kComb => A.kCombTCA
  | .sComb => A.sCombTCA
  | .eComb => A.eComb
  | .app M N => A.app (M.eval A ρ) (N.eval A ρ)

/-- Interpretation of `var x` returns `ρ x`. -/
@[simp] theorem eval_var (A : ArrowStructure.{u}) (ρ : V → A.carrier) (x : V) :
    (var x).eval A ρ = ρ x := by rfl

/-- Interpretation of `iComb` is `A.iComb`. -/
@[simp] theorem eval_iComb (A : ArrowStructure.{u}) (ρ : V → A.carrier) :
    (iComb : CombTerm V).eval A ρ = A.iComb := by rfl

/-- Interpretation of `kComb` is `A.kCombTCA`. -/
@[simp] theorem eval_kComb (A : ArrowStructure.{u}) (ρ : V → A.carrier) :
    (kComb : CombTerm V).eval A ρ = A.kCombTCA := by rfl

/-- Interpretation of `sComb` is `A.sCombTCA`. -/
@[simp] theorem eval_sComb (A : ArrowStructure.{u}) (ρ : V → A.carrier) :
    (sComb : CombTerm V).eval A ρ = A.sCombTCA := by rfl

/-- Interpretation of `eComb` is `A.eComb`. -/
@[simp] theorem eval_eComb (A : ArrowStructure.{u}) (ρ : V → A.carrier) :
    (eComb : CombTerm V).eval A ρ = A.eComb := by rfl

/-- Interpretation of `app M N` is `A.app (M.eval A ρ) (N.eval A ρ)`. -/
@[simp] theorem eval_app (A : ArrowStructure.{u}) (ρ : V → A.carrier) (M N : CombTerm V) :
    (app M N).eval A ρ = A.app (M.eval A ρ) (N.eval A ρ) := by rfl

/-- Evaluation of a combinatory term depends only on `ρ` restricted to `M.freeVars`. -/
theorem eval_congr {A : ArrowStructure.{u}} {M : CombTerm V} {ρ₁ ρ₂ : V → A.carrier}
    (h : ∀ x ∈ M.freeVars, ρ₁ x = ρ₂ x) : M.eval A ρ₁ = M.eval A ρ₂ := by
  induction M with
  | var x => exact h x (by simp)
  | iComb | kComb | sComb | eComb => rfl
  | app M N ihM ihN =>
    simp only [eval_app]
    congr 1
    · exact ihM fun x hx ↦ h x (by simp [hx])
    · exact ihN fun x hx ↦ h x (by simp [hx])

/-- In a strong arrow algebra, any combinatory term whose free variables evaluate into `A.sep`
evaluates into `A.sep` (`{combsep}`). -/
theorem eval_mem_sep (A : ArrowAlgebra.{u}) (hstrong : A.IsStrong) {M : CombTerm V}
    {ρ : V → A.carrier} (hρ : ∀ x ∈ M.freeVars, ρ x ∈ A.sep) :
    M.eval A.toArrowStructure ρ ∈ A.sep := by
  induction M with
  | var x => exact hρ x (by simp)
  | iComb => exact A.iComb_mem
  | kComb => exact A.kCombTCA_mem
  | sComb => exact hstrong.sCombTCA_mem
  | eComb => exact hstrong.eComb_mem
  | app M N ihM ihN =>
    exact hstrong.app_mem (ihM fun x hx ↦ hρ x (by simp [hx]))
      (ihN fun x hx ↦ hρ x (by simp [hx]))

end FreeVarsAndEval

section Abstraction
variable {V : Type*} [DecidableEq V]

/-- Bracket abstraction `⟨x⟩ M` on combinatory terms (`{lambdaforcombterms}`). -/
def abstract (x : V) : CombTerm V → CombTerm V
  | .var y => if y = x then .iComb else .app .kComb (.var y)
  | .iComb => .app .kComb .iComb
  | .kComb => .app .kComb .kComb
  | .sComb => .app .kComb .sComb
  | .eComb => .app .kComb .eComb
  | .app M N => .app (.app .sComb (M.abstract x)) (N.abstract x)

/-- Bracket abstraction of `var x` with respect to `x` is `iComb`. -/
@[simp] theorem abstract_var_self (x : V) : (var x).abstract x = iComb := by
  simp [abstract]

/-- Bracket abstraction of `var y` (`y ≠ x`) with respect to `x` is `kComb (var y)`. -/
@[simp] theorem abstract_var_ne {x y : V} (h : y ≠ x) :
    (var y).abstract x = app kComb (var y) := by
  simp [abstract, h]

/-- Bracket abstraction of `iComb` is `kComb iComb`. -/
@[simp] theorem abstract_iComb (x : V) : (iComb : CombTerm V).abstract x = app kComb iComb := by
  rfl

/-- Bracket abstraction of `kComb` is `kComb kComb`. -/
@[simp] theorem abstract_kComb (x : V) : (kComb : CombTerm V).abstract x = app kComb kComb := by
  rfl

/-- Bracket abstraction of `sComb` is `kComb sComb`. -/
@[simp] theorem abstract_sComb (x : V) : (sComb : CombTerm V).abstract x = app kComb sComb := by
  rfl

/-- Bracket abstraction of `eComb` is `kComb eComb`. -/
@[simp] theorem abstract_eComb (x : V) : (eComb : CombTerm V).abstract x = app kComb eComb := by
  rfl

/-- Bracket abstraction commutes with application via `sComb`. -/
@[simp] theorem abstract_app (x : V) (M N : CombTerm V) :
    (app M N).abstract x = app (app sComb (M.abstract x)) (N.abstract x) := by rfl

/-- Bracket abstraction `⟨x⟩ M` removes `x` from `M.freeVars` and preserves all other free
variables (`{combabs}`(1)). -/
theorem freeVars_abstract (x : V) (M : CombTerm V) :
    (M.abstract x).freeVars = M.freeVars \ {x} := by
  induction M with
  | var y =>
    by_cases h : y = x
    · subst h; simp
    · simp only [abstract_var_ne h, freeVars_app, freeVars_kComb, freeVars_var,
        Set.empty_union]
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_sdiff]
      exact ⟨fun hz ↦ ⟨hz, hz ▸ h⟩, fun hz ↦ hz.1⟩
  | iComb | kComb | sComb | eComb => simp
  | app M N ihM ihN =>
    simp [ihM, ihN, Set.union_sdiff_distrib]

private theorem app_iComb_le (A : ArrowStructure.{u}) (a : A.carrier) :
    A.le (A.app A.iComb a) a :=
  A.app_le_of_le_himp (A.iComb_le a)

/-- Bracket abstraction soundness (`{combabs}`(2)): `((⟨x⟩ M)^A[ρ]) · a ≤ M^A[ρ[x ↦ a]]`. -/
theorem app_eval_abstract_le (A : ArrowStructure.{u}) (x : V) (M : CombTerm V)
    (ρ : V → A.carrier) (a : A.carrier) :
    A.le (A.app ((M.abstract x).eval A ρ) a) (M.eval A (Function.update ρ x a)) := by
  induction M with
  | var y =>
    by_cases hy : y = x
    · subst hy; simpa [abstract_var_self] using app_iComb_le A a
    · simp only [abstract_var_ne hy, eval_app, eval_kComb, eval_var]
      dsimp only [Function.update]
      split_ifs
      exact A.app_app_kCombTCA_le (ρ y) a
  | iComb => simpa using A.app_app_kCombTCA_le A.iComb a
  | kComb => simpa using A.app_app_kCombTCA_le A.kCombTCA a
  | sComb => simpa using A.app_app_kCombTCA_le A.sCombTCA a
  | eComb => simpa using A.app_app_kCombTCA_le A.eComb a
  | app M₁ M₂ ih₁ ih₂ =>
    simp only [abstract_app, eval_app, eval_sComb]
    exact A.le_trans (A.app_app_app_sCombTCA_le _ _ a) (A.app_mono ih₁ ih₂)

end Abstraction
end CombTerm

namespace LambdaTerm
section Translation
variable {V : Type*} [DecidableEq V]

/-- Translation `M_*` of a `λ`-term `M` into a combinatory term using `E` and bracket abstraction
(`{translatinglambdatocomb}`). -/
def toCombTerm : LambdaTerm V → CombTerm V
  | .var x => .var x
  | .app M N => .app M.toCombTerm N.toCombTerm
  | .abs x M => .app .eComb (M.toCombTerm.abstract x)

/-- Translation of `var x` is `CombTerm.var x`. -/
@[simp] theorem toCombTerm_var (x : V) : (var x).toCombTerm = CombTerm.var x := by rfl

/-- Translation commutes with application. -/
@[simp] theorem toCombTerm_app (M N : LambdaTerm V) :
    (app M N).toCombTerm = CombTerm.app M.toCombTerm N.toCombTerm := by rfl

/-- Translation maps `abs x M` to `E · (⟨x⟩ M_*)`. -/
@[simp] theorem toCombTerm_abs (x : V) (M : LambdaTerm V) :
    (abs x M).toCombTerm = CombTerm.app CombTerm.eComb (M.toCombTerm.abstract x) := by rfl

/-- Translation preserves free variables exactly. -/
theorem freeVars_toCombTerm (M : LambdaTerm V) : M.toCombTerm.freeVars = M.freeVars := by
  induction M with
  | var x => rfl
  | app M N ihM ihN => simp [ihM, ihN]
  | abs x M ih => simp [CombTerm.freeVars_abstract, ih]

/-- Combinatory-translation lower bound (`{lambdacomb}`): `M_*^A[ρ] ≤ M^A[ρ]` in any arrow
structure `A`. -/
theorem toCombTerm_eval_le (A : ArrowStructure.{u}) (M : LambdaTerm V) (ρ : V → A.carrier) :
    A.le (M.toCombTerm.eval A ρ) (M.eval A ρ) := by
  induction M generalizing ρ with
  | var x => exact A.le_refl _
  | app M N ihM ihN =>
    simp only [toCombTerm_app, CombTerm.eval_app, eval_app]
    exact A.app_mono (ihM ρ) (ihN ρ)
  | abs x M ih =>
    simp only [toCombTerm_abs, CombTerm.eval_app, CombTerm.eval_eComb, eval_abs]
    rw [A.lam_def]
    refine A.le_iInf fun a ↦ ?_
    have h_e : A.le (A.app A.eComb ((M.toCombTerm.abstract x).eval A ρ))
        (A.himp a (A.app ((M.toCombTerm.abstract x).eval A ρ) a)) :=
      A.le_trans (A.app_eComb_le ((M.toCombTerm.abstract x).eval A ρ)) (A.iInf_le _ a)
    have h_abs : A.le (A.app ((M.toCombTerm.abstract x).eval A ρ) a)
        (M.toCombTerm.eval A (Function.update ρ x a)) :=
      CombTerm.app_eval_abstract_le A x M.toCombTerm ρ a
    exact A.le_trans h_e (A.himp_mono_right (A.le_trans h_abs (ih (Function.update ρ x a))))

/-- Fundamental theorem for `λ`-terms (`{lambda}`): in a strong arrow algebra, if every free
variable of `M` evaluates into `A.sep`, then `M.eval A.toArrowStructure ρ ∈ A.sep`. -/
theorem eval_mem_sep (A : ArrowAlgebra.{u}) (hstrong : A.IsStrong) {M : LambdaTerm V}
    {ρ : V → A.carrier} (hρ : ∀ x ∈ M.freeVars, ρ x ∈ A.sep) :
    M.eval A.toArrowStructure ρ ∈ A.sep := by
  have hcomb : M.toCombTerm.eval A.toArrowStructure ρ ∈ A.sep :=
    CombTerm.eval_mem_sep A hstrong fun x hx ↦ hρ x ((M.freeVars_toCombTerm).symm ▸ hx)
  exact A.mem_sep_of_le hcomb (M.toCombTerm_eval_le A.toArrowStructure ρ)

/-- Every closed `λ`-term evaluates into every separator of a strong arrow algebra under any
environment `ρ` (`{lambda}`). -/
theorem eval_closed_mem_sep (A : ArrowAlgebra.{u}) (hstrong : A.IsStrong) {M : LambdaTerm V}
    (hclosed : M.freeVars = ∅) (ρ : V → A.carrier) :
    M.eval A.toArrowStructure ρ ∈ A.sep :=
  eval_mem_sep A hstrong fun x hx ↦ False.elim (by simp [hclosed] at hx)

private theorem tupleEnv_mem_sep_of_mem_range (A : ArrowAlgebra.{u}) :
    ∀ {n : ℕ} (xs : Fin n → V) (a : Fin n → A.carrier),
      (∀ i : Fin n, a i ∈ A.sep) →
        ∀ x ∈ Set.range xs, tupleEnv A.toArrowStructure xs a x ∈ A.sep
  | 0, _, _, _ => by rintro x ⟨i, _⟩; exact Fin.elim0 i
  | n + 1, xs, a, ha => by
    rintro x ⟨i, rfl⟩
    dsimp only [tupleEnv, Function.update]
    split_ifs with h0
    · simpa using ha 0
    · cases i using Fin.cases with
      | zero => exact absurd rfl h0
      | succ j =>
        exact tupleEnv_mem_sep_of_mem_range A (Fin.tail xs) (Fin.tail a)
          (fun k ↦ ha k.succ) (xs j.succ) ⟨j, rfl⟩

/-- Tuple-evaluation form of the fundamental theorem (`{lambda}`): in a strong arrow algebra, if
`M.freeVars ⊆ Set.range xs` and `a i ∈ A.sep` for all `i`, then
`M.evalTuple A.toArrowStructure xs a ∈ A.sep`. -/
theorem evalTuple_mem_sep (A : ArrowAlgebra.{u}) (hstrong : A.IsStrong) {n : ℕ}
    {xs : Fin n → V} {M : LambdaTerm V} (hsub : M.freeVars ⊆ Set.range xs)
    {a : Fin n → A.carrier} (ha : ∀ i : Fin n, a i ∈ A.sep) :
    M.evalTuple A.toArrowStructure xs a ∈ A.sep := by
  rw [evalTuple_def]
  exact eval_mem_sep A hstrong fun x hx ↦ tupleEnv_mem_sep_of_mem_range A xs a ha x (hsub hx)

end Translation
end LambdaTerm

/-! ### Partial Regularity Removal -/

section PartialRemoval
variable (A : ArrowAlgebra.{u})

/-- Universal inflationary law `⨅ a, a → ∂ a ∈ A.sep` (`{partialcanberemoved}`). -/
theorem ArrowAlgebra.iInf_himp_part_mem_sep :
    (A.iInf fun a ↦ A.himp a (A.part a)) ∈ A.sep := by
  have hk := iInf_evalImpFormula_fin2_mem_sep A
    ((ImpFormula.var 0).imp ((ImpFormula.var 1).imp (ImpFormula.var 0)))
    (ImpDerives.k (.var 0) (.var 1))
  simp only [evalImpFormula_imp, evalImpFormula_var] at hk
  refine A.mem_sep_of_le hk (A.le_iInf fun a ↦ ?_)
  rw [A.toArrowStructure.part_def]
  exact A.le_trans (A.iInf_le _ a) (A.iInf_le _ A.top)

/-- Universal elimination law `⨅ a, ∂ a → a ∈ A.sep` (`{partialcanberemoved}`). -/
theorem ArrowAlgebra.iInf_part_himp_mem_sep :
    (A.iInf fun a ↦ A.himp (A.part a) a) ∈ A.sep := by
  have htaut := fin_heyting_mem_sep (n := 2) A
    ((ImpFormula.var 0).imp (((ImpFormula.var 0).imp (ImpFormula.var 1)).imp (ImpFormula.var 1)))
    fun H _ v ↦ by
      simp only [ImpFormula.eval_imp, ImpFormula.eval_var]
      rw [himp_eq_top_iff, le_himp_iff]
      exact inf_himp_le
  simp only [evalImpFormula_imp, evalImpFormula_var] at htaut
  have h_inst : (A.iInf fun a : A.carrier ↦ A.himp A.top (A.himp (A.part a) a)) ∈ A.sep := by
    refine A.mem_sep_of_le htaut (A.le_iInf fun a ↦ ?_)
    rw [A.toArrowStructure.part_def]
    exact A.iInf_le _ ![A.top, a]
  have h_top : (A.iInf fun _ : A.carrier ↦ A.top) ∈ A.sep :=
    A.mem_sep_of_le A.top_mem (A.le_iInf fun _ ↦ A.le_refl _)
  exact sep_closed_under_limited_mp A (fun _ ↦ A.top) (fun a ↦ A.part a) (fun a ↦ a) h_inst h_top

/-- Individual inflationary arrow `a → ∂ a ∈ A.sep`. -/
theorem ArrowAlgebra.himp_part_mem (a : A.carrier) : A.himp a (A.part a) ∈ A.sep :=
  A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.iInf_le _ a)

/-- Individual elimination arrow `∂ a → a ∈ A.sep`. -/
theorem ArrowAlgebra.part_himp_mem (a : A.carrier) : A.himp (A.part a) a ∈ A.sep :=
  A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.iInf_le _ a)

/-- Strip `∂` from the consequent of an implication in `A.sep`. -/
theorem ArrowAlgebra.himp_mem_of_himp_part_mem {a b : A.carrier}
    (h : A.himp a (A.part b) ∈ A.sep) : A.himp a b ∈ A.sep :=
  A.mp_mem (A.mp_mem (A.mem_sep_of_le A.bComb_mem (A.bComb_le a (A.part b) b))
    (A.part_himp_mem b)) h

/-- Introduce `∂` on the consequent of an implication in `A.sep`. -/
theorem ArrowAlgebra.himp_part_mem_of_himp_mem {a b : A.carrier}
    (h : A.himp a b ∈ A.sep) : A.himp a (A.part b) ∈ A.sep :=
  A.mp_mem (A.mp_mem (A.mem_sep_of_le A.bComb_mem (A.bComb_le a b (A.part b)))
    (A.himp_part_mem b)) h

/-- Forward separator equivalence for `part`: `a ∈ A.sep → ∂ a ∈ A.sep`. -/
theorem ArrowAlgebra.part_mem_of_mem {a : A.carrier} (h : a ∈ A.sep) : A.part a ∈ A.sep :=
  A.mp_mem (A.himp_part_mem a) h

/-- Backward separator equivalence for `part`: `∂ a ∈ A.sep → a ∈ A.sep`. -/
theorem ArrowAlgebra.mem_of_part_mem {a : A.carrier} (h : A.part a ∈ A.sep) : a ∈ A.sep :=
  A.mp_mem (A.part_himp_mem a) h

/-- Uniform separator transfer: strip `∂` from the consequent of pointwise implications in
`A.piUniformSep I`. -/
theorem ArrowAlgebra.piUniformSep_himp_of_himp_part {I : Type w} {φ ψ : I → A.carrier}
    (h : (fun i ↦ A.himp (φ i) (A.part (ψ i))) ∈ A.piUniformSep I) :
    (fun i ↦ A.himp (φ i) (ψ i)) ∈ A.piUniformSep I := by
  have h1 : (A.iInf fun i ↦ A.himp (A.part (ψ i)) (ψ i)) ∈ A.sep :=
    A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (ψ i))
  have h2 : (A.iInf fun i ↦ A.himp (φ i) (A.part (ψ i))) ∈ A.sep :=
    (A.mem_piUniformSep_iff).mp h
  exact (A.mem_piUniformSep_iff).mpr (A.bComb_mp φ (fun i ↦ A.part (ψ i)) ψ h1 h2)

/-- Uniform separator transfer: introduce `∂` on the consequent of pointwise implications in
`A.piUniformSep I`. -/
theorem ArrowAlgebra.piUniformSep_himp_part_of_himp {I : Type w} {φ ψ : I → A.carrier}
    (h : (fun i ↦ A.himp (φ i) (ψ i)) ∈ A.piUniformSep I) :
    (fun i ↦ A.himp (φ i) (A.part (ψ i))) ∈ A.piUniformSep I := by
  have h1 : (A.iInf fun i ↦ A.himp (ψ i) (A.part (ψ i))) ∈ A.sep :=
    A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (ψ i))
  have h2 : (A.iInf fun i ↦ A.himp (φ i) (ψ i)) ∈ A.sep :=
    (A.mem_piUniformSep_iff).mp h
  exact (A.mem_piUniformSep_iff).mpr (A.bComb_mp φ ψ (fun i ↦ A.part (ψ i)) h1 h2)

/-- Uniform separator transfer: strip `∂` from the antecedent of pointwise implications in
`A.piUniformSep I`. -/
theorem ArrowAlgebra.piUniformSep_himp_of_part_himp {I : Type w} {φ ψ : I → A.carrier}
    (h : (fun i ↦ A.himp (A.part (φ i)) (ψ i)) ∈ A.piUniformSep I) :
    (fun i ↦ A.himp (φ i) (ψ i)) ∈ A.piUniformSep I := by
  have h1 : (A.iInf fun i ↦ A.himp (A.part (φ i)) (ψ i)) ∈ A.sep :=
    (A.mem_piUniformSep_iff).mp h
  have h2 : (A.iInf fun i ↦ A.himp (φ i) (A.part (φ i))) ∈ A.sep :=
    A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (φ i))
  exact (A.mem_piUniformSep_iff).mpr (A.bComb_mp φ (fun i ↦ A.part (φ i)) ψ h1 h2)

/-- Uniform separator transfer: introduce `∂` on the antecedent of pointwise implications in
`A.piUniformSep I`. -/
theorem ArrowAlgebra.piUniformSep_part_himp_of_himp {I : Type w} {φ ψ : I → A.carrier}
    (h : (fun i ↦ A.himp (φ i) (ψ i)) ∈ A.piUniformSep I) :
    (fun i ↦ A.himp (A.part (φ i)) (ψ i)) ∈ A.piUniformSep I := by
  have h1 : (A.iInf fun i ↦ A.himp (φ i) (ψ i)) ∈ A.sep :=
    (A.mem_piUniformSep_iff).mp h
  have h2 : (A.iInf fun i ↦ A.himp (A.part (φ i)) (φ i)) ∈ A.sep :=
    A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (φ i))
  exact (A.mem_piUniformSep_iff).mpr (A.bComb_mp (fun i ↦ A.part (φ i)) φ ψ h1 h2)

end PartialRemoval

end Papers.arxiv_2308_14096
