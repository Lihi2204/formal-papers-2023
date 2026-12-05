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

public import Papers.arxiv_2308_14096.TriposDefinitions
public import Papers.arxiv_2308_14096.LambdaInterpretation
public import Papers.arxiv_2308_14096.ArrowCombinators
public import Mathlib.Order.CompleteLattice.Lemmas

import Mathlib.Data.Fin.VecNotation

/-!
# Strong Arrow Triposes and Functional Subalgebras (`arXiv:2308.14096v5`)

Formalizes Sections 5.1–5.3 of Benno van den Berg and Marcus Briet, *"Arrow algebras"*
(`arXiv:2308.14096v5`, `arrow_algebra_revised.tex`, lines 813–1040), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- §5.1 (`{strongHeytconstr}` L813–878): logical preorder `ArrowAlgebra.vdash` / `preOrderedSet`,
  `vdash_iff_exists_app_le`, `∂`-free combinators `pairComb`, `fstProjComb`, `sndProjComb`,
  `inlComb`, `inrComb`, connectives `meetStrong`, `joinStrong`, and `IsStrong.preHeytingAlgebra`.
- §5.2 (`{strongarrowtripos}` L880–965, `{CompExt}` L969–977): `piUniformPreorderedSet`,
  `piUniformIndexedPreorder`, `IsStrong.piUniformPreHeyting`, `forallQuantStrong`,
  `existsQuantStrong`, `beckChevalleyForallStrong`, `IsStrong.arrowTripos`, `existsQuantJoin`.
- §5.3 (`{functional}`–`{partialcanberemoved}` L982–1040): `IsFunctional`, `functionalSub`,
  `functionalSub_isStrong`, `preOrderedSetEquivFunctionalSub`, `piUniformEquivFunctionalSub`,
  `indexedPreorderEquivFunctionalSub`. Under `v5`'s `appSet`, `A.app a b` is not functional in
  general (`exists_arrowAlgebra_not_isFunctional_app`), matching `{propertiesofregularelements}`.
-/

public section

namespace Papers.arxiv_2308_14096

universe u v w

/-! ### Logical Ordering and Strong PreHeyting Algebra (`{strongHeytconstr}`) -/

section LogicalOrderAndStrongHeyting

/-- Logical ordering `a ⊢ b` on an arrow algebra `A`, defined as `a → b ∈ A.sep`. -/
def ArrowAlgebra.vdash (A : ArrowAlgebra.{u}) (a b : A.carrier) : Prop :=
  A.himp a b ∈ A.sep

/-- Definitional characterization of `ArrowAlgebra.vdash`. -/
theorem ArrowAlgebra.vdash_def (A : ArrowAlgebra.{u}) (a b : A.carrier) :
    A.vdash a b = (A.himp a b ∈ A.sep) := by rfl

/-- Membership characterization of `ArrowAlgebra.vdash`. -/
@[simp, grind =] theorem ArrowAlgebra.vdash_iff (A : ArrowAlgebra.{u}) (a b : A.carrier) :
    A.vdash a b ↔ A.himp a b ∈ A.sep := by rfl

/-- The evidential ordering `A.le a b` implies the logical ordering `A.vdash a b`. -/
theorem ArrowAlgebra.vdash_of_le (A : ArrowAlgebra.{u}) {a b : A.carrier} (h : A.le a b) :
    A.vdash a b :=
  A.himp_mem_of_le h

/-- The `PreorderedSet` `(A, ⊢)` associated to an arrow algebra `A`. -/
@[expose] def ArrowAlgebra.preOrderedSet (A : ArrowAlgebra.{u}) : PreorderedSet.{u} where
  carrier := A.carrier
  preorder :=
    { le := A.vdash
      le_refl a := (A.vdash_iff a a).mpr (A.self_himp_mem a)
      le_trans _ _ _ hab hbc := (A.vdash_iff _ _).mpr
        (A.mp_mem (A.mp_mem (A.mem_sep_of_le A.bComb_mem (A.bComb_le _ _ _))
          ((A.vdash_iff _ _).mp hbc)) ((A.vdash_iff _ _).mp hab)) }

/-- Carrier of `A.preOrderedSet` is `A.carrier`. -/
@[simp, grind =] theorem ArrowAlgebra.preOrderedSet_carrier (A : ArrowAlgebra.{u}) :
    A.preOrderedSet.carrier = A.carrier := rfl

/-- Ordering on `A.preOrderedSet` is logical entailment `A.vdash`. -/
@[simp, grind =] theorem ArrowAlgebra.preOrderedSet_le_iff (A : ArrowAlgebra.{u})
    {a b : A.carrier} : A.preOrderedSet.le a b ↔ A.vdash a b :=
  iff_of_eq (A.preOrderedSet.le_def a b)

/-- In a strong arrow algebra, `a ⊢ b` iff there exists `r ∈ A.sep` with `r · a ≤ b`
(`{strongHeytconstr}`, line 820). -/
theorem ArrowAlgebra.vdash_iff_exists_app_le (A : ArrowAlgebra.{u}) (hstrong : A.IsStrong)
    (a b : A.carrier) : A.vdash a b ↔ ∃ r ∈ A.sep, A.le (A.app r a) b :=
  ⟨fun h ↦ ⟨A.himp a b, (A.vdash_iff a b).mp h, A.toArrowStructure.app_himp_le a b⟩,
   fun ⟨_, hr, hle⟩ ↦ (A.vdash_iff a b).mpr (A.mem_sep_of_le
     (hstrong.app_mem hstrong.eComb_mem hr) (A.toArrowStructure.eComb_app_le_himp hle))⟩

/-- Pairing combinator `p := (λ x y z. z x y)^A` in an arrow structure. -/
def ArrowStructure.pairComb (A : ArrowStructure.{u}) : A.carrier :=
  A.lam fun x ↦ A.lam fun y ↦ A.lam fun z ↦ A.app (A.app z x) y

/-- Definitional unfolding of `ArrowStructure.pairComb`. -/
theorem ArrowStructure.pairComb_def (A : ArrowStructure.{u}) :
    A.pairComb = A.lam fun x ↦ A.lam fun y ↦ A.lam fun z ↦ A.app (A.app z x) y := by rfl

/-- First-projection combinator `p₀ := (λ x. x (λ x y. x))^A` in an arrow structure. -/
def ArrowStructure.fstProjComb (A : ArrowStructure.{u}) : A.carrier :=
  A.lam fun x ↦ A.app x (A.lam fun u ↦ A.lam fun _ ↦ u)

/-- Definitional unfolding of `ArrowStructure.fstProjComb`. -/
theorem ArrowStructure.fstProjComb_def (A : ArrowStructure.{u}) :
    A.fstProjComb = A.lam fun x ↦ A.app x (A.lam fun u ↦ A.lam fun _ ↦ u) := by rfl

/-- Second-projection combinator `p₁ := (λ x. x (λ x y. y))^A` in an arrow structure. -/
def ArrowStructure.sndProjComb (A : ArrowStructure.{u}) : A.carrier :=
  A.lam fun x ↦ A.app x (A.lam fun _ ↦ A.lam fun v ↦ v)

/-- Definitional unfolding of `ArrowStructure.sndProjComb`. -/
theorem ArrowStructure.sndProjComb_def (A : ArrowStructure.{u}) :
    A.sndProjComb = A.lam fun x ↦ A.app x (A.lam fun _ ↦ A.lam fun v ↦ v) := by rfl

/-- Left join-injection combinator `i₀ := (λ z x y. x z)^A` in an arrow structure. -/
def ArrowStructure.inlComb (A : ArrowStructure.{u}) : A.carrier :=
  A.lam fun z ↦ A.lam fun x ↦ A.lam fun _ ↦ A.app x z

/-- Definitional unfolding of `ArrowStructure.inlComb`. -/
theorem ArrowStructure.inlComb_def (A : ArrowStructure.{u}) :
    A.inlComb = A.lam fun z ↦ A.lam fun x ↦ A.lam fun _ ↦ A.app x z := by rfl

/-- Right join-injection combinator `i₁ := (λ z x y. y z)^A` in an arrow structure. -/
def ArrowStructure.inrComb (A : ArrowStructure.{u}) : A.carrier :=
  A.lam fun z ↦ A.lam fun _ ↦ A.lam fun y ↦ A.app y z

/-- Definitional unfolding of `ArrowStructure.inrComb`. -/
theorem ArrowStructure.inrComb_def (A : ArrowStructure.{u}) :
    A.inrComb = A.lam fun z ↦ A.lam fun _ ↦ A.lam fun y ↦ A.app y z := by rfl

private theorem eval_closed_nat_mem (A : ArrowAlgebra.{u}) (hstrong : A.IsStrong)
    (M : LambdaTerm ℕ) (hfree : ∀ x : ℕ, x ∉ M.freeVars) {a : A.carrier}
    (heq : M.eval A.toArrowStructure (fun _ ↦ A.top) = a) : a ∈ A.sep :=
  heq ▸ LambdaTerm.eval_closed_mem_sep A hstrong (Set.eq_empty_iff_forall_notMem.mpr hfree) _

/-- In a strong arrow algebra, `pairComb ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.pairComb_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) :
    A.pairComb ∈ A.sep := by
  let M : LambdaTerm ℕ := .abs 0 (.abs 1 (.abs 2 (.app (.app (.var 2) (.var 0)) (.var 1))))
  exact eval_closed_nat_mem A hstrong M (fun x hx ↦ by simp [M] at hx; omega)
    (by simp only [M, LambdaTerm.eval_abs, LambdaTerm.eval_app, LambdaTerm.eval_var]; rfl)

/-- In a strong arrow algebra, `fstProjComb ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.fstProjComb_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) :
    A.fstProjComb ∈ A.sep := by
  let M : LambdaTerm ℕ := .abs 0 (.app (.var 0) (.abs 1 (.abs 2 (.var 1))))
  exact eval_closed_nat_mem A hstrong M (fun x hx ↦ by simp [M] at hx)
    (by simp only [M, LambdaTerm.eval_abs, LambdaTerm.eval_app, LambdaTerm.eval_var]; rfl)

/-- In a strong arrow algebra, `sndProjComb ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.sndProjComb_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) :
    A.sndProjComb ∈ A.sep := by
  let M : LambdaTerm ℕ := .abs 0 (.app (.var 0) (.abs 1 (.abs 2 (.var 2))))
  exact eval_closed_nat_mem A hstrong M (fun x hx ↦ by simp [M] at hx)
    (by simp only [M, LambdaTerm.eval_abs, LambdaTerm.eval_app, LambdaTerm.eval_var]; rfl)

/-- In a strong arrow algebra, `inlComb ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.inlComb_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) :
    A.inlComb ∈ A.sep := by
  let M : LambdaTerm ℕ := .abs 0 (.abs 1 (.abs 2 (.app (.var 1) (.var 0))))
  exact eval_closed_nat_mem A hstrong M (fun x hx ↦ by simp [M] at hx)
    (by simp only [M, LambdaTerm.eval_abs, LambdaTerm.eval_app, LambdaTerm.eval_var]; rfl)

/-- In a strong arrow algebra, `inrComb ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.inrComb_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) :
    A.inrComb ∈ A.sep := by
  let M : LambdaTerm ℕ := .abs 0 (.abs 1 (.abs 2 (.app (.var 2) (.var 0))))
  exact eval_closed_nat_mem A hstrong M (fun x hx ↦ by simp [M] at hx)
    (by simp only [M, LambdaTerm.eval_abs, LambdaTerm.eval_app, LambdaTerm.eval_var]; rfl)

/-- Strong binary meet `meetStrong a b := (p · a) · b` without `∂` (`{strongHeytconstr}`). -/
def ArrowStructure.meetStrong (A : ArrowStructure.{u}) (a b : A.carrier) : A.carrier :=
  A.app (A.app A.pairComb a) b

/-- Definitional unfolding of `ArrowStructure.meetStrong`. -/
theorem ArrowStructure.meetStrong_def (A : ArrowStructure.{u}) (a b : A.carrier) :
    A.meetStrong a b = A.app (A.app A.pairComb a) b := by rfl

/-- Monotonicity of `ArrowStructure.meetStrong` in both arguments. -/
theorem ArrowStructure.meetStrong_mono (A : ArrowStructure.{u}) {a a' b b' : A.carrier}
    (ha : A.le a a') (hb : A.le b b') : A.le (A.meetStrong a b) (A.meetStrong a' b') :=
  A.app_mono (A.app_mono (A.le_refl A.pairComb) ha) hb

private theorem app_meetStrong_le (A : ArrowStructure.{u}) (a b z : A.carrier) :
    A.le (A.app (A.meetStrong a b) z) (A.app (A.app z a) b) := by
  have h1 : A.le (A.app A.pairComb a) (A.lam fun y ↦ A.lam fun z ↦ A.app (A.app z a) y) := by
    rw [A.pairComb_def]; exact A.app_lam_le _ a
  have h2 : A.le (A.meetStrong a b) (A.lam fun z ↦ A.app (A.app z a) b) := by
    rw [A.meetStrong_def]
    exact A.le_trans (A.app_mono h1 (A.le_refl b)) (A.app_lam_le _ b)
  exact A.le_trans (A.app_mono h2 (A.le_refl z)) (A.app_lam_le _ z)

/-- Reduction law `p₀ · (meetStrong a b) ≤ a`. -/
theorem ArrowStructure.app_fstProjComb_meetStrong_le (A : ArrowStructure.{u}) (a b : A.carrier) :
    A.le (A.app A.fstProjComb (A.meetStrong a b)) a := by
  let K₀ := A.lam fun u ↦ A.lam fun _ ↦ u
  have h1 : A.le (A.app A.fstProjComb (A.meetStrong a b)) (A.app (A.meetStrong a b) K₀) := by
    rw [A.fstProjComb_def]; exact A.app_lam_le _ (A.meetStrong a b)
  exact A.le_trans h1 (A.le_trans (app_meetStrong_le A a b K₀)
    (A.le_trans (A.app_mono (A.app_lam_le _ a) (A.le_refl b)) (A.app_lam_le _ b)))

/-- Reduction law `p₁ · (meetStrong a b) ≤ b`. -/
theorem ArrowStructure.app_sndProjComb_meetStrong_le (A : ArrowStructure.{u}) (a b : A.carrier) :
    A.le (A.app A.sndProjComb (A.meetStrong a b)) b := by
  let K₁ := A.lam fun _ ↦ A.lam fun v ↦ v
  have h1 : A.le (A.app A.sndProjComb (A.meetStrong a b)) (A.app (A.meetStrong a b) K₁) := by
    rw [A.sndProjComb_def]; exact A.app_lam_le _ (A.meetStrong a b)
  exact A.le_trans h1 (A.le_trans (app_meetStrong_le A a b K₁)
    (A.le_trans (A.app_mono (A.app_lam_le _ a) (A.le_refl b)) (A.app_lam_le _ b)))

/-- Uniform left strong meet projection `⨅ a b, meetStrong a b → a ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.iInf_meetStrong_proj₁_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp (A.meetStrong a b) a) ∈
      A.sep :=
  A.mem_sep_of_le (hstrong.app_mem hstrong.eComb_mem hstrong.fstProjComb_mem)
    (A.le_iInf fun a ↦ A.le_iInf fun b ↦
      A.toArrowStructure.eComb_app_le_himp (A.toArrowStructure.app_fstProjComb_meetStrong_le a b))

/-- Uniform right strong meet projection `⨅ a b, meetStrong a b → b ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.iInf_meetStrong_proj₂_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp (A.meetStrong a b) b) ∈
      A.sep :=
  A.mem_sep_of_le (hstrong.app_mem hstrong.eComb_mem hstrong.sndProjComb_mem)
    (A.le_iInf fun a ↦ A.le_iInf fun b ↦
      A.toArrowStructure.eComb_app_le_himp (A.toArrowStructure.app_sndProjComb_meetStrong_le a b))

/-- Uniform strong meet pairing `⨅ c a b, (c → a) → (c → b) → (c → meetStrong a b) ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.iInf_meetStrong_pair_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun c : A.carrier ↦ A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      A.himp (A.himp c a) (A.himp (A.himp c b) (A.himp c (A.meetStrong a b)))) ∈ A.sep := by
  let M : LambdaTerm ℕ :=
    .app (.var 0) (.abs 2 (.app (.var 0) (.abs 3 (.app (.var 0) (.abs 4
      (.app (.app (.var 1) (.app (.var 2) (.var 4))) (.app (.var 3) (.var 4))))))))
  let ρ : ℕ → A.carrier := fun | 0 => A.eComb | 1 => A.pairComb | _ => A.top
  have hM : M.eval A.toArrowStructure ρ ∈ A.sep := LambdaTerm.eval_mem_sep A hstrong fun x hx ↦ by
    simp only [M, LambdaTerm.freeVars_app, LambdaTerm.freeVars_abs, LambdaTerm.freeVars_var,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hx
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      [exact hstrong.eComb_mem; exact hstrong.pairComb_mem]
  have hMeq : M.eval A.toArrowStructure ρ =
      A.app A.eComb (A.lam fun r ↦ A.app A.eComb (A.lam fun s ↦ A.app A.eComb
        (A.lam fun x ↦ A.meetStrong (A.app r x) (A.app s x)))) := by
    simp only [M, LambdaTerm.eval_app, LambdaTerm.eval_abs, LambdaTerm.eval_var,
      A.toArrowStructure.meetStrong_def]; rfl
  rw [hMeq] at hM
  refine A.mem_sep_of_le hM (A.le_iInf fun c ↦ A.le_iInf fun a ↦ A.le_iInf fun b ↦ ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ (A.himp c a)) ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ (A.himp c b)) ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ c) ?_)
  exact A.toArrowStructure.meetStrong_mono (A.app_himp_le c a) (A.app_himp_le c b)

/-- Uniform strong currying `⨅ c a b, (meetStrong c a → b) → (c → a → b) ∈ A.sep`
(`{strongHeytconstr}`, lines 840–848). -/
theorem ArrowAlgebra.IsStrong.iInf_himp_curryStrong_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun c : A.carrier ↦ A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      A.himp (A.himp (A.meetStrong c a) b) (A.himp c (A.himp a b))) ∈ A.sep := by
  let M : LambdaTerm ℕ :=
    .app (.var 0) (.abs 2 (.app (.var 0) (.abs 3 (.app (.var 0) (.abs 4
      (.app (.var 2) (.app (.app (.var 1) (.var 3)) (.var 4))))))))
  let ρ : ℕ → A.carrier := fun | 0 => A.eComb | 1 => A.pairComb | _ => A.top
  have hM : M.eval A.toArrowStructure ρ ∈ A.sep := LambdaTerm.eval_mem_sep A hstrong fun x hx ↦ by
    simp only [M, LambdaTerm.freeVars_app, LambdaTerm.freeVars_abs, LambdaTerm.freeVars_var,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hx
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      [exact hstrong.eComb_mem; exact hstrong.pairComb_mem]
  have hMeq : M.eval A.toArrowStructure ρ =
      A.app A.eComb (A.lam fun r ↦ A.app A.eComb (A.lam fun y ↦ A.app A.eComb
        (A.lam fun x ↦ A.app r (A.meetStrong y x)))) := by
    simp only [M, LambdaTerm.eval_app, LambdaTerm.eval_abs, LambdaTerm.eval_var,
      A.toArrowStructure.meetStrong_def]; rfl
  rw [hMeq] at hM
  refine A.mem_sep_of_le hM (A.le_iInf fun c ↦ A.le_iInf fun a ↦ A.le_iInf fun b ↦ ?_)
  refine A.toArrowStructure.eComb_app_le_himp
    (A.le_trans (A.app_lam_le _ (A.himp (A.meetStrong c a) b)) ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ c) ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ a) ?_)
  exact A.app_himp_le (A.meetStrong c a) b

/-- Uniform strong uncurrying `⨅ c a b, (c → a → b) → (meetStrong c a → b) ∈ A.sep`
(`{strongHeytconstr}`, line 851). -/
theorem ArrowAlgebra.IsStrong.iInf_himp_uncurryStrong_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun c : A.carrier ↦ A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      A.himp (A.himp c (A.himp a b)) (A.himp (A.meetStrong c a) b)) ∈ A.sep := by
  let M : LambdaTerm ℕ :=
    .app (.var 0) (.abs 3 (.app (.var 0) (.abs 4
      (.app (.app (.var 3) (.app (.var 1) (.var 4))) (.app (.var 2) (.var 4))))))
  let ρ : ℕ → A.carrier := fun
    | 0 => A.eComb | 1 => A.fstProjComb | 2 => A.sndProjComb | _ => A.top
  have hM : M.eval A.toArrowStructure ρ ∈ A.sep := LambdaTerm.eval_mem_sep A hstrong fun x hx ↦ by
    simp only [M, LambdaTerm.freeVars_app, LambdaTerm.freeVars_abs, LambdaTerm.freeVars_var,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hx
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
      [exact hstrong.eComb_mem; exact hstrong.fstProjComb_mem; exact hstrong.sndProjComb_mem]
  have hMeq : M.eval A.toArrowStructure ρ =
      A.app A.eComb (A.lam fun s ↦ A.app A.eComb
        (A.lam fun x ↦ A.app (A.app s (A.app A.fstProjComb x)) (A.app A.sndProjComb x))) := by
    simp only [M, LambdaTerm.eval_app, LambdaTerm.eval_abs, LambdaTerm.eval_var]; rfl
  rw [hMeq] at hM
  refine A.mem_sep_of_le hM (A.le_iInf fun c ↦ A.le_iInf fun a ↦ A.le_iInf fun b ↦ ?_)
  refine A.toArrowStructure.eComb_app_le_himp
    (A.le_trans (A.app_lam_le _ (A.himp c (A.himp a b))) ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ (A.meetStrong c a)) ?_)
  exact A.le_trans (A.app_mono (A.le_trans
    (A.app_mono (A.le_refl _) (A.toArrowStructure.app_fstProjComb_meetStrong_le c a))
    (A.app_himp_himp_le c a b)) (A.toArrowStructure.app_sndProjComb_meetStrong_le c a))
    (A.app_himp_le a b)

/-- Pointwise left strong meet projection `meetStrong a b → a ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.meetStrong_proj₁_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    (a b : A.carrier) : A.himp (A.meetStrong a b) a ∈ A.sep :=
  A.mem_sep_of_le hstrong.iInf_meetStrong_proj₁_mem (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b))

/-- Pointwise right strong meet projection `meetStrong a b → b ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.meetStrong_proj₂_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    (a b : A.carrier) : A.himp (A.meetStrong a b) b ∈ A.sep :=
  A.mem_sep_of_le hstrong.iInf_meetStrong_proj₂_mem (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b))

/-- Pointwise strong meet pairing rule. -/
theorem ArrowAlgebra.IsStrong.meetStrong_pair_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    {c a b : A.carrier} (ha : A.himp c a ∈ A.sep) (hb : A.himp c b ∈ A.sep) :
    A.himp c (A.meetStrong a b) ∈ A.sep :=
  A.mp_mem (A.mp_mem (A.mem_sep_of_le hstrong.iInf_meetStrong_pair_mem
    (A.le_trans (A.iInf_le _ c) (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b)))) ha) hb

/-- Pointwise strong uncurrying rule. -/
theorem ArrowAlgebra.IsStrong.himp_uncurryStrong_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    {c a b : A.carrier} (h : A.himp c (A.himp a b) ∈ A.sep) :
    A.himp (A.meetStrong c a) b ∈ A.sep :=
  A.mp_mem (A.mem_sep_of_le hstrong.iInf_himp_uncurryStrong_mem
    (A.le_trans (A.iInf_le _ c) (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b)))) h

/-- Pointwise strong currying rule. -/
theorem ArrowAlgebra.IsStrong.himp_curryStrong_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    {c a b : A.carrier} (h : A.himp (A.meetStrong c a) b ∈ A.sep) :
    A.himp c (A.himp a b) ∈ A.sep :=
  A.mp_mem (A.mem_sep_of_le hstrong.iInf_himp_curryStrong_mem
    (A.le_trans (A.iInf_le _ c) (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b)))) h

/-- Strong binary join `joinStrong a b := ⨅ c, (a → c) → (b → c) → c` without `∂`
(`{strongHeytconstr}`, line 855). -/
def ArrowStructure.joinStrong (A : ArrowStructure.{u}) (a b : A.carrier) : A.carrier :=
  A.iInf fun c : A.carrier ↦ A.himp (A.himp a c) (A.himp (A.himp b c) c)

/-- Definitional unfolding of `ArrowStructure.joinStrong`. -/
theorem ArrowStructure.joinStrong_def (A : ArrowStructure.{u}) (a b : A.carrier) :
    A.joinStrong a b =
      A.iInf fun c : A.carrier ↦ A.himp (A.himp a c) (A.himp (A.himp b c) c) := by rfl

/-- Monotonicity of `ArrowStructure.joinStrong` in both arguments. -/
theorem ArrowStructure.joinStrong_mono (A : ArrowStructure.{u}) {a a' b b' : A.carrier}
    (ha : A.le a a') (hb : A.le b b') : A.le (A.joinStrong a b) (A.joinStrong a' b') := by
  rw [A.joinStrong_def, A.joinStrong_def]
  exact A.iInf_mono fun _ ↦
    A.himp_mono (A.himp_anti_left ha) (A.himp_anti_left (A.himp_anti_left hb))

/-- Uniform left strong join injection `⨅ a b, a → joinStrong a b ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.iInf_joinStrong_inl_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp a (A.joinStrong a b)) ∈
      A.sep := by
  refine A.mem_sep_of_le (hstrong.app_mem hstrong.eComb_mem hstrong.inlComb_mem) ?_
  refine A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.toArrowStructure.eComb_app_le_himp ?_
  have h1 : A.le (A.app A.inlComb a) (A.lam fun x ↦ A.lam fun _ ↦ A.app x a) := by
    rw [A.toArrowStructure.inlComb_def]; exact A.app_lam_le _ a
  refine A.le_trans h1 ?_
  rw [A.toArrowStructure.joinStrong_def]
  refine A.le_iInf fun c ↦ A.le_trans (A.le_trans (A.lam_le _ (A.himp a c))
    (A.himp_mono_right (A.lam_le _ (A.himp b c)))) ?_
  exact A.himp_mono_right (A.himp_mono_right (A.app_himp_le a c))

/-- Uniform right strong join injection `⨅ a b, b → joinStrong a b ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.iInf_joinStrong_inr_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp b (A.joinStrong a b)) ∈
      A.sep := by
  refine A.mem_sep_of_le (hstrong.app_mem hstrong.eComb_mem hstrong.inrComb_mem) ?_
  refine A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.toArrowStructure.eComb_app_le_himp ?_
  have h1 : A.le (A.app A.inrComb b) (A.lam fun _ ↦ A.lam fun y ↦ A.app y b) := by
    rw [A.toArrowStructure.inrComb_def]; exact A.app_lam_le _ b
  refine A.le_trans h1 ?_
  rw [A.toArrowStructure.joinStrong_def]
  refine A.le_iInf fun c ↦ A.le_trans (A.le_trans (A.lam_le _ (A.himp a c))
    (A.himp_mono_right (A.lam_le _ (A.himp b c)))) ?_
  exact A.himp_mono_right (A.himp_mono_right (A.app_himp_le b c))

/-- Uniform strong join elimination
`⨅ a b c, (a → c) → (b → c) → (joinStrong a b → c) ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.iInf_joinStrong_elim_mem {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) :
    (A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.iInf fun c : A.carrier ↦
      A.himp (A.himp a c) (A.himp (A.himp b c) (A.himp (A.joinStrong a b) c))) ∈ A.sep := by
  let M : LambdaTerm ℕ :=
    .app (.var 0) (.abs 1 (.app (.var 0) (.abs 2 (.app (.var 0) (.abs 3
      (.app (.app (.var 3) (.var 1)) (.var 2)))))))
  have hM : M.eval A.toArrowStructure (fun _ ↦ A.eComb) ∈ A.sep :=
    LambdaTerm.eval_mem_sep A hstrong fun _ _ ↦ hstrong.eComb_mem
  have hMeq : M.eval A.toArrowStructure (fun _ ↦ A.eComb) =
      A.app A.eComb (A.lam fun u ↦ A.app A.eComb (A.lam fun v ↦ A.app A.eComb
        (A.lam fun x ↦ A.app (A.app x u) v))) := by
    simp only [M, LambdaTerm.eval_app, LambdaTerm.eval_abs, LambdaTerm.eval_var]; rfl
  rw [hMeq] at hM
  refine A.mem_sep_of_le hM (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.le_iInf fun c ↦ ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ (A.himp a c)) ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ (A.himp b c)) ?_)
  refine A.toArrowStructure.eComb_app_le_himp (A.le_trans (A.app_lam_le _ (A.joinStrong a b)) ?_)
  have hjoin : A.le (A.joinStrong a b) (A.himp (A.himp a c) (A.himp (A.himp b c) c)) := by
    rw [A.toArrowStructure.joinStrong_def]; exact A.iInf_le _ c
  exact A.le_trans (A.app_mono (A.le_trans (A.app_mono hjoin (A.le_refl _))
    (A.app_himp_himp_le _ _ _)) (A.le_refl _)) (A.app_himp_le (A.himp b c) c)

/-- Pointwise left strong join injection `a → joinStrong a b ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.joinStrong_inl_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    (a b : A.carrier) : A.himp a (A.joinStrong a b) ∈ A.sep :=
  A.mem_sep_of_le hstrong.iInf_joinStrong_inl_mem (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b))

/-- Pointwise right strong join injection `b → joinStrong a b ∈ A.sep`. -/
theorem ArrowAlgebra.IsStrong.joinStrong_inr_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    (a b : A.carrier) : A.himp b (A.joinStrong a b) ∈ A.sep :=
  A.mem_sep_of_le hstrong.iInf_joinStrong_inr_mem (A.le_trans (A.iInf_le _ a) (A.iInf_le _ b))

/-- Pointwise strong join elimination rule. -/
theorem ArrowAlgebra.IsStrong.joinStrong_elim_mem {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    {a b c : A.carrier} (ha : A.himp a c ∈ A.sep) (hb : A.himp b c ∈ A.sep) :
    A.himp (A.joinStrong a b) c ∈ A.sep :=
  A.mp_mem (A.mp_mem (A.mem_sep_of_le hstrong.iInf_joinStrong_elim_mem
    (A.le_trans (A.iInf_le _ a) (A.le_trans (A.iInf_le _ b) (A.iInf_le _ c)))) ha) hb

/-- The `∂`-free `PreHeytingAlgebra` `(A, ⊢)` induced by a strong arrow algebra
(`{strongHeytconstr}`). -/
@[expose] def ArrowAlgebra.IsStrong.preHeytingAlgebra {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) : PreHeytingAlgebra.{u} where
  toPreorderedSet := A.preOrderedSet
  top := A.top
  bot := A.bot
  inf := A.meetStrong
  sup := A.joinStrong
  himp := A.himp
  le_top' a := (A.vdash_iff a A.top).mpr (A.himp_mem_of_le (A.le_top a))
  bot_le' a := (A.vdash_iff A.bot a).mpr (A.himp_mem_of_le (A.bot_le a))
  inf_le_left' a b := (A.vdash_iff _ _).mpr (hstrong.meetStrong_proj₁_mem a b)
  inf_le_right' a b := (A.vdash_iff _ _).mpr (hstrong.meetStrong_proj₂_mem a b)
  le_inf' _ _ _ ha hb := (A.vdash_iff _ _).mpr
    (hstrong.meetStrong_pair_mem ((A.vdash_iff _ _).mp ha) ((A.vdash_iff _ _).mp hb))
  le_sup_left' a b := (A.vdash_iff _ _).mpr (hstrong.joinStrong_inl_mem a b)
  le_sup_right' a b := (A.vdash_iff _ _).mpr (hstrong.joinStrong_inr_mem a b)
  sup_le' _ _ _ ha hb := (A.vdash_iff _ _).mpr
    (hstrong.joinStrong_elim_mem ((A.vdash_iff _ _).mp ha) ((A.vdash_iff _ _).mp hb))
  le_himp_iff' _ _ _ :=
    ⟨fun h ↦ (A.vdash_iff _ _).mpr (hstrong.himp_uncurryStrong_mem ((A.vdash_iff _ _).mp h)),
     fun h ↦ (A.vdash_iff _ _).mpr (hstrong.himp_curryStrong_mem ((A.vdash_iff _ _).mp h))⟩

section StrongPreHeytingAPI
variable {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)

/-- Underlying preordered set of `hstrong.preHeytingAlgebra` is `A.preOrderedSet`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.preHeytingAlgebra_toPreorderedSet :
    hstrong.preHeytingAlgebra.toPreorderedSet = A.preOrderedSet := rfl

/-- Ordering in `hstrong.preHeytingAlgebra` is `A.vdash`. -/
@[grind =] theorem ArrowAlgebra.IsStrong.preHeytingAlgebra_le_iff {a b : A.carrier} :
    hstrong.preHeytingAlgebra.le a b ↔ A.vdash a b :=
  iff_of_eq (hstrong.preHeytingAlgebra.toPreorderedSet.le_def a b)

/-- Top element of `hstrong.preHeytingAlgebra` is `A.top`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.preHeytingAlgebra_top :
    hstrong.preHeytingAlgebra.top = A.top := rfl

/-- Bottom element of `hstrong.preHeytingAlgebra` is `A.bot`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.preHeytingAlgebra_bot :
    hstrong.preHeytingAlgebra.bot = A.bot := rfl

/-- Binary meet in `hstrong.preHeytingAlgebra` is `A.meetStrong`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.preHeytingAlgebra_inf (a b : A.carrier) :
    hstrong.preHeytingAlgebra.inf a b = A.meetStrong a b := rfl

/-- Binary join in `hstrong.preHeytingAlgebra` is `A.joinStrong`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.preHeytingAlgebra_sup (a b : A.carrier) :
    hstrong.preHeytingAlgebra.sup a b = A.joinStrong a b := rfl

/-- Heyting implication in `hstrong.preHeytingAlgebra` is `A.himp`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.preHeytingAlgebra_himp (a b : A.carrier) :
    hstrong.preHeytingAlgebra.himp a b = A.himp a b := rfl

end StrongPreHeytingAPI

end LogicalOrderAndStrongHeyting

/-! ### Strong Arrow Tripos and Join-Compatible Existential (`{strongarrowtripos}`, `{CompExt}`)
-/

section StrongArrowTripos

/-- Uniform pointwise `PreorderedSet` on `I → A.carrier` ordered by
`φ ≤ ψ ↔ (φ → ψ) ∈ A.piUniformSep I`. Valid for every arrow algebra. -/
@[expose] def ArrowAlgebra.piUniformPreorderedSet (A : ArrowAlgebra.{u}) (I : Type w) :
    PreorderedSet.{max u w} where
  carrier := I → A.carrier
  preorder :=
    { le φ ψ := (A.toArrowStructure.pi I).himp φ ψ ∈ A.piUniformSep I
      le_refl φ := (A.mem_piUniformSep_iff).mpr
        (A.mem_sep_of_le A.iComb_mem (A.le_iInf fun i ↦ A.toArrowStructure.iComb_le (φ i)))
      le_trans φ ψ χ h₁ h₂ := (A.mem_piUniformSep_iff).mpr
        (A.bComb_mp φ ψ χ ((A.mem_piUniformSep_iff).mp h₂) ((A.mem_piUniformSep_iff).mp h₁)) }

/-- Ordering on `A.piUniformPreorderedSet I` is `(⨅ i, φ i → ψ i) ∈ A.sep`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformPreorderedSet_le_iff (A : ArrowAlgebra.{u})
    (I : Type w) {φ ψ : I → A.carrier} :
    (A.piUniformPreorderedSet I).le φ ψ ↔ (A.iInf fun i ↦ A.himp (φ i) (ψ i)) ∈ A.sep :=
  (iff_of_eq ((A.piUniformPreorderedSet I).le_def φ ψ)).trans A.mem_piUniformSep_iff

/-- Uniform pointwise `IndexedPreorder` associated to an arrow algebra `A`. -/
@[expose] def ArrowAlgebra.piUniformIndexedPreorder (A : ArrowAlgebra.{u}) :
    IndexedPreorder.{u, u} where
  obj I := A.piUniformPreorderedSet I
  reindex {I J} f :=
    { toFun := fun α ↦ α ∘ f
      monotone' _ _ h := (A.piUniformPreorderedSet_le_iff I).mpr
        (A.mem_sep_of_le ((A.piUniformPreorderedSet_le_iff J).mp h)
          (A.le_iInf fun i ↦ A.iInf_le _ (f i))) }
  reindex_id _ α := PreorderedSet.equiv_refl _ α
  reindex_comp _ _ _ := PreorderedSet.equiv_refl _ _

/-- Fiber of `A.piUniformIndexedPreorder` over `I` is `A.piUniformPreorderedSet I`. -/
@[simp, grind =] theorem ArrowAlgebra.piUniformIndexedPreorder_obj (A : ArrowAlgebra.{u})
    (I : Type u) : A.piUniformIndexedPreorder.obj I = A.piUniformPreorderedSet I := rfl

/-- Reindexing in `A.piUniformIndexedPreorder` is precomposition `α ∘ f`. -/
@[grind =] theorem ArrowAlgebra.piUniformIndexedPreorder_reindex (A : ArrowAlgebra.{u})
    {I J : Type u} (f : I → J) (α : J → A.carrier) :
    A.piUniformIndexedPreorder.reindex f α = α ∘ f := rfl

/-- Pointwise uniform power `PreHeytingAlgebra` on `I → A.carrier` for a strong arrow algebra,
using `meetStrong`, `joinStrong`, and `hstrong.isSeparator_piUniformSep`. -/
@[expose] def ArrowAlgebra.IsStrong.piUniformPreHeyting {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) (I : Type w) : PreHeytingAlgebra.{max u w} where
  toPreorderedSet := A.piUniformPreorderedSet I
  top _ := A.top
  bot _ := A.bot
  inf φ ψ i := A.meetStrong (φ i) (ψ i)
  sup φ ψ i := A.joinStrong (φ i) (ψ i)
  himp φ ψ i := A.himp (φ i) (ψ i)
  le_top' φ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iComb_mem
    (A.le_iInf fun i ↦ A.le_trans (A.toArrowStructure.iComb_le (φ i))
      (A.himp_mono_right (A.le_top (φ i)))))
  bot_le' φ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le A.iComb_mem
    (A.le_iInf fun i ↦ A.le_trans (A.toArrowStructure.iComb_le A.bot)
      (A.himp_mono_right (A.bot_le (φ i)))))
  inf_le_left' φ ψ :=
    (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le hstrong.iInf_meetStrong_proj₁_mem
      (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))))
  inf_le_right' φ ψ := (A.mem_piUniformSep_iff).mpr
    (A.mem_sep_of_le hstrong.iInf_meetStrong_proj₂_mem
      (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))))
  le_inf' χ φ ψ h₁ h₂ := by
    have hcomb := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le hstrong.iInf_meetStrong_pair_mem
      (A.le_iInf fun i ↦
        A.le_trans (A.iInf_le _ (χ i)) (A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i)))))
    have hmp := ((ArrowStructure.isSeparator_iff _).mp (hstrong.isSeparator_piUniformSep I)).2.1
    exact hmp (hmp hcomb h₁) h₂
  le_sup_left' φ ψ := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le hstrong.iInf_joinStrong_inl_mem
    (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))))
  le_sup_right' φ ψ := (A.mem_piUniformSep_iff).mpr
    (A.mem_sep_of_le hstrong.iInf_joinStrong_inr_mem
      (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))))
  sup_le' φ ψ χ h₁ h₂ := by
    have hcomb := (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le hstrong.iInf_joinStrong_elim_mem
      (A.le_iInf fun i ↦
        A.le_trans (A.iInf_le _ (φ i)) (A.le_trans (A.iInf_le _ (ψ i)) (A.iInf_le _ (χ i)))))
    have hmp := ((ArrowStructure.isSeparator_iff _).mp (hstrong.isSeparator_piUniformSep I)).2.1
    exact hmp (hmp hcomb h₁) h₂
  le_himp_iff' χ φ ψ := by
    have hmp := ((ArrowStructure.isSeparator_iff _).mp (hstrong.isSeparator_piUniformSep I)).2.1
    refine ⟨fun h ↦ hmp ((A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le
        hstrong.iInf_himp_uncurryStrong_mem (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (χ i))
          (A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i)))))) h,
      fun h ↦ hmp ((A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le
        hstrong.iInf_himp_curryStrong_mem (A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ (χ i))
          (A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i)))))) h⟩

section StrongPiUniformPreHeytingAPI
variable {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) (I : Type w)

/-- Underlying preordered set of `hstrong.piUniformPreHeyting I`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.piUniformPreHeyting_toPreorderedSet :
    (hstrong.piUniformPreHeyting I).toPreorderedSet = A.piUniformPreorderedSet I := rfl

/-- Ordering on `hstrong.piUniformPreHeyting I` is `(⨅ i, φ i → ψ i) ∈ A.sep`. -/
@[grind =] theorem ArrowAlgebra.IsStrong.piUniformPreHeyting_le_iff
    {φ ψ : I → A.carrier} :
    (hstrong.piUniformPreHeyting I).le φ ψ ↔ (A.iInf fun i ↦ A.himp (φ i) (ψ i)) ∈ A.sep :=
  (iff_of_eq ((hstrong.piUniformPreHeyting I).toPreorderedSet.le_def φ ψ)).trans
    A.mem_piUniformSep_iff

/-- Top element of `hstrong.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.piUniformPreHeyting_top (i : I) :
    (hstrong.piUniformPreHeyting I).top i = A.top := rfl

/-- Bottom element of `hstrong.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.piUniformPreHeyting_bot (i : I) :
    (hstrong.piUniformPreHeyting I).bot i = A.bot := rfl

/-- Binary meet in `hstrong.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.piUniformPreHeyting_inf (φ ψ : I → A.carrier)
    (i : I) : (hstrong.piUniformPreHeyting I).inf φ ψ i = A.meetStrong (φ i) (ψ i) := rfl

/-- Binary join in `hstrong.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.piUniformPreHeyting_sup (φ ψ : I → A.carrier)
    (i : I) : (hstrong.piUniformPreHeyting I).sup φ ψ i = A.joinStrong (φ i) (ψ i) := rfl

/-- Heyting implication in `hstrong.piUniformPreHeyting I` evaluated at `i`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.piUniformPreHeyting_himp (φ ψ : I → A.carrier)
    (i : I) : (hstrong.piUniformPreHeyting I).himp φ ψ i = A.himp (φ i) (ψ i) := rfl

end StrongPiUniformPreHeytingAPI

/-- `∂`-free universal quantifier `∀_f α j := ⨅ {i // f i = j}, α i` (`{strongarrowtripos}`). -/
def ArrowStructure.forallQuantStrong (A : ArrowStructure.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) (j : J) : A.carrier :=
  A.iInf fun i : { i : I // f i = j } ↦ α i.1

/-- Definitional characterization of `ArrowStructure.forallQuantStrong`. -/
theorem ArrowStructure.forallQuantStrong_def (A : ArrowStructure.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) :
    A.forallQuantStrong f α = fun j ↦ A.iInf fun i : { i : I // f i = j } ↦ α i.1 := by rfl

/-- `∂`-free existential quantifier `∃_f α j := ⨅ c, (⨅ {i // f i = j}, α i → c) → c`
(`{strongarrowtripos}`). -/
def ArrowStructure.existsQuantStrong (A : ArrowStructure.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) (j : J) : A.carrier :=
  A.iInf fun c : A.carrier ↦
    A.himp (A.iInf fun i : { i : I // f i = j } ↦ A.himp (α i.1) c) c

/-- Definitional characterization of `ArrowStructure.existsQuantStrong`. -/
theorem ArrowStructure.existsQuantStrong_def (A : ArrowStructure.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) :
    A.existsQuantStrong f α = fun j ↦ A.iInf fun c : A.carrier ↦
      A.himp (A.iInf fun i : { i : I // f i = j } ↦ A.himp (α i.1) c) c := by rfl

/-- Universal quantifier adjunction in a strong arrow algebra (`{strongarrowtripos}`,
lines 902–910). -/
theorem ArrowAlgebra.IsStrong.forallQuantStrong_adj {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    {I J : Type w} (f : I → J) (β : J → A.carrier) (α : I → A.carrier) :
    (hstrong.piUniformPreHeyting J).le β (A.forallQuantStrong f α) ↔
      (hstrong.piUniformPreHeyting I).le (β ∘ f) α := by
  simp only [piUniformPreHeyting_le_iff]
  have heq : (A.iInf fun i : I ↦ A.himp (β (f i)) (α i)) =
      (A.iInf fun j : J ↦ A.iInf fun i : { i : I // f i = j } ↦ A.himp (β j) (α i.1)) := by
    refine A.le_antisymm (A.le_iInf fun j ↦ A.le_iInf fun i ↦ ?_) (A.le_iInf fun i ↦ ?_)
    · exact A.le_trans (A.iInf_le _ i.1) (by rw [i.2])
    · exact A.le_trans (A.iInf_le _ (f i)) (A.iInf_le _ (⟨i, rfl⟩ : { i' : I // f i' = f i }))
  constructor
  · intro h
    have h1 := A.mem_sep_of_le h (A.iInf_mono fun j ↦ A.himp_iInf_le (β j) _)
    rw [← heq] at h1
    exact h1
  · intro h
    change (A.iInf fun i : I ↦ A.himp (β (f i)) (α i)) ∈ A.sep at h
    rw [heq] at h
    have ha' : (fun j : J ↦ A.himp (A.iInf fun i : { i : I // f i = j } ↦ A.himp (β j) (α i.1))
        (A.himp (β j) (A.forallQuantStrong f α j))) ∈ A.piUniformSep J := by
      refine (A.mem_piUniformSep_iff).mpr (A.mem_sep_of_le ((A.isStrong_iff).mp hstrong)
        (A.le_iInf fun j ↦ ?_))
      let B : Set A.carrier := Set.range fun i : { i : I // f i = j } ↦ α i.1
      have hs1 : A.sInf ((A.himp (β j)) '' B) =
          A.iInf fun i : { i : I // f i = j } ↦ A.himp (β j) (α i.1) := by
        refine A.le_antisymm (A.le_iInf fun i ↦ A.sInf_le ⟨_, ⟨i, rfl⟩, rfl⟩) (A.le_sInf ?_)
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact A.iInf_le _ i
      have hs2 : A.sInf B = A.forallQuantStrong f α j := (A.iInf_eq_sInf _).symm
      rw [← hs1, ← hs2]
      exact A.toArrowStructure.unrestrictedAComb_le (β j) B
    exact (A.mem_piUniformSep_iff).mp (((ArrowStructure.isSeparator_iff _).mp
      (hstrong.isSeparator_piUniformSep J)).2.1 ha' ((A.mem_piUniformSep_iff).mpr h))

/-- Existential quantifier adjunction in a strong arrow algebra (`{strongarrowtripos}`,
lines 912–930). -/
theorem ArrowAlgebra.IsStrong.existsQuantStrong_adj {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    {I J : Type w} (f : I → J) (α : I → A.carrier) (β : J → A.carrier) :
    (hstrong.piUniformPreHeyting J).le (A.existsQuantStrong f α) β ↔
      (hstrong.piUniformPreHeyting I).le α (β ∘ f) := by
  simp only [piUniformPreHeyting_le_iff]
  constructor
  · intro h
    let s := A.iInf fun j : J ↦ A.himp (A.existsQuantStrong f α j) (β j)
    let M : LambdaTerm ℕ := .abs 0 (.app (.var 1) (.abs 2 (.app (.var 2) (.var 0))))
    have hM : M.eval A.toArrowStructure (fun _ ↦ s) ∈ A.sep :=
      LambdaTerm.eval_mem_sep A hstrong fun _ _ ↦ h
    have hMeq : M.eval A.toArrowStructure (fun _ ↦ s) =
        A.lam fun x ↦ A.app s (A.lam fun y ↦ A.app y x) := by
      simp only [M, LambdaTerm.eval_abs, LambdaTerm.eval_app, LambdaTerm.eval_var]; rfl
    rw [hMeq] at hM
    refine A.mem_sep_of_le hM (A.le_iInf fun i ↦ A.le_trans (A.lam_le _ (α i))
      (A.himp_mono_right (A.le_trans (A.app_mono (A.iInf_le _ (f i)) ?_)
        (A.app_himp_le (A.existsQuantStrong f α (f i)) (β (f i))))))
    rw [A.toArrowStructure.existsQuantStrong_def]
    refine A.le_iInf fun c ↦ A.le_trans
      (A.lam_le _ (A.iInf fun i' : { i' : I // f i' = f i } ↦ A.himp (α i'.1) c))
      (A.himp_mono_right (A.le_trans (A.app_mono (A.iInf_le _ ⟨i, rfl⟩) (A.le_refl _))
        (A.app_himp_le (α i) c)))
  · intro h
    let r := A.iInf fun i : I ↦ A.himp (α i) (β (f i))
    let M : LambdaTerm ℕ := .abs 0 (.app (.var 0) (.var 1))
    have hM : M.eval A.toArrowStructure (fun _ ↦ r) ∈ A.sep :=
      LambdaTerm.eval_mem_sep A hstrong fun _ _ ↦ h
    have hMeq : M.eval A.toArrowStructure (fun _ ↦ r) = A.lam fun x ↦ A.app x r := by
      simp only [M, LambdaTerm.eval_abs, LambdaTerm.eval_app, LambdaTerm.eval_var]; rfl
    rw [hMeq] at hM
    refine A.mem_sep_of_le (hstrong.app_mem hstrong.eComb_mem hM) (A.le_iInf fun j ↦ ?_)
    refine A.toArrowStructure.eComb_app_le_himp
      (A.le_trans (A.app_lam_le _ (A.existsQuantStrong f α j)) ?_)
    have hr : A.le r (A.iInf fun i : { i : I // f i = j } ↦ A.himp (α i.1) (β j)) :=
      A.le_iInf fun i ↦ A.le_trans (A.iInf_le _ i.1) (by rw [i.2])
    have hex : A.le (A.existsQuantStrong f α j)
        (A.himp (A.iInf fun i : { i : I // f i = j } ↦ A.himp (α i.1) (β j)) (β j)) := by
      rw [A.toArrowStructure.existsQuantStrong_def]; exact A.iInf_le _ (β j)
    exact A.le_trans (A.app_mono hex hr) (A.app_himp_le _ (β j))

/-- Universal Beck–Chevalley equality for `forallQuantStrong` on pullback squares in `Type w`. -/
theorem ArrowStructure.beckChevalleyForallStrong (A : ArrowStructure.{u}) {W X Y Z : Type w}
    {f₁ : W → X} {f₂ : W → Y} {g₁ : X → Z} {g₂ : Y → Z}
    (hpb : IsTypePullback f₁ f₂ g₁ g₂) (α : Y → A.carrier) :
    (fun x ↦ A.forallQuantStrong g₂ α (g₁ x)) = A.forallQuantStrong f₁ (α ∘ f₂) := by
  funext x
  simp only [ArrowStructure.forallQuantStrong]
  have hpb' := (isTypePullback_iff f₁ f₂ g₁ g₂).mp hpb
  refine A.le_antisymm (A.le_iInf fun w ↦ ?_) (A.le_iInf fun y ↦ ?_)
  · exact A.iInf_le _ (⟨f₂ w.1, (congr_fun hpb'.1 w.1).symm.trans (congrArg g₁ w.2)⟩ :
      { y : Y // g₂ y = g₁ x })
  · obtain ⟨w, ⟨hw₁, hw₂⟩, _⟩ := hpb'.2 x y.1 y.2.symm
    simpa [hw₂] using A.iInf_le (fun w' : { w' : W // f₁ w' = x } ↦ α (f₂ w'.1)) ⟨w, hw₁⟩

/-- The strong arrow tripos associated to a strong arrow algebra (`{strongarrowtripos}`). -/
@[expose] def ArrowAlgebra.IsStrong.arrowTripos {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong) :
    SetTripos.{u, u} where
  obj I := hstrong.piUniformPreHeyting I
  reindex {I J} f :=
    { toFun := fun α ↦ α ∘ f
      monotone' _ _ h := (hstrong.piUniformPreHeyting_le_iff I).mpr
        (A.mem_sep_of_le ((hstrong.piUniformPreHeyting_le_iff J).mp h)
          (A.le_iInf fun i ↦ A.iInf_le _ (f i)))
      map_top' := PreorderedSet.equiv_refl _ _
      map_bot' := PreorderedSet.equiv_refl _ _
      map_inf' _ _ := PreorderedSet.equiv_refl _ _
      map_sup' _ _ := PreorderedSet.equiv_refl _ _
      map_himp' _ _ := PreorderedSet.equiv_refl _ _ }
  reindex_id _ α := PreorderedSet.equiv_refl _ α
  reindex_comp _ _ _ := PreorderedSet.equiv_refl _ _
  existsQuant f := A.existsQuantStrong f
  exists_adj f := hstrong.existsQuantStrong_adj f
  forallQuant f := A.forallQuantStrong f
  forall_adj f := hstrong.forallQuantStrong_adj f
  beckChevalleyForall {W X Y Z} {f₁ f₂ g₁ g₂} hpb α := by
    have heq := A.toArrowStructure.beckChevalleyForallStrong hpb α
    change (hstrong.piUniformPreHeyting X).equiv
      (fun x ↦ A.forallQuantStrong g₂ α (g₁ x)) (A.forallQuantStrong f₁ (α ∘ f₂))
    rw [heq]; exact PreorderedSet.equiv_refl _ _
  genericObj := A.carrier
  genericElem := id
  generic_spec _ φ := ⟨φ, PreorderedSet.equiv_refl _ _⟩

section StrongArrowTriposAPI
variable {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)

/-- Fiber preHeyting algebra of `hstrong.arrowTripos` over `I`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.arrowTripos_obj (I : Type u) :
    hstrong.arrowTripos.obj I = hstrong.piUniformPreHeyting I := rfl

/-- Reindexing in `hstrong.arrowTripos` is precomposition `α ∘ f`. -/
@[grind =] theorem ArrowAlgebra.IsStrong.arrowTripos_reindex {I J : Type u} (f : I → J)
    (α : J → A.carrier) : hstrong.arrowTripos.reindex f α = α ∘ f := rfl

/-- Universal quantifier of `hstrong.arrowTripos` is `A.forallQuantStrong f α`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.arrowTripos_forallQuant {I J : Type u} (f : I → J)
    (α : I → A.carrier) :
    hstrong.arrowTripos.forallQuant f α = A.forallQuantStrong f α := rfl

/-- Existential quantifier of `hstrong.arrowTripos` is `A.existsQuantStrong f α`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.arrowTripos_existsQuant {I J : Type u} (f : I → J)
    (α : I → A.carrier) :
    hstrong.arrowTripos.existsQuant f α = A.existsQuantStrong f α := rfl

/-- Generic object of `hstrong.arrowTripos` is `A.carrier`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.arrowTripos_genericObj :
    hstrong.arrowTripos.genericObj = A.carrier := rfl

/-- Generic element of `hstrong.arrowTripos` is `id`. -/
@[simp, grind =] theorem ArrowAlgebra.IsStrong.arrowTripos_genericElem :
    hstrong.arrowTripos.genericElem = id := rfl

end StrongArrowTriposAPI

/-- Join-based existential quantifier `∃_f^+ α j := ⨆ {i // f i = j}, α i` in `A`. -/
def ArrowAlgebra.existsQuantJoin (A : ArrowAlgebra.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) (j : J) : A.carrier :=
  A.iSup fun i : { i : I // f i = j } ↦ α i.1

/-- Definitional characterization of `ArrowAlgebra.existsQuantJoin`. -/
theorem ArrowAlgebra.existsQuantJoin_def (A : ArrowAlgebra.{u}) {I J : Type w} (f : I → J)
    (α : I → A.carrier) :
    A.existsQuantJoin f α = fun j ↦ A.iSup fun i : { i : I // f i = j } ↦ α i.1 := by rfl

private theorem himp_iSup_eq_iInf (A : ArrowStructure.{u}) (hc : A.IsCompatibleWithJoins)
    {ι : Sort*} (g : ι → A.carrier) (b : A.carrier) :
    A.himp (A.iSup g) b = A.iInf fun i ↦ A.himp (g i) b := by
  rw [A.iSup_eq_sSup, (ArrowStructure.isCompatibleWithJoins_iff A).mp hc b (Set.range g),
    A.iInf_eq_sInf]
  congr 1; ext x; simp

/-- Under join compatibility, `existsQuantJoin f` is left adjoint to reindexing in
`A.piUniformPreorderedSet` for any (not necessarily strong) arrow algebra (`{CompExt}`). -/
theorem ArrowAlgebra.existsQuantJoin_adj_preorderedSet (A : ArrowAlgebra.{u}) {I J : Type w}
    (hc : A.toArrowStructure.IsCompatibleWithJoins) (f : I → J) (α : I → A.carrier)
    (β : J → A.carrier) :
    (A.piUniformPreorderedSet J).le (A.existsQuantJoin f α) β ↔
      (A.piUniformPreorderedSet I).le α (β ∘ f) := by
  simp only [piUniformPreorderedSet_le_iff]
  have himg : (fun j : J ↦ A.himp (A.existsQuantJoin f α j) (β j)) =
      fun j : J ↦ A.iInf fun i : { i : I // f i = j } ↦ A.himp (α i.1) (β j) := by
    funext j
    exact himp_iSup_eq_iInf A.toArrowStructure hc (fun i : { i : I // f i = j } ↦ α i.1) (β j)
  have heq : (A.iInf fun j : J ↦ A.himp (A.existsQuantJoin f α j) (β j)) =
      (A.iInf fun i : I ↦ A.himp (α i) (β (f i))) := by
    rw [himg]
    refine A.le_antisymm (A.le_iInf fun i ↦ ?_) (A.le_iInf fun j ↦ A.le_iInf fun i ↦ ?_)
    · exact A.le_trans (A.iInf_le _ (f i)) (A.iInf_le _ (⟨i, rfl⟩ : { i' : I // f i' = f i }))
    · exact A.le_trans (A.iInf_le _ i.1) (by rw [i.2])
  rw [heq]; rfl

/-- Under join compatibility in a strong arrow algebra, `existsQuantJoin f α` is logically
equivalent to `existsQuantStrong f α` (`{CompExt}`). -/
theorem ArrowAlgebra.IsStrong.existsQuantJoin_equiv_existsQuantStrong {A : ArrowAlgebra.{u}}
    (hstrong : A.IsStrong) {I J : Type w} (hc : A.toArrowStructure.IsCompatibleWithJoins)
    (f : I → J) (α : I → A.carrier) :
    (hstrong.piUniformPreHeyting J).equiv (A.existsQuantJoin f α) (A.existsQuantStrong f α) :=
  (hstrong.piUniformPreHeyting J).equiv_iff.mpr
    ⟨(A.existsQuantJoin_adj_preorderedSet hc f α (A.existsQuantStrong f α)).mpr
        ((hstrong.existsQuantStrong_adj f α (A.existsQuantStrong f α)).mp
          ((hstrong.piUniformPreHeyting J).le_refl _)),
     (hstrong.existsQuantStrong_adj f α (A.existsQuantJoin f α)).mpr
        ((A.existsQuantJoin_adj_preorderedSet hc f α (A.existsQuantJoin f α)).mp
          ((A.piUniformPreorderedSet J).le_refl _))⟩

end StrongArrowTripos

/-! ### Functional Elements (`{functional}`–`{partialcanberemoved}`) -/

section FunctionalElements

/-- Functional elements `A_fun`: elements `a` equal to `⨅ { b → c | a ≤ b → c }`
(`{functional}`). -/
def ArrowStructure.IsFunctional (A : ArrowStructure.{u}) (a : A.carrier) : Prop :=
  a = A.sInf { x : A.carrier | ∃ b c : A.carrier, x = A.himp b c ∧ A.le a (A.himp b c) }

/-- Definitional characterization of `ArrowStructure.IsFunctional`. -/
theorem ArrowStructure.isFunctional_def (A : ArrowStructure.{u}) (a : A.carrier) :
    A.IsFunctional a =
      (a = A.sInf { x : A.carrier | ∃ b c : A.carrier, x = A.himp b c ∧ A.le a (A.himp b c) }) :=
  by rfl

/-- Characterization of `ArrowStructure.IsFunctional`. -/
@[simp, grind =] theorem ArrowStructure.isFunctional_iff (A : ArrowStructure.{u}) (a : A.carrier) :
    A.IsFunctional a ↔
      a = A.sInf { x : A.carrier | ∃ b c : A.carrier, x = A.himp b c ∧ A.le a (A.himp b c) } :=
  by rfl

/-- Every implication `a → b` is functional (`{propertiesofregularelements}`). -/
theorem ArrowStructure.isFunctional_himp (A : ArrowStructure.{u}) (a b : A.carrier) :
    A.IsFunctional (A.himp a b) := by
  rw [A.isFunctional_iff]
  exact A.le_antisymm (A.le_sInf fun _ ⟨_, _, h1, h2⟩ ↦ h1 ▸ h2)
    (A.sInf_le ⟨a, b, rfl, A.le_refl _⟩)

/-- Functional elements are closed under arbitrary infima (`{propertiesofregularelements}`). -/
theorem ArrowStructure.isFunctional_sInf (A : ArrowStructure.{u}) (B : Set A.carrier)
    (hB : ∀ b ∈ B, A.IsFunctional b) : A.IsFunctional (A.sInf B) := by
  rw [A.isFunctional_iff]
  refine A.le_antisymm (A.le_sInf fun _ ⟨_, _, _, h⟩ ↦ by subst_vars; exact h)
    (A.le_sInf fun b hb ↦ ?_)
  conv_rhs => rw [(A.isFunctional_iff b).mp (hB b hb)]
  exact A.sInf_le_sInf fun _ ⟨c, d, h1, h2⟩ ↦ ⟨c, d, h1, A.le_trans (A.sInf_le hb) h2⟩

/-- Functional elements are closed under indexed infima. -/
theorem ArrowStructure.isFunctional_iInf (A : ArrowStructure.{u}) {ι : Sort*}
    (f : ι → A.carrier) (hf : ∀ i, A.IsFunctional (f i)) : A.IsFunctional (A.iInf f) := by
  rw [A.iInf_eq_sInf]; exact A.isFunctional_sInf (Set.range f) (Set.forall_mem_range.mpr hf)

/-- Functional elements are closed under binary meets `A.inf`. -/
theorem ArrowStructure.isFunctional_inf (A : ArrowStructure.{u}) {a b : A.carrier}
    (ha : A.IsFunctional a) (hb : A.IsFunctional b) : A.IsFunctional (A.inf a b) := by
  rw [← A.sInf_pair]
  exact A.isFunctional_sInf {a, b} fun x hx ↦ by rcases hx with rfl | rfl <;> assumption

/-- `A.top` is functional. -/
theorem ArrowStructure.isFunctional_top (A : ArrowStructure.{u}) : A.IsFunctional A.top := by
  rw [← A.sInf_empty]
  exact A.isFunctional_sInf ∅ fun _ hx ↦ False.elim (Set.notMem_empty _ hx)

/-- `A.part a = ⊤ → a` is functional for every `a`. -/
theorem ArrowStructure.isFunctional_part (A : ArrowStructure.{u}) (a : A.carrier) :
    A.IsFunctional (A.part a) := by
  rw [A.part_def]; exact A.isFunctional_himp A.top a

/-- Combinator `kComb` is functional (`{propertiesofregularelements}`). -/
theorem ArrowStructure.isFunctional_kComb (A : ArrowStructure.{u}) : A.IsFunctional A.kComb := by
  rw [A.kComb_def]
  exact A.isFunctional_iInf _ fun a ↦ A.isFunctional_iInf _ fun b ↦ A.isFunctional_himp a _

/-- Combinator `sComb` is functional (`{propertiesofregularelements}`). -/
theorem ArrowStructure.isFunctional_sComb (A : ArrowStructure.{u}) : A.IsFunctional A.sComb := by
  rw [A.sComb_def]
  exact A.isFunctional_iInf _ fun _ ↦ A.isFunctional_iInf _ fun _ ↦
    A.isFunctional_iInf _ fun _ ↦ A.isFunctional_himp _ _

/-- Combinator `aComb` is functional (`{propertiesofregularelements}`). -/
theorem ArrowStructure.isFunctional_aComb (A : ArrowStructure.{u}) : A.IsFunctional A.aComb := by
  rw [A.aComb_def]
  exact A.isFunctional_iInf _ fun _ ↦ A.isFunctional_iInf _ fun _ ↦ A.isFunctional_himp _ _

/-- When `b` is functional, `(a → b) · a ≤ b`. -/
theorem ArrowStructure.app_himp_le_of_isFunctional (A : ArrowStructure.{u}) (a : A.carrier)
    {b : A.carrier} (hb : A.IsFunctional b) : A.le (A.app (A.himp a b) a) b := by
  conv_rhs => rw [(A.isFunctional_iff b).mp hb]
  refine A.le_sInf ?_
  rintro _ ⟨c, d, rfl, h⟩
  exact A.le_trans (A.app_mono (A.himp_mono_right h) (A.le_refl a)) (A.app_himp_himp_le a c d)

/-- Under `v5`'s `appSet a b = { x | a ≤ b → x }`, `A.app a b` need not be functional even in a
finite strong arrow algebra with a proper nontrivial separator. -/
theorem exists_arrowAlgebra_not_isFunctional_app :
    ∃ (A : ArrowAlgebra.{0}) (a b : A.carrier),
      A.IsStrong ∧ Nontrivial A.carrier ∧ (∃ x, x ∉ A.sep) ∧ ¬ A.IsFunctional (A.app a b) := by
  let hfn : Diamond4 → Diamond4 → Diamond4 := fun x y ↦ match x with
    | .top => match y with | .top => .top | _ => .left
    | _ => .top
  let S : ArrowStructure.{0} :=
    { carrier := Diamond4
      completeLattice := inferInstance
      himp := hfn
      himp_anti_left' := by intro a a' b h; cases a <;> cases a' <;> cases b <;> revert h <;> decide
      himp_mono_right' := by
        intro a b b' h; cases a <;> cases b <;> cases b' <;> revert h <;> decide }
  have hle_iff : ∀ x y : Diamond4, S.le x y ↔ x ≤ y := fun x y ↦ iff_of_eq (S.le_def x y)
  have htop_eq : S.top = .top := S.top_def
  have hu : S.unrestrictedAComb = .top := by
    refine S.le_antisymm (htop_eq ▸ S.le_top _) ?_
    rw [S.unrestrictedAComb_def]
    refine S.le_iInf fun a ↦ S.le_iInf fun B ↦ (hle_iff _ _).mpr ?_
    cases a
    case bot | left | right =>
      change hfn (S.sInf ((S.himp _) '' B)) .top ≥ .top
      cases S.sInf ((S.himp _) '' B) <;> decide
    case top =>
      by_cases hB : ∀ b ∈ B, b = .top
      · have hsB : S.sInf B = .top := S.le_antisymm (htop_eq ▸ S.le_top _)
          (S.le_sInf fun b hb ↦ (hle_iff _ _).mpr (by rw [hB b hb]))
        change (Diamond4.top : Diamond4) ≤ hfn (S.sInf ((S.himp .top) '' B)) (hfn .top (S.sInf B))
        rw [hsB]; cases S.sInf ((S.himp .top) '' B) <;> decide
      · push Not at hB
        rcases hB with ⟨b, hb, hbne⟩
        have hb1 : hfn .top b = .left := by cases b <;> simp_all [hfn]
        have hlhs : S.sInf ((S.himp .top) '' B) ≤ .left :=
          (hle_iff _ _).mp (S.le_trans (S.sInf_le ⟨b, hb, rfl⟩)
            ((hle_iff _ _).mpr (by change hfn .top b ≤ .left; rw [hb1])))
        change (Diamond4.top : Diamond4) ≤ hfn (S.sInf ((S.himp .top) '' B)) (hfn .top (S.sInf B))
        cases hx : S.sInf ((S.himp .top) '' B) <;> cases S.sInf B <;> simp_all [hfn]
  have hsep : S.IsSeparator ({.top} : Set Diamond4) := by
    refine (S.isSeparator_iff).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hle
      rw [(show a = .top from ha), hle_iff] at hle
      change b = .top; cases b <;> revert hle <;> decide
    · intro a b hab ha
      have hab' : hfn .top b = .top := (show a = .top from ha) ▸ hab
      change b = .top; cases b <;> simp_all [hfn]
    · refine S.le_antisymm (htop_eq ▸ S.le_top _) ?_
      rw [S.kComb_def]
      refine S.le_iInf fun a ↦ S.le_iInf fun b ↦ (hle_iff _ _).mpr ?_
      cases a <;> cases b <;> decide
    · refine S.le_antisymm (htop_eq ▸ S.le_top _) ?_
      rw [S.sComb_def]
      refine S.le_iInf fun a ↦ S.le_iInf fun b ↦ S.le_iInf fun c ↦ (hle_iff _ _).mpr ?_
      cases a <;> cases b <;> cases c <;> decide
    · exact S.le_antisymm (htop_eq ▸ S.le_top _)
        (S.le_trans ((hle_iff _ _).mpr (by rw [hu])) S.unrestrictedAComb_le_aComb)
  let A : ArrowAlgebra.{0} := ⟨S, {.top}, hsep⟩
  refine ⟨A, .bot, .bot, (A.isStrong_iff).mpr hu, inferInstance, ⟨.bot, nofun⟩, fun hfun ↦ ?_⟩
  have happ : A.app .bot .bot = .bot := by
    refine A.le_antisymm ?_ ((hle_iff .bot (A.app .bot .bot)).mpr bot_le)
    rw [A.toArrowStructure.app_def]
    exact A.sInf_le ((A.toArrowStructure.mem_appSet_iff).mpr
      ((hle_iff (.bot : Diamond4) (A.himp .bot .bot)).mpr bot_le))
  rw [happ, A.toArrowStructure.isFunctional_iff] at hfun
  have hle : A.le .left (A.sInf { x | ∃ b c, x = A.himp b c ∧ A.le .bot (A.himp b c) }) := by
    refine A.le_sInf ?_; rintro _ ⟨b, c, rfl, _⟩
    exact (hle_iff _ _).mpr (by change Diamond4.left ≤ hfn b c; cases b <;> cases c <;> decide)
  have hbot : (Diamond4.left : Diamond4) ≤ .bot :=
    (hle_iff _ _).mp (by rw [← hfun] at hle; exact hle)
  exact absurd hbot (by decide)

/-- Substructure of functional elements `A_fun` of `A` (`{anotherarrowstructure}`). -/
@[expose] def ArrowStructure.functionalSub (A : ArrowStructure.{u}) : ArrowStructure.{u} where
  carrier := { a : A.carrier // A.IsFunctional a }
  completeLattice :=
    { le x y := A.le x.1 y.1
      lt x y := A.le x.1 y.1 ∧ ¬ A.le y.1 x.1
      le_refl x := A.le_refl x.1
      le_trans _ _ _ h1 h2 := A.le_trans h1 h2
      le_antisymm _ _ h1 h2 := Subtype.ext (A.le_antisymm h1 h2)
      lt_iff_le_not_ge _ _ := Iff.rfl
      inf x y := ⟨A.inf x.1 y.1, A.isFunctional_inf x.2 y.2⟩
      inf_le_left x y := A.inf_le_left x.1 y.1
      inf_le_right x y := A.inf_le_right x.1 y.1
      le_inf _ _ _ h1 h2 := A.le_inf h1 h2
      top := ⟨A.top, A.isFunctional_top⟩
      le_top x := A.le_top x.1
      sInf S := ⟨A.sInf (Subtype.val '' S), A.isFunctional_sInf _
        (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
      isGLB_sInf S := ⟨fun _ hx ↦ A.sInf_le ⟨_, hx, rfl⟩,
        fun _ hl ↦ A.le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact hl hy)⟩
      sSup S := ⟨A.sInf (Subtype.val '' { u : { a : A.carrier // A.IsFunctional a } |
        ∀ x ∈ S, A.le x.1 u.1 }), A.isFunctional_sInf _ (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
      isLUB_sSup S := ⟨fun _ hx ↦ A.le_sInf (by rintro _ ⟨u, hu, rfl⟩; exact hu _ hx),
        fun u hu ↦ A.sInf_le ⟨u, hu, rfl⟩⟩
      sup x y := ⟨A.sInf (Subtype.val '' { u : { a : A.carrier // A.IsFunctional a } |
        A.le x.1 u.1 ∧ A.le y.1 u.1 }), A.isFunctional_sInf _ (by rintro _ ⟨u, _, rfl⟩; exact u.2)⟩
      le_sup_left x y := A.le_sInf (by rintro _ ⟨u, hu, rfl⟩; exact hu.1)
      le_sup_right x y := A.le_sInf (by rintro _ ⟨u, hu, rfl⟩; exact hu.2)
      sup_le _ _ u h1 h2 := A.sInf_le ⟨u, ⟨h1, h2⟩, rfl⟩
      bot := ⟨A.sInf (Subtype.val '' (Set.univ : Set { a : A.carrier // A.IsFunctional a })),
        A.isFunctional_sInf _ (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
      bot_le x := A.sInf_le ⟨x, Set.mem_univ x, rfl⟩ }
  himp x y := ⟨A.himp x.1 y.1, A.isFunctional_himp x.1 y.1⟩
  himp_anti_left' {_ _ _} h := A.himp_anti_left h
  himp_mono_right' {_ _ _} h := A.himp_mono_right h

section FunctionalSubAPI
variable (A : ArrowStructure.{u})

/-- Carrier of `A.functionalSub` is `{ a : A.carrier // A.IsFunctional a }`. -/
@[simp] theorem ArrowStructure.functionalSub_carrier :
    A.functionalSub.carrier = { a : A.carrier // A.IsFunctional a } := rfl

/-- Ordering on `A.functionalSub` reduces to `A.le` on underlying elements. -/
@[simp] theorem ArrowStructure.functionalSub_le_iff {x y : A.functionalSub.carrier} :
    A.functionalSub.le x y ↔ A.le x.1 y.1 :=
  iff_of_eq (A.functionalSub.le_def x y)

/-- Underlying element of `(A.functionalSub.himp x y)` is `A.himp x.1 y.1`. -/
@[simp] theorem ArrowStructure.functionalSub_himp_coe (x y : A.functionalSub.carrier) :
    (A.functionalSub.himp x y).1 = A.himp x.1 y.1 := rfl

/-- Underlying element of `(A.functionalSub.sInf S)` is `A.sInf (Subtype.val '' S)`. -/
@[simp] theorem ArrowStructure.functionalSub_sInf_coe (S : Set A.functionalSub.carrier) :
    (A.functionalSub.sInf S).1 = A.sInf (Subtype.val '' S) :=
  congrArg Subtype.val (A.functionalSub.sInf_def S)

/-- Underlying element of `(A.functionalSub.iInf f)` is `A.iInf (fun i ↦ (f i).1)`. -/
@[simp] theorem ArrowStructure.functionalSub_iInf_coe {ι : Sort*}
    (f : ι → A.functionalSub.carrier) :
    (A.functionalSub.iInf f).1 = A.iInf (fun i ↦ (f i).1) := by
  rw [A.functionalSub.iInf_eq_sInf, A.functionalSub_sInf_coe, A.iInf_eq_sInf]
  congr 1; ext a
  exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩,
    by rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩⟩

/-- Underlying element of `A.functionalSub.top` is `A.top`. -/
@[simp] theorem ArrowStructure.functionalSub_top_coe : A.functionalSub.top.1 = A.top :=
  congrArg Subtype.val A.functionalSub.top_def

end FunctionalSubAPI

/-- `S_fun = S ∩ A_fun` is a separator on `A.toArrowStructure.functionalSub`
(`{anotherarrowstructure}`). -/
theorem ArrowAlgebra.isSeparator_functionalSub (A : ArrowAlgebra.{u}) :
    A.toArrowStructure.functionalSub.IsSeparator
      { x : A.toArrowStructure.functionalSub.carrier | x.1 ∈ A.sep } := by
  refine (ArrowStructure.isSeparator_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hle
    exact A.mem_sep_of_le hx ((A.toArrowStructure.functionalSub_le_iff).mp hle)
  · intro x y hxy hx
    exact A.mp_mem hxy hx
  · change (A.toArrowStructure.functionalSub.kComb).1 ∈ A.sep
    rw [ArrowStructure.kComb_def]
    simp_rw [ArrowStructure.functionalSub_iInf_coe, ArrowStructure.functionalSub_himp_coe]
    exact A.mem_sep_of_le A.kComb_mem (A.le_iInf fun x ↦ A.le_iInf fun y ↦ A.kComb_le x.1 y.1)
  · change (A.toArrowStructure.functionalSub.sComb).1 ∈ A.sep
    rw [ArrowStructure.sComb_def]
    simp_rw [ArrowStructure.functionalSub_iInf_coe, ArrowStructure.functionalSub_himp_coe]
    exact A.mem_sep_of_le A.sComb_mem
      (A.le_iInf fun x ↦ A.le_iInf fun y ↦ A.le_iInf fun z ↦ A.sComb_le x.1 y.1 z.1)
  · change (A.toArrowStructure.functionalSub.aComb).1 ∈ A.sep
    rw [ArrowStructure.aComb_def]
    simp_rw [ArrowStructure.functionalSub_iInf_coe, ArrowStructure.functionalSub_himp_coe]
    refine A.mem_sep_of_le A.aComb_mem (A.le_iInf fun x ↦ A.le_iInf fun ⟨B, hB⟩ ↦ ?_)
    let B' : Set A.carrier := Subtype.val '' B
    have hB' : ∀ b ∈ B', ∃ y z : A.carrier, A.himp y z = b := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨y, z, hyz⟩ := hB b hb
      exact ⟨y.1, z.1, congrArg Subtype.val hyz⟩
    have hs1 : (A.toArrowStructure.functionalSub.sInf
        ((A.toArrowStructure.functionalSub.himp x) '' B)).1 = A.sInf ((A.himp x.1) '' B') := by
      rw [ArrowStructure.functionalSub_sInf_coe]
      congr 1; ext w
      exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩⟩
    have hs2 : (A.toArrowStructure.functionalSub.sInf B).1 = A.sInf B' :=
      ArrowStructure.functionalSub_sInf_coe A.toArrowStructure B
    change A.le A.aComb (A.himp _ (A.himp x.1 _))
    rw [hs1, hs2]
    exact A.aComb_le x.1 B' hB'

/-- Functional subalgebra `(A_fun, ≤, →, S_fun)` of `A` (`{anotherarrowstructure}`). -/
@[expose] def ArrowAlgebra.functionalSub (A : ArrowAlgebra.{u}) : ArrowAlgebra.{u} where
  toArrowStructure := A.toArrowStructure.functionalSub
  sep := { x | x.1 ∈ A.sep }
  isSeparator' := A.isSeparator_functionalSub

/-- Carrier of `A.functionalSub` is `{ a : A.carrier // A.IsFunctional a }`. -/
@[simp, grind =] theorem ArrowAlgebra.functionalSub_carrier (A : ArrowAlgebra.{u}) :
    A.functionalSub.carrier = { a : A.carrier // A.IsFunctional a } := rfl

/-- Separator of `A.functionalSub` is `{ x | x.1 ∈ A.sep }`. -/
@[grind =] theorem ArrowAlgebra.functionalSub_sep (A : ArrowAlgebra.{u}) :
    A.functionalSub.sep = { x : A.functionalSub.carrier | x.1 ∈ A.sep } := rfl

/-- Membership in `A.functionalSub.sep` reduces to `x.1 ∈ A.sep`. -/
@[simp, grind =] theorem ArrowAlgebra.mem_functionalSub_sep_iff (A : ArrowAlgebra.{u})
    {x : A.functionalSub.carrier} : x ∈ A.functionalSub.sep ↔ x.1 ∈ A.sep := Iff.rfl

/-- Underlying element of `A.functionalSub.himp x y` is `A.himp x.1 y.1`. -/
@[simp] theorem ArrowAlgebra.functionalSub_himp_coe (A : ArrowAlgebra.{u})
    (x y : A.functionalSub.carrier) : (A.functionalSub.himp x y).1 = A.himp x.1 y.1 := rfl

/-- Underlying element of `A.functionalSub.sInf S` is `A.sInf (Subtype.val '' S)`. -/
@[simp] theorem ArrowAlgebra.functionalSub_sInf_coe (A : ArrowAlgebra.{u})
    (S : Set A.functionalSub.carrier) :
    (A.functionalSub.sInf S).1 = A.sInf (Subtype.val '' S) :=
  A.toArrowStructure.functionalSub_sInf_coe S

/-- Underlying element of `A.functionalSub.iInf f` is `A.iInf (fun i ↦ (f i).1)`. -/
@[simp] theorem ArrowAlgebra.functionalSub_iInf_coe (A : ArrowAlgebra.{u}) {ι : Sort*}
    (f : ι → A.functionalSub.carrier) :
    (A.functionalSub.iInf f).1 = A.iInf (fun i ↦ (f i).1) :=
  A.toArrowStructure.functionalSub_iInf_coe f

/-- Underlying element of `A.functionalSub.top` is `A.top`. -/
@[simp] theorem ArrowAlgebra.functionalSub_top_coe (A : ArrowAlgebra.{u}) :
    A.functionalSub.top.1 = A.top :=
  A.toArrowStructure.functionalSub_top_coe

/-- Unrestricted `a'` inequality for subsets `B` of functional elements
(`{combaforregularelements}`). -/
theorem ArrowStructure.aComb_le_unrestricted_of_isFunctional (A : ArrowStructure.{u})
    (a : A.carrier) (B : Set A.carrier) (hB : ∀ b ∈ B, A.IsFunctional b) :
    A.le A.aComb (A.himp (A.sInf ((A.himp a) '' B)) (A.himp a (A.sInf B))) := by
  let C : Set A.carrier :=
    { c : A.carrier | ∃ b ∈ B, ∃ y z : A.carrier, c = A.himp y z ∧ A.le b (A.himp y z) }
  have hC : ∀ c ∈ C, ∃ y z : A.carrier, A.himp y z = c := by
    rintro c ⟨_, _, y, z, rfl, _⟩; exact ⟨y, z, rfl⟩
  have hCsInf : A.sInf C = A.sInf B := by
    refine A.le_antisymm (A.le_sInf fun b hb ↦ ?_) (A.le_sInf fun c hc ↦ ?_)
    · conv_rhs => rw [(A.isFunctional_iff b).mp (hB b hb)]
      exact A.sInf_le_sInf fun _ ⟨y, z, h1, h2⟩ ↦ ⟨b, hb, y, z, h1, h2⟩
    · rcases hc with ⟨_, hb, _, _, rfl, hle⟩
      exact A.le_trans (A.sInf_le hb) hle
  have himg : A.le (A.sInf ((A.himp a) '' B)) (A.sInf ((A.himp a) '' C)) := by
    refine A.le_sInf ?_
    rintro _ ⟨c, ⟨b, hb, y, z, rfl, hle⟩, rfl⟩
    exact A.le_trans (A.sInf_le ⟨b, hb, rfl⟩) (A.himp_mono_right hle)
  have ha := A.aComb_le a C hC
  rw [hCsInf] at ha
  exact A.le_trans ha (A.himp_anti_left himg)

/-- For every arrow algebra `A`, its functional subalgebra `A.functionalSub` is strong
(`{combaforregularelements}`). -/
theorem ArrowAlgebra.functionalSub_isStrong (A : ArrowAlgebra.{u}) :
    A.functionalSub.IsStrong := by
  rw [ArrowAlgebra.isStrong_iff, ArrowAlgebra.mem_functionalSub_sep_iff]
  change (A.toArrowStructure.functionalSub.unrestrictedAComb).1 ∈ A.sep
  rw [ArrowStructure.unrestrictedAComb_def]
  simp_rw [ArrowStructure.functionalSub_iInf_coe, ArrowStructure.functionalSub_himp_coe]
  refine A.mem_sep_of_le A.aComb_mem (A.le_iInf fun a ↦ A.le_iInf fun B ↦ ?_)
  let B' : Set A.carrier := Subtype.val '' B
  have hB' : ∀ b ∈ B', A.IsFunctional b := by rintro _ ⟨b, _, rfl⟩; exact b.2
  have hs1 : (A.toArrowStructure.functionalSub.sInf
      ((A.toArrowStructure.functionalSub.himp a) '' B)).1 = A.sInf ((A.himp a.1) '' B') := by
    rw [ArrowStructure.functionalSub_sInf_coe]
    congr 1; ext w
    exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩⟩
  have hs2 : (A.toArrowStructure.functionalSub.sInf B).1 = A.sInf B' :=
    ArrowStructure.functionalSub_sInf_coe A.toArrowStructure B
  change A.le A.aComb (A.himp _ (A.himp a.1 _))
  rw [hs1, hs2]
  exact A.toArrowStructure.aComb_le_unrestricted_of_isFunctional a.1 B' hB'

private def funPart (A : ArrowAlgebra.{u}) (a : A.carrier) : A.functionalSub.carrier :=
  ⟨A.part a, A.isFunctional_part a⟩

private def piFunPart (A : ArrowAlgebra.{u}) (I : Type w) (φ : I → A.carrier) (i : I) :
    A.functionalSub.carrier := funPart A (φ i)

private def piFunVal (A : ArrowAlgebra.{u}) (I : Type w) (φ : I → A.functionalSub.carrier)
    (i : I) : A.carrier := (φ i).1

/-- Preorder equivalence between `(A, ⊢)` and `(A_fun, ⊢)` (`{partialcanberemoved}`). -/
def ArrowAlgebra.preOrderedSetEquivFunctionalSub (A : ArrowAlgebra.{u}) :
    PreorderEquiv A.preOrderedSet A.functionalSub.preOrderedSet where
  toHom :=
    { toFun := funPart A
      monotone' := fun (a b : A.carrier) hab ↦ by
        refine (A.functionalSub.preOrderedSet_le_iff).mpr ((A.functionalSub.vdash_iff _ _).mpr ?_)
        rw [A.mem_functionalSub_sep_iff, A.functionalSub_himp_coe]
        have ha := (A.preOrderedSet_le_iff).mpr ((A.vdash_iff _ _).mpr (A.part_himp_mem a))
        have hb := (A.preOrderedSet_le_iff).mpr ((A.vdash_iff _ _).mpr (A.himp_part_mem b))
        exact (A.vdash_iff _ _).mp ((A.preOrderedSet_le_iff).mp
          (A.preOrderedSet.le_trans ha (A.preOrderedSet.le_trans hab hb))) }
  invHom :=
    { toFun := fun x ↦ x.1
      monotone' := fun (x y : A.functionalSub.carrier) h ↦ (A.preOrderedSet_le_iff).mpr
        ((A.vdash_iff x.1 y.1).mpr ((A.mem_functionalSub_sep_iff).mp
          ((A.functionalSub.vdash_iff x y).mp ((A.functionalSub.preOrderedSet_le_iff).mp h)))) }
  left_inv a := by
    rw [A.preOrderedSet.equiv_iff]
    exact ⟨(A.preOrderedSet_le_iff).mpr ((A.vdash_iff _ _).mpr (A.part_himp_mem a)),
      (A.preOrderedSet_le_iff).mpr ((A.vdash_iff _ _).mpr (A.himp_part_mem a))⟩
  right_inv x := by
    rw [A.functionalSub.preOrderedSet.equiv_iff]
    exact ⟨(A.functionalSub.preOrderedSet_le_iff).mpr ((A.functionalSub.vdash_iff _ _).mpr
        (A.mem_functionalSub_sep_iff.mpr (A.part_himp_mem x.1))),
      (A.functionalSub.preOrderedSet_le_iff).mpr ((A.functionalSub.vdash_iff _ _).mpr
        (A.mem_functionalSub_sep_iff.mpr (A.himp_part_mem x.1)))⟩

/-- Pointwise uniform preorder equivalence between `A^I` and `(A_fun)^I`
(`{partialcanberemoved}`). -/
def ArrowAlgebra.piUniformEquivFunctionalSub (A : ArrowAlgebra.{u}) (I : Type w) :
    PreorderEquiv (A.piUniformPreorderedSet I) (A.functionalSub.piUniformPreorderedSet I) where
  toHom :=
    { toFun := piFunPart A I
      monotone' := fun (φ ψ : I → A.carrier) h ↦ by
        refine (A.functionalSub.piUniformPreorderedSet_le_iff I).mpr ?_
        simp_rw [A.mem_functionalSub_sep_iff, A.functionalSub_iInf_coe, A.functionalSub_himp_coe]
        have h1 : (fun i ↦ A.himp (φ i) (ψ i)) ∈ A.piUniformSep I :=
          (A.mem_piUniformSep_iff).mpr ((A.piUniformPreorderedSet_le_iff I).mp h)
        exact (A.mem_piUniformSep_iff).mp
          (A.piUniformSep_part_himp_of_himp (A.piUniformSep_himp_part_of_himp h1)) }
  invHom :=
    { toFun := piFunVal A I
      monotone' := fun (φ ψ : I → A.functionalSub.carrier) h ↦ by
        refine (A.piUniformPreorderedSet_le_iff I).mpr ?_
        have h1 := (A.functionalSub.piUniformPreorderedSet_le_iff I).mp h
        simp_rw [A.mem_functionalSub_sep_iff, A.functionalSub_iInf_coe,
          A.functionalSub_himp_coe] at h1
        exact h1 }
  left_inv φ := by
    let φ' : I → A.carrier := φ
    refine ((A.piUniformPreorderedSet I).equiv_iff).mpr ⟨?_, ?_⟩
    · exact (A.piUniformPreorderedSet_le_iff I).mpr
        (A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (φ' i)))
    · exact (A.piUniformPreorderedSet_le_iff I).mpr
        (A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (φ' i)))
  right_inv φ := by
    let φ' : I → A.functionalSub.carrier := φ
    refine ((A.functionalSub.piUniformPreorderedSet I).equiv_iff).mpr ⟨?_, ?_⟩
    · refine (A.functionalSub.piUniformPreorderedSet_le_iff I).mpr ?_
      change (A.functionalSub.iInf fun i ↦ A.functionalSub.himp (funPart A (φ' i).1) (φ' i)) ∈
        A.functionalSub.sep
      simp_rw [A.mem_functionalSub_sep_iff, A.functionalSub_iInf_coe, A.functionalSub_himp_coe]
      exact A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (φ' i).1)
    · refine (A.functionalSub.piUniformPreorderedSet_le_iff I).mpr ?_
      change (A.functionalSub.iInf fun i ↦ A.functionalSub.himp (φ' i) (funPart A (φ' i).1)) ∈
        A.functionalSub.sep
      simp_rw [A.mem_functionalSub_sep_iff, A.functionalSub_iInf_coe, A.functionalSub_himp_coe]
      exact A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun i ↦ A.iInf_le _ (φ' i).1)

/-- Equivalence of `IndexedPreorder`s between `A.piUniformIndexedPreorder` and
`A.functionalSub.piUniformIndexedPreorder` (`{partialcanberemoved}`). -/
def ArrowAlgebra.indexedPreorderEquivFunctionalSub (A : ArrowAlgebra.{u}) :
    IndexedPreorderEquiv A.piUniformIndexedPreorder A.functionalSub.piUniformIndexedPreorder where
  toTrans :=
    { app := fun I ↦ (A.piUniformEquivFunctionalSub I).toHom
      naturality := fun _ _ ↦ (A.functionalSub.piUniformPreorderedSet _).equiv_refl _ }
  invTrans :=
    { app := fun I ↦ (A.piUniformEquivFunctionalSub I).invHom
      naturality := fun _ _ ↦ (A.piUniformPreorderedSet _).equiv_refl _ }
  left_inv I := (A.piUniformEquivFunctionalSub I).left_inv
  right_inv I := (A.piUniformEquivFunctionalSub I).right_inv

/-- Non-vacuity witness: `(ImplicativeAlgebra.ofFramePFilter Prop (.principal True)).toArrowAlgebra`
is a nontrivial strong arrow algebra yielding a `SetTripos.{0, 0}` with nontrivial fiber over
`PUnit`. -/
theorem exists_strongArrowTripos_nontrivial :
    ∃ (A : ArrowAlgebra.{0}) (hstrong : A.IsStrong),
      Nontrivial A.carrier ∧ Nontrivial (hstrong.arrowTripos.obj PUnit).carrier ∧
        ¬ (hstrong.arrowTripos.obj PUnit).le (fun _ ↦ A.top) (fun _ ↦ A.bot) := by
  let I := ImplicativeAlgebra.ofFramePFilter Prop (Order.PFilter.principal True)
  let A := I.toArrowAlgebra
  have hstrong : A.IsStrong := I.isStrong
  refine ⟨A, hstrong, show Nontrivial Prop from inferInstance, ?_, ?_⟩
  · refine ⟨⟨fun _ ↦ A.top, fun _ ↦ A.bot, fun h ↦ ?_⟩⟩
    have hval : A.top = A.bot := congrFun h PUnit.unit
    rw [A.top_def, A.bot_def] at hval; change True = False at hval; exact hval ▸ trivial
  · intro hle
    change (hstrong.piUniformPreHeyting PUnit).le (fun _ ↦ A.top) (fun _ ↦ A.bot) at hle
    rw [hstrong.piUniformPreHeyting_le_iff] at hle
    have hmem : A.himp A.top A.bot ∈ A.sep :=
      A.mem_sep_of_le hle (A.iInf_le (fun _ : PUnit ↦ A.himp A.top A.bot) PUnit.unit)
    rw [A.top_def, A.bot_def] at hmem
    change (True ⇨ False) ∈ ((Order.PFilter.principal True : Order.PFilter Prop) : Set Prop) at hmem
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hmem
    exact (hmem trivial) trivial

/-- Non-vacuity witness: `diamondArrowAlgebra.functionalSub` is a nontrivial strong arrow
algebra strictly smaller than `diamondArrowAlgebra`, with equivalent indexed preorder. -/
theorem exists_functionalSub_strong_nontrivial :
    diamondArrowAlgebra.functionalSub.IsStrong ∧
      Nontrivial diamondArrowAlgebra.functionalSub.carrier ∧
        (∃ a : diamondArrowAlgebra.carrier, ¬ diamondArrowStructure.IsFunctional a) ∧
          Nonempty (IndexedPreorderEquiv diamondArrowAlgebra.piUniformIndexedPreorder
            diamondArrowAlgebra.functionalSub.piUniformIndexedPreorder) := by
  refine ⟨diamondArrowAlgebra.functionalSub_isStrong, ?_, ⟨.right, ?_⟩,
    ⟨diamondArrowAlgebra.indexedPreorderEquivFunctionalSub⟩⟩
  · refine ⟨⟨⟨diamondArrowStructure.himp .left .bot,
        diamondArrowStructure.isFunctional_himp .left .bot⟩,
      ⟨diamondArrowStructure.top, diamondArrowStructure.isFunctional_top⟩, fun h ↦ ?_⟩⟩
    have hval : diamondArrowStructure.himp .left .bot = diamondArrowStructure.top :=
      congrArg Subtype.val h
    rw [diamondArrowStructure.top_def] at hval
    change Diamond4.bot = Diamond4.top at hval; cases hval
  · intro hfun
    have hfun' := (diamondArrowStructure.isFunctional_iff .right).mp hfun
    have hle_top : diamondArrowStructure.le diamondArrowStructure.top .right := by
      conv_rhs => rw [hfun']
      refine diamondArrowStructure.le_sInf ?_
      rintro _ ⟨b, c, rfl, hle⟩
      have hle' : Diamond4.leRel .right (diamondArrowStructure.himp b c) = true :=
        (iff_of_eq (diamondArrowStructure.le_def _ _)).mp hle
      cases b <;> cases c <;> cases hle'
    have htop' : Diamond4.leRel diamondArrowStructure.top .right = true :=
      (iff_of_eq (diamondArrowStructure.le_def _ _)).mp hle_top
    have htop'' : Diamond4.leRel .top .right = true := by
      have ht : diamondArrowStructure.top = .top := diamondArrowStructure.top_def
      rwa [ht] at htop'
    exact absurd htop'' (by decide)

end FunctionalElements

end Papers.arxiv_2308_14096
