module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Maschio, "Implicative models of
   intuitionistic set theory", arXiv:2301.11740, https://arxiv.org/abs/2301.11740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11740.Deduction

/-!
# Validity of the Axiom of Infinity in $\mathbf{W}$ (Section 4.2.6)

This module formalizes Section 4.2.6 of Samuele Maschio, *Implicative models of intuitionistic set
theory* (`arXiv:2301.11740v1`), constructing Krivine/Church numerals $\overline{n}$, the
hereditarily finite $\mathbb{A}$-valued sets $\widehat{n} \in \mathbf{W}$, the infinite ordinal
$\widehat{\omega} \in \mathbf{W}$, the recursive decision combinator $f \in \Sigma$, and proving
$\mathbf{W} \vDash \mathbf{Inf}$.

## Main declarations

- `churchIter`, `churchNum`, `isPure_churchNum`, `shift_churchNum`: Krivine/Church numerals
  $\overline{n} := \lambda f.\,\lambda x.\,f^n x$ and their purity and shift invariance.
- `succTerm`, `isZeroTerm`, `predStep`, `predTerm`, `mapLeftTerm`, `infDecideBodyTerm`,
  `infDecideStep`, `infDecideComb`, `infDecideComb_mem_separator`: combinator arithmetic and the
  recursive decision combinator $f \in \Sigma$ separating $m < n$ from $m = n$.
- `finW`, `omegaW`: the hereditarily finite sets $\widehat{n} \in \mathbf{W}$ and the infinite
  ordinal $\widehat{\omega} \in \mathbf{W}$.
- `inf1IntFormula`, `inf2IntFormula`, `infIntSentence`, `toBoundedFormula_infIntSentence`,
  `validInW_infSentence`: intuitionistic Infinity sentence and proof that
  $\mathbf{W} \vDash \mathbf{Inf}$ (Section 4.2.6).

## Source correspondence

- Section 4.2.6 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 367–382):
  `churchNum`, `infDecideComb`, `finW`, `omegaW`, `inf1IntFormula`, `inf2IntFormula`,
  `infIntSentence`, `validInW_infSentence`.
-/

@[expose] public section

namespace Papers.arxiv_2301_11740

open CategoryTheory CategoryTheory.ImplicativeAlgebra
open scoped Cardinal

universe u

/-! ### 1. Krivine/Church Numerals and Combinator Arithmetic -/

section ChurchArithmetic

/-- Iterated application `f^n x` in `LTerm α` for constructing Krivine/Church numerals. -/
def churchIter {α : Type u} (f x : LTerm α) : ℕ → LTerm α
  | 0 => x
  | n + 1 => .app f (churchIter f x n)

/-- Krivine/Church numeral $\overline{n} := \lambda f.\,\lambda x.\,f^n x$
(Section 4.2.6, line 368). -/
def churchNum {α : Type u} (n : ℕ) : LTerm α :=
  .lam (.lam (churchIter (.var 1) (.var 0) n))

private theorem isPure_churchIter {α : Type u} {f x : LTerm α} (hf : f.IsPure) (hx : x.IsPure) :
    ∀ n : ℕ, (churchIter f x n).IsPure
  | 0 => hx
  | n + 1 => ⟨hf, isPure_churchIter hf hx n⟩

/-- Every Krivine/Church numeral `churchNum n` is pure (`IsPure`). -/
theorem isPure_churchNum {α : Type u} (n : ℕ) : (churchNum (α := α) n).IsPure :=
  isPure_churchIter (by trivial : (LTerm.var 1 : LTerm α).IsPure)
    (by trivial : (LTerm.var 0 : LTerm α).IsPure) n

private theorem shift_churchIter_vars {α : Type u} (c : ℕ) :
    ∀ n : ℕ, (churchIter (α := α) (.var 1) (.var 0) n).shift (c + 2) =
      churchIter (.var 1) (.var 0) n
  | 0 => by simp [churchIter]
  | n + 1 => by simp [churchIter, shift_churchIter_vars c n]

/-- Shifting a closed Church numeral `churchNum n` leaves it unchanged. -/
@[simp]
theorem shift_churchNum {α : Type u} (n c : ℕ) :
    (churchNum (α := α) n).shift c = churchNum n := by
  simp [churchNum, shift_churchIter_vars c n]

private theorem eval_lam_lam_app_app_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier)
    (body u v : LTerm A.carrier) :
    (LTerm.app (LTerm.app (.lam (.lam body)) u) v).eval A env ≤
      body.eval A
        (fun r ↦ Nat.casesOn r (v.eval A env) (fun k ↦ Nat.casesOn k (u.eval A env) env)) := by
  have h1 : (LTerm.app (.lam (.lam body)) u).eval A env ≤
      (LTerm.lam body).eval A (fun k ↦ Nat.casesOn k (u.eval A env) env) := by
    rw [LTerm.eval_app, LTerm.eval_lam, app_le_iff]
    exact iInf_le _ (u.eval A env)
  refine (app_mono_left h1).trans ?_
  rw [LTerm.eval_lam, app_le_iff]
  exact iInf_le _ (v.eval A env)

private theorem churchIter_eval_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier)
    (X : A.carrier) (hf : env 1 ≤ A.imp X X) (hx : env 0 ≤ X) :
    ∀ n : ℕ, (churchIter (.var 1) (.var 0) n).eval A env ≤ X
  | 0 => hx
  | n + 1 => app_rule hf (churchIter_eval_le A env X hf hx n)

private theorem churchNum_eval_env_indep (A : ImplicativeAlgebra.{u})
    (env₁ env₂ : ℕ → A.carrier) (m : ℕ) :
    (churchNum m : LTerm A.carrier).eval A env₁ = (churchNum m : LTerm A.carrier).eval A env₂ := by
  simp only [churchNum, LTerm.eval_lam]
  refine iInf_congr fun f ↦ congrArg (A.imp f) (iInf_congr fun x ↦ congrArg (A.imp x) ?_)
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [churchIter, LTerm.eval_app]
      exact congrArg (A.app _) ih

private theorem churchNum_le_natType (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier) (n : ℕ) :
    (churchNum n : LTerm A.carrier).eval A env ≤
      ⨅ X : A.carrier, A.imp (A.imp X X) (A.imp X X) := by
  dsimp only [churchNum]
  refine le_iInf fun X ↦ lam_rule fun f hf ↦ lam_rule fun x hx ↦ ?_
  let env' : ℕ → A.carrier := fun r ↦ Nat.casesOn r x (fun k ↦ Nat.casesOn k f env)
  exact churchIter_eval_le A env' X hf hx n

private theorem churchNum_app_app_ind_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier)
    (u v : LTerm A.carrier) (P : ℕ → A.carrier)
    (hstep : ∀ k : ℕ, u.eval A env ≤ A.imp (P k) (P (k + 1)))
    (hbase : v.eval A env ≤ P 0) :
    ∀ n : ℕ, (LTerm.app (LTerm.app (churchNum n) u) v).eval A env ≤ P n
  | 0 => (eval_lam_lam_app_app_le A env (.var 0) u v).trans hbase
  | n + 1 => by
      refine (eval_lam_lam_app_app_le A env
        (.app (.var 1) (churchIter (.var 1) (.var 0) n)) u v).trans ?_
      have hiter : ∀ m : ℕ, (churchIter (.var 1) (.var 0) m).eval A
          (fun r ↦ Nat.casesOn r (v.eval A env) (fun k ↦ Nat.casesOn k (u.eval A env) env)) ≤
          P m := by
        intro m
        induction m with
        | zero => exact hbase
        | succ k ihk =>
            exact app_rule
              (hstep k : (LTerm.var 1 : LTerm A.carrier).eval A _ ≤ A.imp (P k) (P (k + 1))) ihk
      exact app_rule
        (hstep n : (LTerm.var 1 : LTerm A.carrier).eval A _ ≤ A.imp (P n) (P (n + 1))) (hiter n)

/-- Pure Church successor `λ u f x. f (u f x)`. -/
def succTerm {α : Type u} : LTerm α :=
  .lam (.lam (.lam (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))

private theorem isPure_succTerm {α : Type u} : (succTerm : LTerm α).IsPure := by
  simp [succTerm]

private theorem succTerm_app_churchNum_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier)
    (k : ℕ) :
    (LTerm.app succTerm (churchNum k) : LTerm A.carrier).eval A env ≤
      (churchNum (k + 1) : LTerm A.carrier).eval A env := by
  have hlam : (succTerm : LTerm A.carrier).eval A env ≤
      A.imp ((churchNum k : LTerm A.carrier).eval A env)
        ((churchNum (k + 1) : LTerm A.carrier).eval A env) := by
    dsimp only [succTerm]
    refine lam_rule fun u hu ↦ ?_
    change (LTerm.lam (.lam (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))) :
        LTerm A.carrier).eval A (fun r ↦ Nat.casesOn r u env) ≤
      (LTerm.lam (.lam (churchIter (.var 1) (.var 0) (k + 1))) : LTerm A.carrier).eval A env
    conv_lhs => rw [LTerm.eval_lam]
    refine iInf_mono fun f ↦ A.imp_monotone_right ?_
    conv_lhs => rw [LTerm.eval_lam]
    refine iInf_mono fun x ↦ A.imp_monotone_right ?_
    let env1 : ℕ → A.carrier :=
      fun r ↦ Nat.casesOn r x (fun m ↦ Nat.casesOn m f (fun l ↦ Nat.casesOn l u env))
    have hu1 : (LTerm.var 2 : LTerm A.carrier).eval A env1 ≤
        (churchNum k : LTerm A.carrier).eval A env := hu
    have hf1 : (LTerm.var 1 : LTerm A.carrier).eval A env1 ≤ f := le_rfl
    have hmono : (.app (.app (.var 2) (.var 1)) (.var 0) : LTerm A.carrier).eval A env1 ≤
        (LTerm.app (LTerm.app (churchNum k) (.var 1)) (.var 0) : LTerm A.carrier).eval A env1 := by
      rw [← churchNum_eval_env_indep A env1 env k] at hu1
      simp only [LTerm.eval_app]
      exact app_mono_left (app_mono_left hu1)
    have happ : (.app (.app (.var 2) (.var 1)) (.var 0) : LTerm A.carrier).eval A env1 ≤
        (churchIter (.var 1) (.var 0) k).eval A
          (fun r ↦ Nat.casesOn r x (fun m ↦ Nat.casesOn m f env)) := by
      refine hmono.trans ?_
      dsimp only [churchNum]
      refine (eval_lam_lam_app_app_le A env1
        (churchIter (.var 1) (.var 0) k) (.var 1) (.var 0)).trans (le_of_eq ?_)
      have hiter_eq : ∀ m : ℕ, (churchIter (.var 1) (.var 0) m).eval A
          (fun r ↦ Nat.casesOn r (LTerm.eval A env1 (.var 0))
            (fun j ↦ Nat.casesOn j (LTerm.eval A env1 (.var 1)) env1)) =
          (churchIter (.var 1) (.var 0) m).eval A
            (fun r ↦ Nat.casesOn r x (fun j ↦ Nat.casesOn j f env)) := by
        intro m
        induction m with
        | zero => rfl
        | succ j ihj =>
            simp only [churchIter, LTerm.eval_app]
            exact congrArg (A.app _) ihj
      exact hiter_eq k
    exact (app_mono_left hf1).trans (app_mono_right happ)
  exact app_rule hlam le_rfl

/-- Pure zero-test combinator `λ u. u (λ r. j₂ r) (j₁ I)` on Church numerals. -/
def isZeroTerm {α : Type u} : LTerm α :=
  .lam (.app (.app (.var 0) (.lam (.app LTerm.j2Lam (.var 0))))
    (.app LTerm.j1Lam (.lam (.var 0))))

private theorem isPure_isZeroTerm {α : Type u} : (isZeroTerm : LTerm α).IsPure := by
  simp [isZeroTerm]

private theorem isZeroTerm_zero_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier) :
    (LTerm.app isZeroTerm (churchNum 0) : LTerm A.carrier).eval A env ≤ A.sum ⊤ ⊥ := by
  have hlam : (isZeroTerm : LTerm A.carrier).eval A env ≤
      A.imp ((churchNum 0 : LTerm A.carrier).eval A env) (A.sum ⊤ ⊥) := by
    dsimp only [isZeroTerm]
    refine lam_rule fun u hu ↦ ?_
    let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r u env
    have hu1 : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤
        (churchNum 0 : LTerm A.carrier).eval A env1 :=
      (hu : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤
        (churchNum 0 : LTerm A.carrier).eval A env).trans_eq
        (churchNum_eval_env_indep A env env1 0)
    let P : ℕ → A.carrier := fun m ↦ Nat.casesOn m (A.sum ⊤ ⊥) (fun _ ↦ A.sum ⊥ ⊤)
    have hstep : ∀ m : ℕ,
        (LTerm.lam (.app LTerm.j2Lam (.var 0)) : LTerm A.carrier).eval A env1 ≤
          A.imp (P m) (P (m + 1)) := fun _ ↦ lam_rule fun _ _ ↦ inr_rule le_top
    have hbase : (LTerm.app LTerm.j1Lam (.lam (.var 0)) : LTerm A.carrier).eval A env1 ≤ P 0 :=
      inl_rule le_top
    have hind := churchNum_app_app_ind_le A env1 _ _ P hstep hbase 0
    have hmono : (LTerm.app (LTerm.app (.var 0) (.lam (.app LTerm.j2Lam (.var 0))))
        (.app LTerm.j1Lam (.lam (.var 0))) : LTerm A.carrier).eval A env1 ≤
        (LTerm.app (LTerm.app (churchNum 0) (.lam (.app LTerm.j2Lam (.var 0))))
          (.app LTerm.j1Lam (.lam (.var 0))) : LTerm A.carrier).eval A env1 := by
      simp only [LTerm.eval_app]
      exact app_mono_left (app_mono_left hu1)
    exact hmono.trans hind
  exact app_rule hlam le_rfl

private theorem isZeroTerm_succ_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier) (k : ℕ) :
    (LTerm.app isZeroTerm (churchNum (k + 1)) : LTerm A.carrier).eval A env ≤ A.sum ⊥ ⊤ := by
  have hlam : (isZeroTerm : LTerm A.carrier).eval A env ≤
      A.imp ((churchNum (k + 1) : LTerm A.carrier).eval A env) (A.sum ⊥ ⊤) := by
    dsimp only [isZeroTerm]
    refine lam_rule fun u hu ↦ ?_
    let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r u env
    have hu1 : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤
        (churchNum (k + 1) : LTerm A.carrier).eval A env1 :=
      (hu : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤
        (churchNum (k + 1) : LTerm A.carrier).eval A env).trans_eq
        (churchNum_eval_env_indep A env env1 (k + 1))
    let P : ℕ → A.carrier := fun m ↦ Nat.casesOn m (A.sum ⊤ ⊥) (fun _ ↦ A.sum ⊥ ⊤)
    have hstep : ∀ m : ℕ,
        (LTerm.lam (.app LTerm.j2Lam (.var 0)) : LTerm A.carrier).eval A env1 ≤
          A.imp (P m) (P (m + 1)) := fun _ ↦ lam_rule fun _ _ ↦ inr_rule le_top
    have hbase : (LTerm.app LTerm.j1Lam (.lam (.var 0)) : LTerm A.carrier).eval A env1 ≤ P 0 :=
      inl_rule le_top
    have hind := churchNum_app_app_ind_le A env1 _ _ P hstep hbase (k + 1)
    have hmono : (LTerm.app (LTerm.app (.var 0) (.lam (.app LTerm.j2Lam (.var 0))))
        (.app LTerm.j1Lam (.lam (.var 0))) : LTerm A.carrier).eval A env1 ≤
        (LTerm.app (LTerm.app (churchNum (k + 1)) (.lam (.app LTerm.j2Lam (.var 0))))
          (.app LTerm.j1Lam (.lam (.var 0))) : LTerm A.carrier).eval A env1 := by
      simp only [LTerm.eval_app]
      exact app_mono_left (app_mono_left hu1)
    exact hmono.trans hind
  exact app_rule hlam le_rfl

/-- Pure Kleene predecessor step `λ p. pLam (p2Lam p) (succTerm (p2Lam p))`. -/
def predStep {α : Type u} : LTerm α :=
  .lam (.app (.app LTerm.pLam (.app LTerm.p2Lam (.var 0)))
    (.app succTerm (.app LTerm.p2Lam (.var 0))))

/-- Pure Church predecessor combinator `λ u. p1Lam (u predStep (pLam 0 0))`. -/
def predTerm {α : Type u} : LTerm α :=
  .lam (.app LTerm.p1Lam
    (.app (.app (.var 0) predStep)
      (.app (.app LTerm.pLam (churchNum 0)) (churchNum 0))))

private theorem isPure_predTerm {α : Type u} : (predTerm : LTerm α).IsPure := by
  simp [predTerm, predStep, isPure_succTerm, isPure_churchNum]

private theorem predTerm_app_succ_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier) (k : ℕ) :
    (LTerm.app predTerm (churchNum (k + 1)) : LTerm A.carrier).eval A env ≤
      (churchNum k : LTerm A.carrier).eval A env := by
  have hlam : (predTerm : LTerm A.carrier).eval A env ≤
      A.imp ((churchNum (k + 1) : LTerm A.carrier).eval A env)
        ((churchNum k : LTerm A.carrier).eval A env) := by
    dsimp only [predTerm]
    refine lam_rule fun u hu ↦ ?_
    let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r u env
    have hu1 : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤
        (churchNum (k + 1) : LTerm A.carrier).eval A env1 :=
      (hu : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤
        (churchNum (k + 1) : LTerm A.carrier).eval A env).trans_eq
        (churchNum_eval_env_indep A env env1 (k + 1))
    let P : ℕ → A.carrier := fun m ↦
      A.prod ((churchNum (m - 1) : LTerm A.carrier).eval A env)
        ((churchNum m : LTerm A.carrier).eval A env)
    have hstep : ∀ m : ℕ, (predStep : LTerm A.carrier).eval A env1 ≤ A.imp (P m) (P (m + 1)) := by
      intro m
      refine lam_rule fun p hp ↦ ?_
      let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r p env1
      have hp2 : (LTerm.app LTerm.p2Lam (.var 0) : LTerm A.carrier).eval A env2 ≤
          (churchNum m : LTerm A.carrier).eval A env := snd_rule hp
      have hsucc : (LTerm.app succTerm (.app LTerm.p2Lam (.var 0)) : LTerm A.carrier).eval A env2 ≤
          (churchNum (m + 1) : LTerm A.carrier).eval A env :=
        (app_mono_right hp2).trans (succTerm_app_churchNum_le A env m)
      exact pair_rule hp2 hsucc
    have hbase : (LTerm.app (.app LTerm.pLam (churchNum 0)) (churchNum 0) : LTerm A.carrier).eval A
        env1 ≤ P 0 :=
      pair_rule (le_of_eq (churchNum_eval_env_indep A env1 env 0))
        (le_of_eq (churchNum_eval_env_indep A env1 env 0))
    have hmono : (LTerm.app (LTerm.app (.var 0) predStep)
        (.app (.app LTerm.pLam (churchNum 0)) (churchNum 0)) : LTerm A.carrier).eval A env1 ≤
        (LTerm.app (LTerm.app (churchNum (k + 1)) predStep)
          (.app (.app LTerm.pLam (churchNum 0)) (churchNum 0)) : LTerm A.carrier).eval A env1 := by
      simp only [LTerm.eval_app]
      exact app_mono_left (app_mono_left hu1)
    have hpair : (LTerm.app (LTerm.app (.var 0) predStep)
        (.app (.app LTerm.pLam (churchNum 0)) (churchNum 0)) : LTerm A.carrier).eval A env1 ≤
        P (k + 1) :=
      hmono.trans (churchNum_app_app_ind_le A env1 predStep _ P hstep hbase (k + 1))
    exact fst_rule hpair
  exact app_rule hlam le_rfl

/-- Pure left-branch successor mapper
`λ w. e w (λ q. q (λ x y. j₁ (p (succ x) y))) (λ r. r (λ x y. j₂ (p x y)))`,
propagating `⊥` strictly when either branch is `⊥`. -/
def mapLeftTerm {α : Type u} : LTerm α :=
  .lam (.app (.app (.app LTerm.eLam (.var 0))
    (.lam (.app (.var 0)
      (.lam (.lam (.app LTerm.j1Lam
        (.app (.app LTerm.pLam (.app succTerm (.var 1))) (.var 0))))))))
    (.lam (.app (.var 0)
      (.lam (.lam (.app LTerm.j2Lam (.app (.app LTerm.pLam (.var 1)) (.var 0))))))))

private theorem isPure_mapLeftTerm {α : Type u} : (mapLeftTerm : LTerm α).IsPure := by
  simp [mapLeftTerm, isPure_succTerm]

private noncomputable def rhoUnfolded (A : ImplicativeAlgebra.{u}) : A.carrier :=
  let branch : LTerm A.carrier :=
    .lam (.lam (.app (.var 0) (.app (.app LTerm.pLam (.var 1)) (.var 2))))
  let b := branch.eval A (fun r ↦ Nat.casesOn r (rhoComb A) (fun _ ↦ A.iComb))
  A.prod b b

private theorem rhoComb_le_rhoUnfolded (A : ImplicativeAlgebra.{u}) :
    rhoComb A ≤ rhoUnfolded A := by
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let branch : LTerm A.carrier :=
    .lam (.lam (.app (.var 0) (.app (.app LTerm.pLam (.var 1)) (.var 2))))
  have hred := (LTerm.betaRed_turingY_app (α := A.carrier) rhoBodyTerm).eval_le env
  have hstep : LTerm.BetaStep (.app rhoBodyTerm rhoTerm)
      ((LTerm.app (.app LTerm.pLam branch) branch).subst0 rhoTerm) := by
    rw [rhoBodyTerm_def]
    exact LTerm.BetaStep.beta (LTerm.app (.app LTerm.pLam branch) branch) rhoTerm
  have hred2 : LTerm.BetaRed (.app rhoBodyTerm rhoTerm)
      ((LTerm.app (.app LTerm.pLam branch) branch).subst0 rhoTerm) :=
    Relation.ReflTransGen.single hstep
  have hsub0 : ((LTerm.app (.app LTerm.pLam branch) branch).subst0 rhoTerm).eval A env =
      (LTerm.app (.app LTerm.pLam branch) branch).eval A
        (fun n ↦ Nat.casesOn n (rhoComb A) env) :=
    LTerm.eval_subst0 _ rhoTerm env
  exact (hred.trans ((hred2.eval_le env).trans (le_of_eq hsub0))).trans (pair_rule le_rfl le_rfl)

private theorem mapLeftTerm_app_le (A : ImplicativeAlgebra.{u}) (n m : ℕ) {z : A.carrier}
    (hz : z ≤ A.sum
      (if m < n then
        (LTerm.app (.app LTerm.pLam (churchNum m)) rhoTerm : LTerm A.carrier).eval A
          (fun _ ↦ A.iComb)
      else ⊥)
      (if m < n then ⊥ else rhoUnfolded A)) :
    A.app ((mapLeftTerm : LTerm A.carrier).eval A (fun _ ↦ A.iComb)) z ≤
      A.sum
        (if m + 1 < n + 1 then
          (LTerm.app (.app LTerm.pLam (churchNum (m + 1))) rhoTerm : LTerm A.carrier).eval A
            (fun _ ↦ A.iComb)
        else ⊥)
        (if m + 1 < n + 1 then ⊥ else rhoUnfolded A) := by
  simp only [Nat.succ_lt_succ_iff]
  have hlam : (mapLeftTerm : LTerm A.carrier).eval A (fun _ ↦ A.iComb) ≤
      A.imp
        (A.sum
          (if m < n then
            (LTerm.app (.app LTerm.pLam (churchNum m)) rhoTerm : LTerm A.carrier).eval A
              (fun _ ↦ A.iComb)
          else ⊥)
          (if m < n then ⊥ else rhoUnfolded A))
        (A.sum
          (if m < n then
            (LTerm.app (.app LTerm.pLam (churchNum (m + 1))) rhoTerm : LTerm A.carrier).eval A
              (fun _ ↦ A.iComb)
          else ⊥)
          (if m < n then ⊥ else rhoUnfolded A)) := by
    refine lam_rule fun w hw ↦ ?_
    let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r w (fun _ ↦ A.iComb)
    have hw' : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤
        A.sum
          (if m < n then
            (LTerm.app (.app LTerm.pLam (churchNum m)) rhoTerm : LTerm A.carrier).eval A
              (fun _ ↦ A.iComb)
          else ⊥)
          (if m < n then ⊥ else rhoUnfolded A) := hw
    refine sumElim_rule hw' (lam_rule fun q hq ↦ ?_) (lam_rule fun r hr ↦ ?_)
    · by_cases hlt : m < n
      · simp only [hlt, ↓reduceIte] at hq ⊢
        let env2 : ℕ → A.carrier := fun k ↦ Nat.casesOn k q env1
        let aM := (churchNum m : LTerm A.carrier).eval A (fun _ ↦ A.iComb)
        let bR := (rhoTerm : LTerm A.carrier).eval A (fun _ ↦ A.iComb)
        let res := A.sum
          ((LTerm.app (.app LTerm.pLam (churchNum (m + 1))) rhoTerm : LTerm A.carrier).eval A
            (fun _ ↦ A.iComb)) ⊥
        have hq_prod : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ A.prod aM bR :=
          hq.trans
            (pair_rule (t := churchNum m) (s := rhoTerm) (env := fun _ ↦ A.iComb) le_rfl le_rfl)
        have hq' : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤
            A.imp (A.imp aM (A.imp bR res)) res :=
          hq_prod.trans (iInf_le (fun Z : A.carrier ↦ A.imp (A.imp aM (A.imp bR Z)) Z) res)
        refine app_rule hq' (lam_rule fun x hx ↦ lam_rule fun y hy ↦ ?_)
        let env3 : ℕ → A.carrier := fun l ↦ Nat.casesOn l y (fun k ↦ Nat.casesOn k x env2)
        have hsucc : (LTerm.app succTerm (.var 1) : LTerm A.carrier).eval A env3 ≤
            (churchNum (m + 1) : LTerm A.carrier).eval A (fun _ ↦ A.iComb) :=
          (app_mono_right hx).trans (succTerm_app_churchNum_le A (fun _ ↦ A.iComb) m)
        have hpair : (LTerm.app (.app LTerm.pLam (.app succTerm (.var 1))) (.var 0) :
            LTerm A.carrier).eval A env3 ≤
            (LTerm.app (.app LTerm.pLam (churchNum (m + 1))) rhoTerm : LTerm A.carrier).eval A
              (fun _ ↦ A.iComb) := by
          simp only [LTerm.eval_app]
          exact (app_mono_left (app_mono_right hsucc)).trans (app_mono_right hy)
        exact inl_rule hpair
      · simp only [hlt, ↓reduceIte] at hq ⊢
        exact (app_le_iff _ _ _).mpr (hq.trans bot_le)
    · by_cases hlt : m < n
      · simp only [hlt, ↓reduceIte] at hr ⊢
        exact (app_le_iff _ _ _).mpr (hr.trans bot_le)
      · simp only [hlt, ↓reduceIte] at hr ⊢
        let env2 : ℕ → A.carrier := fun k ↦ Nat.casesOn k r env1
        let branch : LTerm A.carrier :=
          .lam (.lam (.app (.var 0) (.app (.app LTerm.pLam (.var 1)) (.var 2))))
        let b := branch.eval A (fun r ↦ Nat.casesOn r (rhoComb A) (fun _ ↦ A.iComb))
        let res := A.sum (⊥ : A.carrier) (rhoUnfolded A)
        have hr' : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤
            A.imp (A.imp b (A.imp b res)) res :=
          hr.trans (iInf_le (fun Z : A.carrier ↦ A.imp (A.imp b (A.imp b Z)) Z) res)
        refine app_rule hr' (lam_rule fun x hx ↦ lam_rule fun y hy ↦ ?_)
        exact inr_rule (pair_rule hx hy)
  exact app_rule (t := mapLeftTerm) (s := .const z) (env := fun _ ↦ A.iComb) hlam hz

/-- Body term for the recursive decision combinator in Infinity, dispatching via Church numerals
`n` (`var 1`) and `m` (`var 0`) without dead `⊥` branches. -/
noncomputable def infDecideBodyTerm (A : ImplicativeAlgebra.{u}) : LTerm A.carrier :=
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let cZero := (churchNum 0).eval A env
  let cRho := rhoComb A
  let cPred := (predTerm : LTerm A.carrier).eval A env
  let cMapLeft := (mapLeftTerm : LTerm A.carrier).eval A env
  let cP := (LTerm.pLam : LTerm A.carrier).eval A env
  let cJ1 := (LTerm.j1Lam : LTerm A.carrier).eval A env
  let cJ2 := (LTerm.j2Lam : LTerm A.carrier).eval A env
  let zeroPair := LTerm.app (.const cJ1) (.app (.app (.const cP) (.const cZero)) (.const cRho))
  let caseNZero := LTerm.app (.const cJ2) (.const cRho)
  let recCall :=
    LTerm.app (.const cMapLeft)
      (.app (.app (.var 4) (.app (.const cPred) (.var 3))) (.app (.const cPred) (.var 2)))
  let caseNSucc := LTerm.lam (.app (.app (.var 1) (.lam recCall)) zeroPair)
  .app (.app (.var 1) caseNSucc) caseNZero

private theorem infDecideBodyTerm_paramsIn (A : ImplicativeAlgebra.{u}) :
    (infDecideBodyTerm A).ParamsIn A.separator := by
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  have h0 : (churchNum 0).eval A env ∈ A.separator :=
    (isPure_churchNum 0).eval_mem_separator fun _ ↦ A.iComb_mem_separator
  have hpr : (predTerm : LTerm A.carrier).eval A env ∈ A.separator :=
    isPure_predTerm.eval_mem_separator fun _ ↦ A.iComb_mem_separator
  have hml : (mapLeftTerm : LTerm A.carrier).eval A env ∈ A.separator :=
    isPure_mapLeftTerm.eval_mem_separator fun _ ↦ A.iComb_mem_separator
  have hp : (LTerm.pLam : LTerm A.carrier).eval A env ∈ A.separator :=
    LTerm.isPure_pLam.eval_mem_separator fun _ ↦ A.iComb_mem_separator
  have hj1 : (LTerm.j1Lam : LTerm A.carrier).eval A env ∈ A.separator :=
    LTerm.isPure_j1Lam.eval_mem_separator fun _ ↦ A.iComb_mem_separator
  have hj2 : (LTerm.j2Lam : LTerm A.carrier).eval A env ∈ A.separator :=
    LTerm.isPure_j2Lam.eval_mem_separator fun _ ↦ A.iComb_mem_separator
  have hrho : rhoComb A ∈ A.separator := rhoComb_mem_separator A
  simp only [infDecideBodyTerm, LTerm.paramsIn_lam, LTerm.paramsIn_app, LTerm.paramsIn_const,
    LTerm.paramsIn_var, and_true, true_and]
  exact ⟨⟨⟨hml, hpr, hpr⟩, hj1, ⟨hp, h0⟩, hrho⟩, hj2, hrho⟩

/-- Step element in `A.separator` for the recursive decision combinator in Infinity. -/
noncomputable def infDecideStep (A : ImplicativeAlgebra.{u}) : A.carrier :=
  (LTerm.lam (.lam (.lam (infDecideBodyTerm A))) : LTerm A.carrier).eval A (fun _ ↦ A.iComb)

private theorem infDecideStep_mem_separator (A : ImplicativeAlgebra.{u}) :
    infDecideStep A ∈ A.separator :=
  LTerm.eval_mem_separator (infDecideBodyTerm_paramsIn A) fun _ ↦ A.iComb_mem_separator

/-- Semantic fixed-point decision combinator $f \in \Sigma$ for Infinity
(Section 4.2.6, lines 373–375): for $m \le n$, $f\,\overline{n}\,\overline{m}$ realizes
$\mathbf{j}_1(\mathbf{p}\,\overline{m}\,\rho)$ when $m < n$ and $\mathbf{j}_2\,\rho$ when $m = n$.
-/
noncomputable def infDecideComb (A : ImplicativeAlgebra.{u}) : A.carrier :=
  A.app (LTerm.turingY.eval A (fun _ ↦ A.iComb)) (infDecideStep A)

/-- `infDecideComb A` belongs to `A.separator`. -/
theorem infDecideComb_mem_separator (A : ImplicativeAlgebra.{u}) :
    infDecideComb A ∈ A.separator :=
  A.app_mem_separator (LTerm.isPure_turingY.eval_mem_separator fun _ ↦ A.iComb_mem_separator)
    (infDecideStep_mem_separator A)

private theorem infDecideStep_eq_lam (A : ImplicativeAlgebra.{u}) (b : LTerm A.carrier)
    (hb : infDecideBodyTerm A = b) :
    infDecideStep A =
      (LTerm.lam (.lam (.lam b)) : LTerm A.carrier).eval A (fun _ ↦ A.iComb) := by
  subst hb; rfl

private theorem infDecideComb_app_app_le (A : ImplicativeAlgebra.{u}) (n m : A.carrier) :
    A.app (A.app (infDecideComb A) n) m ≤
      (infDecideBodyTerm A).eval A
        (fun r ↦ Nat.casesOn r m
          (fun k ↦ Nat.casesOn k n
            (fun l ↦ Nat.casesOn l (infDecideComb A) (fun _ ↦ A.iComb)))) := by
  generalize hb : infDecideBodyTerm A = b
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  have hfix := LTerm.betaRed_turingY_app (α := A.carrier) (.const (infDecideStep A))
  have hstep : infDecideComb A ≤ A.app (infDecideStep A) (infDecideComb A) := by
    have hfix' : infDecideComb A ≤
        (LTerm.app (.const (infDecideStep A))
          (.app LTerm.turingY (.const (infDecideStep A)))).eval A env := hfix.eval_le env
    simpa only [LTerm.eval_app, LTerm.eval_const, infDecideComb] using hfix'
  let env1 : ℕ → A.carrier := fun l ↦ Nat.casesOn l (infDecideComb A) env
  have h2 : infDecideComb A ≤ (LTerm.lam (LTerm.lam b)).eval A env1 := by
    refine hstep.trans ?_
    rw [infDecideStep_eq_lam A b hb, LTerm.eval_lam, app_le_iff]
    exact iInf_le
      (fun a : A.carrier ↦
        A.imp a ((LTerm.lam (LTerm.lam b)).eval A (fun r ↦ Nat.casesOn r a env)))
      (infDecideComb A)
  have happ : (LTerm.app (LTerm.app (.const (infDecideComb A)) (.const n)) (.const m)).eval A
      env ≤
      (LTerm.app (LTerm.app (LTerm.lam (LTerm.lam b)) (.const n)) (.const m)).eval A env1 := by
    simp only [LTerm.eval_app, LTerm.eval_const]
    exact app_mono_left (app_mono_left h2)
  exact happ.trans (eval_lam_lam_app_app_le A env1 b (.const n) (.const m))

private theorem infDecideBodyTerm_eval (A : ImplicativeAlgebra.{u}) (e : ℕ → A.carrier) :
    (infDecideBodyTerm A).eval A e =
      (let env : ℕ → A.carrier := fun _ ↦ A.iComb
      let cZero := (churchNum 0).eval A env
      let cRho := rhoComb A
      let cPred := (predTerm : LTerm A.carrier).eval A env
      let cMapLeft := (mapLeftTerm : LTerm A.carrier).eval A env
      let cP := (LTerm.pLam : LTerm A.carrier).eval A env
      let cJ1 := (LTerm.j1Lam : LTerm A.carrier).eval A env
      let cJ2 := (LTerm.j2Lam : LTerm A.carrier).eval A env
      let zeroPair := LTerm.app (.const cJ1) (.app (.app (.const cP) (.const cZero)) (.const cRho))
      let caseNZero := LTerm.app (.const cJ2) (.const cRho)
      let recCall :=
        LTerm.app (.const cMapLeft)
          (.app (.app (.var 4) (.app (.const cPred) (.var 3))) (.app (.const cPred) (.var 2)))
      let caseNSucc := LTerm.lam (.app (.app (.var 1) (.lam recCall)) zeroPair)
      (.app (.app (.var 1) caseNSucc) caseNZero : LTerm A.carrier).eval A e) := rfl

private theorem churchNum_zero_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier)
    (U V : A.carrier) :
    (churchNum 0 : LTerm A.carrier).eval A env ≤ A.imp U (A.imp V V) :=
  lam_rule fun _ _ ↦ lam_rule fun _ hv ↦ hv

private theorem churchNum_succ_const_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier)
    (k : ℕ) (U V : A.carrier) :
    (churchNum (k + 1) : LTerm A.carrier).eval A env ≤ A.imp (A.imp ⊤ V) (A.imp U V) := by
  refine lam_rule fun f hf ↦ lam_rule fun u _ ↦ ?_
  let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r u (fun m ↦ Nat.casesOn m f env)
  have hf1 : (LTerm.var 1 : LTerm A.carrier).eval A env1 ≤ A.imp ⊤ V := hf
  exact app_rule hf1 le_top

private theorem infDecideComb_eval_le (A : ImplicativeAlgebra.{u}) :
    ∀ (n m : ℕ) (_ : m ≤ n),
      A.app (A.app (infDecideComb A) ((churchNum n : LTerm A.carrier).eval A (fun _ ↦ A.iComb)))
        ((churchNum m : LTerm A.carrier).eval A (fun _ ↦ A.iComb)) ≤
        A.sum
          (if m < n then
            (LTerm.app (.app LTerm.pLam (churchNum m)) rhoTerm : LTerm A.carrier).eval A
              (fun _ ↦ A.iComb)
          else ⊥)
          (if m < n then ⊥ else rhoUnfolded A)
  | 0, 0, _ => by
      let env : ℕ → A.carrier := fun _ ↦ A.iComb
      simp only [lt_self_iff_false, ↓reduceIte]
      refine (infDecideComb_app_app_le A _ _).trans ?_
      rw [infDecideBodyTerm_eval]
      dsimp only
      let env0 : ℕ → A.carrier :=
        fun r ↦ Nat.casesOn r ((churchNum 0 : LTerm A.carrier).eval A env)
          (fun k ↦ Nat.casesOn k ((churchNum 0 : LTerm A.carrier).eval A env)
            (fun l ↦ Nat.casesOn l (infDecideComb A) env))
      have hk0 : (LTerm.var 1 : LTerm A.carrier).eval A env0 ≤
          A.imp ⊤ (A.imp (A.sum ⊥ (rhoUnfolded A)) (A.sum ⊥ (rhoUnfolded A))) :=
        churchNum_zero_le A env ⊤ (A.sum ⊥ (rhoUnfolded A))
      refine app_rule (app_rule hk0 le_top) ?_
      simpa only [LTerm.eval_app, LTerm.eval_const] using
        (inr_rule (t := .const (rhoComb A)) (env := env) (rhoComb_le_rhoUnfolded A) :
          _ ≤ A.sum ⊥ (rhoUnfolded A))
  | n + 1, 0, _ => by
      let env : ℕ → A.carrier := fun _ ↦ A.iComb
      simp only [Nat.zero_lt_succ, ↓reduceIte]
      refine (infDecideComb_app_app_le A _ _).trans ?_
      rw [infDecideBodyTerm_eval]
      dsimp only
      let env0 : ℕ → A.carrier :=
        fun r ↦ Nat.casesOn r ((churchNum 0 : LTerm A.carrier).eval A env)
          (fun k ↦ Nat.casesOn k ((churchNum (n + 1) : LTerm A.carrier).eval A env)
            (fun l ↦ Nat.casesOn l (infDecideComb A) env))
      let res := A.sum
        ((LTerm.app (.app LTerm.pLam (churchNum 0)) rhoTerm : LTerm A.carrier).eval A env) ⊥
      have hk1 : (LTerm.var 1 : LTerm A.carrier).eval A env0 ≤
          A.imp (A.imp ⊤ res) (A.imp ⊤ res) :=
        churchNum_succ_const_le A env n ⊤ res
      refine app_rule (app_rule hk1 ?_) le_top
      refine lam_rule fun r _ ↦ ?_
      let env1 : ℕ → A.carrier := fun k ↦ Nat.casesOn k r env0
      have hm0 : (LTerm.var 1 : LTerm A.carrier).eval A env1 ≤ A.imp ⊤ (A.imp res res) :=
        churchNum_zero_le A env ⊤ res
      refine app_rule (app_rule hm0 le_top) ?_
      simpa only [LTerm.eval_app, LTerm.eval_const, rhoComb_def, res] using
        (inl_rule (t := .app (.app LTerm.pLam (churchNum 0)) rhoTerm) (env := env) le_rfl :
          _ ≤ res)
  | n + 1, m + 1, hmn => by
      let env : ℕ → A.carrier := fun _ ↦ A.iComb
      have ih := infDecideComb_eval_le A n m (Nat.succ_le_succ_iff.mp hmn)
      simp only [Nat.succ_lt_succ_iff]
      refine (infDecideComb_app_app_le A _ _).trans ?_
      rw [infDecideBodyTerm_eval]
      dsimp only
      let env0 : ℕ → A.carrier :=
        fun r ↦ Nat.casesOn r ((churchNum (m + 1) : LTerm A.carrier).eval A env)
          (fun k ↦ Nat.casesOn k ((churchNum (n + 1) : LTerm A.carrier).eval A env)
            (fun l ↦ Nat.casesOn l (infDecideComb A) env))
      let res := A.sum
        (if m < n then
          (LTerm.app (.app LTerm.pLam (churchNum (m + 1))) rhoTerm : LTerm A.carrier).eval A env
        else ⊥)
        (if m < n then ⊥ else rhoUnfolded A)
      have hk1 : (LTerm.var 1 : LTerm A.carrier).eval A env0 ≤
          A.imp (A.imp ⊤ res) (A.imp ⊤ res) :=
        churchNum_succ_const_le A env n ⊤ res
      refine app_rule (app_rule hk1 ?_) le_top
      refine lam_rule fun r _ ↦ ?_
      let env1 : ℕ → A.carrier := fun k ↦ Nat.casesOn k r env0
      have hm1 : (LTerm.var 1 : LTerm A.carrier).eval A env1 ≤
          A.imp (A.imp ⊤ res) (A.imp ⊤ res) :=
        churchNum_succ_const_le A env m ⊤ res
      refine app_rule (app_rule hm1 ?_) le_top
      refine lam_rule fun s _ ↦ ?_
      let env2 : ℕ → A.carrier := fun l ↦ Nat.casesOn l s env1
      have hp_n : (LTerm.app (.const ((predTerm : LTerm A.carrier).eval A env)) (.var 3) :
          LTerm A.carrier).eval A env2 ≤
          (churchNum n : LTerm A.carrier).eval A env := predTerm_app_succ_le A env n
      have hp_m : (LTerm.app (.const ((predTerm : LTerm A.carrier).eval A env)) (.var 2) :
          LTerm A.carrier).eval A env2 ≤
          (churchNum m : LTerm A.carrier).eval A env := predTerm_app_succ_le A env m
      have hv4 : (LTerm.var 4 : LTerm A.carrier).eval A env2 = infDecideComb A := rfl
      have hmono : (LTerm.app (.app (.var 4)
          (.app (.const ((predTerm : LTerm A.carrier).eval A env)) (.var 3)))
          (.app (.const ((predTerm : LTerm A.carrier).eval A env)) (.var 2)) :
          LTerm A.carrier).eval A env2 ≤
          A.app (A.app (infDecideComb A) ((churchNum n : LTerm A.carrier).eval A env))
            ((churchNum m : LTerm A.carrier).eval A env) := by
        simp only [LTerm.eval_app, hv4]
        exact (app_mono_left (app_mono_right hp_n)).trans (app_mono_right hp_m)
      have hstep_ml := mapLeftTerm_app_le A n m (hmono.trans ih)
      simp only [Nat.succ_lt_succ_iff] at hstep_ml
      exact hstep_ml

end ChurchArithmetic

/-! ### 2. Hereditary Finite Sets $\widehat{n}$, $\widehat{\omega}$,
and $\mathbf{W} \vDash \mathbf{Inf}$ -/

section Infinity

/-- Cardinality bound on the range of a finite sequence `Fin n → α` below `lift κ`. -/
theorem mk_range_fin_lt_lift {α : Type (u + 1)} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (n : ℕ) (f : Fin n → α) :
    #(Set.range f) < Cardinal.lift.{u + 1, u} κ := by
  have h1 : Cardinal.lift.{0, u + 1} #(Set.range f) ≤ Cardinal.lift.{u + 1, 0} #(Fin n) :=
    Cardinal.mk_range_le_lift
  rw [Cardinal.lift_uzero, Cardinal.mk_fintype (Fin n), Fintype.card_fin,
    Cardinal.lift_natCast] at h1
  have hn : (n : Cardinal.{u}) < κ := (Cardinal.natCast_lt_aleph0 (n := n)).trans hκ.aleph0_lt
  have hfin : (n : Cardinal.{u + 1}) < Cardinal.lift.{u + 1, u} κ := by
    rw [← Cardinal.lift_natCast.{u + 1, u} n]
    exact (Cardinal.lift_lt (a := (n : Cardinal.{u})) (b := κ)).mpr hn
  exact h1.trans_lt hfin

/-- Cardinality bound on the range of an `ℕ`-indexed sequence `ℕ → α` below `lift κ`. -/
theorem mk_range_nat_lt_lift {α : Type (u + 1)} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (f : ℕ → α) :
    #(Set.range f) < Cardinal.lift.{u + 1, u} κ := by
  have h1 : Cardinal.lift.{0, u + 1} #(Set.range f) ≤ Cardinal.lift.{u + 1, 0} #ℕ :=
    Cardinal.mk_range_le_lift
  rw [Cardinal.lift_uzero, Cardinal.mk_eq_aleph0 ℕ, Cardinal.lift_aleph0] at h1
  have hinf : Cardinal.aleph0.{u + 1} < Cardinal.lift.{u + 1, u} κ := by
    rw [← Cardinal.lift_aleph0.{u + 1, u}]
    exact (Cardinal.lift_lt (a := Cardinal.aleph0.{u}) (b := κ)).mpr hκ.aleph0_lt
  exact h1.trans_lt hinf

private theorem val_mkW_range {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {ι : Type*} (f : ι → WSet A κ)
    (hrange : #(Set.range f) < Cardinal.lift.{u + 1, u} κ)
    (g : ι → A.carrier) (hinj : Function.Injective f) (i : ι)
    (hmem : f i ∈ dom (mkW hκ hA (Set.range f) hrange (fun u ↦ g u.2.choose))) :
    val (mkW hκ hA (Set.range f) hrange (fun u ↦ g u.2.choose)) ⟨f i, hmem⟩ = g i := by
  have hi_mem : f i ∈ Set.range f := ⟨i, rfl⟩
  rw [val_mkW hκ hA (Set.range f) hrange (fun u ↦ g u.2.choose) (f i) hi_mem hmem]
  congr 1
  exact hinj hi_mem.choose_spec

/-- Hereditary finite $\mathbb{A}$-valued sets $\widehat{n} \in \mathbf{W}$ defined recursively
by $\widehat{0} := \emptyset$ and $\widehat{n+1}$ having domain
$\{\widehat{0}, \dots, \widehat{n}\}$ and values $\widehat{n+1}(\widehat{i}) := \overline{i}$
(Section 4.2.6, line 368). -/
noncomputable def finW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) : ℕ → WSet A κ
  | 0 => WSet.empty hκ
  | n + 1 =>
      mkW hκ hA (Set.range fun i : Fin (n + 1) ↦ finW hκ hA i.1)
        (mk_range_fin_lt_lift hκ (n + 1) fun i ↦ finW hκ hA i.1)
        (fun u ↦ (churchNum u.2.choose.1).eval A (fun _ ↦ A.iComb))

private theorem finW_mem_dom_succ {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {i n : ℕ} (hi : i < n + 1) :
    finW hκ hA i ∈ dom (finW hκ hA (n + 1)) := by
  rw [finW, dom_mkW]
  exact ⟨⟨i, hi⟩, rfl⟩

private theorem finW_rank_strictMono {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) :
    StrictMono (fun n : ℕ ↦ (finW hκ hA n).1.rank) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  exact rank_lt_of_mem_dom (finW_mem_dom_succ hκ hA (Nat.lt_succ_self n))

private theorem finW_injective {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) :
    Function.Injective (finW hκ hA) := by
  intro m n hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (finW_rank_strictMono hκ hA hlt).ne (congrArg (fun x : WSet A κ ↦ x.1.rank) hmn)
  · exact (finW_rank_strictMono hκ hA hgt).ne (congrArg (fun x : WSet A κ ↦ x.1.rank) hmn).symm

private theorem finW_succ_eq {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (n : ℕ) :
    finW hκ hA (n + 1) = mkW hκ hA
      (Set.range fun j : Fin (n + 1) ↦ finW hκ hA j.1)
      (mk_range_fin_lt_lift hκ (n + 1) fun j ↦ finW hκ hA j.1)
      (fun u ↦ (churchNum u.2.choose.1).eval A (fun _ ↦ A.iComb)) := by
  rw [finW]

private theorem val_finW_succ {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {i n : ℕ} (hi : i < n + 1) :
    val (finW hκ hA (n + 1)) ⟨finW hκ hA i, finW_mem_dom_succ hκ hA hi⟩ =
      (churchNum i).eval A (fun _ ↦ A.iComb) := by
  have h_eq := finW_succ_eq hκ hA n
  have hmem : finW hκ hA i ∈ dom (finW hκ hA (n + 1)) := finW_mem_dom_succ hκ hA hi
  have h_val_eq : ∀ (w : WSet A κ) (hw : finW hκ hA i ∈ dom w),
      w = finW hκ hA (n + 1) → val w ⟨finW hκ hA i, hw⟩ =
        val (finW hκ hA (n + 1)) ⟨finW hκ hA i, hmem⟩ := by
    rintro w hw rfl; rfl
  rw [← h_val_eq _ (h_eq ▸ hmem) h_eq.symm]
  exact val_mkW_range hκ hA (fun j : Fin (n + 1) ↦ finW hκ hA j.1)
    (mk_range_fin_lt_lift hκ (n + 1) fun j ↦ finW hκ hA j.1)
    (fun j : Fin (n + 1) ↦ (churchNum j.1).eval A (fun _ ↦ A.iComb))
    (fun j₁ j₂ h ↦ Fin.ext (finW_injective hκ hA h)) ⟨i, hi⟩ (h_eq ▸ hmem)

/-- The infinite ordinal $\widehat{\omega} \in \mathbf{W}$ with domain
$\{\widehat{n} \mid n \in \omega\}$ and values $\widehat{\omega}(\widehat{n}) := \overline{n}$
(Section 4.2.6, line 369). -/
noncomputable def omegaW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) : WSet A κ :=
  mkW hκ hA (Set.range (finW hκ hA)) (mk_range_nat_lt_lift hκ (finW hκ hA))
    (fun u ↦ (churchNum u.2.choose).eval A (fun _ ↦ A.iComb))

private theorem finW_mem_dom_omegaW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (n : ℕ) :
    finW hκ hA n ∈ dom (omegaW hκ hA) := by
  dsimp only [omegaW]
  rw [dom_mkW]
  exact ⟨n, rfl⟩

private theorem val_omegaW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (n : ℕ) :
    val (omegaW hκ hA) ⟨finW hκ hA n, finW_mem_dom_omegaW hκ hA n⟩ =
      (churchNum n).eval A (fun _ ↦ A.iComb) :=
  val_mkW_range hκ hA (finW hκ hA) (mk_range_nat_lt_lift hκ (finW hκ hA))
    (fun k ↦ (churchNum k).eval A (fun _ ↦ A.iComb))
    (finW_injective hκ hA) n (finW_mem_dom_omegaW hκ hA n)

/-- First intuitionistic conjunct $\mathbf{Inf}_1(u) :\equiv \exists x \in u\,\forall y \in x\,\bot$
of Infinity. -/
def inf1IntFormula : IntFormula 1 :=
  IntFormula.exMem (0 : Fin 1) (IntFormula.allMem (1 : Fin 2) .falsum)

/-- Second intuitionistic conjunct
$\mathbf{Inf}_2(u) :\equiv \forall x \in u\,\exists y \in u\,(x \subseteq y \wedge x \in y \wedge
\forall z \in y\,(z \in x \vee z = x))$ of Infinity. -/
def inf2IntFormula : IntFormula 1 :=
  IntFormula.allMem (0 : Fin 1)
    (IntFormula.exMem (0 : Fin 2)
      (IntFormula.and
        (IntFormula.and (IntFormula.subset (1 : Fin 3) 2) (IntFormula.mem (1 : Fin 3) 2))
        (IntFormula.allMem (2 : Fin 3)
          (IntFormula.or (IntFormula.mem (3 : Fin 4) 1) (IntFormula.equal (3 : Fin 4) 1)))))

/-- Intuitionistic sentence $\mathbf{Inf} :\equiv \exists u\,(\mathbf{Inf}_1(u) \wedge
\mathbf{Inf}_2(u))$. -/
def infIntSentence : IntFormula 0 :=
  (inf1IntFormula.and inf2IntFormula).ex

@[simp]
theorem toBoundedFormula_infIntSentence :
    infIntSentence.toBoundedFormula = infSentence :=
  rfl

private theorem exists_exMem_realizer (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    ∃ c ∈ A.separator, ∀ α : Fin n → WSet A κ,
      c ≤ A.imp (A.iExists fun u : dom (α y) ↦ A.prod (val (α y) u) (φ.eval A (Fin.snoc α u.1)))
        ((IntFormula.exMem y φ).eval A α) :=
  ⟨_, (exMem_eval_equiv A (κ := κ) y φ).2, fun α ↦ iInf_le _ α⟩

private theorem exists_allMem_realizer (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    ∃ c ∈ A.separator, ∀ α : Fin n → WSet A κ,
      c ≤ A.imp (A.iForall fun u : dom (α y) ↦ A.imp (val (α y) u) (φ.eval A (Fin.snoc α u.1)))
        ((IntFormula.allMem y φ).eval A α) :=
  ⟨_, (allMem_eval_equiv A (κ := κ) y φ).2, fun α ↦ iInf_le _ α⟩

/-- **Section 4.2.6 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 367–382)**:
$\mathbf{W} \vDash \mathbf{Inf}$. -/
theorem validInW_infSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) :
    SentenceValidInW A κ infIntSentence := by
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  obtain ⟨c_ex1, hc1, h_ex1⟩ := exists_exMem_realizer A (κ := κ) (0 : Fin 1)
    (IntFormula.allMem (1 : Fin 2) .falsum)
  obtain ⟨c_all1, ha1, h_all1⟩ := exists_allMem_realizer A (κ := κ) (1 : Fin 2)
    (.falsum : IntFormula 3)
  let body2 : IntFormula 2 :=
    IntFormula.exMem (0 : Fin 2)
      (IntFormula.and
        (IntFormula.and (IntFormula.subset (1 : Fin 3) 2) (IntFormula.mem (1 : Fin 3) 2))
        (IntFormula.allMem (2 : Fin 3)
          (IntFormula.or (IntFormula.mem (3 : Fin 4) 1) (IntFormula.equal (3 : Fin 4) 1))))
  obtain ⟨c_all2, ha2, h_all2⟩ := exists_allMem_realizer A (κ := κ) (0 : Fin 1) body2
  let body3 : IntFormula 3 :=
    IntFormula.and
      (IntFormula.and (IntFormula.subset (1 : Fin 3) 2) (IntFormula.mem (1 : Fin 3) 2))
      (IntFormula.allMem (2 : Fin 3)
        (IntFormula.or (IntFormula.mem (3 : Fin 4) 1) (IntFormula.equal (3 : Fin 4) 1)))
  obtain ⟨c_ex2, hc2, h_ex2⟩ := exists_exMem_realizer A (κ := κ) (0 : Fin 2) body3
  obtain ⟨c_sub, hsub, h_sub⟩ := exists_allMem_realizer A (κ := κ) (1 : Fin 3)
    (IntFormula.mem (Fin.last 3) (2 : Fin 3).castSucc)
  let body4 : IntFormula 4 :=
    IntFormula.or (IntFormula.mem (3 : Fin 4) 1) (IntFormula.equal (3 : Fin 4) 1)
  obtain ⟨c_all3, ha3, h_all3⟩ := exists_allMem_realizer A (κ := κ) (2 : Fin 3) body4
  let cZero : A.carrier := (churchNum 0).eval A env
  let cRho : A.carrier := rhoComb A
  let cDec : A.carrier := infDecideComb A
  let cP : A.carrier := (LTerm.pLam : LTerm A.carrier).eval A env
  let cJ1 : A.carrier := (LTerm.j1Lam : LTerm A.carrier).eval A env
  let cJ2 : A.carrier := (LTerm.j2Lam : LTerm A.carrier).eval A env
  let cE : A.carrier := (LTerm.eLam : LTerm A.carrier).eval A env
  let t1 : LTerm A.carrier :=
    .app (.const c_ex1)
      (.lam (.app (.var 0) (.app (.app (.const cP) (.const cZero))
        (.app (.const c_all1) (.const ⊤)))))
  let memId : LTerm A.carrier :=
    .lam (.lam (.app (.var 0)
      ((.app (.app LTerm.pLam (.var 0)) (.const cRho) : LTerm A.carrier).shift 0)))
  let subStep : LTerm A.carrier :=
    .app (.const c_sub) memId
  let memSucc : LTerm A.carrier :=
    .lam (.app (.var 0)
      ((.app (.app LTerm.pLam (.var 0)) (.const cRho) : LTerm A.carrier).shift 0))
  let predBranch : LTerm A.carrier :=
    .lam (.app (.var 0) (.lam (.lam (.app LTerm.j1Lam
      (.lam (.app (.var 0)
        (((.app (.app LTerm.pLam (.var 1)) (.var 0)) : LTerm A.carrier).shift 0)))))))
  let eqBranch : LTerm A.carrier :=
    .lam (.app (.var 0) (.lam (.lam (.app LTerm.j2Lam (.const cRho)))))
  let all3Body : LTerm A.carrier :=
    .lam (.app (.app (.app (.const cE)
      (.app (.app (.const cDec) (.var 1)) (.var 0))) predBranch) eqBranch)
  let all3Step : LTerm A.carrier :=
    .app (.const c_all3) all3Body
  let ex2Witness : LTerm A.carrier :=
    .app (.app LTerm.pLam (.app succTerm (.var 0)))
      (.app (.app LTerm.pLam (.app (.app LTerm.pLam subStep) memSucc)) all3Step)
  let ex2Body : LTerm A.carrier :=
    .lam (.app (.var 0) (ex2Witness.shift 0))
  let t2 : LTerm A.carrier :=
    .app (.const c_all2) (.lam (.app (.const c_ex2) ex2Body))
  let pairTerm : LTerm A.carrier := .app (.app (.const cP) t1) t2
  let realizer : LTerm A.carrier := .lam (.app (.var 0) (pairTerm.shift 0))
  have hr : realizer.ParamsIn A.separator := by
    have htop : (⊤ : A.carrier) ∈ A.separator :=
      A.separator_upper A.iComb_mem_separator le_top
    have h0 : cZero ∈ A.separator :=
      (isPure_churchNum 0).eval_mem_separator fun _ ↦ A.iComb_mem_separator
    have hp : cP ∈ A.separator :=
      LTerm.isPure_pLam.eval_mem_separator fun _ ↦ A.iComb_mem_separator
    have he : cE ∈ A.separator :=
      LTerm.isPure_eLam.eval_mem_separator fun _ ↦ A.iComb_mem_separator
    have hp_param : (LTerm.pLam : LTerm A.carrier).ParamsIn A.separator :=
      LTerm.isPure_pLam.paramsIn A.separator
    simp [realizer, pairTerm, t1, t2, ex2Body, ex2Witness, all3Step, all3Body, eqBranch,
      predBranch, memSucc, subStep, memId, succTerm, hc1, ha1, ha2, hc2, hsub, ha3, htop, h0,
      hp, he, cRho, cDec, rhoComb_mem_separator A, infDecideComb_mem_separator A,
      ((hp_param.shift 0).shift 2).shift 4, ((hp_param.shift 0).shift 1).shift 3,
      ((hp_param.shift 0).shift 5).shift 7]
  refine A.separator_upper (LTerm.eval_mem_separator hr fun _ ↦ A.iComb_mem_separator) ?_
  change realizer.eval A env ≤
    (IntFormula.ex
      (IntFormula.and
        (IntFormula.exMem (0 : Fin 1) (IntFormula.allMem (1 : Fin 2) .falsum))
        (IntFormula.allMem (0 : Fin 1) body2))).eval A ![]
  rw [IntFormula.eval_ex]
  let ωW : WSet A κ := omegaW hκ hA
  refine existsIntro_rule ωW ?_
  rw [IntFormula.eval_and]
  refine pair_rule ?_ ?_
  · -- Conjunct 1: `Inf_1(ωW)`
    refine app_rule (h_ex1 (Fin.snoc ![] ωW)) ?_
    let u0 : dom ωW := ⟨finW hκ hA 0, finW_mem_dom_omegaW hκ hA 0⟩
    simp only [Fin.snoc_zero]
    refine existsIntro_rule
      (t := .app (.app (.const cP) (.const cZero)) (.app (.const c_all1) (.const ⊤)))
      (f := fun u : dom ωW ↦ A.prod (val ωW u)
        ((IntFormula.allMem (1 : Fin 2) .falsum).eval A (Fin.snoc (Fin.snoc ![] ωW) u.1))) u0 ?_
    have hall1 := h_all1 (Fin.snoc (Fin.snoc ![] ωW) u0.1)
    change c_all1 ≤ A.imp (A.iForall fun v : dom u0.1 ↦
      A.imp (val u0.1 v)
        ((IntFormula.falsum : IntFormula 3).eval A
          (Fin.snoc (Fin.snoc (Fin.snoc ![] ωW) u0.1) v.1))) _ at hall1
    have hbot : A.iForall
        (fun v : dom u0.1 ↦
          A.imp (val u0.1 v)
            ((IntFormula.falsum : IntFormula 3).eval A
              (Fin.snoc (Fin.snoc (Fin.snoc ![] ωW) u0.1) v.1))) = ⊤ := by
      have hempty : IsEmpty (dom u0.1) := by
        dsimp only [u0]
        rw [finW, dom_empty]; exact Set.isEmpty_coe_sort.mpr rfl
      exact (iInf_of_isEmpty _).trans sInf_empty
    rw [hbot] at hall1
    have hval0 : val ωW u0 = cZero := val_omegaW hκ hA 0
    rw [hval0]
    exact pair_rule le_rfl (app_rule hall1 le_top)
  · -- Conjunct 2: `Inf_2(ωW)`
    change _ ≤ (IntFormula.allMem (0 : Fin 1) body2).eval A (Fin.snoc ![] ωW)
    refine app_rule (h_all2 (Fin.snoc ![] ωW)) ?_
    simp only [Fin.snoc_zero]
    refine le_iInf fun u ↦ ?_
    have hu_range : u.1 ∈ Set.range (finW hκ hA) := by
      have hu' : u.1 ∈ dom (omegaW hκ hA) := u.2
      rw [omegaW, dom_mkW] at hu'
      exact hu'
    obtain ⟨n, hn_eq⟩ := hu_range
    have hu_eq : u = ⟨finW hκ hA n, finW_mem_dom_omegaW hκ hA n⟩ := Subtype.ext hn_eq.symm
    subst hu_eq
    dsimp only
    rw [val_omegaW hκ hA n]
    refine lam_rule fun x hx ↦ ?_
    have hx_val : (LTerm.var 0 : LTerm A.carrier).eval A (fun r ↦ Nat.casesOn r x env) ≤
        (churchNum n).eval A env := hx
    refine app_rule (h_ex2 (Fin.snoc (Fin.snoc ![] ωW) (finW hκ hA n))) ?_
    let vSucc : dom ωW := ⟨finW hκ hA (n + 1), finW_mem_dom_omegaW hκ hA (n + 1)⟩
    refine existsIntro_rule (t := ex2Witness)
      (f := fun v : dom ωW ↦ A.prod (val ωW v)
        (body3.eval A (Fin.snoc (Fin.snoc (Fin.snoc ![] ωW) (finW hκ hA n)) v.1))) vSucc ?_
    rw [val_omegaW hκ hA (n + 1)]
    dsimp only [vSucc, ex2Witness, body3]
    rw [IntFormula.eval_and, IntFormula.eval_and]
    refine pair_rule ?_ (pair_rule (pair_rule ?_ ?_) ?_)
    · -- `ωW(vSucc) = churchNum (n + 1)` realized by `succTerm x`
      have hx_rec : (LTerm.var 0 : LTerm A.carrier).eval A
          (fun m ↦ Nat.rec x (fun k _ ↦ env k) m) ≤ (churchNum n).eval A env := hx_val
      exact (app_mono_right hx_rec).trans (succTerm_app_churchNum_le A env n)
    · -- `finW n ⊆_W finW (n + 1)`
      dsimp only [subStep]
      refine app_rule (h_sub (Fin.snoc (Fin.snoc (Fin.snoc ![] ωW) (finW hκ hA n))
        (finW hκ hA (n + 1)))) ?_
      simp only [IntFormula.eval_mem, Fin.snoc_last, Fin.snoc_castSucc]
      rw [← subsetVal_eq, subsetVal_eq]
      refine forallIntro_rule fun w ↦ lam_rule fun y hy ↦ ?_
      have hw_range : w.1 ∈ Set.range fun i : Fin n ↦ finW hκ hA i.1 := by
        let wVal : WSet A κ := w.1
        have hw' : wVal ∈ dom (finW hκ hA n) := w.2
        cases n with
        | zero => rw [finW.eq_1, dom_empty] at hw'; exact False.elim hw'
        | succ m => rw [finW.eq_2, dom_mkW] at hw'; exact hw'
      obtain ⟨i, hi_eq⟩ := hw_range
      have hw_succ : w.1 ∈ dom (finW hκ hA (n + 1)) :=
        hi_eq ▸ finW_mem_dom_succ hκ hA (Nat.lt_succ_of_lt i.2)
      have hval_eq : val (finW hκ hA (n + 1)) ⟨w.1, hw_succ⟩ = val (finW hκ hA n) w := by
        cases n with
        | zero => exact Fin.elim0 i
        | succ m =>
            have hw_w : w = ⟨finW hκ hA i.1, finW_mem_dom_succ hκ hA i.2⟩ := Subtype.ext hi_eq.symm
            subst hw_w
            change val (finW hκ hA (m + 1 + 1)) ⟨finW hκ hA i.1, _⟩ =
              val (finW hκ hA (m + 1)) ⟨finW hκ hA i.1, finW_mem_dom_succ hκ hA i.2⟩
            rw [val_finW_succ hκ hA (Nat.lt_succ_of_lt i.2), val_finW_succ hκ hA i.2]
      rw [memVal_eq]
      refine existsIntro_rule ⟨w.1, hw_succ⟩ ?_
      change _ ≤ A.prod (val (finW hκ hA (n + 1)) ⟨w.1, hw_succ⟩) (eqVal w.1 w.1)
      rw [hval_eq]
      exact pair_rule hy ((rhoComb_le_eqVal A κ).trans (iInf_le _ w.1))
    · -- `finW n ∈_W finW (n + 1)`
      have h1 : (1 : Fin 3) = (Fin.last 1).castSucc := by decide
      have h2 : (2 : Fin 3) = Fin.last 2 := by decide
      rw [IntFormula.eval_mem, h1, h2, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last, memVal_eq]
      let u_n : dom (finW hκ hA (n + 1)) :=
        ⟨finW hκ hA n, finW_mem_dom_succ hκ hA (Nat.lt_succ_self n)⟩
      refine existsIntro_rule u_n ?_
      change _ ≤ A.prod (val (finW hκ hA (n + 1)) u_n) (eqVal (finW hκ hA n) (finW hκ hA n))
      rw [val_finW_succ hκ hA (Nat.lt_succ_self n)]
      exact pair_rule hx_val ((rhoComb_le_eqVal A κ).trans (iInf_le _ (finW hκ hA n)))
    · -- `∀ z ∈ finW (n + 1), z ∈_W finW n ∨ z =_W finW n`
      refine app_rule (h_all3 (Fin.snoc (Fin.snoc (Fin.snoc ![] ωW) (finW hκ hA n))
        (finW hκ hA (n + 1))))
        (forallIntro_rule fun z ↦ lam_rule fun y hy ↦ ?_)
      have hz_range : z.1 ∈ Set.range fun i : Fin (n + 1) ↦ finW hκ hA i.1 := by
        let zVal : WSet A κ := z.1
        have hz' : zVal ∈ dom (finW hκ hA (n + 1)) := z.2
        rw [finW.eq_2, dom_mkW] at hz'
        exact hz'
      obtain ⟨m, hm_eq⟩ := hz_range
      have hz_eq : z = ⟨finW hκ hA m.1, finW_mem_dom_succ hκ hA m.2⟩ := Subtype.ext hm_eq.symm
      subst hz_eq
      have hy_val : y ≤ (churchNum m.1).eval A env := by
        have hy' : y ≤ val (finW hκ hA (n + 1)) ⟨finW hκ hA m.1, finW_mem_dom_succ hκ hA m.2⟩ := hy
        rwa [val_finW_succ hκ hA m.2] at hy'
      have hdec_mono : (.app (.app (.const cDec) (.var 1)) (.var 0) : LTerm A.carrier).eval A
          (fun r ↦ Nat.casesOn r y (fun k ↦ Nat.casesOn k x env)) ≤
          A.app (A.app (infDecideComb A) ((churchNum n : LTerm A.carrier).eval A env))
            ((churchNum m.1 : LTerm A.carrier).eval A env) := by
        simp only [LTerm.eval_app, LTerm.eval_const]
        exact (app_mono_left (app_mono_right hx_val)).trans (app_mono_right hy_val)
      have hdec := hdec_mono.trans (infDecideComb_eval_le A n m.1 (Nat.le_of_lt_succ m.2))
      change _ ≤ A.sum (memVal (finW hκ hA m.1) (finW hκ hA n))
        (eqVal (finW hκ hA m.1) (finW hκ hA n))
      refine sumElim_rule hdec (lam_rule fun q hq ↦ ?_) (lam_rule fun r hr ↦ ?_)
      · -- Left disjunct `finW m ∈_W finW n` (requires `m < n`)
        by_cases hlt : m.1 < n
        · simp only [hlt, ↓reduceIte] at hq
          let resL := A.sum (memVal (finW hκ hA m.1) (finW hκ hA n))
            (eqVal (finW hκ hA m.1) (finW hκ hA n))
          have hq_prod : (LTerm.var 0 : LTerm A.carrier).eval A
              (fun r ↦ Nat.casesOn r q (fun k ↦ Nat.casesOn k y (fun l ↦ Nat.casesOn l x env))) ≤
              A.prod ((churchNum m.1).eval A env) (rhoComb A) :=
            (hq : (LTerm.var 0 : LTerm A.carrier).eval A _ ≤ _).trans
              (pair_rule (t := churchNum m.1) (s := rhoTerm) (env := env) le_rfl le_rfl)
          have hq' : (LTerm.var 0 : LTerm A.carrier).eval A
              (fun r ↦ Nat.casesOn r q (fun k ↦ Nat.casesOn k y (fun l ↦ Nat.casesOn l x env))) ≤
              A.imp (A.imp ((churchNum m.1).eval A env) (A.imp (rhoComb A) resL)) resL :=
            hq_prod.trans
              (iInf_le (fun Z : A.carrier ↦
                A.imp (A.imp ((churchNum m.1).eval A env) (A.imp (rhoComb A) Z)) Z) resL)
          refine app_rule hq' (lam_rule fun _ hx1 ↦ lam_rule fun _ hx2 ↦ ?_)
          refine inl_rule ?_
          rw [memVal_eq]
          cases n with
          | zero => exact False.elim (Nat.not_lt_zero _ hlt)
          | succ k =>
              let u_m : dom (finW hκ hA (k + 1)) := ⟨finW hκ hA m.1, finW_mem_dom_succ hκ hA hlt⟩
              refine existsIntro_rule u_m ?_
              rw [val_finW_succ hκ hA hlt]
              exact pair_rule hx1 (hx2.trans ((rhoComb_le_eqVal A κ).trans (iInf_le _ _)))
        · simp only [hlt, ↓reduceIte] at hq
          exact (app_le_iff _ _ _).mpr (hq.trans bot_le)
      · -- Right disjunct `finW m =_W finW n`
        by_cases hlt : m.1 < n
        · simp only [hlt, ↓reduceIte] at hr
          exact (app_le_iff _ _ _).mpr (hr.trans bot_le)
        · simp only [hlt, ↓reduceIte] at hr
          have hmn_eq : m.1 = n := Nat.le_antisymm (Nat.le_of_lt_succ m.2) (Nat.not_lt.mp hlt)
          rw [hmn_eq]
          let branch : LTerm A.carrier :=
            .lam (.lam (.app (.var 0) (.app (.app LTerm.pLam (.var 1)) (.var 2))))
          let b := branch.eval A (fun r ↦ Nat.casesOn r (rhoComb A) (fun _ ↦ A.iComb))
          let resR := A.sum (memVal (finW hκ hA n) (finW hκ hA n))
            (eqVal (finW hκ hA n) (finW hκ hA n))
          have hr' : (LTerm.var 0 : LTerm A.carrier).eval A
              (fun j ↦ Nat.casesOn j r (fun k ↦ Nat.casesOn k y (fun l ↦ Nat.casesOn l x env))) ≤
              A.imp (A.imp b (A.imp b resR)) resR :=
            (hr : (LTerm.var 0 : LTerm A.carrier).eval A _ ≤ _).trans
              (iInf_le (fun Z : A.carrier ↦ A.imp (A.imp b (A.imp b Z)) Z) resR)
          refine app_rule hr' (lam_rule fun _ _ ↦ lam_rule fun _ _ ↦ ?_)
          exact inr_rule ((rhoComb_le_eqVal A κ).trans (iInf_le _ (finW hκ hA n)))

end Infinity

end Papers.arxiv_2301_11740
