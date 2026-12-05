module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastián Urciuoli, "A Formal Proof of the Strong Normalization Theorem for System T in Agda",
arXiv:2303.13258 (EPTCS 376, 2023, pp. 81-99, DOI: 10.4204/EPTCS.376.8),
https://arxiv.org/abs/2303.13258. Original paper copyright (c) 2023 Sebastián Urciuoli, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_13258/README.md. -/

public import Papers.arxiv_2303_13258.Alpha
public import PaperLib.Logic.ProofTheory.AbstractRewriting
import Mathlib.Tactic.ByContra

/-!
# Parameterized Reduction, Alpha-Commutativity, and Strong Normalization

This module formalizes the parameterized reduction theory and accessibility-based strong
normalization of the lambda calculus framework.

## Main declarations

- `Papers.arxiv_2303_13258.RedStep`: syntactic closure of an arbitrary contraction relation
  `contr : Term C → Term C → Prop` under abstraction and left/right application.
- `Papers.arxiv_2303_13258.BetaContraction`, `Papers.arxiv_2303_13258.BetaStep`: inductive
  beta-contraction and its syntactic closure (beta-reduction).
- `Papers.arxiv_2303_13258.not_betaStep_subst_iota_example`: explicit counterexample showing
  that strict substitution compatibility fails for `BetaStep` under canonical binder renaming.
- `Papers.arxiv_2303_13258.CompatSubst`, `Papers.arxiv_2303_13258.CommAlpha`,
  `Papers.arxiv_2303_13258.PreservesFresh`: alpha-compatibility with substitution,
  alpha-commutativity, and freshness preservation.
- `Papers.arxiv_2303_13258.preservesFresh_redStep`,
  `Papers.arxiv_2303_13258.compatSubst_redStep`,
  `Papers.arxiv_2303_13258.commAlpha_redStep`: lifting freshness preservation, substitution
  compatibility, and alpha-commutativity from any contraction relation to its syntactic closure.
- `Papers.arxiv_2303_13258.preservesFresh_betaContraction`,
  `Papers.arxiv_2303_13258.compatSubst_betaContraction`,
  `Papers.arxiv_2303_13258.commAlpha_betaContraction`,
  `Papers.arxiv_2303_13258.betaContraction_props`,
  `Papers.arxiv_2303_13258.compatSubst_betaStep`,
  `Papers.arxiv_2303_13258.commAlpha_betaStep`: freshness preservation, alpha-compatibility with
  substitution, and alpha-commutativity for beta-contraction and beta-reduction.
- `Papers.arxiv_2303_13258.StrongNorm`, `Papers.arxiv_2303_13258.StrongNorm.inversion_app`,
  `Papers.arxiv_2303_13258.StrongNorm.closure_alpha`: accessibility characterization of strong
  normalization (reusing `Relation.IsNormalizingAt` from
  `PaperLib.Logic.ProofTheory.AbstractRewriting`), inversion on applications, and closure under
  alpha-conversion.
- `Papers.arxiv_2303_13258.strongNorm_betaStep_id`,
  `Papers.arxiv_2303_13258.not_strongNorm_betaStep_omega`: positive and negative strong
  normalization benchmark examples on pure lambda terms.

## Source correspondence

- `main.tex` (`arXiv:2303.13258`, EPTCS 376, 2023):
  -  (lines 390–508): `RedStep`, `BetaContraction`, `BetaStep`,
    `not_betaStep_subst_iota_example`, `CompatSubst`, `CommAlpha`, `PreservesFresh`,
    `preservesFresh_redStep`, `compatSubst_redStep`, `commAlpha_redStep`, `betaContraction_props`.
  - : `RedStep`.
  - : `BetaContraction`.
  - : `BetaStep`.
  - : `CompatSubst`.
  - : `CommAlpha`.
  - , :
    `preservesFresh_redStep`, `compatSubst_redStep`, `commAlpha_redStep`.
  - : `betaContraction_props`.
  - : `StrongNorm`.
  - : `StrongNorm.inversion_app`.
  - : `StrongNorm.closure_alpha`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13258

universe u

/-! ### Parameterized Reduction and Beta-Reduction -/

/-- Syntactic closure of a contraction relation `contr` on `Term C` under lambda abstractions and
both sides of application. -/
inductive RedStep {C : Type u} (contr : Term C → Term C → Prop) : Term C → Term C → Prop where
  /-- Reduction inside the body of a lambda abstraction. -/
  | abs {x : ℕ} {M N : Term C} : RedStep contr M N → RedStep contr (.lam x M) (.lam x N)
  /-- Reduction in the function position of an application. -/
  | appL {M N P : Term C} : RedStep contr M N → RedStep contr (.app M P) (.app N P)
  /-- Reduction in the argument position of an application. -/
  | appR {M N P : Term C} : RedStep contr M N → RedStep contr (.app P M) (.app P N)
  /-- Top-level contraction step. -/
  | redex {M N : Term C} : contr M N → RedStep contr M N

/-- Inversion for `RedStep` on a constant term. -/
@[simp, grind =]
theorem redStep_k_iff {C : Type u} {contr : Term C → Term C → Prop} {c : C} {Q : Term C} :
    RedStep contr (.k c) Q ↔ contr (.k c) Q :=
  ⟨fun h ↦ by cases h with | redex hr => exact hr, RedStep.redex⟩

/-- Inversion for `RedStep` on a variable term. -/
@[simp, grind =]
theorem redStep_v_iff {C : Type u} {contr : Term C → Term C → Prop} {x : ℕ} {Q : Term C} :
    RedStep contr (.v x) Q ↔ contr (.v x) Q :=
  ⟨fun h ↦ by cases h with | redex hr => exact hr, RedStep.redex⟩

/-- Structural inversion for `RedStep` on a lambda abstraction. -/
theorem redStep_lam_iff {C : Type u} {contr : Term C → Term C → Prop} {x : ℕ}
    {M Q : Term C} :
    RedStep contr (.lam x M) Q ↔
      contr (.lam x M) Q ∨ ∃ N, Q = .lam x N ∧ RedStep contr M N := by
  constructor
  · intro h
    cases h with
    | redex hr => exact Or.inl hr
    | abs hr => exact Or.inr ⟨_, rfl, hr⟩
  · rintro (hr | ⟨N, rfl, hr⟩)
    · exact RedStep.redex hr
    · exact RedStep.abs hr

/-- Structural inversion for `RedStep` on an application. -/
theorem redStep_app_iff {C : Type u} {contr : Term C → Term C → Prop} {M N Q : Term C} :
    RedStep contr (.app M N) Q ↔
      contr (.app M N) Q ∨
        (∃ M', Q = .app M' N ∧ RedStep contr M M') ∨
        (∃ N', Q = .app M N' ∧ RedStep contr N N') := by
  constructor
  · intro h
    cases h with
    | redex hr => exact Or.inl hr
    | appL hr => exact Or.inr (Or.inl ⟨_, rfl, hr⟩)
    | appR hr => exact Or.inr (Or.inr ⟨_, rfl, hr⟩)
  · rintro (hr | ⟨M', rfl, hr⟩ | ⟨N', rfl, hr⟩)
    · exact RedStep.redex hr
    · exact RedStep.appL hr
    · exact RedStep.appR hr

/-- Top-level beta-contraction relation `(λ x. M) N ▹β M [ N / x ]`. -/
inductive BetaContraction {C : Type u} : Term C → Term C → Prop where
  /-- Contracts a beta-redex by unary substitution into the abstraction body. -/
  | beta {x : ℕ} {M N : Term C} : BetaContraction (.app (.lam x M) N) (M.subst1 N x)

/-- Characterization of `BetaContraction` via explicit redex matching. -/
theorem betaContraction_iff {C : Type u} {M P : Term C} :
    BetaContraction M P ↔ ∃ x M' N, M = .app (.lam x M') N ∧ P = M'.subst1 N x := by
  constructor
  · intro h
    cases h with
    | beta => exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨x, M', N, rfl, rfl⟩
    exact BetaContraction.beta

@[simp]
theorem not_betaContraction_k {C : Type u} {c : C} {P : Term C} :
    ¬ BetaContraction (.k c) P := by
  intro h; cases h

@[simp]
theorem not_betaContraction_v {C : Type u} {x : ℕ} {P : Term C} :
    ¬ BetaContraction (.v x) P := by
  intro h; cases h

@[simp]
theorem not_betaContraction_lam {C : Type u} {x : ℕ} {M P : Term C} :
    ¬ BetaContraction (.lam x M) P := by
  intro h; cases h

/-- One-step beta-reduction on `Term C`, defined as the syntactic closure of `BetaContraction`.
-/
def BetaStep {C : Type u} : Term C → Term C → Prop :=
  RedStep (@BetaContraction C)

/-- Definitional expansion of `BetaStep`. -/
theorem betaStep_def {C : Type u} :
    (@BetaStep C) = RedStep (@BetaContraction C) := rfl

/-- Counterexample showing strict substitution compatibility fails for `BetaStep` under canonical
binder renaming: `M = λ v₁. (λ v₀. λ v₀. v₀) v₀` reduces in one step to `N = λ v₁. λ v₀. v₀`,
yet `M.subst Subst.iota` does not step directly to `N.subst Subst.iota`, stepping instead to a term
alpha-convertible to `N.subst Subst.iota`. -/
theorem not_betaStep_subst_iota_example :
    let M : PureTerm := .lam 1 (.app (.lam 0 (.lam 0 (.v 0))) (.v 0))
    let N : PureTerm := .lam 1 (.lam 0 (.v 0))
    BetaStep M N ∧ ¬ BetaStep (M.subst Subst.iota) (N.subst Subst.iota) ∧
      ∃ P, BetaStep (M.subst Subst.iota) P ∧ Alpha P (N.subst Subst.iota) := by
  intro M N
  have hfn0 : firstNotIn [0] = 1 := by
    have hne0 : firstNotIn [0] ≠ 0 := fun h ↦ not_mem_firstNotIn [0] (by rw [h]; simp)
    have hle1 : firstNotIn [0] ≤ 1 :=
      Nat.le_of_not_lt fun hlt ↦ (by decide : (1 : ℕ) ∉ [0]) (mem_of_lt_firstNotIn hlt)
    omega
  have hlam0 : ∀ σ : Subst Empty, (Term.lam 0 (.v 0) : PureTerm).subst σ = .lam 0 (.v 0) := by
    intro σ
    have hfv : (Term.lam 0 (.v 0) : PureTerm).fv = [] := by simp
    have hchi : chooseFresh σ (.lam 0 (.v 0)) = 0 := by
      rw [chooseFresh_def, hfv, List.flatMap_nil, firstNotIn_nil]
    rw [Term.subst_lam, hchi, Term.subst_v, Subst.update_self]
  have hlam00 : ∀ σ : Subst Empty,
      (Term.lam 0 (.lam 0 (.v 0)) : PureTerm).subst σ = .lam 0 (.lam 0 (.v 0)) := by
    intro σ
    have hfv : (Term.lam 0 (.lam 0 (.v 0)) : PureTerm).fv = [] := by simp
    have hchi : chooseFresh σ (.lam 0 (.lam 0 (.v 0))) = 0 := by
      rw [chooseFresh_def, hfv, List.flatMap_nil, firstNotIn_nil]
    rw [Term.subst_lam, hchi, hlam0]
  have hM : M.subst Subst.iota = M := by
    have hfv : M.fv = [0] := by simp [M]
    have hflat : (M.fv.flatMap fun x ↦ ((Subst.iota : Subst Empty) x).fv) = [0] := by
      rw [hfv]
      simp [Subst.iota_apply]
    have hchi : chooseFresh (Subst.iota : Subst Empty) M = 1 := by
      rw [chooseFresh_def, hflat, hfn0]
    dsimp only [M]
    rw [Term.subst_lam, hchi, Term.subst_app, hlam00, Term.subst_v,
      Subst.update_of_ne Subst.iota (by decide), Subst.iota_apply]
  have hN : N.subst Subst.iota = .lam 0 (.lam 0 (.v 0)) := by
    have hfv : N.fv = [] := by simp [N]
    have hchi : chooseFresh (Subst.iota : Subst Empty) N = 0 := by
      rw [chooseFresh_def, hfv, List.flatMap_nil, firstNotIn_nil]
    dsimp only [N]
    rw [Term.subst_lam, hchi, hlam0]
  have hredex : BetaStep M N := by
    have heq : (Term.lam 0 (.v 0) : PureTerm).subst1 (.v 0) 0 = .lam 0 (.v 0) := by
      rw [Term.subst1_def]
      exact hlam0 _
    refine RedStep.abs ?_
    conv_rhs => rw [← heq]
    exact RedStep.redex BetaContraction.beta
  refine ⟨hredex, ?_, N, ?_, ?_⟩
  · rw [hM, hN]
    intro hstep
    rw [betaStep_def, redStep_lam_iff] at hstep
    rcases hstep with hcontr | ⟨_, hEq, _⟩
    · cases hcontr
    · cases hEq
  · rw [hM]
    exact hredex
  · rw [hN]
    refine Alpha.lam (y := 0) (by simp) (by simp) ?_
    exact Alpha.refl _

/-! ### Alpha-Compatibility, Alpha-Commutativity, and Freshness Preservation -/

/-- A binary relation `r` on terms is alpha-compatible with substitution if whenever `r M N`,
`M.subst σ` steps under `r` to some `P` alpha-convertible to `N.subst σ`. -/
def CompatSubst {C : Type u} (r : Term C → Term C → Prop) : Prop :=
  ∀ {M N : Term C} {σ : Subst C}, r M N → ∃ P, r (M.subst σ) P ∧ Alpha P (N.subst σ)

/-- Definitional expansion of `CompatSubst`. -/
theorem compatSubst_def {C : Type u} (r : Term C → Term C → Prop) :
    CompatSubst r =
      (∀ {M N : Term C} {σ : Subst C}, r M N → ∃ P, r (M.subst σ) P ∧ Alpha P (N.subst σ)) :=
  rfl

/-- Equivalence characterization of `CompatSubst`. -/
@[simp, grind =]
theorem compatSubst_iff {C : Type u} {r : Term C → Term C → Prop} :
    CompatSubst r ↔
      ∀ {M N : Term C} {σ : Subst C}, r M N → ∃ P, r (M.subst σ) P ∧ Alpha P (N.subst σ) :=
  Iff.rfl

/-- A binary relation `r` on terms commutes with alpha-conversion if `Alpha M N` and `r N P` imply
the existence of `Q` with `r M Q` and `Alpha Q P`. -/
def CommAlpha {C : Type u} (r : Term C → Term C → Prop) : Prop :=
  ∀ {M N P : Term C}, Alpha M N → r N P → ∃ Q, r M Q ∧ Alpha Q P

/-- Definitional expansion of `CommAlpha`. -/
theorem commAlpha_def {C : Type u} (r : Term C → Term C → Prop) :
    CommAlpha r =
      (∀ {M N P : Term C}, Alpha M N → r N P → ∃ Q, r M Q ∧ Alpha Q P) :=
  rfl

/-- Equivalence characterization of `CommAlpha`. -/
@[simp, grind =]
theorem commAlpha_iff {C : Type u} {r : Term C → Term C → Prop} :
    CommAlpha r ↔
      ∀ {M N P : Term C}, Alpha M N → r N P → ∃ Q, r M Q ∧ Alpha Q P :=
  Iff.rfl

/-- A binary relation `r` on terms preserves freshness if every variable fresh in `M` remains fresh
in `N` whenever `r M N`. -/
def PreservesFresh {C : Type u} (r : Term C → Term C → Prop) : Prop :=
  ∀ {x : ℕ} {M N : Term C}, r M N → Fresh x M → Fresh x N

/-- Definitional expansion of `PreservesFresh`. -/
theorem preservesFresh_def {C : Type u} (r : Term C → Term C → Prop) :
    PreservesFresh r =
      (∀ {x : ℕ} {M N : Term C}, r M N → Fresh x M → Fresh x N) :=
  rfl

/-- Equivalence characterization of `PreservesFresh`. -/
@[simp, grind =]
theorem preservesFresh_iff {C : Type u} {r : Term C → Term C → Prop} :
    PreservesFresh r ↔ ∀ {x : ℕ} {M N : Term C}, r M N → Fresh x M → Fresh x N :=
  Iff.rfl

/-- If a contraction relation preserves freshness, then its syntactic closure `RedStep` preserves
freshness. -/
theorem preservesFresh_redStep {C : Type u} {contr : Term C → Term C → Prop}
    (hfresh : PreservesFresh contr) : PreservesFresh (RedStep contr) := by
  intro x M N hstep hx
  induction hstep with
  | abs _ ih =>
    rw [fresh_lam_iff] at hx ⊢
    rcases hx with rfl | hxM
    · exact Or.inl rfl
    · exact Or.inr (ih hxM)
  | appL _ ih =>
    rw [fresh_app_iff] at hx ⊢
    exact ⟨ih hx.1, hx.2⟩
  | appR _ ih =>
    rw [fresh_app_iff] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩
  | redex hc =>
    exact hfresh hc hx

/-- If a contraction relation preserves freshness and is alpha-compatible with substitution, then
its syntactic closure `RedStep` is alpha-compatible with substitution. -/
theorem compatSubst_redStep {C : Type u} {contr : Term C → Term C → Prop}
    (hfresh : PreservesFresh contr) (hcompat : CompatSubst contr) :
    CompatSubst (RedStep contr) := by
  have hstepFresh : PreservesFresh (RedStep contr) := preservesFresh_redStep hfresh
  intro M N σ hstep
  induction hstep generalizing σ with
  | @abs x M N hMN ih =>
    let y := chooseFresh σ (.lam x M)
    obtain ⟨Q, hQstep, hQα⟩ := ih (σ := Subst.update σ x (.v y))
    refine ⟨.lam y Q, ?_, ?_⟩
    · simp only [Term.subst_lam]
      exact RedStep.abs hQstep
    · have hlam : Alpha (.lam y Q) (.lam y (N.subst (Subst.update σ x (.v y)))) :=
        Alpha.lam_congr y hQα
      have hyN : FreshRestr y σ (.lam x N) := by
        intro w hw
        apply freshRestr_chooseFresh σ (.lam x M)
        by_contra hnf
        exact (fresh_iff_not_free.mp (hstepFresh (RedStep.abs hMN) (fresh_iff_not_free.mpr hnf))) hw
      exact hlam.trans (Alpha.lam_subst_comm hyN).symm
  | @appL M N P hMN ih =>
    obtain ⟨Q, hQstep, hQα⟩ := ih (σ := σ)
    exact ⟨.app Q (P.subst σ), RedStep.appL hQstep, Alpha.app hQα (Alpha.refl _)⟩
  | @appR M N P hMN ih =>
    obtain ⟨Q, hQstep, hQα⟩ := ih (σ := σ)
    exact ⟨.app (P.subst σ) Q, RedStep.appR hQstep, Alpha.app (Alpha.refl _) hQα⟩
  | redex hc =>
    obtain ⟨P, hPcontr, hPα⟩ := hcompat hc (σ := σ)
    exact ⟨P, RedStep.redex hPcontr, hPα⟩

private theorem subst1_subst1_cancel_of_fresh {C : Type u} {x y : ℕ} {M : Term C}
    (hy : Fresh y (.lam x M)) :
    (M.subst1 (.v y) x).subst1 (.v x) y = M.subst Subst.iota := by
  rw [Term.subst1_def, Term.subst1_def, subst_comp]
  apply subst_eq_of_agree
  intro w hw
  by_cases hxw : x = w
  · subst hxw
    simp
  · rw [Subst.update_of_ne Subst.iota hxw]
    have hyw : y ≠ w := fun heq ↦
      (fresh_iff_not_free.mp hy) (heq ▸ Free.lam (Ne.symm hxw) hw)
    simp [Subst.update_of_ne Subst.iota hyw]

/-- If a contraction relation preserves freshness, is alpha-compatible with substitution, and
commutes with alpha-conversion, then its syntactic closure `RedStep` commutes with
alpha-conversion. -/
theorem commAlpha_redStep {C : Type u} {contr : Term C → Term C → Prop}
    (hfresh : PreservesFresh contr) (hcompat : CompatSubst contr) (hcomm : CommAlpha contr) :
    CommAlpha (RedStep contr) := by
  have hstepFresh : PreservesFresh (RedStep contr) := preservesFresh_redStep hfresh
  have hstepCompat : CompatSubst (RedStep contr) := compatSubst_redStep hfresh hcompat
  have hmain : ∀ n : ℕ, ∀ M N P : Term C,
      M.size ≤ n → Alpha M N → RedStep contr N P → ∃ Q, RedStep contr M Q ∧ Alpha Q P := by
    intro n
    induction n with
    | zero =>
      intro M _ _ hle _ _
      exact False.elim (Nat.not_lt.mpr hle (Term.size_pos M))
    | succ n ih =>
      intro M N P hle hα hstep
      cases hstep with
      | redex hc =>
        obtain ⟨Q, hQcontr, hQα⟩ := hcomm hα hc
        exact ⟨Q, RedStep.redex hQcontr, hQα⟩
      | @appL N₁ P₁ N₂ hN₁ =>
        rcases alpha_app_right_iff.mp hα with ⟨M₁, M₂, rfl, hα₁, hα₂⟩
        have hsz₁ : M₁.size ≤ n := by
          simp only [Term.size_app] at hle
          omega
        obtain ⟨Q₁, hQ₁step, hQ₁α⟩ := ih M₁ N₁ P₁ hsz₁ hα₁ hN₁
        exact ⟨.app Q₁ M₂, RedStep.appL hQ₁step, Alpha.app hQ₁α hα₂⟩
      | @appR N₁ P₁ N₂ hN₁ =>
        rcases alpha_app_right_iff.mp hα with ⟨M₁, M₂, rfl, hα₁, hα₂⟩
        have hsz₂ : M₂.size ≤ n := by
          simp only [Term.size_app] at hle
          omega
        obtain ⟨Q₂, hQ₂step, hQ₂α⟩ := ih M₂ N₁ P₁ hsz₂ hα₂ hN₁
        exact ⟨.app M₁ Q₂, RedStep.appR hQ₂step, Alpha.app hα₁ hQ₂α⟩
      | @abs x' N₁ P₁ hN₁ =>
        rcases alpha_lam_right_iff.mp hα with ⟨x, M₁, y, rfl, hyM, hyN, hbody⟩
        obtain ⟨R₁, hR₁step, hR₁α⟩ := hstepCompat hN₁ (σ := Subst.update Subst.iota x' (.v y))
        rw [← Term.subst1_def] at hR₁step hR₁α
        have hszM₁ : (M₁.subst1 (.v y) x).size ≤ n := by
          rw [size_subst1_var]
          simp only [Term.size_lam] at hle
          omega
        obtain ⟨R₂, hR₂step, hR₂α⟩ := ih _ _ _ hszM₁ hbody hR₁step
        obtain ⟨R₃, hR₃step, hR₃α⟩ := hstepCompat hR₂step (σ := Subst.update Subst.iota y (.v x))
        rw [← Term.subst1_def] at hR₃step hR₃α
        rw [subst1_subst1_cancel_of_fresh hyM] at hR₃step
        have hsz₁ : M₁.size ≤ n := by
          simp only [Term.size_lam] at hle
          omega
        obtain ⟨Q₁, hQ₁step, hQ₁α⟩ :=
          ih M₁ (M₁.subst Subst.iota) R₃ hsz₁ (Alpha.subst_iota M₁) hR₃step
        refine ⟨.lam x Q₁, RedStep.abs hQ₁step, ?_⟩
        have hyQ : Fresh y (.lam x Q₁) := by
          rw [fresh_lam_iff] at hyM ⊢
          rcases hyM with rfl | hyM₁
          · exact Or.inl rfl
          · exact Or.inr (hstepFresh hQ₁step hyM₁)
        have hyP : Fresh y (.lam x' P₁) := by
          rw [fresh_lam_iff] at hyN ⊢
          rcases hyN with rfl | hyN₁
          · exact Or.inl rfl
          · exact Or.inr (hstepFresh hN₁ hyN₁)
        refine Alpha.lam hyQ hyP ?_
        have hxR₂ : Fresh x (.lam y R₂) := by
          rw [fresh_lam_iff]
          by_cases hxy : x = y
          · exact Or.inl hxy
          · refine Or.inr (hstepFresh hR₂step ?_)
            rw [Term.subst1_def, fresh_subst_iff]
            intro w _
            by_cases hxw : x = w
            · subst hxw; simp [hxy]
            · simp [hxw]
        have hR₂back : Alpha ((R₂.subst1 (.v x) y).subst1 (.v y) x) R₂ := by
          rw [subst1_subst1_cancel_of_fresh hxR₂]
          exact Alpha.subst_iota_left R₂
        have h1 : Alpha (Q₁.subst1 (.v y) x) (R₃.subst1 (.v y) x) :=
          hQ₁α.subst1_congr (Alpha.refl _) x
        have h2 : Alpha (R₃.subst1 (.v y) x) ((R₂.subst1 (.v x) y).subst1 (.v y) x) :=
          hR₃α.subst1_congr (Alpha.refl _) x
        exact ((h1.trans h2).trans hR₂back).trans (hR₂α.trans hR₁α)
  intro M N P hα hstep
  exact hmain M.size M N P (Nat.le_refl _) hα hstep

/-- `BetaContraction` preserves freshness. -/
theorem preservesFresh_betaContraction {C : Type u} : PreservesFresh (@BetaContraction C) := by
  intro z M N hcontr hz
  cases hcontr with
  | @beta x M' N' =>
    rw [fresh_app_iff, fresh_lam_iff] at hz
    rcases hz with ⟨hzM | hzM, hzN⟩
    · rw [Term.subst1_def, fresh_subst_iff]
      intro w _
      by_cases hxw : x = w
      · subst hxw; simpa using hzN
      · subst hzM
        simp [hxw]
    · rw [Term.subst1_def, fresh_subst_iff]
      intro w hw
      by_cases hxw : x = w
      · subst hxw; simpa using hzN
      · rw [Subst.update_of_ne Subst.iota hxw, Subst.iota_apply, fresh_v_iff]
        intro heq
        subst heq
        exact (fresh_iff_not_free.mp hzM) hw

/-- `BetaContraction` is alpha-compatible with substitution. -/
theorem compatSubst_betaContraction {C : Type u} : CompatSubst (@BetaContraction C) := by
  intro M N σ hcontr
  cases hcontr with
  | @beta x M' N' =>
    simp only [Term.subst_app, Term.subst_lam]
    exact ⟨_, BetaContraction.beta, Alpha.subst_beta_comm x M' N' σ⟩

/-- `BetaContraction` commutes with alpha-conversion. -/
theorem commAlpha_betaContraction {C : Type u} : CommAlpha (@BetaContraction C) := by
  intro M N P hα hcontr
  cases hcontr with
  | @beta x N₁ N₂ =>
    rcases alpha_app_right_iff.mp hα with ⟨M₁, M₂, rfl, hα₁, hα₂⟩
    rcases alpha_lam_right_iff.mp hα₁ with ⟨x', M₁', y, rfl, hyM, hyN, hbody⟩
    have hlam : Alpha (.lam x' M₁') (.lam x N₁) := Alpha.lam hyM hyN hbody
    exact ⟨M₁'.subst1 M₂ x', BetaContraction.beta, hlam.subst1_of_lam_alpha hα₂⟩

/-- Bundled substitution-compatibility, freshness-preservation, and alpha-commutativity properties
of beta-contraction. -/
theorem betaContraction_props {C : Type u} :
    PreservesFresh (@BetaContraction C) ∧
      CompatSubst (@BetaContraction C) ∧
      CommAlpha (@BetaContraction C) :=
  ⟨preservesFresh_betaContraction, compatSubst_betaContraction, commAlpha_betaContraction⟩

/-- One-step beta-reduction `BetaStep` is alpha-compatible with substitution. -/
theorem compatSubst_betaStep {C : Type u} : CompatSubst (@BetaStep C) :=
  compatSubst_redStep preservesFresh_betaContraction compatSubst_betaContraction

/-- One-step beta-reduction `BetaStep` commutes with alpha-conversion. -/
theorem commAlpha_betaStep {C : Type u} : CommAlpha (@BetaStep C) :=
  commAlpha_redStep preservesFresh_betaContraction compatSubst_betaContraction
    commAlpha_betaContraction

/-! ### Strongly Normalizing Terms -/

/-- A term `M` is strongly normalizing with respect to a reduction relation `r` if `M` is
accessible under `fun y x ↦ r x y`, i.e. every reduction sequence starting from `M` terminates. -/
abbrev StrongNorm {C : Type u} (r : Term C → Term C → Prop) (M : Term C) : Prop :=
  Relation.IsNormalizingAt r M

/-- Definitional expansion of `StrongNorm`. -/
theorem strongNorm_def {C : Type u} (r : Term C → Term C → Prop) (M : Term C) :
    StrongNorm r M = Relation.IsNormalizingAt r M := rfl

/-- Characterization of `StrongNorm r M` via accessibility of the converse relation. -/
theorem strongNorm_iff_acc {C : Type u} {r : Term C → Term C → Prop} {M : Term C} :
    StrongNorm r M ↔ Acc (fun y x ↦ r x y) M :=
  Relation.isNormalizingAt_iff

/-- Characterization of `StrongNorm r M` as strong normalization of all one-step reducts of `M`.
-/
theorem strongNorm_iff {C : Type u} {r : Term C → Term C → Prop} {M : Term C} :
    StrongNorm r M ↔ ∀ N, r M N → StrongNorm r N :=
  Relation.isNormalizingAt_iff_forall

/-- Introduces `StrongNorm r M` from strong normalization of every one-step `r`-reduct of `M`. -/
theorem StrongNorm.intro {C : Type u} {r : Term C → Term C → Prop} {M : Term C}
    (h : ∀ N, r M N → StrongNorm r N) : StrongNorm r M :=
  Relation.isNormalizingAt_iff_forall.mpr h

/-- Eliminates `StrongNorm r M` along a single reduction step `r M N`. -/
theorem StrongNorm.inv {C : Type u} {r : Term C → Term C → Prop} {M N : Term C}
    (hsn : StrongNorm r M) (hstep : r M N) : StrongNorm r N :=
  hsn.of_step hstep

/-- If an application `M · N` is strongly normalizing under `RedStep contr`, then both `M` and `N`
are strongly normalizing under `RedStep contr`. -/
theorem StrongNorm.inversion_app {C : Type u} {contr : Term C → Term C → Prop} {M N : Term C}
    (hsn : StrongNorm (RedStep contr) (.app M N)) :
    StrongNorm (RedStep contr) M ∧ StrongNorm (RedStep contr) N := by
  have hgen : ∀ T : Term C, StrongNorm (RedStep contr) T →
      ∀ A B : Term C, T = .app A B →
        StrongNorm (RedStep contr) A ∧ StrongNorm (RedStep contr) B := by
    intro T hT
    induction Relation.isNormalizingAt_iff.mp hT with
    | intro T hacc ih =>
      intro A B hEq
      subst hEq
      refine ⟨StrongNorm.intro fun A' hA' ↦ ?_, StrongNorm.intro fun B' hB' ↦ ?_⟩
      · have hsn' : StrongNorm (RedStep contr) (.app A' B) :=
          Relation.isNormalizingAt_iff.mpr (hacc (.app A' B) (RedStep.appL hA'))
        exact (ih (.app A' B) (RedStep.appL hA') hsn' A' B rfl).1
      · have hsn' : StrongNorm (RedStep contr) (.app A B') :=
          Relation.isNormalizingAt_iff.mpr (hacc (.app A B') (RedStep.appR hB'))
        exact (ih (.app A B') (RedStep.appR hB') hsn' A B' rfl).2
  exact hgen (.app M N) hsn M N rfl

/-- Strong normalization is closed under alpha-conversion whenever the reduction relation commutes
with alpha-conversion. -/
theorem StrongNorm.closure_alpha {C : Type u} {r : Term C → Term C → Prop}
    (hcomm : CommAlpha r) {M N : Term C} (hsn : StrongNorm r M) (hα : Alpha M N) :
    StrongNorm r N := by
  induction Relation.isNormalizingAt_iff.mp hsn generalizing N with
  | intro M hacc ih =>
    refine StrongNorm.intro fun P hNP ↦ ?_
    obtain ⟨Q, hMQ, hQα⟩ := hcomm hα hNP
    exact ih Q hMQ (Relation.isNormalizingAt_iff.mpr (hacc Q hMQ)) hQα

/-! ### Non-Triviality Benchmark Witnesses -/

/-- Positive benchmark: the identity abstraction `λ v₀. v₀` has no beta-reducts and is strongly
normalizing under `BetaStep`. -/
theorem strongNorm_betaStep_id : StrongNorm (@BetaStep Empty) (.lam 0 (.v 0)) := by
  refine StrongNorm.intro fun Q hstep ↦ ?_
  rw [betaStep_def, redStep_lam_iff] at hstep
  rcases hstep with hcontr | ⟨_, _, hstep'⟩
  · cases hcontr
  · rw [redStep_v_iff] at hstep'
    cases hstep'

/-- Negative benchmark: the self-application term `(λ v₀. v₀ v₀) (λ v₀. v₀ v₀)` reduces to an
alpha-equivalent term (in fact itself up to `Subst.iota`), so it is not strongly normalizing under
`BetaStep`. -/
theorem not_strongNorm_betaStep_omega :
    ¬ StrongNorm (@BetaStep Empty)
        (.app (.lam 0 (.app (.v 0) (.v 0))) (.lam 0 (.app (.v 0) (.v 0)))) := by
  let δ : PureTerm := .lam 0 (.app (.v 0) (.v 0))
  let Ω : PureTerm := .app δ δ
  have hstep : BetaStep Ω Ω := by
    have hsub : (Term.app (.v 0) (.v 0) : PureTerm).subst1 δ 0 = Ω := by
      rw [Term.subst1_def, Term.subst_app, Term.subst_v, Subst.update_self]
    change BetaStep (.app (.lam 0 (.app (.v 0) (.v 0))) δ) Ω
    rw [← hsub]
    exact RedStep.redex BetaContraction.beta
  intro hsn
  have hloop : ∀ T : PureTerm, StrongNorm (@BetaStep Empty) T → T = Ω → False := by
    intro T hT
    induction Relation.isNormalizingAt_iff.mp hT with
    | intro T hacc ih =>
      intro hEq
      subst hEq
      exact ih Ω hstep (Relation.isNormalizingAt_iff.mpr (hacc Ω hstep)) rfl
  exact hloop Ω hsn rfl

end Papers.arxiv_2303_13258
