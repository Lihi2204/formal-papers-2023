module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v1),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02174.Defs
public import TauCeti.Analysis.Complex.Conformal.Monodromy
public import TauCeti.Analysis.Complex.Conformal.Continuation.Trans
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.GroupTheory.Solvable
import Mathlib.Topology.Homotopy.Path
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Semantic Multivalued Elementary Germs and Logarithmic Monodromy

This module develops the semantic theory of multivalued elementary analytic germs, formal
log-depth and iterated commutator words, analytic continuation of logarithms along zero-free paths,
and invariance of logarithmic germs under commutators of base-fixing loops under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2312.02174».ElementaryGermAt`: inductive semantic relation for analytic germs
  built from constants, the identity variable, field operations, $\exp$, and arbitrary local
  analytic branches of $\log$.
* `Papers.«arxiv-2312.02174».IsElementaryGermAt`: existential predicate for elementary germs.
* `Papers.«arxiv-2312.02174».IsElementaryGermAt.of_pow_eq`: closure under all analytic $n$-th
  roots $h^{1/n}$.
* `Papers.«arxiv-2312.02174».ElementaryExpr.logDepth`,
  `Papers.«arxiv-2312.02174».iterCommWord`, `Papers.«arxiv-2312.02174».evalLoopWord`,
  `Papers.«arxiv-2312.02174».evalGroupWord`: formal log-depth and iterated commutator words.
* `Papers.«arxiv-2312.02174».ContinuesTo`: analytic continuation between germs along a path.
* `Papers.«arxiv-2312.02174».exists_log_continuation_along` and
  `Papers.«arxiv-2312.02174».log_commutator_invariant`: analytic continuation of logarithms along
  zero-free paths and invariance of logarithmic germs under commutators of base-fixing loops.
-/

public section

namespace Papers.arxiv_2312_02174

open Complex Filter Metric Set Topology

/-! ### Section 1: Semantic Multivalued Elementary Germs -/

/-- Inductive semantic relation characterizing analytic germs at `a₀` represented by an
`ElementaryExpr`, allowing arbitrary local analytic branches of the complex logarithm. -/
inductive ElementaryGermAt : ElementaryExpr → ℂ → (ℂ → ℂ) → Prop
  | const (c a₀ : ℂ) {g : ℂ → ℂ} :
      g =ᶠ[𝓝 a₀] (fun _ => c) → ElementaryGermAt (.const c) a₀ g
  | var (a₀ : ℂ) {g : ℂ → ℂ} :
      g =ᶠ[𝓝 a₀] id → ElementaryGermAt .var a₀ g
  | add {e₁ e₂ : ElementaryExpr} {a₀ : ℂ} {g₁ g₂ g : ℂ → ℂ} :
      ElementaryGermAt e₁ a₀ g₁ → ElementaryGermAt e₂ a₀ g₂ →
      g =ᶠ[𝓝 a₀] (fun z => g₁ z + g₂ z) → ElementaryGermAt (.add e₁ e₂) a₀ g
  | sub {e₁ e₂ : ElementaryExpr} {a₀ : ℂ} {g₁ g₂ g : ℂ → ℂ} :
      ElementaryGermAt e₁ a₀ g₁ → ElementaryGermAt e₂ a₀ g₂ →
      g =ᶠ[𝓝 a₀] (fun z => g₁ z - g₂ z) → ElementaryGermAt (.sub e₁ e₂) a₀ g
  | mul {e₁ e₂ : ElementaryExpr} {a₀ : ℂ} {g₁ g₂ g : ℂ → ℂ} :
      ElementaryGermAt e₁ a₀ g₁ → ElementaryGermAt e₂ a₀ g₂ →
      g =ᶠ[𝓝 a₀] (fun z => g₁ z * g₂ z) → ElementaryGermAt (.mul e₁ e₂) a₀ g
  | div {e₁ e₂ : ElementaryExpr} {a₀ : ℂ} {g₁ g₂ g : ℂ → ℂ} :
      ElementaryGermAt e₁ a₀ g₁ → ElementaryGermAt e₂ a₀ g₂ →
      g₂ a₀ ≠ 0 → g =ᶠ[𝓝 a₀] (fun z => g₁ z / g₂ z) → ElementaryGermAt (.div e₁ e₂) a₀ g
  | exp {e₁ : ElementaryExpr} {a₀ : ℂ} {g₁ g : ℂ → ℂ} :
      ElementaryGermAt e₁ a₀ g₁ →
      g =ᶠ[𝓝 a₀] (fun z => Complex.exp (g₁ z)) → ElementaryGermAt (.exp e₁) a₀ g
  | log {e₁ : ElementaryExpr} {a₀ : ℂ} {g₁ g : ℂ → ℂ} :
      ElementaryGermAt e₁ a₀ g₁ → AnalyticAt ℂ g a₀ →
      (fun z => Complex.exp (g z)) =ᶠ[𝓝 a₀] g₁ → ElementaryGermAt (.log e₁) a₀ g

/-- A germ `g` at `a₀` is elementary if it realizes some `ElementaryExpr`. -/
def IsElementaryGermAt (a₀ : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ e : ElementaryExpr, ElementaryGermAt e a₀ g

theorem isElementaryGermAt_def (a₀ : ℂ) (g : ℂ → ℂ) :
    IsElementaryGermAt a₀ g ↔ ∃ e : ElementaryExpr, ElementaryGermAt e a₀ g := Iff.rfl

private theorem analyticAt_complex_log {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z :=
  DifferentiableOn.analyticOnNhd
    (fun _ hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
    Complex.isOpen_slitPlane z hz

private theorem analyticAt_complex_exp (z : ℂ) : AnalyticAt ℂ Complex.exp z :=
  Complex.differentiable_exp.analyticAt z

/-- Every elementary germ at `a₀` is complex-analytic at `a₀`. -/
theorem ElementaryGermAt.analyticAt {e : ElementaryExpr} {a₀ : ℂ} {g : ℂ → ℂ}
    (h : ElementaryGermAt e a₀ g) : AnalyticAt ℂ g a₀ := by
  induction h with
  | const c a₀ heq => exact analyticAt_const.congr heq.symm
  | var a₀ heq => exact analyticAt_id.congr heq.symm
  | add _ _ heq ih₁ ih₂ => exact (ih₁.add ih₂).congr heq.symm
  | sub _ _ heq ih₁ ih₂ => exact (ih₁.sub ih₂).congr heq.symm
  | mul _ _ heq ih₁ ih₂ => exact (ih₁.mul ih₂).congr heq.symm
  | div _ _ hne heq ih₁ ih₂ => exact (ih₁.div ih₂ hne).congr heq.symm
  | exp _ heq ih => exact ((analyticAt_complex_exp _).comp ih).congr heq.symm
  | log _ hg _ _ => exact hg

/-- Elementary germs depend only on the local germ at `a₀`. -/
theorem ElementaryGermAt.congr {e : ElementaryExpr} {a₀ : ℂ} {g g' : ℂ → ℂ}
    (h : ElementaryGermAt e a₀ g) (hgg' : g =ᶠ[𝓝 a₀] g') : ElementaryGermAt e a₀ g' := by
  cases h with
  | const c a₀ heq => exact .const c a₀ (hgg'.symm.trans heq)
  | var a₀ heq => exact .var a₀ (hgg'.symm.trans heq)
  | add h₁ h₂ heq => exact .add h₁ h₂ (hgg'.symm.trans heq)
  | sub h₁ h₂ heq => exact .sub h₁ h₂ (hgg'.symm.trans heq)
  | mul h₁ h₂ heq => exact .mul h₁ h₂ (hgg'.symm.trans heq)
  | div h₁ h₂ hne heq => exact .div h₁ h₂ hne (hgg'.symm.trans heq)
  | exp h₁ heq => exact .exp h₁ (hgg'.symm.trans heq)
  | log h₁ hg hexp =>
      exact .log h₁ (hg.congr hgg') ((hgg'.symm.fun_comp Complex.exp).trans hexp)

/-- An elementary germ at `a₀` remains an elementary germ of the same expression at all nearby
points `a₁`. -/
theorem ElementaryGermAt.eventually_shift {e : ElementaryExpr} {a₀ : ℂ} {g : ℂ → ℂ}
    (h : ElementaryGermAt e a₀ g) : ∀ᶠ a₁ in 𝓝 a₀, ElementaryGermAt e a₁ g := by
  induction h with
  | const c a₀ heq =>
      filter_upwards [heq.eventuallyEq_nhds] with a₁ ha₁
      exact .const c a₁ ha₁
  | var a₀ heq =>
      filter_upwards [heq.eventuallyEq_nhds] with a₁ ha₁
      exact .var a₁ ha₁
  | add _ _ heq ih₁ ih₂ =>
      filter_upwards [ih₁, ih₂, heq.eventuallyEq_nhds] with a₁ h₁ h₂ ha₁
      exact .add h₁ h₂ ha₁
  | sub _ _ heq ih₁ ih₂ =>
      filter_upwards [ih₁, ih₂, heq.eventuallyEq_nhds] with a₁ h₁ h₂ ha₁
      exact .sub h₁ h₂ ha₁
  | mul _ _ heq ih₁ ih₂ =>
      filter_upwards [ih₁, ih₂, heq.eventuallyEq_nhds] with a₁ h₁ h₂ ha₁
      exact .mul h₁ h₂ ha₁
  | @div _ _ a₀ g₁ g₂ _ _ h₂ hne heq ih₁ ih₂ =>
      have hne' : ∀ᶠ a₁ in 𝓝 a₀, g₂ a₁ ≠ 0 := h₂.analyticAt.continuousAt.eventually_ne hne
      filter_upwards [ih₁, ih₂, hne', heq.eventuallyEq_nhds] with a₁ h₁ h₂' hne₁ ha₁
      exact .div h₁ h₂' hne₁ ha₁
  | exp _ heq ih =>
      filter_upwards [ih, heq.eventuallyEq_nhds] with a₁ h₁ ha₁
      exact .exp h₁ ha₁
  | log _ hg hexp ih =>
      filter_upwards [ih, hg.eventually_analyticAt, hexp.eventuallyEq_nhds] with a₁ h₁ hg₁ hexp₁
      exact .log h₁ hg₁ hexp₁

/-- Composition of elementary germs realizes the syntactic composition `e₁.comp e₂`. -/
theorem ElementaryGermAt.comp {e₁ e₂ : ElementaryExpr} {a₀ : ℂ} {g₁ g₂ : ℂ → ℂ}
    (h₁ : ElementaryGermAt e₁ (g₂ a₀) g₁) (h₂ : ElementaryGermAt e₂ a₀ g₂) :
    ElementaryGermAt (e₁.comp e₂) a₀ (g₁ ∘ g₂) := by
  have hcont : ContinuousAt g₂ a₀ := h₂.analyticAt.continuousAt
  generalize hb : g₂ a₀ = b₀ at h₁
  induction h₁ generalizing a₀ with
  | const c _ heq =>
      subst hb
      exact .const c a₀ (heq.comp_tendsto hcont)
  | var _ heq =>
      subst hb
      exact h₂.congr (heq.comp_tendsto hcont).symm
  | add _ _ heq ih₁ ih₂ =>
      subst hb
      exact .add (ih₁ h₂ hcont rfl) (ih₂ h₂ hcont rfl) (heq.comp_tendsto hcont)
  | sub _ _ heq ih₁ ih₂ =>
      subst hb
      exact .sub (ih₁ h₂ hcont rfl) (ih₂ h₂ hcont rfl) (heq.comp_tendsto hcont)
  | mul _ _ heq ih₁ ih₂ =>
      subst hb
      exact .mul (ih₁ h₂ hcont rfl) (ih₂ h₂ hcont rfl) (heq.comp_tendsto hcont)
  | div _ _ hne heq ih₁ ih₂ =>
      subst hb
      exact .div (ih₁ h₂ hcont rfl) (ih₂ h₂ hcont rfl) hne (heq.comp_tendsto hcont)
  | exp _ heq ih =>
      subst hb
      exact .exp (ih h₂ hcont rfl) (heq.comp_tendsto hcont)
  | log _ hg₁ hexp ih =>
      subst hb
      exact .log (ih h₂ hcont rfl) (hg₁.comp h₂.analyticAt) (hexp.comp_tendsto hcont)

private theorem exists_analyticAt_log_of_ne_zero {g : ℂ → ℂ} {a₀ : ℂ}
    (hg : AnalyticAt ℂ g a₀) (hne : g a₀ ≠ 0) :
    ∃ ℓ : ℂ → ℂ, AnalyticAt ℂ ℓ a₀ ∧ (fun z => Complex.exp (ℓ z)) =ᶠ[𝓝 a₀] g := by
  let ℓ : ℂ → ℂ := fun z => Complex.log (g a₀) + Complex.log (g z / g a₀)
  have h1 : g a₀ / g a₀ ∈ Complex.slitPlane := by
    rw [div_self hne]
    exact Complex.one_mem_slitPlane
  have hdiv_ana : AnalyticAt ℂ (fun z => g z / g a₀) a₀ := hg.div analyticAt_const hne
  have hℓ_ana : AnalyticAt ℂ ℓ a₀ :=
    analyticAt_const.add (AnalyticAt.comp_of_eq (analyticAt_complex_log h1) hdiv_ana rfl)
  have hmem : ∀ᶠ z in 𝓝 a₀, g z / g a₀ ∈ Complex.slitPlane :=
    hdiv_ana.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h1)
  refine ⟨ℓ, hℓ_ana, ?_⟩
  filter_upwards [hmem] with z hz
  have hz' : g z / g a₀ ≠ 0 := Complex.slitPlane_ne_zero hz
  dsimp only [ℓ]
  rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_log hz', mul_div_cancel₀ _ hne]

/-- Closure of elementary germs under analytic $n$-th roots ($n \neq 0$) at nonvanishing points. -/
theorem IsElementaryGermAt.of_pow_eq {a₀ : ℂ} {g h : ℂ → ℂ} {n : ℕ} (hn : n ≠ 0)
    (hh : IsElementaryGermAt a₀ h) (hg : AnalyticAt ℂ g a₀)
    (hpow : (fun z => (g z) ^ n) =ᶠ[𝓝 a₀] h) (hgz : g a₀ ≠ 0) :
    IsElementaryGermAt a₀ g := by
  rcases hh with ⟨e, he⟩
  obtain ⟨ℓ, hℓ_ana, hℓ_exp⟩ := exists_analyticAt_log_of_ne_zero hg hgz
  let L : ℂ → ℂ := fun z => (n : ℂ) * ℓ z
  have hL_ana : AnalyticAt ℂ L a₀ := analyticAt_const.mul hℓ_ana
  have hL_exp : (fun z => Complex.exp (L z)) =ᶠ[𝓝 a₀] h := by
    refine (EventuallyEq.trans ?_ hpow)
    filter_upwards [hℓ_exp] with z hz
    dsimp only [L]
    rw [Complex.exp_nat_mul, hz]
  have hL_elem : ElementaryGermAt (.log e) a₀ L := .log he hL_ana hL_exp
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hℓ_elem : ElementaryGermAt (.mul (.const (n : ℂ)⁻¹) (.log e)) a₀ ℓ :=
    .mul (.const _ a₀ EventuallyEq.rfl) hL_elem (Eventually.of_forall fun z => by
      dsimp only [L]
      rw [← mul_assoc, inv_mul_cancel₀ hnC, one_mul])
  exact ⟨.exp (.mul (.const (n : ℂ)⁻¹) (.log e)), .exp hℓ_elem hℓ_exp.symm⟩

/-- `doubleExp` is an elementary germ at every point `z₀ ∈ ℂ`. -/
theorem isElementaryGermAt_doubleExp (z₀ : ℂ) : IsElementaryGermAt z₀ doubleExp := by
  refine ⟨doubleExpExpr, ?_⟩
  rw [doubleExpExpr_def]
  have hvar : ElementaryGermAt .var z₀ id := .var z₀ EventuallyEq.rfl
  have hexp1 : ElementaryGermAt (.exp .var) z₀ Complex.exp := .exp hvar EventuallyEq.rfl
  exact .exp hexp1 (Eventually.of_forall fun z => doubleExp_apply z)

/-- `doubleLog` realizes `doubleLogExpr` wherever `x₀` and `Complex.log x₀` lie in the slit
plane. -/
theorem ElementaryGermAt.of_eval_doubleLog {x₀ : ℂ} (hx₀ : x₀ ∈ Complex.slitPlane)
    (hlog : Complex.log x₀ ∈ Complex.slitPlane) :
    ElementaryGermAt doubleLogExpr x₀ doubleLog := by
  rw [doubleLogExpr_def]
  have hvar : ElementaryGermAt .var x₀ id := .var x₀ EventuallyEq.rfl
  have hlog1_ana : AnalyticAt ℂ Complex.log x₀ := analyticAt_complex_log hx₀
  have hlog1_exp : (fun z => Complex.exp (Complex.log z)) =ᶠ[𝓝 x₀] id := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx₀] with z hz
    exact Complex.exp_log (Complex.slitPlane_ne_zero hz)
  have hlog1 : ElementaryGermAt (.log .var) x₀ Complex.log := .log hvar hlog1_ana hlog1_exp
  have hlog2_ana : AnalyticAt ℂ doubleLog x₀ := by
    have hcomp : AnalyticAt ℂ (Complex.log ∘ Complex.log) x₀ :=
      (analyticAt_complex_log hlog).comp hlog1_ana
    exact hcomp.congr (Eventually.of_forall fun z => (doubleLog_apply z).symm)
  have hlog2_exp : (fun z => Complex.exp (doubleLog z)) =ᶠ[𝓝 x₀] Complex.log := by
    have hmem : ∀ᶠ z in 𝓝 x₀, Complex.log z ∈ Complex.slitPlane :=
      hlog1_ana.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hlog)
    filter_upwards [hmem] with z hz
    rw [doubleLog_apply]
    exact Complex.exp_log (Complex.slitPlane_ne_zero hz)
  exact .log hlog1 hlog2_ana hlog2_exp

/-! ### Section 2: Log-Depth and Iterated Commutator Words -/

/-- The nesting depth of logarithms in an `ElementaryExpr`. -/
@[expose]
def ElementaryExpr.logDepth : ElementaryExpr → ℕ
  | .const _ => 0
  | .var => 0
  | .add e₁ e₂ => max e₁.logDepth e₂.logDepth
  | .sub e₁ e₂ => max e₁.logDepth e₂.logDepth
  | .mul e₁ e₂ => max e₁.logDepth e₂.logDepth
  | .div e₁ e₂ => max e₁.logDepth e₂.logDepth
  | .exp e₁ => e₁.logDepth
  | .log e₁ => e₁.logDepth + 1

@[simp] theorem ElementaryExpr.logDepth_const (c : ℂ) :
    (ElementaryExpr.const c).logDepth = 0 := rfl
@[simp] theorem ElementaryExpr.logDepth_var : ElementaryExpr.var.logDepth = 0 := rfl
@[simp] theorem ElementaryExpr.logDepth_add (e₁ e₂ : ElementaryExpr) :
    (ElementaryExpr.add e₁ e₂).logDepth = max e₁.logDepth e₂.logDepth := rfl
@[simp] theorem ElementaryExpr.logDepth_sub (e₁ e₂ : ElementaryExpr) :
    (ElementaryExpr.sub e₁ e₂).logDepth = max e₁.logDepth e₂.logDepth := rfl
@[simp] theorem ElementaryExpr.logDepth_mul (e₁ e₂ : ElementaryExpr) :
    (ElementaryExpr.mul e₁ e₂).logDepth = max e₁.logDepth e₂.logDepth := rfl
@[simp] theorem ElementaryExpr.logDepth_div (e₁ e₂ : ElementaryExpr) :
    (ElementaryExpr.div e₁ e₂).logDepth = max e₁.logDepth e₂.logDepth := rfl
@[simp] theorem ElementaryExpr.logDepth_exp (e₁ : ElementaryExpr) :
    (ElementaryExpr.exp e₁).logDepth = e₁.logDepth := rfl
@[simp] theorem ElementaryExpr.logDepth_log (e₁ : ElementaryExpr) :
    (ElementaryExpr.log e₁).logDepth = e₁.logDepth + 1 := rfl

/-- A signed generator letter over `Fin N` (`true` for forward, `false` for inverse). -/
abbrev LoopLetter (N : ℕ) := Fin N × Bool

/-- A formal word in `N` loop generators and their formal inverses. -/
abbrev LoopWord (N : ℕ) := List (LoopLetter N)

/-- Evaluation of a formal word as a concatenated loop at `a₀`. -/
noncomputable def evalLoopWord {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀) :
    LoopWord N → Path a₀ a₀
  | [] => Path.refl a₀
  | (i, true) :: w => (α i).trans (evalLoopWord α w)
  | (i, false) :: w => (α i).symm.trans (evalLoopWord α w)

@[simp]
theorem evalLoopWord_nil {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀) :
    evalLoopWord α [] = Path.refl a₀ := by rfl

@[simp]
theorem evalLoopWord_cons_true {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀)
    (i : Fin N) (w : LoopWord N) :
    evalLoopWord α ((i, true) :: w) = (α i).trans (evalLoopWord α w) := by rfl

@[simp]
theorem evalLoopWord_cons_false {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀)
    (i : Fin N) (w : LoopWord N) :
    evalLoopWord α ((i, false) :: w) = (α i).symm.trans (evalLoopWord α w) := by rfl

/-- Formal inverse of a `LoopWord`. -/
def invLoopWord {N : ℕ} (w : LoopWord N) : LoopWord N :=
  (w.map fun p => (p.1, !p.2)).reverse

theorem invLoopWord_def {N : ℕ} (w : LoopWord N) :
    invLoopWord w = (w.map fun p => (p.1, !p.2)).reverse := by rfl

/-- Formal commutator `u v u⁻¹ v⁻¹` of two `LoopWord`s. -/
def commLoopWord {N : ℕ} (u v : LoopWord N) : LoopWord N :=
  u ++ v ++ invLoopWord u ++ invLoopWord v

theorem commLoopWord_def {N : ℕ} (u v : LoopWord N) :
    commLoopWord u v = u ++ v ++ invLoopWord u ++ invLoopWord v := by rfl

/-- Inclusion of `Fin (2 ^ d)` into the first half of `Fin (2 ^ (d + 1))`. -/
def leftShift {d : ℕ} (i : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
  ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩

@[simp]
theorem leftShift_val {d : ℕ} (i : Fin (2 ^ d)) : (leftShift i).1 = i.1 := by rfl

/-- Inclusion of `Fin (2 ^ d)` into the second half of `Fin (2 ^ (d + 1))`. -/
def rightShift {d : ℕ} (i : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
  ⟨i.1 + 2 ^ d, by have := i.2; rw [pow_succ]; omega⟩

@[simp]
theorem rightShift_val {d : ℕ} (i : Fin (2 ^ d)) : (rightShift i).1 = i.1 + 2 ^ d := by rfl

/-- The `d`-th balanced iterated commutator word in `2 ^ d` independent generators. -/
def iterCommWord : (d : ℕ) → LoopWord (2 ^ d)
  | 0 => [(⟨0, by decide⟩, true)]
  | d + 1 =>
      commLoopWord
        ((iterCommWord d).map fun p => (leftShift p.1, p.2))
        ((iterCommWord d).map fun p => (rightShift p.1, p.2))

@[simp]
theorem iterCommWord_zero : iterCommWord 0 = [(⟨0, by decide⟩, true)] := by rfl

theorem iterCommWord_succ (d : ℕ) :
    iterCommWord (d + 1) =
      commLoopWord
        ((iterCommWord d).map fun p => (leftShift p.1, p.2))
        ((iterCommWord d).map fun p => (rightShift p.1, p.2)) := by rfl

/-- Substitution of generators `f : Fin (2 ^ k) → Fin N` into `iterCommWord k`. -/
def subIterCommWord {N : ℕ} (k : ℕ) (f : Fin (2 ^ k) → Fin N) : LoopWord N :=
  (iterCommWord k).map fun p => (f p.1, p.2)

theorem subIterCommWord_def {N : ℕ} (k : ℕ) (f : Fin (2 ^ k) → Fin N) :
    subIterCommWord k f = (iterCommWord k).map fun p => (f p.1, p.2) := by rfl

@[simp]
theorem subIterCommWord_id (d : ℕ) : subIterCommWord d id = iterCommWord d := by
  simp [subIterCommWord]

/-- Evaluation of a `LoopWord` in any group `G`. -/
def evalGroupWord {G : Type*} [Group G] {N : ℕ} (σ : Fin N → G) : LoopWord N → G
  | [] => 1
  | (i, true) :: w => σ i * evalGroupWord σ w
  | (i, false) :: w => (σ i)⁻¹ * evalGroupWord σ w

@[simp]
theorem invLoopWord_length {N : ℕ} (w : LoopWord N) : (invLoopWord w).length = w.length := by
  simp [invLoopWord]

@[simp]
theorem iterCommWord_length (d : ℕ) : (iterCommWord d).length = 4 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [iterCommWord, commLoopWord, List.length_append, invLoopWord_length,
        List.length_map, ih, pow_succ]
      ring

@[simp]
theorem subIterCommWord_length {N : ℕ} (k : ℕ) (f : Fin (2 ^ k) → Fin N) :
    (subIterCommWord k f).length = 4 ^ k := by
  simp [subIterCommWord]

theorem subIterCommWord_succ {N : ℕ} (m : ℕ) (f : Fin (2 ^ (m + 1)) → Fin N) :
    subIterCommWord (m + 1) f =
      commLoopWord (subIterCommWord m (f ∘ leftShift)) (subIterCommWord m (f ∘ rightShift)) := by
  simp [subIterCommWord, iterCommWord, commLoopWord, invLoopWord, List.map_reverse,
    List.map_map, Function.comp_def]

@[simp]
theorem evalGroupWord_append {G : Type*} [Group G] {N : ℕ} (σ : Fin N → G)
    (u v : LoopWord N) :
    evalGroupWord σ (u ++ v) = evalGroupWord σ u * evalGroupWord σ v := by
  induction u with
  | nil => simp [evalGroupWord]
  | cons p u ih =>
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWord, ih, mul_assoc]

@[simp]
theorem evalGroupWord_invLoopWord {G : Type*} [Group G] {N : ℕ} (σ : Fin N → G)
    (w : LoopWord N) :
    evalGroupWord σ (invLoopWord w) = (evalGroupWord σ w)⁻¹ := by
  induction w with
  | nil => simp [invLoopWord, evalGroupWord]
  | cons p w ih =>
      have h1 : invLoopWord (p :: w) = invLoopWord w ++ [(p.1, !p.2)] := by
        simp [invLoopWord]
      rw [h1, evalGroupWord_append, ih]
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWord, mul_inv_rev]

@[simp]
theorem evalGroupWord_commLoopWord {G : Type*} [Group G] {N : ℕ} (σ : Fin N → G)
    (u v : LoopWord N) :
    evalGroupWord σ (commLoopWord u v) =
      evalGroupWord σ u * evalGroupWord σ v *
        (evalGroupWord σ u)⁻¹ * (evalGroupWord σ v)⁻¹ := by
  simp [commLoopWord, mul_assoc]

/-! ### Section 3: Analytic Continuation of `exp`, `inv`, `div`, `log` and Commutator Invariance -/

/-- `ContinuesTo g₀ g₁ γ` states that the germ `g₀` at `a` continues analytically along `γ` to the
germ `g₁` at `b`. -/
def ContinuesTo (g₀ g₁ : ℂ → ℂ) {a b : ℂ} (γ : Path a b) : Prop :=
  ∃ F : unitInterval → ℂ → ℂ,
    TauCeti.IsAnalyticContinuationAlong F γ Set.univ ∧
    F 0 =ᶠ[𝓝 a] g₀ ∧ F 1 =ᶠ[𝓝 b] g₁

theorem continuesTo_iff (g₀ g₁ : ℂ → ℂ) {a b : ℂ} (γ : Path a b) :
    ContinuesTo g₀ g₁ γ ↔
      ∃ F : unitInterval → ℂ → ℂ,
        TauCeti.IsAnalyticContinuationAlong F γ Set.univ ∧
        F 0 =ᶠ[𝓝 a] g₀ ∧ F 1 =ᶠ[𝓝 b] g₁ := by
  rfl

/-- Analytic continuation along a path is preserved by post-composition with `Complex.exp`. -/
theorem IsAnalyticContinuationAlong.exp {X : Type*} [TopologicalSpace X]
    {f : X → ℂ → ℂ} {γ : X → ℂ} {s : Set X}
    (hf : TauCeti.IsAnalyticContinuationAlong f γ s) :
    TauCeti.IsAnalyticContinuationAlong (fun t z => Complex.exp (f t z)) γ s :=
  ⟨hf.continuousOn, fun t ht => (analyticAt_complex_exp _).comp (hf.analyticAt t ht),
    fun t ht => (hf.locallyEq t ht).mono fun _ hu => hu.fun_comp Complex.exp⟩

/-- Analytic continuation along a path is preserved by pointwise inversion whenever the carried
germs are nowhere zero along `γ`. -/
theorem IsAnalyticContinuationAlong.inv {X : Type*} [TopologicalSpace X]
    {f : X → ℂ → ℂ} {γ : X → ℂ} {s : Set X}
    (hf : TauCeti.IsAnalyticContinuationAlong f γ s)
    (hne : ∀ t ∈ s, f t (γ t) ≠ 0) :
    TauCeti.IsAnalyticContinuationAlong (fun t z => (f t z)⁻¹) γ s :=
  ⟨hf.continuousOn, fun t ht => (hf.analyticAt t ht).inv (hne t ht),
    fun t ht => (hf.locallyEq t ht).mono fun _ hu => hu.fun_comp Inv.inv⟩

/-- Analytic continuation along a path is preserved by pointwise division whenever the denominator
germs are nowhere zero along `γ`. -/
theorem IsAnalyticContinuationAlong.div {X : Type*} [TopologicalSpace X]
    {f g : X → ℂ → ℂ} {γ : X → ℂ} {s : Set X}
    (hf : TauCeti.IsAnalyticContinuationAlong f γ s)
    (hg : TauCeti.IsAnalyticContinuationAlong g γ s)
    (hne : ∀ t ∈ s, g t (γ t) ≠ 0) :
    TauCeti.IsAnalyticContinuationAlong (fun t z => f t z / g t z) γ s := by
  have hmul := hf.mul (IsAnalyticContinuationAlong.inv hg hne)
  exact hmul.congr fun t _ => Eventually.of_forall fun z => div_eq_mul_inv (f t z) (g t z)

private theorem exists_const_add_of_exp_eq_nhds {L₁ L₂ : ℂ → ℂ} {a : ℂ}
    (hL₁ : AnalyticAt ℂ L₁ a) (hL₂ : AnalyticAt ℂ L₂ a)
    (hexp : (fun z => Complex.exp (L₁ z)) =ᶠ[𝓝 a] (fun z => Complex.exp (L₂ z))) :
    ∃ c : ℂ, L₁ =ᶠ[𝓝 a] (fun z => L₂ z + c) ∧ Complex.exp c = 1 := by
  have hsub : AnalyticAt ℂ (fun z => L₁ z - L₂ z) a := hL₁.sub hL₂
  have hopen : ∀ᶠ z in 𝓝 a,
      AnalyticAt ℂ (fun w => L₁ w - L₂ w) z ∧ Complex.exp (L₁ z) = Complex.exp (L₂ z) :=
    hsub.eventually_analyticAt.and hexp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hopen
  have hdiff : DifferentiableOn ℂ (fun z => L₁ z - L₂ z) (ball a r) :=
    fun z hz => (hball (mem_ball.mp hz)).1.differentiableAt.differentiableWithinAt
  have hderiv : ∀ z ∈ ball a r, deriv (fun w => L₁ w - L₂ w) z = 0 := by
    intro z hz
    have h1 : (fun w => Complex.exp (L₁ w - L₂ w)) =ᶠ[𝓝 z] (fun _ => (1 : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [Complex.exp_sub, (hball (mem_ball.mp hw)).2, div_self (Complex.exp_ne_zero _)]
    have hd1 : HasDerivAt (fun w => Complex.exp (L₁ w - L₂ w)) 0 z :=
      (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq h1
    have hd2 : HasDerivAt (fun w => Complex.exp (L₁ w - L₂ w))
        (Complex.exp (L₁ z - L₂ z) * deriv (fun w => L₁ w - L₂ w) z) z :=
      ((hball (mem_ball.mp hz)).1.differentiableAt.hasDerivAt).cexp
    have hmul : Complex.exp (L₁ z - L₂ z) * deriv (fun w => L₁ w - L₂ w) z = 0 :=
      hd2.unique hd1
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.exp_ne_zero _)
  have hconst : ∀ z ∈ ball a r, L₁ z - L₂ z = L₁ a - L₂ a := fun z hz =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected hdiff hderiv hz
      (mem_ball_self hr)
  refine ⟨L₁ a - L₂ a, ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have := hconst z hz
    linear_combination this
  · rw [Complex.exp_sub, (hball (mem_ball_self hr)).2, div_self (Complex.exp_ne_zero _)]

private theorem exists_analyticOnNhd_log_ball {F : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball c r)) (hr : 0 < r) (hFc : F c ≠ 0) :
    ∃ r' > 0, r' ≤ r ∧ ∃ L : ℂ → ℂ,
      AnalyticOnNhd ℂ L (ball c r') ∧ ∀ z ∈ ball c r', Complex.exp (L z) = F z := by
  have hcont : ContinuousAt (fun z => F z / F c) c :=
    (hF c (mem_ball_self hr)).continuousAt.div continuousAt_const hFc
  have h1 : F c / F c ∈ Complex.slitPlane := by
    rw [div_self hFc]
    exact Complex.one_mem_slitPlane
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.eventually (Complex.isOpen_slitPlane.mem_nhds h1))
  refine ⟨min r r₁, lt_min hr hr₁, min_le_left _ _,
    fun z => Complex.log (F c) + Complex.log (F z / F c), ?_, ?_⟩
  · intro z hz
    have hzr : z ∈ ball c r := ball_subset_ball (min_le_left _ _) hz
    have hz1 : F z / F c ∈ Complex.slitPlane :=
      hball₁ (mem_ball.mp (ball_subset_ball (min_le_right _ _) hz))
    exact analyticAt_const.add
      (AnalyticAt.comp_of_eq (analyticAt_complex_log hz1) ((hF z hzr).div analyticAt_const hFc) rfl)
  · intro z hz
    have hz1 : F z / F c ∈ Complex.slitPlane :=
      hball₁ (mem_ball.mp (ball_subset_ball (min_le_right _ _) hz))
    rw [Complex.exp_add, Complex.exp_log hFc, Complex.exp_log (Complex.slitPlane_ne_zero hz1),
      mul_div_cancel₀ _ hFc]

/-- Analytic continuation of a logarithm along any path on which the base continuation is nowhere
zero. -/
theorem exists_log_continuation_along {f : unitInterval → ℂ → ℂ} {γ : unitInterval → ℂ}
    (hf : TauCeti.IsAnalyticContinuationAlong f γ Set.univ) (hne : ∀ t, f t (γ t) ≠ 0)
    {ℓ₀ : ℂ → ℂ} (hℓ₀ : AnalyticAt ℂ ℓ₀ (γ 0))
    (hexp₀ : (fun z => Complex.exp (ℓ₀ z)) =ᶠ[𝓝 (γ 0)] f 0) :
    ∃ ℓ : unitInterval → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong ℓ γ Set.univ ∧
      ℓ 0 =ᶠ[𝓝 (γ 0)] ℓ₀ ∧
      ∀ t, (fun z => Complex.exp (ℓ t z)) =ᶠ[𝓝 (γ t)] f t := by
  obtain ⟨ρ, hρ, F, hF_ana, hF_eq, hF_loc⟩ := hf.exists_representatives isCompact_univ
  have hlocal : ∀ t : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ t ∈ U ∧
      ∃ L : ℂ → ℂ, (∀ u ∈ U, AnalyticAt ℂ L (γ u)) ∧
        ∀ u ∈ U, (fun z => Complex.exp (L z)) =ᶠ[𝓝 (γ u)] f u := by
    intro t
    have hFt_ne : F t (γ t) ≠ 0 := by
      rw [(hF_eq t trivial).eq_of_nhds]
      exact hne t
    obtain ⟨r', hr', hr'ρ, L, hL_ana, hL_exp⟩ :=
      exists_analyticOnNhd_log_ball (hF_ana t trivial) hρ hFt_ne
    have hγ_cont : ContinuousAt γ t :=
      (hf.continuousOn t trivial).continuousAt Filter.univ_mem
    have hmem : ∀ᶠ u in 𝓝 t,
        γ u ∈ ball (γ t) r' ∧ EqOn (F u) (F t) (ball (γ t) ρ) := by
      have hloc' : ∀ᶠ u in 𝓝 t, EqOn (F u) (F t) (ball (γ t) ρ) := by
        simpa [nhdsWithin_univ] using hF_loc t trivial
      exact (hγ_cont.eventually (isOpen_ball.mem_nhds (mem_ball_self hr'))).and hloc'
    obtain ⟨U, hU_sub, hU_open, htU⟩ := _root_.mem_nhds_iff.mp hmem
    refine ⟨U, hU_open, htU, L, fun u hu => hL_ana _ (hU_sub hu).1, fun u hu => ?_⟩
    have hball_u : ball (γ t) r' ∈ 𝓝 (γ u) := isOpen_ball.mem_nhds (hU_sub hu).1
    have h1 : (fun z => Complex.exp (L z)) =ᶠ[𝓝 (γ u)] F t :=
      eventuallyEq_of_mem hball_u hL_exp
    have h2 : F t =ᶠ[𝓝 (γ u)] F u :=
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds (ball_subset_ball hr'ρ (hU_sub hu).1))
        (hU_sub hu).2).symm
    exact (h1.trans h2).trans (hF_eq u trivial)
  choose U hU_open htU L hL_ana hL_exp using hlocal
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open
    (fun t _ => Set.mem_iUnion.mpr ⟨t, htU t⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNR]
    have h1 : 1 < (N : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ] at hN
    linarith
  have hpiece : ∀ k : ℕ, k < N →
      ∃ G : ℂ → ℂ,
        let s := {t : unitInterval | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N}
        TauCeti.IsAnalyticContinuationAlong (fun _ => G) γ s ∧
        ∀ t ∈ s, (fun z => Complex.exp (G z)) =ᶠ[𝓝 (γ t)] f t := by
    intro k hk
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hkN : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hNR), ?_⟩
      rw [div_le_one hNR]
      exact_mod_cast le_of_lt hk
    let tk : unitInterval := ⟨(k : ℝ) / N, hkN⟩
    obtain ⟨t₀, ht₀⟩ := hleb tk trivial
    refine ⟨L t₀, ?_, ?_⟩
    · refine TauCeti.IsAnalyticContinuationAlong.const (hf.continuousOn.mono (subset_univ _)) ?_
      intro u hu
      have hu_ball : u ∈ ball tk δ := by
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have hdiff : (u : ℝ) - (k : ℝ) / N ≤ 1 / N := by
          have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
          linarith [hu.2]
        exact lt_of_le_of_lt hdiff hstep_lt
      exact hL_ana t₀ u (ht₀ hu_ball)
    · intro u hu
      have hu_ball : u ∈ ball tk δ := by
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have hdiff : (u : ℝ) - (k : ℝ) / N ≤ 1 / N := by
          have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
          linarith [hu.2]
        exact lt_of_le_of_lt hdiff hstep_lt
      exact hL_exp t₀ u (ht₀ hu_ball)
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ ℓ : unitInterval → ℂ → ℂ,
        let s := {t : unitInterval | (t : ℝ) ≤ (k : ℝ) / N}
        TauCeti.IsAnalyticContinuationAlong ℓ γ s ∧
        ℓ 0 =ᶠ[𝓝 (γ 0)] ℓ₀ ∧
        ∀ t ∈ s, (fun z => Complex.exp (ℓ t z)) =ᶠ[𝓝 (γ t)] f t := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨fun _ => ℓ₀, ?_, EventuallyEq.rfl, ?_⟩
        · refine TauCeti.IsAnalyticContinuationAlong.const (hf.continuousOn.mono (subset_univ _)) ?_
          intro t ht
          have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
          subst ht0
          exact hℓ₀
        · intro t ht
          have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
          subst ht0
          exact hexp₀
    | succ k ih =>
        intro hkN
        obtain ⟨ℓ_prev, hprev_cont, hprev0, hprev_exp⟩ := ih (Nat.le_of_succ_le hkN)
        obtain ⟨G, hG_cont, hG_exp⟩ := hpiece k (Nat.lt_of_succ_le hkN)
        have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
        have htk_mem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hNR), ?_⟩
          rw [div_le_one hNR]
          exact_mod_cast Nat.le_of_succ_le hkN
        let tk : unitInterval := ⟨(k : ℝ) / N, htk_mem⟩
        have htk_prev : tk ∈ {t : unitInterval | (t : ℝ) ≤ (k : ℝ) / N} := le_refl ((k : ℝ) / N)
        have htk_next : tk ∈ {t : unitInterval |
            (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} := by
          refine ⟨le_refl _, ?_⟩
          have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          exact div_le_div_of_nonneg_right hk1 (le_of_lt hNR)
        obtain ⟨c, hc_eq, hc_exp⟩ := exists_const_add_of_exp_eq_nhds
          (hprev_cont.analyticAt tk htk_prev) (hG_cont.analyticAt tk htk_next)
          ((hprev_exp tk htk_prev).trans (hG_exp tk htk_next).symm)
        let G' : ℂ → ℂ := fun z => G z + c
        let ℓ_new : unitInterval → ℂ → ℂ :=
          fun t => if (t : ℝ) ≤ (k : ℝ) / N then ℓ_prev t else G'
        let A : Set unitInterval := {t : unitInterval | (t : ℝ) ≤ (k : ℝ) / N}
        let B : Set unitInterval :=
          {t : unitInterval | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N}
        have hA_closed : IsClosed A := isClosed_le continuous_subtype_val continuous_const
        have hB_closed : IsClosed B :=
          (isClosed_le continuous_const continuous_subtype_val).inter
            (isClosed_le continuous_subtype_val continuous_const)
        have hAB : A ∪ B = {t : unitInterval | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} := by
          ext t
          simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]
          constructor
          · rintro (ht | ⟨_, ht⟩)
            · have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
              exact le_trans ht (div_le_div_of_nonneg_right hk1 (le_of_lt hNR))
            · exact ht
          · intro ht
            rcases le_total (t : ℝ) ((k : ℝ) / N) with hle | hge
            · exact Or.inl hle
            · exact Or.inr ⟨hge, ht⟩
        have hcont_A : TauCeti.IsAnalyticContinuationAlong ℓ_new γ A :=
          hprev_cont.congr fun t ht => by
            have ht' : (t : ℝ) ≤ (k : ℝ) / N := ht
            simp only [ℓ_new, ht', ↓reduceIte]
            exact EventuallyEq.rfl
        have hG'_cont : TauCeti.IsAnalyticContinuationAlong (fun _ => G') γ B :=
          hG_cont.add (TauCeti.IsAnalyticContinuationAlong.const
            (hf.continuousOn.mono (subset_univ _)) fun _ _ => analyticAt_const)
        have hcont_B : TauCeti.IsAnalyticContinuationAlong ℓ_new γ B :=
          hG'_cont.congr fun t ht => by
            dsimp only [ℓ_new]
            split_ifs with hle
            · have hteq : t = tk := Subtype.ext (le_antisymm hle ht.1)
              subst hteq
              exact hc_eq
            · rfl
        have hcont_AB : TauCeti.IsAnalyticContinuationAlong ℓ_new γ (A ∪ B) :=
          hcont_A.union hcont_B hA_closed hB_closed
        rw [hAB] at hcont_AB
        refine ⟨ℓ_new, hcont_AB, ?_, ?_⟩
        · dsimp only [ℓ_new]
          have h0le : ((0 : unitInterval) : ℝ) ≤ (k : ℝ) / N :=
            div_nonneg (Nat.cast_nonneg k) (le_of_lt hNR)
          split_ifs
          exact hprev0
        · intro t ht
          dsimp only [ℓ_new]
          split_ifs with hle
          · exact hprev_exp t hle
          · have htB : t ∈ B := ⟨le_of_not_ge hle, ht⟩
            filter_upwards [hG_exp t htB] with z hz
            dsimp only [G']
            rw [Complex.exp_add, hc_exp, mul_one, hz]
  obtain ⟨ℓ, hℓ_cont, hℓ0, hℓ_exp⟩ := hind N (le_refl N)
  have huniv : {t : unitInterval | (t : ℝ) ≤ (N : ℝ) / N} = Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [div_self (Nat.cast_ne_zero.mpr (ne_of_gt hNpos))]
    exact t.2.2
  rw [huniv] at hℓ_cont
  exact ⟨ℓ, hℓ_cont, hℓ0, fun t => hℓ_exp t (by rw [huniv]; trivial)⟩

/-- Left germ congruence for `ContinuesTo`. -/
theorem ContinuesTo.congr_left {g₀ g₀' g₁ : ℂ → ℂ} {a b : ℂ} {γ : Path a b}
    (h : ContinuesTo g₀ g₁ γ) (heq : g₀ =ᶠ[𝓝 a] g₀') : ContinuesTo g₀' g₁ γ := by
  rcases h with ⟨F, hF, h0, h1⟩
  exact ⟨F, hF, h0.trans heq, h1⟩

/-- Right germ congruence for `ContinuesTo`. -/
theorem ContinuesTo.congr_right {g₀ g₁ g₁' : ℂ → ℂ} {a b : ℂ} {γ : Path a b}
    (h : ContinuesTo g₀ g₁ γ) (heq : g₁ =ᶠ[𝓝 b] g₁') : ContinuesTo g₀ g₁' γ := by
  rcases h with ⟨F, hF, h0, h1⟩
  exact ⟨F, hF, h0, h1.trans heq⟩

/-- Constant analytic continuation along the trivial path `Path.refl a`. -/
theorem ContinuesTo.refl {g₀ : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g₀ a) :
    ContinuesTo g₀ g₀ (Path.refl a) :=
  ⟨fun _ => g₀,
    TauCeti.IsAnalyticContinuationAlong.const (Path.refl a).continuous.continuousOn
      (fun _ _ => hg),
    EventuallyEq.rfl, EventuallyEq.rfl⟩

/-- Reversing the path reverses `ContinuesTo`. -/
theorem ContinuesTo.symm {g₀ g₁ : ℂ → ℂ} {a b : ℂ} {γ : Path a b}
    (h : ContinuesTo g₀ g₁ γ) : ContinuesTo g₁ g₀ γ.symm := by
  rcases h with ⟨F, hF, h0, h1⟩
  refine ⟨F ∘ unitInterval.symm, ?_, ?_, ?_⟩
  · exact hF.reparam unitInterval.continuous_symm.continuousOn (mapsTo_univ _ _)
  · simpa using h1
  · simpa using h0

/-- Concatenation of paths composes `ContinuesTo`. -/
theorem ContinuesTo.trans {g₀ g₁ g₂ : ℂ → ℂ} {a b c : ℂ}
    {p : Path a b} {q : Path b c}
    (hp : ContinuesTo g₀ g₁ p) (hq : ContinuesTo g₁ g₂ q) :
    ContinuesTo g₀ g₂ (p.trans q) := by
  rcases hp with ⟨F, hF, hF0, hF1⟩
  rcases hq with ⟨G, hG, hG0, hG1⟩
  refine ⟨TauCeti.transFamily F G, hF.trans hG (hF1.trans hG0.symm), ?_, ?_⟩
  · simpa [TauCeti.transFamily_zero] using hF0
  · simpa [TauCeti.transFamily_one] using hG1

/-- Decomposition of `ContinuesTo` along a concatenated path `p.trans q`. -/
theorem ContinuesTo.of_trans {g₀ g₂ : ℂ → ℂ} {a b c : ℂ}
    {p : Path a b} {q : Path b c}
    (h : ContinuesTo g₀ g₂ (p.trans q)) :
    ∃ g₁, ContinuesTo g₀ g₁ p ∧ ContinuesTo g₁ g₂ q := by
  rcases h with ⟨H, hH, hH0, hH1⟩
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid0 : Set.projIcc (0 : ℝ) 1 zero_le_one (((0 : unitInterval) : ℝ) / 2) = 0 := by
    have hmem : ((0 : unitInterval) : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [Set.projIcc_of_mem _ hmem]
    apply Subtype.ext; norm_num
  have hmid1 : Set.projIcc (0 : ℝ) 1 zero_le_one (((1 : unitInterval) : ℝ) / 2) = mid := by
    have hmem : ((1 : unitInterval) : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [Set.projIcc_of_mem _ hmem]
    apply Subtype.ext; norm_num [mid]
  have hmid2 :
      Set.projIcc (0 : ℝ) 1 zero_le_one ((((0 : unitInterval) : ℝ) + 1) / 2) = mid := by
    have hmem : (((0 : unitInterval) : ℝ) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [Set.projIcc_of_mem _ hmem]
    apply Subtype.ext; norm_num [mid]
  have hmid3 :
      Set.projIcc (0 : ℝ) 1 zero_le_one ((((1 : unitInterval) : ℝ) + 1) / 2) = 1 := by
    have hmem : (((1 : unitInterval) : ℝ) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [Set.projIcc_of_mem _ hmem]
    apply Subtype.ext; norm_num
  refine ⟨H mid,
    ⟨fun t => H (Set.projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / 2)), hH.left_of_trans, ?_, ?_⟩,
    ⟨fun t => H (Set.projIcc (0 : ℝ) 1 zero_le_one (((t : ℝ) + 1) / 2)), hH.right_of_trans,
      ?_, ?_⟩⟩
  · dsimp only; rw [hmid0]; exact hH0
  · dsimp only; rw [hmid1]
  · dsimp only; rw [hmid2]
  · dsimp only; rw [hmid3]; exact hH1

/-- Uniqueness of the terminal germ of an analytic continuation along `γ`. -/
theorem ContinuesTo.unique {g₀ g₁ g₂ : ℂ → ℂ} {a b : ℂ} {γ : Path a b}
    (h₁ : ContinuesTo g₀ g₁ γ) (h₂ : ContinuesTo g₀ g₂ γ) : g₁ =ᶠ[𝓝 b] g₂ := by
  rcases h₁ with ⟨F₁, hF₁, hF₁0, hF₁1⟩
  rcases h₂ with ⟨F₂, hF₂, hF₂0, hF₂1⟩
  have hstart : F₁ 0 =ᶠ[𝓝 (γ 0)] F₂ 0 := by
    simpa [γ.source] using hF₁0.trans hF₂0.symm
  have hend : F₁ 1 =ᶠ[𝓝 (γ 1)] F₂ 1 :=
    hF₁.eventuallyEq hF₂ isPreconnected_univ trivial trivial hstart
  rw [γ.target] at hend
  exact hF₁1.symm.trans (hend.trans hF₂1)

/-- Adding a constant commutes with `ContinuesTo`. -/
theorem ContinuesTo.const_add {g₀ g₁ : ℂ → ℂ} {a b : ℂ} {γ : Path a b} (c : ℂ)
    (h : ContinuesTo g₀ g₁ γ) :
    ContinuesTo (fun z => g₀ z + c) (fun z => g₁ z + c) γ := by
  rcases h with ⟨F, hF, h0, h1⟩
  refine ⟨fun t z => F t z + c,
    hF.add (TauCeti.IsAnalyticContinuationAlong.const γ.continuous.continuousOn
      fun _ _ => analyticAt_const),
    h0.mono fun z hz => by dsimp only; rw [hz],
    h1.mono fun z hz => by dsimp only; rw [hz]⟩

/-- Post-composing with `Complex.exp` preserves `ContinuesTo`. -/
theorem ContinuesTo.exp {g₀ g₁ : ℂ → ℂ} {a b : ℂ} {γ : Path a b}
    (h : ContinuesTo g₀ g₁ γ) :
    ContinuesTo (fun z => Complex.exp (g₀ z)) (fun z => Complex.exp (g₁ z)) γ := by
  rcases h with ⟨F, hF, h0, h1⟩
  exact ⟨fun t z => Complex.exp (F t z), IsAnalyticContinuationAlong.exp hF,
    h0.fun_comp Complex.exp, h1.fun_comp Complex.exp⟩

/-- Pointwise addition of germs preserves `ContinuesTo`. -/
theorem ContinuesTo.add {g₀ g₁ h₀ h₁ : ℂ → ℂ} {a b : ℂ} {γ : Path a b}
    (hg : ContinuesTo g₀ g₁ γ) (hh : ContinuesTo h₀ h₁ γ) :
    ContinuesTo (fun z => g₀ z + h₀ z) (fun z => g₁ z + h₁ z) γ := by
  rcases hg with ⟨F, hF, hF0, hF1⟩
  rcases hh with ⟨G, hG, hG0, hG1⟩
  exact ⟨F + G, hF.add hG, hF0.add hG0, hF1.add hG1⟩

/-- Pointwise subtraction of germs preserves `ContinuesTo`. -/
theorem ContinuesTo.sub {g₀ g₁ h₀ h₁ : ℂ → ℂ} {a b : ℂ} {γ : Path a b}
    (hg : ContinuesTo g₀ g₁ γ) (hh : ContinuesTo h₀ h₁ γ) :
    ContinuesTo (fun z => g₀ z - h₀ z) (fun z => g₁ z - h₁ z) γ := by
  rcases hg with ⟨F, hF, hF0, hF1⟩
  rcases hh with ⟨G, hG, hG0, hG1⟩
  exact ⟨F - G, hF.sub hG, hF0.sub hG0, hF1.sub hG1⟩

/-- Pointwise multiplication of germs preserves `ContinuesTo`. -/
theorem ContinuesTo.mul {g₀ g₁ h₀ h₁ : ℂ → ℂ} {a b : ℂ} {γ : Path a b}
    (hg : ContinuesTo g₀ g₁ γ) (hh : ContinuesTo h₀ h₁ γ) :
    ContinuesTo (fun z => g₀ z * h₀ z) (fun z => g₁ z * h₁ z) γ := by
  rcases hg with ⟨F, hF, hF0, hF1⟩
  rcases hh with ⟨G, hG, hG0, hG1⟩
  exact ⟨F * G, hF.mul hG, hF0.mul hG0, hF1.mul hG1⟩

/-- If a loop `γ` fixes `g₀` and `h₀` (`h₀ a ≠ 0`) and `g₀ / h₀` continues along `γ`, then `γ`
fixes `g₀ / h₀`. -/
theorem ContinuesTo.div_self_of_continuesAlong {g₀ h₀ : ℂ → ℂ} {a : ℂ} {γ : Path a a}
    (hg : ContinuesTo g₀ g₀ γ) (hh : ContinuesTo h₀ h₀ γ) (ha : h₀ a ≠ 0)
    (hdiv : TauCeti.ContinuesAlong (fun z => g₀ z / h₀ z) γ) :
    ContinuesTo (fun z => g₀ z / h₀ z) (fun z => g₀ z / h₀ z) γ := by
  obtain ⟨F, hF, hF0⟩ := TauCeti.continuesAlong_iff_exists.mp hdiv
  have hq : ContinuesTo (fun z => g₀ z / h₀ z) (F 1) γ :=
    ⟨F, hF, by simpa using hF0, EventuallyEq.rfl⟩
  have hh_ana : AnalyticAt ℂ h₀ a := by
    rcases hh with ⟨G, hG, hG0, _⟩
    have hG0_ana : AnalyticAt ℂ (G 0) a := by simpa using hG.analyticAt 0 trivial
    exact hG0_ana.congr hG0
  have hdiv_mul : (fun z => (g₀ z / h₀ z) * h₀ z) =ᶠ[𝓝 a] g₀ := by
    filter_upwards [hh_ana.continuousAt.eventually_ne ha] with z hz
    exact div_mul_cancel₀ _ hz
  have heq1 : (fun z => F 1 z * h₀ z) =ᶠ[𝓝 a] g₀ :=
    ((hq.mul hh).congr_left hdiv_mul).unique hg
  have heq2 : F 1 =ᶠ[𝓝 a] (fun z => g₀ z / h₀ z) := by
    filter_upwards [heq1, hh_ana.continuousAt.eventually_ne ha] with z hz hzne
    exact eq_div_of_mul_eq hzne hz
  exact hq.congr_right heq2

theorem continuesTo_evalLoopWord_append {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀)
    (u v : LoopWord N) (g₀ g₂ : ℂ → ℂ) :
    ContinuesTo g₀ g₂ (evalLoopWord α (u ++ v)) ↔
      ∃ g₁, ContinuesTo g₀ g₁ (evalLoopWord α u) ∧ ContinuesTo g₁ g₂ (evalLoopWord α v) := by
  induction u generalizing g₀ with
  | nil =>
      constructor
      · intro h
        have hg₀ : AnalyticAt ℂ g₀ a₀ := by
          rcases h with ⟨F, hF, h0, _⟩
          have ha : AnalyticAt ℂ (F 0) a₀ := by simpa [evalLoopWord] using hF.analyticAt 0 trivial
          exact ha.congr h0
        exact ⟨g₀, .refl hg₀, h⟩
      · rintro ⟨g₁, h1, h2⟩
        have heq : g₀ =ᶠ[𝓝 a₀] g₁ := by
          rcases h1 with ⟨F, hF, h0, h1'⟩
          have ha : AnalyticAt ℂ (F 0) a₀ := by simpa [evalLoopWord] using hF.analyticAt 0 trivial
          have ha' : ∀ t ∈ (Set.univ : Set unitInterval),
              AnalyticAt ℂ (F 0) (evalLoopWord α [] t) := fun t _ => by
            simpa [evalLoopWord] using ha
          have hconst := hF.eventuallyEq
            (TauCeti.IsAnalyticContinuationAlong.const (evalLoopWord α []).continuous.continuousOn
              ha')
            isPreconnected_univ (a := (0 : unitInterval)) (b := (1 : unitInterval))
            trivial trivial EventuallyEq.rfl
          rw [(evalLoopWord α []).target] at hconst
          exact h0.symm.trans (hconst.symm.trans h1')
        exact h2.congr_left heq.symm
  | cons p u ih =>
      rcases p with ⟨i, _ | _⟩
      · simp only [List.cons_append, evalLoopWord]
        constructor
        · intro h
          obtain ⟨gm, hm1, hm2⟩ := h.of_trans
          obtain ⟨g₁, hu, hv⟩ := (ih gm).mp hm2
          exact ⟨g₁, hm1.trans hu, hv⟩
        · rintro ⟨g₁, h1, h2⟩
          obtain ⟨gm, hm1, hm2⟩ := h1.of_trans
          exact hm1.trans ((ih gm).mpr ⟨g₁, hm2, h2⟩)
      · simp only [List.cons_append, evalLoopWord]
        constructor
        · intro h
          obtain ⟨gm, hm1, hm2⟩ := h.of_trans
          obtain ⟨g₁, hu, hv⟩ := (ih gm).mp hm2
          exact ⟨g₁, hm1.trans hu, hv⟩
        · rintro ⟨g₁, h1, h2⟩
          obtain ⟨gm, hm1, hm2⟩ := h1.of_trans
          exact hm1.trans ((ih gm).mpr ⟨g₁, hm2, h2⟩)

theorem continuesTo_evalLoopWord_invLoopWord {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀)
    (w : LoopWord N) (g₀ g₁ : ℂ → ℂ) :
    ContinuesTo g₀ g₁ (evalLoopWord α (invLoopWord w)) ↔
      ContinuesTo g₁ g₀ (evalLoopWord α w) := by
  induction w generalizing g₀ g₁ with
  | nil =>
      simp only [invLoopWord, List.map_nil, List.reverse_nil, evalLoopWord]
      constructor <;> intro h
      · exact h.symm
      · exact h.symm
  | cons p w ih =>
      have hinv : invLoopWord (p :: w) = invLoopWord w ++ [(p.1, !p.2)] := by
        simp [invLoopWord]
      rw [hinv, continuesTo_evalLoopWord_append]
      rcases p with ⟨i, b⟩
      have hsingle : ∀ g' g'',
          ContinuesTo g' g'' (evalLoopWord α [(i, !b)]) ↔
            ContinuesTo g'' g' (if b then α i else (α i).symm) := by
        intro g' g''
        have htr : ∀ {x y : ℂ} (γ : Path x y) (g₀ g₁ : ℂ → ℂ),
            ContinuesTo g₀ g₁ (γ.trans (Path.refl y)) ↔ ContinuesTo g₀ g₁ γ := by
          intro x y γ g₀ g₁
          constructor
          · intro h
            obtain ⟨gm, h1, h2⟩ := h.of_trans
            have heq : gm =ᶠ[𝓝 y] g₁ := by
              have ha : AnalyticAt ℂ gm y := by
                rcases h2 with ⟨F, hF, h0, _⟩
                have hF0 : AnalyticAt ℂ (F 0) y := by
                  simpa using hF.analyticAt 0 trivial
                exact hF0.congr h0
              exact (ContinuesTo.refl ha).unique h2
            exact h1.congr_right heq
          · intro h
            have ha : AnalyticAt ℂ g₁ y := by
              rcases h with ⟨F, hF, _, h1⟩
              have hF1 : AnalyticAt ℂ (F 1) y := by
                simpa using hF.analyticAt 1 trivial
              exact hF1.congr h1
            exact h.trans (.refl ha)
        cases b
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, evalLoopWord]
          rw [htr (α i) g' g'']
          constructor <;> intro h
          · exact h.symm
          · have hs : ContinuesTo g' g'' (α i).symm.symm := h.symm
            rw [Path.symm_symm] at hs
            exact hs
        · simp only [Bool.not_true, ↓reduceIte, evalLoopWord]
          rw [htr (α i).symm g' g'']
          constructor <;> intro h
          · have hs : ContinuesTo g'' g' (α i).symm.symm := h.symm
            rw [Path.symm_symm] at hs
            exact hs
          · exact h.symm
      constructor
      · rintro ⟨gm, h1, h2⟩
        have h1' := (ih g₀ gm).mp h1
        have h2' := (hsingle gm g₁).mp h2
        cases b
        · exact h2'.trans h1'
        · exact h2'.trans h1'
      · intro h
        cases b
        · obtain ⟨gm, h1, h2⟩ := h.of_trans
          exact ⟨gm, (ih g₀ gm).mpr h2, (hsingle gm g₁).mpr h1⟩
        · obtain ⟨gm, h1, h2⟩ := h.of_trans
          exact ⟨gm, (ih g₀ gm).mpr h2, (hsingle gm g₁).mpr h1⟩

/-- If a germ `g₀` is fixed by both `evalLoopWord α u` and `evalLoopWord α v`, then `g₀` is
fixed by the commutator loop `evalLoopWord α (commLoopWord u v)`. -/
theorem ContinuesTo.commLoopWord {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀)
    {u v : LoopWord N} {g₀ : ℂ → ℂ}
    (hu : ContinuesTo g₀ g₀ (evalLoopWord α u))
    (hv : ContinuesTo g₀ g₀ (evalLoopWord α v)) :
    ContinuesTo g₀ g₀ (evalLoopWord α (commLoopWord u v)) := by
  have hu_inv : ContinuesTo g₀ g₀ (evalLoopWord α (invLoopWord u)) :=
    (continuesTo_evalLoopWord_invLoopWord α u g₀ g₀).mpr hu
  have hv_inv : ContinuesTo g₀ g₀ (evalLoopWord α (invLoopWord v)) :=
    (continuesTo_evalLoopWord_invLoopWord α v g₀ g₀).mpr hv
  rw [commLoopWord_def, continuesTo_evalLoopWord_append]
  refine ⟨g₀, ?_, hv_inv⟩
  rw [continuesTo_evalLoopWord_append]
  refine ⟨g₀, ?_, hu_inv⟩
  rw [continuesTo_evalLoopWord_append]
  exact ⟨g₀, hu, hv⟩

/-- **Log-Commutator Invariance**: if a germ `u₀` is fixed by both loops `evalLoopWord α u` and
`evalLoopWord α v`, and a logarithm branch `ℓ₀` (`exp ∘ ℓ₀ =ᶠ u₀`) continues along both loops,
then `ℓ₀` is fixed by the commutator loop `evalLoopWord α (commLoopWord u v)`. -/
theorem log_commutator_invariant {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀)
    {u v : LoopWord N} {u₀ ℓ₀ : ℂ → ℂ}
    (hℓ₀ : AnalyticAt ℂ ℓ₀ a₀)
    (hexp : (fun z => Complex.exp (ℓ₀ z)) =ᶠ[𝓝 a₀] u₀)
    (hu_fix : ContinuesTo u₀ u₀ (evalLoopWord α u))
    (hv_fix : ContinuesTo u₀ u₀ (evalLoopWord α v))
    (hℓu : TauCeti.ContinuesAlong ℓ₀ (evalLoopWord α u))
    (hℓv : TauCeti.ContinuesAlong ℓ₀ (evalLoopWord α v)) :
    ContinuesTo ℓ₀ ℓ₀ (evalLoopWord α (commLoopWord u v)) := by
  obtain ⟨Fu, hFu, hFu0⟩ := TauCeti.continuesAlong_iff_exists.mp hℓu
  obtain ⟨Fv, hFv, hFv0⟩ := TauCeti.continuesAlong_iff_exists.mp hℓv
  have hℓ₁_to : ContinuesTo ℓ₀ (Fu 1) (evalLoopWord α u) :=
    ⟨Fu, hFu, by simpa using hFu0, EventuallyEq.rfl⟩
  have hℓ₂_to : ContinuesTo ℓ₀ (Fv 1) (evalLoopWord α v) :=
    ⟨Fv, hFv, by simpa using hFv0, EventuallyEq.rfl⟩
  have hexp₁ : (fun z => Complex.exp (Fu 1 z)) =ᶠ[𝓝 a₀] (fun z => Complex.exp (ℓ₀ z)) :=
    ((hℓ₁_to.exp.congr_left hexp).unique hu_fix).trans hexp.symm
  have hexp₂ : (fun z => Complex.exp (Fv 1 z)) =ᶠ[𝓝 a₀] (fun z => Complex.exp (ℓ₀ z)) :=
    ((hℓ₂_to.exp.congr_left hexp).unique hv_fix).trans hexp.symm
  have hFu1_ana : AnalyticAt ℂ (Fu 1) a₀ := by simpa using hFu.analyticAt 1 trivial
  have hFv1_ana : AnalyticAt ℂ (Fv 1) a₀ := by simpa using hFv.analyticAt 1 trivial
  obtain ⟨c₁, hc₁, _⟩ := exists_const_add_of_exp_eq_nhds hFu1_ana hℓ₀ hexp₁
  obtain ⟨c₂, hc₂, _⟩ := exists_const_add_of_exp_eq_nhds hFv1_ana hℓ₀ hexp₂
  have hstep1 : ContinuesTo ℓ₀ (fun z => ℓ₀ z + c₁) (evalLoopWord α u) :=
    hℓ₁_to.congr_right hc₁
  have hstep2 : ContinuesTo (fun z => ℓ₀ z + c₁) (fun z => ℓ₀ z + (c₁ + c₂))
      (evalLoopWord α v) := by
    have := (hℓ₂_to.congr_right hc₂).const_add c₁
    exact this.congr_right (Eventually.of_forall fun z => by ring)
  have hstep3 : ContinuesTo (fun z => ℓ₀ z + (c₁ + c₂)) (fun z => ℓ₀ z + c₂)
      (evalLoopWord α (invLoopWord u)) := by
    rw [continuesTo_evalLoopWord_invLoopWord]
    exact (hstep1.const_add c₂).congr_right (Eventually.of_forall fun z => by ring)
  have hstep4 : ContinuesTo (fun z => ℓ₀ z + c₂) ℓ₀ (evalLoopWord α (invLoopWord v)) := by
    rw [continuesTo_evalLoopWord_invLoopWord]
    exact hℓ₂_to.congr_right hc₂
  rw [commLoopWord, continuesTo_evalLoopWord_append]
  refine ⟨fun z => ℓ₀ z + c₂, ?_, hstep4⟩
  rw [continuesTo_evalLoopWord_append]
  refine ⟨fun z => ℓ₀ z + (c₁ + c₂), ?_, hstep3⟩
  rw [continuesTo_evalLoopWord_append]
  exact ⟨fun z => ℓ₀ z + c₁, hstep1, hstep2⟩

end Papers.arxiv_2312_02174

end
