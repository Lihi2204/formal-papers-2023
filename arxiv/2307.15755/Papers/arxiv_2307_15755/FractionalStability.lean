module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Carmenate, Paul Bosch, Juan E.
   Nápoles, José M. Sigarreta, "Generalized Bernoulli Differential Equation", arXiv:2307.15755
   (v1), https://arxiv.org/abs/2307.15755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2307_15755.FractionalGronwall
public import Papers.arxiv_2307_15755.MultiOrderPicard

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability Theory for Generalized Fractional and Bernoulli Differential Equations

Formalizes Lyapunov stability and uniform stability (`Definition 3`), asymptotic stability,
equivalence with the Volterra fractional integral equation (`Proposition 5`), uniform stability via
the generalized fractional Gronwall inequality (`Theorem 9`), linear homogeneous stability criteria
(`Lemma 2` and `\label{b:3}`–`\label{Jlim}`), asymptotic stability of nonlinearly perturbed linear
equations (`Theorem 10`), and asymptotic stability of the generalized Bernoulli differential
equation (`Corollary 1`) from Section 2.1 of Carmenate, Bosch, Nápoles, and Sigarreta,
*Generalized Bernoulli Differential Equation* (`arXiv:2307.15755v1`).

## Main declarations

* `IsGenLocalSol`, `isGenLocalSol_def`, `isGenLocalSol_iff`, `IsGenLocalSol.mono`,
  `isGenLocalSol_iff_isMultiOrderGenLocalSol`:
  single-order generalized local fractional differential system predicate and equivalence with
  constant-order multi-order systems.
* `IsTrivialSolStable`, `IsTrivialSolUniformlyStable`, `IsTrivialSolAsymptoticallyStable`,
  `IsScalarTrivialSolStableOnIoi`, `IsScalarTrivialSolAsymptoticallyStableOnIoi`:
  Lyapunov stability, uniform stability (`Definition 3`), and asymptotic stability predicates.
* `hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegralVec`,
  `hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegral`:
  equivalence between the Cauchy problem and the Volterra integral equation (`Proposition 5`).
* `isTrivialSolUniformlyStable_of_integrable_bound`:
  uniform stability under an integrable linear growth bound (`Theorem 9`).
* `linearHomog_stable_of_bddBelow_genLocalIntegral`, `linearHomog_stable_of_liminf_gt_neg_infty`,
  `linearHomog_asymptoticallyStable_of_tendsto_atTop`,
  `linearHomog_stable_iff_bddBelow_genLocalIntegral`,
  `linearHomog_asymptoticallyStable_iff_tendsto_atTop`, `tendsto_genLocalIntegral_zero_atTop_iff`:
  necessary and sufficient integral criteria for stability and asymptotic stability of linear
  homogeneous fractional equations (`Lemma 2` and `\label{b:3}`–`\label{Jlim}`).
* `perturbedLinear_asymptoticallyStable`, `perturbedLinear_asymptoticallyStable_of_tendsto_sSup`,
  `bernoulli_trivialSol_asymptoticallyStable`, `bernoulli_trivialSol_asymptoticallyStable_npow`:
  asymptotic stability for perturbed linear systems (`Theorem 10`) and generalized Bernoulli
  equations (`Corollary 1`).

## Source correspondence

* `main.tex` (`arXiv:2307.15755v1`, Section 2.1, lines 552–746):
  * `Definition 3` (lines 557–563) and lines 677–680: `IsTrivialSolStable`,
    `IsTrivialSolUniformlyStable`, `IsTrivialSolAsymptoticallyStable`,
    `IsScalarTrivialSolStableOnIoi`, `IsScalarTrivialSolAsymptoticallyStableOnIoi`.
  * `Proposition 5` (`\label{p:equivalence}`, lines 569–578):
    `hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegralVec`,
    `hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegral`.
  * `Theorem 9` (`\label{t:boundedness1}`, lines 580–651):
    `isTrivialSolUniformlyStable_of_integrable_bound`.
  * `Lemma 2` (lines 682–692) and `\label{b:3}`–`\label{Jlim}` (lines 694–708):
    `linearHomog_stable_of_bddBelow_genLocalIntegral`, `linearHomog_stable_of_liminf_gt_neg_infty`,
    `linearHomog_asymptoticallyStable_of_tendsto_atTop`,
    `linearHomog_stable_iff_bddBelow_genLocalIntegral`,
    `linearHomog_asymptoticallyStable_iff_tendsto_atTop`,
    `tendsto_genLocalIntegral_zero_atTop_iff`.
  * `Theorem 10` (`\label{t:1}`, lines 711–739): `perturbedLinear_asymptoticallyStable`,
    `perturbedLinear_asymptoticallyStable_of_tendsto_sSup`.
  * `Corollary 1` (lines 743–745): `bernoulli_trivialSol_asymptoticallyStable`,
    `bernoulli_trivialSol_asymptoticallyStable_npow`.

## Notes

* In `main.tex` (`arXiv:2307.15755v1`, lines 699–702), the prose
  states that the trivial solution of `G_T^\alpha y + p(x) y = 0` is *stable* if and only if
  `J_{T,0}^\alpha(p)(+\infty) = +\infty`. From the explicit solution
  `y(x) = y_0 \exp(-J_{T,x_0}^\alpha p(x))`, divergence `J_{T,x_0}^\alpha(p)(+\infty) = +\infty`
  characterizes *asymptotic* stability (`linearHomog_asymptoticallyStable_iff_tendsto_atTop`),
  whereas Lyapunov stability is characterized by `J_{T,x_0}^\alpha(p)` being bounded below on
  `[x_0, \infty)` (`linearHomog_stable_iff_bddBelow_genLocalIntegral`). Both equivalences are
  formalized.
-/

@[expose] public section

namespace Papers.arxiv_2307_15755

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### 1. Stability Definitions for Fractional Differential Equations -/

section StabilityDefs

/-- A curve `x : ℝ → E` is a generalized local fractional solution of `G_T^α x(t) = F(t, x(t))` on
`J` if `HasGenLocalDerivWithinAt T α x J (F t (x t)) t` holds for every `t ∈ J`. -/
def IsGenLocalSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → ℝ → ℝ) (α : ℝ) (F : ℝ → E → E) (J : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ J, HasGenLocalDerivWithinAt T α x J (F t (x t)) t

/-- Definitional unfolding formula for `IsGenLocalSol`. -/
theorem isGenLocalSol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → ℝ → ℝ) (α : ℝ) (F : ℝ → E → E) (J : Set ℝ) (x : ℝ → E) :
    IsGenLocalSol T α F J x ↔
      ∀ t ∈ J, HasGenLocalDerivWithinAt T α x J (F t (x t)) t :=
  Iff.rfl

/-- Pointwise characterization of `IsGenLocalSol`. -/
@[simp, grind =]
theorem isGenLocalSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → ℝ → ℝ) (α : ℝ) (F : ℝ → E → E) (J : Set ℝ) (x : ℝ → E) :
    IsGenLocalSol T α F J x ↔
      ∀ t ∈ J, HasGenLocalDerivWithinAt T α x J (F t (x t)) t :=
  Iff.rfl

/-- Restricting a solution `IsGenLocalSol` to a subset `K ⊆ J`. -/
theorem IsGenLocalSol.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → ℝ → ℝ} {α : ℝ} {F : ℝ → E → E} {J K : Set ℝ} {x : ℝ → E}
    (h : IsGenLocalSol T α F J x) (hKJ : K ⊆ J) :
    IsGenLocalSol T α F K x :=
  fun t ht ↦ (h t (hKJ ht)).mono hKJ

/-- For `0 < α ≤ 1` with positive kernel `T · α` on `J`, single-order `EuclideanSpace` solutions
coincide with constant-order `IsMultiOrderGenLocalSol`. -/
theorem isGenLocalSol_iff_isMultiOrderGenLocalSol {n : ℕ} {T : ℝ → ℝ → ℝ} {α : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {J : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hTpos : ∀ ω ∈ J, 0 < T ω α) :
    IsGenLocalSol T α F J x ↔ IsMultiOrderGenLocalSol T (fun _ ↦ α) F J x := by
  rw [isGenLocalSol_iff, isMultiOrderGenLocalSol_iff_hasDerivWithinAt
    (fun _ ↦ hα0) (fun _ ↦ hα1) (fun _ ω hω ↦ hTpos ω hω)]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hd := (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 (hTpos t ht)).mp (h t ht)
    convert hd using 1; ext j; simp [scaledVectorField_apply, smul_eq_mul]
  · refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 (hTpos t ht)).mpr ?_
    convert h t ht using 1; ext j; simp [scaledVectorField_apply, smul_eq_mul]

/-- **Lyapunov stability of the trivial solution** (`Definition 3`, part 1): `F(t, 0) = 0` for all
`t ≥ a`, and for every `t₀ ≥ a` and `ε > 0` there exists `δ = δ(t₀, ε) > 0` such that any
solution `x` on `[t₀, ∞)` with `‖x(t₀)‖ < δ` satisfies `‖x(t)‖ < ε` for all `t ≥ t₀`. -/
def IsTrivialSolStable {n : ℕ} (T : ℝ → ℝ → ℝ) (α a : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t ∈ Set.Ici a, F t 0 = 0) ∧
    ∀ t₀ ∈ Set.Ici a, ∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ‖x₀‖ < δ → ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsGenLocalSol T α F (Set.Ici t₀) x → x t₀ = x₀ →
          ∀ t ∈ Set.Ici t₀, ‖x t‖ < ε

/-- Definitional unfolding formula for `IsTrivialSolStable`. -/
theorem isTrivialSolStable_def {n : ℕ} (T : ℝ → ℝ → ℝ) (α a : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsTrivialSolStable T α a F ↔
      (∀ t ∈ Set.Ici a, F t 0 = 0) ∧
        ∀ t₀ ∈ Set.Ici a, ∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n),
          ‖x₀‖ < δ → ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
            IsGenLocalSol T α F (Set.Ici t₀) x → x t₀ = x₀ →
              ∀ t ∈ Set.Ici t₀, ‖x t‖ < ε :=
  Iff.rfl

/-- **Uniform stability of the trivial solution** (`Definition 3`, part 2): `F(t, 0) = 0` for all
`t ≥ a`, and for every `ε > 0` there exists `δ = δ(ε) > 0` independent of `t₀ ≥ a` such that any
solution `x` on `[t₀, ∞)` with `‖x(t₀)‖ < δ` satisfies `‖x(t)‖ < ε` for all `t ≥ t₀`. -/
def IsTrivialSolUniformlyStable {n : ℕ} (T : ℝ → ℝ → ℝ) (α a : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t ∈ Set.Ici a, F t 0 = 0) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ t₀ ∈ Set.Ici a, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ‖x₀‖ < δ → ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsGenLocalSol T α F (Set.Ici t₀) x → x t₀ = x₀ →
          ∀ t ∈ Set.Ici t₀, ‖x t‖ < ε

/-- Definitional unfolding formula for `IsTrivialSolUniformlyStable`. -/
theorem isTrivialSolUniformlyStable_def {n : ℕ} (T : ℝ → ℝ → ℝ) (α a : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsTrivialSolUniformlyStable T α a F ↔
      (∀ t ∈ Set.Ici a, F t 0 = 0) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ t₀ ∈ Set.Ici a, ∀ x₀ : EuclideanSpace ℝ (Fin n),
          ‖x₀‖ < δ → ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
            IsGenLocalSol T α F (Set.Ici t₀) x → x t₀ = x₀ →
              ∀ t ∈ Set.Ici t₀, ‖x t‖ < ε :=
  Iff.rfl

/-- Uniform stability implies Lyapunov stability. -/
theorem IsTrivialSolUniformlyStable.isTrivialSolStable {n : ℕ} {T : ℝ → ℝ → ℝ} {α a : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsTrivialSolUniformlyStable T α a F) :
    IsTrivialSolStable T α a F := by
  refine ⟨h.1, fun t₀ ht₀ ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun x₀ hx₀ x hx hx_init t ht ↦ hstab t₀ ht₀ x₀ hx₀ x hx hx_init t ht⟩

/-- **Asymptotic stability of the trivial solution**: the trivial solution is Lyapunov stable on
`[a, ∞)` and for every `t₀ ≥ a` there exists `δ₀ > 0` such that every solution `x` on `[t₀, ∞)`
with `‖x(t₀)‖ < δ₀` satisfies `x(t) → 0` as `t → ∞`. -/
def IsTrivialSolAsymptoticallyStable {n : ℕ} (T : ℝ → ℝ → ℝ) (α a : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsTrivialSolStable T α a F ∧
    ∀ t₀ ∈ Set.Ici a, ∃ δ₀ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ‖x₀‖ < δ₀ → ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsGenLocalSol T α F (Set.Ici t₀) x → x t₀ = x₀ →
          Filter.Tendsto x Filter.atTop (𝓝 0)

/-- Definitional unfolding formula for `IsTrivialSolAsymptoticallyStable`. -/
theorem isTrivialSolAsymptoticallyStable_def {n : ℕ} (T : ℝ → ℝ → ℝ) (α a : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsTrivialSolAsymptoticallyStable T α a F ↔
      IsTrivialSolStable T α a F ∧
        ∀ t₀ ∈ Set.Ici a, ∃ δ₀ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n),
          ‖x₀‖ < δ₀ → ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
            IsGenLocalSol T α F (Set.Ici t₀) x → x t₀ = x₀ →
              Filter.Tendsto x Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- **Scalar Lyapunov stability on `(0, ∞)`**: `f(x, 0) = 0` for all `x > 0`, and for every
`x₀ > 0` and `ε > 0` there exists `δ > 0` such that any scalar solution `y` on `[x₀, ∞)` with
`|y(x₀)| < δ` satisfies `|y(x)| < ε` for all `x ≥ x₀`. -/
def IsScalarTrivialSolStableOnIoi (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioi 0, f x 0 = 0) ∧
    ∀ x₀ ∈ Set.Ioi 0, ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ,
      |y₀| < δ → ∀ y : ℝ → ℝ,
        IsGenLocalSol T α f (Set.Ici x₀) y → y x₀ = y₀ →
          ∀ x ∈ Set.Ici x₀, |y x| < ε

/-- Definitional unfolding formula for `IsScalarTrivialSolStableOnIoi`. -/
theorem isScalarTrivialSolStableOnIoi_def (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ → ℝ) :
    IsScalarTrivialSolStableOnIoi T α f ↔
      (∀ x ∈ Set.Ioi 0, f x 0 = 0) ∧
        ∀ x₀ ∈ Set.Ioi 0, ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ,
          |y₀| < δ → ∀ y : ℝ → ℝ,
            IsGenLocalSol T α f (Set.Ici x₀) y → y x₀ = y₀ →
              ∀ x ∈ Set.Ici x₀, |y x| < ε :=
  Iff.rfl

/-- **Scalar asymptotic stability on `(0, ∞)`**: the trivial solution is Lyapunov stable on
`(0, ∞)` and for every `x₀ > 0` there exists `δ₀ > 0` such that every scalar solution `y` on
`[x₀, ∞)` with `|y(x₀)| < δ₀` converges to `0` as `x → ∞`. -/
def IsScalarTrivialSolAsymptoticallyStableOnIoi (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  IsScalarTrivialSolStableOnIoi T α f ∧
    ∀ x₀ ∈ Set.Ioi 0, ∃ δ₀ > 0, ∀ y₀ : ℝ,
      |y₀| < δ₀ → ∀ y : ℝ → ℝ,
        IsGenLocalSol T α f (Set.Ici x₀) y → y x₀ = y₀ →
          Filter.Tendsto y Filter.atTop (𝓝 0)

/-- Definitional unfolding formula for `IsScalarTrivialSolAsymptoticallyStableOnIoi`. -/
theorem isScalarTrivialSolAsymptoticallyStableOnIoi_def (T : ℝ → ℝ → ℝ) (α : ℝ)
    (f : ℝ → ℝ → ℝ) :
    IsScalarTrivialSolAsymptoticallyStableOnIoi T α f ↔
      IsScalarTrivialSolStableOnIoi T α f ∧
        ∀ x₀ ∈ Set.Ioi 0, ∃ δ₀ > 0, ∀ y₀ : ℝ,
          |y₀| < δ₀ → ∀ y : ℝ → ℝ,
            IsGenLocalSol T α f (Set.Ici x₀) y → y x₀ = y₀ →
              Filter.Tendsto y Filter.atTop (𝓝 0) :=
  Iff.rfl

end StabilityDefs

/-! ### 2. Equivalence with the Volterra Fractional Integral Equation -/

section VolterraEquivalence

/-- **Equivalence between the Cauchy problem and the Volterra fractional integral equation**
(`Proposition 5`, `\label{p:equivalence}`, vector form): for `0 < α ≤ 1`, positive continuous
kernel `T · α` on an interval `I`, `t₀ ∈ I`, and continuous `F : I × E → E`, a curve `x : ℝ → E`
solves `G_T^α x(t) = F(t, x(t))` on `I` with `x(t₀) = x₀` if and only if `x` is continuous on `I`
and satisfies `x(t) = x₀ + J_{T, t₀}^α (F(·, x(·)))(t)` for all `t ∈ I`. -/
theorem hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegralVec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → ℝ → ℝ} {α t₀ : ℝ} {x₀ : E} {F : ℝ → E → E} {x : ℝ → E} {I : Set ℝ}
    (hI : I.OrdConnected) (ht₀ : t₀ ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hFcont : ContinuousOn (Function.uncurry F) (I ×ˢ Set.univ)) :
    ((∀ t ∈ I, HasGenLocalDerivWithinAt T α x I (F t (x t)) t) ∧ x t₀ = x₀) ↔
      ContinuousOn x I ∧
        ∀ t ∈ I, x t = x₀ + genLocalIntegralVec T α t₀ (fun s ↦ F s (x s)) t := by
  constructor
  · rintro ⟨hx, hxt₀⟩
    have hx_cont : ContinuousOn x I := fun t ht ↦
      ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 (hTpos t ht)).mp
        (hx t ht)).continuousWithinAt
    have hFx_cont : ContinuousOn (fun s ↦ F s (x s)) I :=
      hFcont.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, trivial⟩
    refine ⟨hx_cont, fun t ht ↦ ?_⟩
    rw [genLocalIntegralVec_of_hasGenLocalDerivWithinAt hI ht₀ ht hα0 hα1 hTcont hTpos hx hFx_cont,
      hxt₀, add_sub_cancel]
  · rintro ⟨hx_cont, hint⟩
    have hFx_cont : ContinuousOn (fun s ↦ F s (x s)) I :=
      hFcont.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, trivial⟩
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hd := hasGenLocalDerivWithinAt_genLocalIntegralVec hI ht₀ ht hα0 hα1 hTcont hTpos
        hFx_cont
      have hsum := (hasGenLocalDerivWithinAt_const (T := T) hα0 x₀ I t).linear_comb 1 1 hd
      simp only [one_smul, zero_add] at hsum
      exact hsum.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hint s hs).symm)
    · rw [hint t₀ ht₀, genLocalIntegralVec_self, add_zero]

/-- **Scalar equivalence between the Cauchy problem and the Volterra integral equation**
(`Proposition 5`, `\label{p:equivalence}`, scalar form). -/
theorem hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegral
    {T : ℝ → ℝ → ℝ} {α t₀ y₀ : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ht₀ : t₀ ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hfcont : ContinuousOn (Function.uncurry f) (I ×ˢ Set.univ)) :
    ((∀ t ∈ I, HasGenLocalDerivWithinAt T α y I (f t (y t)) t) ∧ y t₀ = y₀) ↔
      ContinuousOn y I ∧
        ∀ t ∈ I, y t = y₀ + genLocalIntegral T α t₀ (fun s ↦ f s (y s)) t := by
  simpa [genLocalIntegralVec_apply, genLocalIntegral_apply, smul_eq_mul, inv_mul_eq_div] using
    hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegralVec (E := ℝ) (x₀ := y₀) (x := y)
      hI ht₀ hα0 hα1 hTcont hTpos hfcont

end VolterraEquivalence

/-! ### 3. Uniform Stability via Fractional Gronwall Inequality -/

section GronwallStability

/-- **Uniform stability via the generalized fractional Gronwall inequality** (`Theorem 9`,
`\label{t:boundedness1}`): if `0 < α ≤ 1`, `T · α` is positive and continuous on `[a, ∞)`, `F` is
continuous on `[a, ∞) × ℝ^n` with `F(t, 0) = 0` and `‖F(t, x)‖ ≤ k(t) ‖x‖` for a continuous
function `k` with `∫_a^∞ (k(t) / T(t, α)) dt < ∞`, then the trivial solution `x ≡ 0` of
`G_T^α x(t) = F(t, x(t))` is uniformly stable on `[a, ∞)`. -/
theorem isTrivialSolUniformlyStable_of_integrable_bound {n : ℕ} {T : ℝ → ℝ → ℝ} {α a : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {k : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici a))
    (hTpos : ∀ ω ∈ Set.Ici a, 0 < T ω α)
    (hFcont : ContinuousOn (Function.uncurry F) (Set.Ici a ×ˢ Set.univ))
    (hF0 : ∀ t ∈ Set.Ici a, F t 0 = 0)
    (hk_cont : ContinuousOn k (Set.Ici a))
    (hbound : ∀ t ∈ Set.Ici a, ∀ x : EuclideanSpace ℝ (Fin n), ‖F t x‖ ≤ k t * ‖x‖)
    (hint : IntegrableOn (fun t ↦ k t / T t α) (Set.Ici a) volume) :
    IsTrivialSolUniformlyStable T α a F := by
  refine ⟨hF0, fun ε hε ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, zero_lt_one, fun _ _ _ _ x _ _ t _ ↦ by simpa [Subsingleton.elim (x t) 0] using hε⟩
  have hk_nonneg : ∀ t ∈ Set.Ici a, 0 ≤ k t := fun t ht ↦ by
    let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
    have he₀ : 0 < ‖e₀‖ := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_pos]; simp [e₀, Nat.pos_of_ne_zero hn]
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hbound t ht e₀)) he₀
  let N : ℝ := ∫ ω in Set.Ici a, k ω / T ω α
  let δ : ℝ := Real.exp (-N) * ε
  refine ⟨δ, mul_pos (Real.exp_pos (-N)) hε, fun t₀ ht₀ x₀ hx₀ x hx_sol hx_init t ht ↦ ?_⟩
  have hsub_t₀ : Set.Ici t₀ ⊆ Set.Ici a := Set.Ici_subset_Ici.mpr ht₀
  have hvol := (hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegralVec ordConnected_Ici
    Set.self_mem_Ici hα0 hα1 (hTcont.mono hsub_t₀) (fun ω hω ↦ hTpos ω (hsub_t₀ hω))
    (hFcont.mono (Set.prod_mono hsub_t₀ Set.Subset.rfl))).mp ⟨hx_sol, hx_init⟩
  have hx_cont : ContinuousOn x (Set.Ici t₀) := hvol.1
  have hIcc_sub : Set.Icc t₀ t ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hT_Icc_cont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc t₀ t) :=
    hTcont.mono (hIcc_sub.trans hsub_t₀)
  have hT_Icc_pos : ∀ ω ∈ Set.Icc t₀ t, 0 < T ω α :=
    fun ω hω ↦ hTpos ω (hsub_t₀ (hIcc_sub hω))
  have hk_Icc_cont : ContinuousOn k (Set.Icc t₀ t) := hk_cont.mono (hIcc_sub.trans hsub_t₀)
  have hineq : ∀ s ∈ Set.Icc t₀ t,
      ‖x s‖ ≤ ‖x₀‖ + 1 * genLocalIntegral T α t₀ (fun ω ↦ k ω * ‖x ω‖) s := fun s hs ↦ by
    have hs_int := intervalIntegrable_inv_smul_of_continuousOn ordConnected_Ici
      Set.self_mem_Ici hs.1
      ((hFcont.mono (Set.prod_mono hsub_t₀ Set.Subset.rfl)).comp
        (continuousOn_id.prodMk hx_cont) fun ω hω ↦ ⟨hω, trivial⟩)
      (hTcont.mono hsub_t₀) (fun ω hω ↦ (hTpos ω (hsub_t₀ hω)).ne')
    have hnorm_le : ‖genLocalIntegralVec T α t₀ (fun ω ↦ F ω (x ω)) s‖ ≤
        genLocalIntegral T α t₀ (fun ω ↦ k ω * ‖x ω‖) s := by
      rw [genLocalIntegralVec_apply, genLocalIntegral_apply]
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
        (intervalIntegral.integral_mono_on hs.1 hs_int.norm
          (intervalIntegrable_div_kernel_of_continuousOn ordConnected_Ici Set.self_mem_Ici hs.1
            ((hk_cont.mono hsub_t₀).mul hx_cont.norm) (hTcont.mono hsub_t₀)
            fun ω hω ↦ (hTpos ω (hsub_t₀ hω)).ne') fun ω hω ↦ ?_)
      have hω_a : ω ∈ Set.Ici a := hsub_t₀ hω.1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hTpos ω hω_a)), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hbound ω hω_a (x ω)) (hTpos ω hω_a).le
    calc
      ‖x s‖ = ‖x₀ + genLocalIntegralVec T α t₀ (fun ω ↦ F ω (x ω)) s‖ := by rw [hvol.2 s hs.1]
      _ ≤ ‖x₀‖ + ‖genLocalIntegralVec T α t₀ (fun ω ↦ F ω (x ω)) s‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 1 * genLocalIntegral T α t₀ (fun ω ↦ k ω * ‖x ω‖) s := by linarith
  have hgron := genLocalGronwall_le_Icc (Set.right_mem_Icc.mpr ht) hα0 hα1
    hT_Icc_cont hT_Icc_pos (hx_cont.norm.mono hIcc_sub) continuousOn_const continuousOn_const
    hk_Icc_cont (fun _ _ ↦ zero_le_one) (fun ω hω ↦ hk_nonneg ω (hsub_t₀ (hIcc_sub hω))) hineq
  let K_int : ℝ → ℝ := genLocalIntegral T α t₀ k
  have hK_cont : ContinuousOn K_int (Set.Icc t₀ t) :=
    continuousOn_genLocalIntegral ordConnected_Icc (Set.left_mem_Icc.mpr ht)
      (hk_Icc_cont.locallyIntegrableOn measurableSet_Icc) hT_Icc_cont
      fun ω hω ↦ (hT_Icc_pos ω hω).ne'
  have hloc : LocallyIntegrableOn (fun ω ↦ k ω * Real.exp (-K_int ω)) (Set.Icc t₀ t) volume :=
    (hk_Icc_cont.mul (Real.continuous_exp.comp_continuousOn
      hK_cont.neg)).locallyIntegrableOn measurableSet_Icc
  have hExp_deriv : ∀ ω ∈ Set.Icc t₀ t,
      HasGenLocalDerivWithinAt T α (fun s ↦ -Real.exp (-K_int s)) (Set.Icc t₀ t)
        (k ω * Real.exp (-K_int ω)) ω := fun ω hω ↦ by
    have hK_d := hasGenLocalDerivWithinAt_genLocalIntegral ordConnected_Icc
      (Set.left_mem_Icc.mpr ht) hω hα0 hα1 hT_Icc_cont hT_Icc_pos hk_Icc_cont
    have hd := HasDerivAt.comp_hasGenLocalDerivWithinAt_real hα0 hα1 hω (hT_Icc_pos ω hω)
      hK_d (HasDerivAt.comp (K_int ω) (Real.hasDerivAt_exp (-K_int ω))
        (hasDerivAt_neg (K_int ω))).neg
    convert hd using 1 <;> first | rfl | ring
  have hftc_val : genLocalIntegral T α t₀ (fun ω ↦ k ω * Real.exp (-K_int ω)) t =
      1 - Real.exp (-K_int t) := by
    rw [genLocalIntegral_of_hasGenLocalDerivWithinAt ordConnected_Icc
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) hα0 hα1 hT_Icc_cont hT_Icc_pos
      hExp_deriv hloc, show K_int t₀ = 0 from genLocalIntegral_self T α t₀ k,
      neg_zero, Real.exp_zero]; ring
  have hlin_c : genLocalIntegral T α t₀
      (fun ω ↦ ‖x₀‖ * k ω * Real.exp (-genLocalIntegral T α t₀ (fun u ↦ 1 * k u) ω)) t =
      ‖x₀‖ * (1 - Real.exp (-K_int t)) := by
    have h1 := genLocalIntegral_linear_comb ordConnected_Icc (Set.left_mem_Icc.mpr ht)
      (Set.right_mem_Icc.mpr ht) hloc hloc hT_Icc_cont (fun ω hω ↦ (hT_Icc_pos ω hω).ne')
      ‖x₀‖ 0
    simp only [zero_mul, add_zero] at h1
    rw [← hftc_val, ← h1]
    simp only [genLocalIntegral_apply]
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    simp only [K_int, genLocalIntegral_apply, one_mul]; ring
  have hKt_le_N : K_int t ≤ N := by
    dsimp only [K_int, N]
    rw [genLocalIntegral_apply, intervalIntegral.integral_of_le ht]
    refine setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ici fun ω hω ↦
        div_nonneg (hk_nonneg ω hω) (hTpos ω hω).le)
      (Eventually.of_forall fun ω hω ↦ ht₀.trans hω.1.le)
  have hnorm_bound : ‖x t‖ ≤ ‖x₀‖ * Real.exp N := by
    have hexp_cancel : (1 - Real.exp (-K_int t)) * Real.exp (K_int t) = Real.exp (K_int t) - 1 := by
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      ‖x t‖ ≤ ‖x₀‖ + 1 *
          genLocalIntegral T α t₀
            (fun ω ↦ ‖x₀‖ * k ω * Real.exp (-genLocalIntegral T α t₀ (fun u ↦ 1 * k u) ω)) t *
          Real.exp (genLocalIntegral T α t₀ (fun u ↦ 1 * k u) t) := hgron
      _ = ‖x₀‖ + ‖x₀‖ * ((1 - Real.exp (-K_int t)) * Real.exp (K_int t)) := by
          rw [hlin_c, show genLocalIntegral T α t₀ (fun u ↦ 1 * k u) t = K_int t by simp [K_int]]
          ring
      _ = ‖x₀‖ * Real.exp (K_int t) := by rw [hexp_cancel]; ring
      _ ≤ ‖x₀‖ * Real.exp N :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKt_le_N) (norm_nonneg x₀)
  calc
    ‖x t‖ ≤ ‖x₀‖ * Real.exp N := hnorm_bound
    _ < δ * Real.exp N := mul_lt_mul_of_pos_right hx₀ (Real.exp_pos N)
    _ = ε := by
        simp only [δ]; rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end GronwallStability

/-! ### 4. Stability Criteria for Linear Homogeneous Equations -/

section LinearHomogStability

private lemma linearHomog_sol_eqOn {T : ℝ → ℝ → ℝ} {α t₀ : ℝ} {p y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici t₀))
    (hTpos : ∀ ω ∈ Set.Ici t₀, 0 < T ω α)
    (hp : ContinuousOn p (Set.Ici t₀))
    (hy : IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀) y) :
    Set.EqOn y (fun t ↦ y t₀ * Real.exp (-genLocalIntegral T α t₀ p t)) (Set.Ici t₀) := by
  have heq := eqOn_linearGenSol_of_hasGenLocalDerivWithinAt (q := fun _ ↦ (0 : ℝ)) (y := y)
    ordConnected_Ici Set.self_mem_Ici hα0 hα1 hTcont hTpos hp continuousOn_const fun t ht ↦ by
      convert hy t ht using 1; ring
  intro t ht; simpa [linearGenSol_apply, mul_comm] using heq ht

private lemma hasGenLocalSol_linearHomog {T : ℝ → ℝ → ℝ} {α t₀ : ℝ} {p : ℝ → ℝ} (y₀ : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici t₀))
    (hTpos : ∀ ω ∈ Set.Ici t₀, 0 < T ω α)
    (hp : ContinuousOn p (Set.Ici t₀)) :
    IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀)
      (fun t ↦ y₀ * Real.exp (-genLocalIntegral T α t₀ p t)) ∧
    y₀ * Real.exp (-genLocalIntegral T α t₀ p t₀) = y₀ := by
  have hsol : linearGenSol T α t₀ p (fun _ ↦ (0 : ℝ)) y₀ =
      fun t ↦ y₀ * Real.exp (-genLocalIntegral T α t₀ p t) := by
    ext t; simp [linearGenSol_apply, mul_comm]
  refine ⟨fun t ht ↦ ?_, by simp⟩
  have hd := hasGenLocalDerivWithinAt_linearGenSol (q := fun _ ↦ (0 : ℝ))
    ordConnected_Ici Set.self_mem_Ici ht hα0 hα1 hTcont hTpos hp continuousOn_const y₀
  rw [hsol] at hd; convert hd using 1; ring

private lemma bddBelow_genLocalIntegral_of_eventually_ge {T : ℝ → ℝ → ℝ} {α t₀ : ℝ}
    {p : ℝ → ℝ} (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici t₀))
    (hTpos : ∀ ω ∈ Set.Ici t₀, 0 < T ω α) (hp : ContinuousOn p (Set.Ici t₀))
    (M₁ : ℝ) (hev : ∀ᶠ t in Filter.atTop, M₁ ≤ genLocalIntegral T α t₀ p t) :
    BddBelow (Set.range fun t : Set.Ici t₀ ↦ genLocalIntegral T α t₀ p t) := by
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hev
  let b : ℝ := max t₀ T₁
  have hP_cont : ContinuousOn (genLocalIntegral T α t₀ p) (Set.Icc t₀ b) :=
    continuousOn_genLocalIntegral ordConnected_Icc (Set.left_mem_Icc.mpr (le_max_left t₀ T₁))
      ((hp.mono Set.Icc_subset_Ici_self).locallyIntegrableOn measurableSet_Icc)
      (hTcont.mono Set.Icc_subset_Ici_self)
      fun ω hω ↦ (hTpos ω (Set.Icc_subset_Ici_self hω)).ne'
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn hP_cont).bddBelow
  refine ⟨min M₁ M₂, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  rcases le_total t b with htb | hbt
  · exact (min_le_right M₁ M₂).trans (hM₂ ⟨t, ⟨ht, htb⟩, rfl⟩)
  · exact (min_le_left M₁ M₂).trans (hT₁ t ((le_max_right t₀ T₁).trans hbt))

/-- **Stability of the linear homogeneous equation from lower boundedness** (`Lemma 2(1)` core):
if `J_{T, t₀}^α(p)` is bounded below on `[t₀, ∞)`, then the trivial solution of
`G_T^α y + p(t) y = 0` is Lyapunov stable on `[t₀, ∞)`. -/
theorem linearHomog_stable_of_bddBelow_genLocalIntegral {T : ℝ → ℝ → ℝ} {α t₀ : ℝ} {p : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici t₀))
    (hTpos : ∀ ω ∈ Set.Ici t₀, 0 < T ω α)
    (hp : ContinuousOn p (Set.Ici t₀))
    (hbdd : BddBelow (Set.range fun t : Set.Ici t₀ ↦ genLocalIntegral T α t₀ p t)) :
    ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀| < δ → ∀ y : ℝ → ℝ,
      IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀) y → y t₀ = y₀ →
        ∀ t ∈ Set.Ici t₀, |y t| < ε := by
  obtain ⟨M, hM⟩ := hbdd
  intro ε hε
  refine ⟨ε * Real.exp M, mul_pos hε (Real.exp_pos M), fun y₀ hy₀ y hy hy_init t ht ↦ ?_⟩
  have heq := linearHomog_sol_eqOn hα0 hα1 hTcont hTpos hp hy ht
  rw [hy_init] at heq
  have hexp : Real.exp (-genLocalIntegral T α t₀ p t) ≤ Real.exp (-M) :=
    Real.exp_le_exp.mpr (neg_le_neg (hM ⟨⟨t, ht⟩, rfl⟩))
  calc
    |y t| = |y₀| * Real.exp (-genLocalIntegral T α t₀ p t) := by
        rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ |y₀| * Real.exp (-M) := mul_le_mul_of_nonneg_left hexp (abs_nonneg y₀)
    _ < (ε * Real.exp M) * Real.exp (-M) := mul_lt_mul_of_pos_right hy₀ (Real.exp_pos (-M))
    _ = ε := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Lemma 2(1)**: if `liminf_{t → ∞} J_{T, t₀}^α(p)(t) > -∞`, then the trivial solution
`y ≡ 0` of `G_T^α y + p(t) y = 0` is Lyapunov stable on `[t₀, ∞)`. -/
theorem linearHomog_stable_of_liminf_gt_neg_infty {T : ℝ → ℝ → ℝ} {α t₀ : ℝ} {p : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici t₀))
    (hTpos : ∀ ω ∈ Set.Ici t₀, 0 < T ω α)
    (hp : ContinuousOn p (Set.Ici t₀))
    (hliminf : ⊥ < Filter.liminf (fun t : ℝ ↦ (genLocalIntegral T α t₀ p t : EReal)) Filter.atTop) :
    ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀| < δ → ∀ y : ℝ → ℝ,
      IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀) y → y t₀ = y₀ →
        ∀ t ∈ Set.Ici t₀, |y t| < ε := by
  obtain ⟨M₁, _, hlt⟩ := EReal.exists_between_coe_real hliminf
  refine linearHomog_stable_of_bddBelow_genLocalIntegral hα0 hα1 hTcont hTpos hp
    (bddBelow_genLocalIntegral_of_eventually_ge hTcont hTpos hp M₁ ?_)
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with t ht
  exact le_of_lt (EReal.coe_lt_coe_iff.mp ht)

/-- **Lemma 2(2)**: if `lim_{t → ∞} J_{T, t₀}^α(p)(t) = +∞`, then the trivial solution
`y ≡ 0` of `G_T^α y + p(t) y = 0` is asymptotically stable on `[t₀, ∞)`. -/
theorem linearHomog_asymptoticallyStable_of_tendsto_atTop {T : ℝ → ℝ → ℝ} {α t₀ : ℝ} {p : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici t₀))
    (hTpos : ∀ ω ∈ Set.Ici t₀, 0 < T ω α)
    (hp : ContinuousOn p (Set.Ici t₀))
    (htend : Filter.Tendsto (genLocalIntegral T α t₀ p) Filter.atTop Filter.atTop) :
    (∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀| < δ → ∀ y : ℝ → ℝ,
      IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀) y → y t₀ = y₀ →
        ∀ t ∈ Set.Ici t₀, |y t| < ε) ∧
    ∃ δ₀ > 0, ∀ y₀ : ℝ, |y₀| < δ₀ → ∀ y : ℝ → ℝ,
      IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀) y → y t₀ = y₀ →
        Filter.Tendsto y Filter.atTop (𝓝 0) := by
  have hbdd := bddBelow_genLocalIntegral_of_eventually_ge hTcont hTpos hp 0
    (htend.eventually (Filter.eventually_ge_atTop 0))
  refine ⟨linearHomog_stable_of_bddBelow_genLocalIntegral hα0 hα1 hTcont hTpos hp hbdd,
    1, zero_lt_one, fun y₀ _ y hy hy_init ↦ ?_⟩
  have heq := linearHomog_sol_eqOn hα0 hα1 hTcont hTpos hp hy
  have hlim : Filter.Tendsto (fun t ↦ y₀ * Real.exp (-genLocalIntegral T α t₀ p t))
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp htend))
  exact hlim.congr' (by
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht; rw [heq ht, hy_init])

/-- **Characterization of Lyapunov stability for the linear homogeneous equation** (`\label{b:3}`):
the trivial solution of `G_T^α y + p(t) y = 0` is Lyapunov stable on `[t₀, ∞)` if and only if
`J_{T, t₀}^α(p)` is bounded below on `[t₀, ∞)`. -/
theorem linearHomog_stable_iff_bddBelow_genLocalIntegral {T : ℝ → ℝ → ℝ} {α t₀ : ℝ} {p : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici t₀))
    (hTpos : ∀ ω ∈ Set.Ici t₀, 0 < T ω α)
    (hp : ContinuousOn p (Set.Ici t₀)) :
    (∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀| < δ → ∀ y : ℝ → ℝ,
      IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀) y → y t₀ = y₀ →
        ∀ t ∈ Set.Ici t₀, |y t| < ε) ↔
      BddBelow (Set.range fun t : Set.Ici t₀ ↦ genLocalIntegral T α t₀ p t) := by
  refine ⟨fun hstab ↦ ?_, linearHomog_stable_of_bddBelow_genLocalIntegral hα0 hα1 hTcont hTpos hp⟩
  obtain ⟨δ, hδ, h⟩ := hstab 1 zero_lt_one
  let y₀ : ℝ := δ / 2
  have hy₀ : |y₀| < δ := by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  obtain ⟨hysol, hyinit⟩ := hasGenLocalSol_linearHomog y₀ hα0 hα1 hTcont hTpos hp
  refine ⟨-Real.log (2 / δ), ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have hlt := h y₀ hy₀ _ hysol hyinit t ht
  rw [abs_mul, abs_of_pos (half_pos hδ), abs_of_pos (Real.exp_pos _)] at hlt
  have hexp_lt : Real.exp (-genLocalIntegral T α t₀ p t) < 2 / δ := by
    simpa [one_div_div] using (lt_div_iff₀' (half_pos hδ)).mpr hlt
  have hlog : -genLocalIntegral T α t₀ p t ≤ Real.log (2 / δ) :=
    (Real.log_le_log (Real.exp_pos _) hexp_lt.le).trans' (by simp)
  linarith

/-- **Characterization of asymptotic stability for the linear homogeneous equation**
(`\label{b:3}`–`\label{Jlim}`): the trivial solution of `G_T^α y + p(t) y = 0` is asymptotically
stable on `[t₀, ∞)` if and only if `lim_{t → ∞} J_{T, t₀}^α(p)(t) = +∞`. -/
theorem linearHomog_asymptoticallyStable_iff_tendsto_atTop {T : ℝ → ℝ → ℝ} {α t₀ : ℝ} {p : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ici t₀))
    (hTpos : ∀ ω ∈ Set.Ici t₀, 0 < T ω α)
    (hp : ContinuousOn p (Set.Ici t₀)) :
    ((∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀| < δ → ∀ y : ℝ → ℝ,
      IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀) y → y t₀ = y₀ →
        ∀ t ∈ Set.Ici t₀, |y t| < ε) ∧
      ∃ δ₀ > 0, ∀ y₀ : ℝ, |y₀| < δ₀ → ∀ y : ℝ → ℝ,
        IsGenLocalSol T α (fun x z ↦ -p x * z) (Set.Ici t₀) y → y t₀ = y₀ →
          Filter.Tendsto y Filter.atTop (𝓝 0)) ↔
      Filter.Tendsto (genLocalIntegral T α t₀ p) Filter.atTop Filter.atTop := by
  refine ⟨fun ⟨_, δ₀, hδ₀, hasymp⟩ ↦ ?_,
    linearHomog_asymptoticallyStable_of_tendsto_atTop hα0 hα1 hTcont hTpos hp⟩
  let y₀ : ℝ := δ₀ / 2
  have hy₀_pos : 0 < y₀ := half_pos hδ₀
  have hy₀ : |y₀| < δ₀ := by rw [abs_of_pos hy₀_pos]; exact half_lt_self hδ₀
  obtain ⟨hysol, hyinit⟩ := hasGenLocalSol_linearHomog y₀ hα0 hα1 hTcont hTpos hp
  have htend_exp : Filter.Tendsto (fun t ↦ Real.exp (-genLocalIntegral T α t₀ p t))
      Filter.atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun t ↦ Real.exp_pos _⟩
    have hmul := tendsto_const_nhds (x := y₀⁻¹).mul (hasymp y₀ hy₀ _ hysol hyinit)
    simp only [mul_zero] at hmul
    exact hmul.congr fun t ↦ by simp [inv_mul_cancel_left₀ hy₀_pos.ne']
  have htend_neg : Filter.Tendsto (fun t ↦ -genLocalIntegral T α t₀ p t)
      Filter.atTop Filter.atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp htend_exp).congr fun t ↦ by simp
  exact (Filter.tendsto_neg_atBot_atTop.comp htend_neg).congr fun t ↦ neg_neg _

/-- **Basepoint invariance of divergence at `+∞`** (`\label{Jlim}`): on an interval `I` containing
`a` and `b` where `p` and `T · α` are continuous and `T · α > 0`,
`J_{T, a}^α(p)(t) → +∞` as `t → +∞` if and only if `J_{T, b}^α(p)(t) → +∞` as `t → +∞`. -/
theorem tendsto_genLocalIntegral_zero_atTop_iff {T : ℝ → ℝ → ℝ} {α a b : ℝ} {p : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (hb : b ∈ I) (hI_ici : Set.Ici b ⊆ I)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) :
    Filter.Tendsto (genLocalIntegral T α a p) Filter.atTop Filter.atTop ↔
      Filter.Tendsto (genLocalIntegral T α b p) Filter.atTop Filter.atTop := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  have hp_loc : LocallyIntegrableOn p I volume := hp.locallyIntegrableOn hI.measurableSet
  have hdiff : ∀ᶠ t in Filter.atTop,
      genLocalIntegral T α a p t - genLocalIntegral T α b p t = genLocalIntegral T α a p b := by
    filter_upwards [Filter.eventually_ge_atTop b] with t ht
    exact genLocalIntegral_sub_genLocalIntegral hI ha hb (hI_ici ht) hp_loc hTcont hTne
  refine ⟨fun ha_top ↦ (ha_top.atTop_add (tendsto_const_nhds
      (x := -genLocalIntegral T α a p b))).congr' ?_,
    fun hb_top ↦ (hb_top.atTop_add (tendsto_const_nhds
      (x := genLocalIntegral T α a p b))).congr' ?_⟩
  · filter_upwards [hdiff] with t ht; linarith
  · filter_upwards [hdiff] with t ht; linarith

end LinearHomogStability

/-! ### 5. Asymptotic Stability of Perturbed Linear and Generalized Bernoulli Equations -/

section PerturbedAndBernoulli

/-- **Asymptotic stability of nonlinearly perturbed linear fractional equations** (`Theorem 10`,
`\label{t:1}`, uniform `ε`-`δ` smallness form): consider `G_T^α y + p(x) y = g(x, y)` on
`(0, ∞)` where `0 < α ≤ 1`, `T · α` is positive and continuous on `(0, ∞)` with
`∫_{x₀}^x (T ω α)⁻¹ dω → +∞` as `x → +∞`, `p` is continuous on `(0, ∞)` with `0 < p₀ ≤ p(x)`,
and `g(x, 0) = 0` with `|g(x, z)| ≤ ε |z|` uniformly for `x > 0` as `z → 0`. Then the trivial
solution `y ≡ 0` is asymptotically stable on `(0, ∞)`. -/
theorem perturbedLinear_asymptoticallyStable {T : ℝ → ℝ → ℝ} {α p₀ : ℝ} {p : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ioi 0))
    (hTpos : ∀ ω ∈ Set.Ioi 0, 0 < T ω α)
    (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp₀ : 0 < p₀) (hp_ge : ∀ x ∈ Set.Ioi 0, p₀ ≤ p x)
    (hTint : ∀ x₀ ∈ Set.Ioi 0,
      Filter.Tendsto (fun x ↦ ∫ ω in x₀..x, (T ω α)⁻¹) Filter.atTop Filter.atTop)
    (hg_zero : ∀ x ∈ Set.Ioi 0, g x 0 = 0)
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ, |z| ≤ δ → ∀ x ∈ Set.Ioi 0, |g x z| ≤ ε * |z|) :
    IsScalarTrivialSolAsymptoticallyStableOnIoi T α (fun x y ↦ g x y - p x * y) := by
  let ε₀ : ℝ := p₀ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hp₀
  have hpe_pos : 0 < p₀ - ε₀ := by simp only [ε₀]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hsmall ε₀ hε₀_pos
  have hexp_bound : ∀ x₀ ∈ Set.Ioi 0, ∀ y₀ : ℝ, |y₀| < δ₁ → ∀ y : ℝ → ℝ,
      IsGenLocalSol T α (fun x z ↦ g x z - p x * z) (Set.Ici x₀) y → y x₀ = y₀ →
        ∀ x ∈ Set.Ici x₀,
          |y x| ≤ |y₀| * Real.exp (-genLocalIntegral T α x₀ (fun ω ↦ p ω - ε₀) x) := by
    intro x₀ hx₀ y₀ hy₀ y hy_sol hy_init
    have hsub_x₀ : Set.Ici x₀ ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr hx₀
    have hy_cont : ContinuousOn y (Set.Ici x₀) := fun x hx ↦
      ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real hx hα0 hα1
        (hTpos x (hsub_x₀ hx))).mp (hy_sol x hx)).continuousWithinAt
    let P : ℝ → ℝ := genLocalIntegral T α x₀ (fun ω ↦ p ω - ε₀)
    let μ : ℝ → ℝ := fun x ↦ Real.exp (P x)
    have hP_nonneg : ∀ x ∈ Set.Ici x₀, 0 ≤ P x := fun x hx ↦ by
      rw [← show genLocalIntegral T α x₀ (fun _ ↦ (0 : ℝ)) x = 0 by simp [genLocalIntegral_apply]]
      exact genLocalIntegral_mono ordConnected_Ici Set.self_mem_Ici hx hx
        (((hp_cont.mono hsub_x₀).sub (continuousOn_const (c := ε₀))).locallyIntegrableOn
          measurableSet_Ici)
        (continuousOn_const.locallyIntegrableOn measurableSet_Ici)
        (hTcont.mono hsub_x₀) (fun ω hω ↦ hTpos ω (hsub_x₀ hω))
        fun ω hω ↦ by linarith [hp_ge ω (hsub_x₀ hω)]
    have hstep_Icc : ∀ x₁ ∈ Set.Ici x₀, (∀ s ∈ Set.Icc x₀ x₁, |y s| ≤ δ₁) →
        ∀ s ∈ Set.Icc x₀ x₁, (y s * μ s) ^ 2 ≤ y₀ ^ 2 := by
      intro x₁ hx₁ hy_le_δ
      let J : Set ℝ := Set.Icc x₀ x₁
      have hJ_sub : J ⊆ Set.Ici x₀ := Set.Icc_subset_Ici_self
      let u : ℝ → ℝ := fun s ↦ (y s * μ s) ^ 2
      have hu_deriv : ∀ s ∈ J, HasDerivWithinAt u
          (2 * (y s * μ s) * (μ s * (g s (y s) - ε₀ * y s) / T s α)) J s := fun s hs ↦ by
        have hs_ici : s ∈ Set.Ici x₀ := hJ_sub hs
        have hP_d := hasGenLocalDerivWithinAt_genLocalIntegral (f := fun ω ↦ p ω - ε₀)
          ordConnected_Icc (Set.left_mem_Icc.mpr hx₁) hs hα0 hα1
          (hTcont.mono (hJ_sub.trans hsub_x₀)) (fun ω hω ↦ hTpos ω (hsub_x₀ (hJ_sub hω)))
          ((hp_cont.sub (continuousOn_const (c := ε₀))).mono (hJ_sub.trans hsub_x₀))
        have hμ_d : HasGenLocalDerivWithinAt T α μ J ((p s - ε₀) * μ s) s := by
          convert HasDerivAt.comp_hasGenLocalDerivWithinAt_real hα0 hα1 hs
            (hTpos s (hsub_x₀ hs_ici)) hP_d (Real.hasDerivAt_exp (P s)) using 1 <;>
            first | rfl | ring
        have hyμ_d := ((hy_sol s hs_ici).mono hJ_sub).mul hs hα0 hα1
          (hTpos s (hsub_x₀ hs_ici)) hμ_d
        rw [show y s * ((p s - ε₀) * μ s) + μ s * (g s (y s) - p s * y s) =
          μ s * (g s (y s) - ε₀ * y s) by ring] at hyμ_d
        have hsq := ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real hs hα0 hα1
          (hTpos s (hsub_x₀ hs_ici))).mp hyμ_d).pow 2
        convert hsq using 1; ring
      have hu_antitone : AntitoneOn u J := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ x₁)
          (fun s hs ↦ (hu_deriv s hs).continuousWithinAt)
          (fun s hs ↦ ((hu_deriv s (interior_subset hs)).differentiableWithinAt.differentiableAt
            (mem_interior_iff_mem_nhds.mp hs)).differentiableWithinAt)
          (fun s hs ↦ ?_)
        have hsJ : s ∈ J := interior_subset hs
        have hs_ici : s ∈ Set.Ici x₀ := hJ_sub hsJ
        rw [((hu_deriv s hsJ).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
        have hg_le : y s * g s (y s) ≤ ε₀ * y s ^ 2 := by
          calc
            y s * g s (y s) ≤ |y s * g s (y s)| := le_abs_self _
            _ = |y s| * |g s (y s)| := abs_mul _ _
            _ ≤ |y s| * (ε₀ * |y s|) :=
                mul_le_mul_of_nonneg_left (hδ₁ (y s) (hy_le_δ s hsJ) s (hsub_x₀ hs_ici))
                  (abs_nonneg _)
            _ = ε₀ * y s ^ 2 := by rw [← sq_abs]; ring
        have hnum : 2 * (y s * μ s) * (μ s * (g s (y s) - ε₀ * y s)) ≤ 0 := by
          rw [show 2 * (y s * μ s) * (μ s * (g s (y s) - ε₀ * y s)) =
            2 * μ s ^ 2 * (y s * g s (y s) - ε₀ * y s ^ 2) by ring]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (sq_nonneg _))
            (sub_nonpos.mpr hg_le)
        have hdiv := div_nonpos_of_nonpos_of_nonneg hnum (hTpos s (hsub_x₀ hs_ici)).le
        linarith [show 2 * (y s * μ s) * (μ s * (g s (y s) - ε₀ * y s) / T s α) =
          2 * (y s * μ s) * (μ s * (g s (y s) - ε₀ * y s)) / T s α by ring]
      intro s hs
      rw [show y₀ ^ 2 = u x₀ by simp [u, P, μ, hy_init]]
      exact hu_antitone (Set.left_mem_Icc.mpr hx₁) hs hs.1
    have hy_all_le_δ : ∀ s ∈ Set.Ici x₀, |y s| ≤ δ₁ := by
      by_contra hnot; push Not at hnot
      let S : Set ℝ := { s ∈ Set.Ici x₀ | δ₁ < |y s| }
      have hS_ne : S.Nonempty := hnot
      have hS_bdd : BddBelow S := ⟨x₀, fun s hs ↦ hs.1⟩
      let x₁ : ℝ := sInf S
      have hx₁_ge : x₀ ≤ x₁ := le_csInf hS_ne fun s hs ↦ hs.1
      have hy_lt_x₁ : ∀ s ∈ Set.Ico x₀ x₁, |y s| ≤ δ₁ := fun s hs ↦ by
        by_contra hgt; push Not at hgt; exact not_lt_of_ge (csInf_le hS_bdd ⟨hs.1, hgt⟩) hs.2
      have hy_x₁_ge : δ₁ ≤ |y x₁| := by
        by_contra hlt; push Not at hlt
        obtain ⟨r, hr, hball⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
          ((hy_cont.norm x₁ hx₁_ge).eventually (gt_mem_nhds hlt))
        obtain ⟨s, hsS, hsr⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : x₁ < x₁ + r)
        have hx₁_le_s : x₁ ≤ s := csInf_le hS_bdd hsS
        exact not_lt_of_gt hsS.2 (hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩, hsS.1⟩)
      have hy_Icc_le : ∀ s ∈ Set.Icc x₀ x₁, |y s| ≤ δ₁ := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with hseq | hlt
        · rw [hseq]
          by_cases hx₀_eq : x₀ = x₁
          · rw [← hx₀_eq, hy_init]; exact hy₀.le
          · have hx₀_lt : x₀ < x₁ := lt_of_le_of_ne hx₁_ge hx₀_eq
            refine le_of_tendsto
              (((hy_cont.norm x₁ hx₁_ge).continuousAt (Ici_mem_nhds hx₀_lt)).continuousWithinAt
                (s := Set.Iio x₁)) ?_
            filter_upwards [Ioo_mem_nhdsLT hx₀_lt] with r hr
            exact hy_lt_x₁ r ⟨hr.1.le, hr.2⟩
        · exact hy_lt_x₁ s ⟨hs.1, hlt⟩
      have habs_le : |y x₁| * μ x₁ ≤ |y₀| := by
        have h1 : |y x₁ * μ x₁| ≤ |y₀| :=
          sq_le_sq.mp (hstep_Icc x₁ hx₁_ge hy_Icc_le x₁ (Set.right_mem_Icc.mpr hx₁_ge))
        rwa [abs_mul, abs_of_pos (Real.exp_pos _)] at h1
      exact lt_irrefl δ₁ (calc
        δ₁ ≤ |y x₁| := hy_x₁_ge
        _ ≤ |y x₁| * μ x₁ :=
            le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (hP_nonneg x₁ hx₁_ge))
        _ ≤ |y₀| := habs_le
        _ < δ₁ := hy₀)
    intro x hx
    have hμ_pos : 0 < μ x := Real.exp_pos _
    have habs_le : |y x| * μ x ≤ |y₀| := by
      have h1 : |y x * μ x| ≤ |y₀| :=
        sq_le_sq.mp (hstep_Icc x hx (fun s hs ↦ hy_all_le_δ s hs.1) x (Set.right_mem_Icc.mpr hx))
      rwa [abs_mul, abs_of_pos hμ_pos] at h1
    calc
      |y x| = (|y x| * μ x) * (μ x)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hμ_pos.ne', mul_one]
      _ ≤ |y₀| * (μ x)⁻¹ := mul_le_mul_of_nonneg_right habs_le (inv_nonneg.mpr hμ_pos.le)
      _ = |y₀| * Real.exp (-genLocalIntegral T α x₀ (fun ω ↦ p ω - ε₀) x) := by
          simp only [μ, P, Real.exp_neg]
  refine ⟨⟨fun x hx ↦ by simp [hg_zero x hx], fun x₀ hx₀ ε hε ↦ ?_⟩,
    fun x₀ hx₀ ↦ ⟨δ₁, hδ₁_pos, fun y₀ hy₀ y hy_sol hy_init ↦ ?_⟩⟩
  · refine ⟨min δ₁ ε, lt_min hδ₁_pos hε, fun y₀ hy₀ y hy_sol hy_init x hx ↦ ?_⟩
    have hsub_x₀ : Set.Ici x₀ ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr hx₀
    have hnonneg : 0 ≤ genLocalIntegral T α x₀ (fun ω ↦ p ω - ε₀) x := by
      rw [← show genLocalIntegral T α x₀ (fun _ ↦ (0 : ℝ)) x = 0 by simp [genLocalIntegral_apply]]
      exact genLocalIntegral_mono ordConnected_Ici Set.self_mem_Ici hx hx
        (((hp_cont.mono hsub_x₀).sub (continuousOn_const (c := ε₀))).locallyIntegrableOn
          measurableSet_Ici)
        (continuousOn_const.locallyIntegrableOn measurableSet_Ici)
        (hTcont.mono hsub_x₀) (fun ω hω ↦ hTpos ω (hsub_x₀ hω))
        fun ω hω ↦ by linarith [hp_ge ω (hsub_x₀ hω)]
    calc
      |y x| ≤ |y₀| * Real.exp (-genLocalIntegral T α x₀ (fun ω ↦ p ω - ε₀) x) :=
          hexp_bound x₀ hx₀ y₀ (lt_of_lt_of_le hy₀ (min_le_left _ _)) y hy_sol hy_init x hx
      _ ≤ |y₀| * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (abs_nonneg _)
      _ < min δ₁ ε := by simpa using hy₀
      _ ≤ ε := min_le_right _ _
  · have hsub_x₀ : Set.Ici x₀ ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr hx₀
    have hP_tend : Filter.Tendsto (genLocalIntegral T α x₀ (fun ω ↦ p ω - ε₀))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ ((hTint x₀ hx₀).const_mul_atTop hpe_pos)
      filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
      rw [genLocalIntegral_apply, ← intervalIntegral.integral_const_mul]
      have hcont_left : ContinuousOn (fun ω ↦ (p₀ - ε₀) * (T ω α)⁻¹) (Set.Icc x₀ x) :=
        continuousOn_const.mul (((hTcont.mono hsub_x₀).inv₀
          fun ω hω ↦ (hTpos ω (hsub_x₀ hω)).ne').mono Set.Icc_subset_Ici_self)
      refine intervalIntegral.integral_mono_on hx (hcont_left.intervalIntegrable_of_Icc hx)
        (intervalIntegrable_div_kernel_of_continuousOn ordConnected_Ici Set.self_mem_Ici hx
          ((hp_cont.mono hsub_x₀).sub (continuousOn_const (c := ε₀))) (hTcont.mono hsub_x₀)
          fun ω hω ↦ (hTpos ω (hsub_x₀ hω)).ne') fun ω hω ↦ ?_
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by linarith [hp_ge ω (hsub_x₀ hω.1)])
        (hTpos ω (hsub_x₀ hω.1)).le
    have hlim_bound : Filter.Tendsto
        (fun x ↦ |y₀| * Real.exp (-genLocalIntegral T α x₀ (fun ω ↦ p ω - ε₀) x))
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hP_tend))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_bound
    filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
    simpa [Real.norm_eq_abs] using hexp_bound x₀ hx₀ y₀ hy₀ y hy_sol hy_init x hx

/-- **Asymptotic stability of nonlinearly perturbed linear fractional equations** (`Theorem 10`,
`\label{t:1}`, `sSup` quotient limit form `\label{limG}`). -/
theorem perturbedLinear_asymptoticallyStable_of_tendsto_sSup {T : ℝ → ℝ → ℝ} {α p₀ : ℝ}
    {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ioi 0))
    (hTpos : ∀ ω ∈ Set.Ioi 0, 0 < T ω α)
    (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp₀ : 0 < p₀) (hp_ge : ∀ x ∈ Set.Ioi 0, p₀ ≤ p x)
    (hTint : ∀ x₀ ∈ Set.Ioi 0,
      Filter.Tendsto (fun x ↦ ∫ ω in x₀..x, (T ω α)⁻¹) Filter.atTop Filter.atTop)
    (hg_zero : ∀ x ∈ Set.Ioi 0, g x 0 = 0)
    (hbdd : ∀ᶠ z : ℝ in 𝓝[≠] 0, BddAbove { r : ℝ | ∃ x ∈ Set.Ioi 0, r = |g x z| / |z| })
    (hlim : Filter.Tendsto (fun z : ℝ ↦ sSup { r : ℝ | ∃ x ∈ Set.Ioi 0, r = |g x z| / |z| })
      (𝓝[≠] 0) (𝓝 0)) :
    IsScalarTrivialSolAsymptoticallyStableOnIoi T α (fun x y ↦ g x y - p x * y) := by
  refine perturbedLinear_asymptoticallyStable hα0 hα1 hTcont hTpos hp_cont hp₀ hp_ge hTint
    hg_zero fun ε hε ↦ ?_
  have hev := hbdd.and (hlim.eventually (gt_mem_nhds hε))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ / 2, half_pos hδ_pos, fun z hz x hx ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hg_zero x hx]
  · obtain ⟨hbdd_z, hsup_z⟩ := hδ
      (by rw [Real.dist_eq, sub_zero]; linarith [half_pos hδ_pos]) hz0
    exact (div_le_iff₀ (abs_pos.mpr hz0)).mp ((le_csSup hbdd_z ⟨x, hx, rfl⟩).trans hsup_z.le)

private lemma abs_rpow_le_abs_rpow (z n : ℝ) : |z ^ n| ≤ |z| ^ n := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [Real.rpow_def_of_neg hz, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.log_neg_eq_log,
      ← abs_of_neg hz, ← Real.rpow_def_of_pos (abs_pos.mpr hz.ne)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg z) n) (Real.abs_cos_le_one _)
  · rw [abs_zero]
    by_cases hn : n = 0
    · simp [hn]
    · simp [Real.zero_rpow hn]
  · rw [abs_of_pos hz, abs_of_pos (Real.rpow_pos_of_pos hz n)]

/-- **Corollary 1** (real exponent `1 < n`): under the hypotheses of `Theorem 10` on `p` and `T`,
if `q` is bounded on `(0, ∞)` and `1 < n`, then the trivial solution `y ≡ 0` of the generalized
Bernoulli equation `G_T^α y + p(x) y = q(x) y^n` is asymptotically stable on `(0, ∞)`. -/
theorem bernoulli_trivialSol_asymptoticallyStable {T : ℝ → ℝ → ℝ} {α p₀ n : ℝ}
    {p q : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 1 < n)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ioi 0))
    (hTpos : ∀ ω ∈ Set.Ioi 0, 0 < T ω α)
    (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp₀ : 0 < p₀) (hp_ge : ∀ x ∈ Set.Ioi 0, p₀ ≤ p x)
    (hTint : ∀ x₀ ∈ Set.Ioi 0,
      Filter.Tendsto (fun x ↦ ∫ ω in x₀..x, (T ω α)⁻¹) Filter.atTop Filter.atTop)
    (hq_bdd : ∃ M : ℝ, ∀ x ∈ Set.Ioi 0, |q x| ≤ M) :
    IsScalarTrivialSolAsymptoticallyStableOnIoi T α (fun x y ↦ q x * y ^ n - p x * y) := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hn1_pos : 0 < n - 1 := sub_pos.mpr hn
  obtain ⟨M, hM⟩ := hq_bdd
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine perturbedLinear_asymptoticallyStable hα0 hα1 hTcont hTpos hp_cont hp₀ hp_ge hTint
    (fun x _ ↦ by simp [Real.zero_rpow hn_pos.ne']) fun ε hε ↦ ?_
  let δ : ℝ := min 1 ((ε / M₀) ^ ((n - 1)⁻¹))
  refine ⟨δ, lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε hM₀_pos) _), fun z hz x hx ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [Real.zero_rpow hn_pos.ne']
  · have habs_pos : 0 < |z| := abs_pos.mpr hz0
    have hpow_le : |z| ^ (n - 1) ≤ ε / M₀ :=
      (Real.rpow_le_rpow (abs_nonneg z) hz hn1_pos.le).trans
        ((Real.rpow_le_rpow (le_min zero_le_one (Real.rpow_nonneg (div_pos hε hM₀_pos).le _))
          (min_le_right 1 _) hn1_pos.le).trans_eq
          (Real.rpow_inv_rpow (div_pos hε hM₀_pos).le hn1_pos.ne'))
    calc
      |q x * z ^ n| = |q x| * |z ^ n| := abs_mul _ _
      _ ≤ M₀ * |z| ^ n :=
          mul_le_mul ((hM x hx).trans (le_max_left M 1)) (abs_rpow_le_abs_rpow z n)
            (abs_nonneg _) hM₀_pos.le
      _ = M₀ * (|z| ^ (n - 1) * |z|) := by
          rw [← Real.rpow_add_one habs_pos.ne', sub_add_cancel]
      _ ≤ M₀ * ((ε / M₀) * |z|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le habs_pos.le) hM₀_pos.le
      _ = ε * |z| := by rw [← mul_assoc, mul_div_cancel₀ _ hM₀_pos.ne']

/-- **Corollary 1** (natural exponent `1 < n`): specialization of
`bernoulli_trivialSol_asymptoticallyStable` to integer exponents `n ≥ 2`. -/
theorem bernoulli_trivialSol_asymptoticallyStable_npow {T : ℝ → ℝ → ℝ} {α p₀ : ℝ} {n : ℕ}
    {p q : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 1 < n)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Ioi 0))
    (hTpos : ∀ ω ∈ Set.Ioi 0, 0 < T ω α)
    (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp₀ : 0 < p₀) (hp_ge : ∀ x ∈ Set.Ioi 0, p₀ ≤ p x)
    (hTint : ∀ x₀ ∈ Set.Ioi 0,
      Filter.Tendsto (fun x ↦ ∫ ω in x₀..x, (T ω α)⁻¹) Filter.atTop Filter.atTop)
    (hq_bdd : ∃ M : ℝ, ∀ x ∈ Set.Ioi 0, |q x| ≤ M) :
    IsScalarTrivialSolAsymptoticallyStableOnIoi T α (fun x y ↦ q x * y ^ n - p x * y) := by
  simpa only [Real.rpow_natCast] using
    bernoulli_trivialSol_asymptoticallyStable (n := (n : ℝ)) hα0 hα1
      (by exact_mod_cast hn) hTcont hTpos hp_cont hp₀ hp_ge hTint hq_bdd

end PerturbedAndBernoulli

end Papers.arxiv_2307_15755
