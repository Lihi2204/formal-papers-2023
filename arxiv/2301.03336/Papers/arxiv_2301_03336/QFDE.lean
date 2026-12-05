module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amor Fahem, Aref Jeribi, Najib Kaddachi,
   "On existence theorems of a functional differential equations in partially ordered Banach
   algebras", arXiv:2301.03336v1, https://arxiv.org/abs/2301.03336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Papers.arxiv_2301_03336.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Existence of Solutions for Quadratic Functional Differential Equations in $C(J, \mathbb{R})$

This module formalizes Section 5 of Fahem, Jeribi, and Kaddachi (`arXiv:2301.03336v1`), studying
existence of solutions in the Banach algebra $C(J, \mathbb{R})$ ($J = [0, T]$) for the coupled
system of quadratic nonlinear functional differential equations `(1.1)`:
$$\begin{cases}
\left(\dfrac{x(t) - f_1(t, x(t))}{f_2(t, y(t))}\right)' + \lambda
\left(\dfrac{x(t) - f_1(t, x(t))}{f_2(t, y(t))}\right) = g(t, y(t)), \\[8pt]
y(t) = \dfrac{1}{1 + b(t)|x(t)|} - p\!\left(t, \dfrac{1}{1 + b(t)|x(t)|}\right) + p(t, y(t)),
\\[6pt]
(x(0), y(0)) = (x_0, y_0) \in \mathbb{R}^2.
\end{cases}$$

Theorem 5.1 and Remark 5.2 are proved here for arbitrary continuous nonnegative
coupling $b \in C(J, \mathbb{R})$ ($b \ge 0$) under standard Lean axioms, combining pointwise
implicit-equation inversion with Schauder's fixed-point theorem and Arzelà–Ascoli compactness.

## Main declarations

- `Papers.arxiv_2301_03336.isOrderNormCompatible_continuousMap`,
  `Papers.arxiv_2301_03336.isOrderNormCompatibleOn_of_isPartiallyCompact`: Lemma 5.1
  (`\cite{dhage sb}`).
- `Papers.arxiv_2301_03336.IsQFDESolution`,
  `Papers.arxiv_2301_03336.IsQFDELowerSolution`,
  `Papers.arxiv_2301_03336.IsQFDEUpperSolution`,
  `Papers.arxiv_2301_03336.IsQFDEIntegralSolution`: Definition 5.1 and integral formulation
  `(5.3)`.
- `Papers.arxiv_2301_03336.isQFDESolution_imp_integral`,
  `Papers.arxiv_2301_03336.isQFDEIntegralSolution_imp_solution`: Remark 5.1.
- `Papers.arxiv_2301_03336.init_unique_of_smallness`,
  `Papers.arxiv_2301_03336.exists_qfde_solution`: Theorem 5.1 and Remark 5.2 for
  arbitrary continuous nonnegative `b`.

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:2301.03336v1`):

- Lemma 5.1 (`\cite{dhage sb}`): `isOrderNormCompatible_continuousMap`,
  `isOrderNormCompatibleOn_of_isPartiallyCompact`.
- Definition 5.1: `IsQFDESolution`, `IsQFDELowerSolution`, `IsQFDEUpperSolution`.
- Remark 5.1: `IsQFDEIntegralSolution`, `isQFDESolution_imp_integral`,
  `isQFDEIntegralSolution_imp_solution`.
- Theorem 5.1 and Remark 5.2: `init_unique_of_smallness`, `exists_qfde_solution`.

## Formalization notes

In Section 5 of `arXiv:2301.03336v1`, the denominator in the second equation is written
$1 - b(t)|x(t)|$ in `(1.1)`, Definition 5.1, Remark 5.1, and Steps 1–3, but $1 + b(t)|x(t)|$ in
Step 4 (lines 1021–1036), where positivity and the bound $(1 + b(t)|x(t)|)^{-1} \le 1$ are used.
This module uses $1 + b(t)|x(t)|$ with $b(t) \ge 0$ and establishes existence in
`exists_qfde_solution` for arbitrary continuous $b \ge 0$ under the smallness condition
$L((|c| + h_{\mathrm{bound}})\|b\|_\infty + 1) \le K$. Moreover, the converse of Remark 5.1
(`isQFDEIntegralSolution_imp_solution`) requires the initial-value uniqueness hypothesis
`hinit_uniq` (documented with counterexample in `ErrataCounterexamples.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2301_03336

open Set Filter Metric Bornology Topology MeasureTheory intervalIntegral NNReal

/-- Pointwise evaluation `f ↦ f t` on `C(J, ℝ)` is continuous with respect to the supremum norm. -/
private theorem continuous_eval_at {J : Type*} [TopologicalSpace J] [CompactSpace J] (t : J) :
    Continuous fun f : C(J, ℝ) ↦ f t :=
  Metric.continuous_iff.2 fun f ε hε ↦ ⟨ε, hε, fun f' hf' ↦ by
    rw [Real.dist_eq]
    have h0 := (f' - f).norm_coe_le_norm t
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h0
    exact h0.trans_lt (dist_eq_norm f' f ▸ hf')⟩

section ContinuousMapCompatibility

/-- Lemma 5.1 of `arXiv:2301.03336v1` (`\cite{dhage sb}`), global form:
on the partially ordered Banach algebra `C(J, ℝ)` over any compact topological space `J` equipped
with the supremum norm and pointwise partial order, the order relation `≤` and the norm `‖·‖` are
compatible. -/
theorem isOrderNormCompatible_continuousMap {J : Type*} [TopologicalSpace J] [CompactSpace J] :
    IsOrderNormCompatible C(J, ℝ) := by
  intro u xStar _ hmon ⟨φ, hφ_mono, hφ_lim⟩
  have hφ_lim' := hφ_lim
  rw [Metric.tendsto_atTop] at hφ_lim' ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hφ_lim' (ε / 2) (half_pos hε)
  refine ⟨φ K, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hK_lt : ‖u (φ K) - xStar‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hK K le_rfl
  have heval_lim : ∀ t : J, Tendsto (fun k ↦ u (φ k) t) atTop (nhds (xStar t)) := fun t ↦
    ((continuous_eval_at t).tendsto xStar).comp hφ_lim
  rcases hmon with hmono | hanti
  · have hle_xStar : ∀ m : ℕ, u m ≤ xStar := by
      intro m t
      exact ge_of_tendsto (heval_lim t)
        (Eventually.mono (hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop m))
          fun k hk ↦ hmono hk t)
    have hnorm_le : ‖u n - xStar‖ ≤ ‖u (φ K) - xStar‖ := by
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
      have hnt : u n t ≤ xStar t := hle_xStar n t
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_of_nonpos (sub_nonpos.2 hnt)]
      have h1 : u (φ K) t ≤ u n t := hmono hn t
      have h2 : u (φ K) t ≤ xStar t := hle_xStar (φ K) t
      have h3 := (u (φ K) - xStar).norm_coe_le_norm t
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_of_nonpos (sub_nonpos.2 h2)] at h3
      linarith
    exact hnorm_le.trans_lt (hK_lt.trans (half_lt_self hε))
  · have hge_xStar : ∀ m : ℕ, xStar ≤ u m := by
      intro m t
      exact le_of_tendsto (heval_lim t)
        (Eventually.mono (hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop m))
          fun k hk ↦ hanti hk t)
    have hnorm_le : ‖u n - xStar‖ ≤ ‖u (φ K) - xStar‖ := by
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
      have hnt : xStar t ≤ u n t := hge_xStar n t
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_of_nonneg (sub_nonneg.2 hnt)]
      have h1 : u n t ≤ u (φ K) t := hanti hn t
      have h2 : xStar t ≤ u (φ K) t := hge_xStar (φ K) t
      have h3 := (u (φ K) - xStar).norm_coe_le_norm t
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_of_nonneg (sub_nonneg.2 h2)] at h3
      linarith
    exact hnorm_le.trans_lt (hK_lt.trans (half_lt_self hε))

/-- Lemma 5.1 of `arXiv:2301.03336v1` (`\cite{dhage sb}`): `≤` and `‖·‖` are compatible on every
subset `S` of `C(J, ℝ)` (in particular on every partially compact subset). -/
theorem isOrderNormCompatibleOn_of_isPartiallyCompact {J : Type*} [TopologicalSpace J]
    [CompactSpace J] (S : Set C(J, ℝ)) :
    IsOrderNormCompatibleOn S :=
  isOrderNormCompatible_continuousMap.on S

end ContinuousMapCompatibility

section QFDEDefinitions

/-- Continuous extension of `f : C(Icc 0 T, ℝ)` to `ℝ` via projection onto `[0, T]`. -/
@[expose] noncomputable def extendIcc {T : ℝ} (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, ℝ)) (t : ℝ) : ℝ :=
  f (Set.projIcc 0 T hT t)

@[simp]
theorem extendIcc_of_mem {T : ℝ} (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, ℝ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    extendIcc hT f t = f ⟨t, ht⟩ := by
  simp [extendIcc, Set.projIcc_of_mem hT ht]

theorem continuous_extendIcc {T : ℝ} (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, ℝ)) :
    Continuous (extendIcc hT f) :=
  f.continuous.comp continuous_projIcc

@[simp]
theorem extendIcc_const {T : ℝ} (hT : 0 ≤ T) (c t : ℝ) :
    extendIcc hT ⟨fun _ ↦ c, continuous_const⟩ t = c := rfl

/-- Quotient function $t \mapsto \frac{x(t) - f_1(t, x(t))}{f_2(t, y(t))}$ appearing in `(1.1)`. -/
@[expose] noncomputable def qfdeQuotient {T : ℝ} (hT : 0 ≤ T) (f₁ f₂ : ℝ → ℝ → ℝ)
    (x y : C(Icc (0 : ℝ) T, ℝ)) (t : ℝ) : ℝ :=
  (extendIcc hT x t - f₁ t (extendIcc hT x t)) / f₂ t (extendIcc hT y t)

theorem qfdeQuotient_apply {T : ℝ} (hT : 0 ≤ T) (f₁ f₂ : ℝ → ℝ → ℝ)
    (x y : C(Icc (0 : ℝ) T, ℝ)) (t : ℝ) :
    qfdeQuotient hT f₁ f₂ x y t =
      (extendIcc hT x t - f₁ t (extendIcc hT x t)) / f₂ t (extendIcc hT y t) := rfl

/-- Definition 5.1 of `arXiv:2301.03336v1` (solution of the coupled QFDE `(1.1)`
`\label{fie.}`): a pair `(x, y) : C(J, ℝ) × C(J, ℝ)` (`J = [0, T]`, `T > 0`) is a solution of
`(1.1)` with initial condition `(x₀, y₀)` if the denominators `f₂(t, y(t))` and `1 + b(t)|x(t)|`
are non-vanishing on `J`, `t ↦ (x(t) - f₁(t, x(t))) / f₂(t, y(t))` is differentiable on `J`, and
the coupled system and initial condition hold on `J`. -/
@[expose] def IsQFDESolution {T : ℝ} (hT : 0 < T) (lam : ℝ) (b : ℝ → ℝ) (f₁ f₂ g p : ℝ → ℝ → ℝ)
    (x₀ y₀ : ℝ) (sol : C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) : Prop :=
  (∀ t : Icc (0 : ℝ) T, f₂ t.1 (sol.2 t) ≠ 0) ∧
  (∀ t : Icc (0 : ℝ) T, 1 + b t.1 * |sol.1 t| ≠ 0) ∧
  (∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (qfdeQuotient hT.le f₁ f₂ sol.1 sol.2)
      (g t.1 (sol.2 t) - lam * qfdeQuotient hT.le f₁ f₂ sol.1 sol.2 t.1)
      (Icc (0 : ℝ) T) t.1) ∧
  (∀ t : Icc (0 : ℝ) T,
    sol.2 t = (1 + b t.1 * |sol.1 t|)⁻¹ - p t.1 ((1 + b t.1 * |sol.1 t|)⁻¹) +
      p t.1 (sol.2 t)) ∧
  sol.1 ⟨0, left_mem_Icc.2 hT.le⟩ = x₀ ∧
  sol.2 ⟨0, left_mem_Icc.2 hT.le⟩ = y₀

/-- Definition 5.1 of `arXiv:2301.03336v1` (lower solution):
`(u, v) : C(J, ℝ) × C(J, ℝ)` (`J = [0, T]`, `T > 0`) is a lower solution of `(1.1)` if the
denominators `f₂(t, v(t))` and `1 + b(t)|u(t)|` are non-vanishing on `J` and there exists a
continuous derivative `w : ℝ → ℝ` of `qfdeQuotient hT.le f₁ f₂ u v` on `J` satisfying the
differential, algebraic, and initial inequalities. -/
@[expose] def IsQFDELowerSolution {T : ℝ} (hT : 0 < T) (lam : ℝ) (b : ℝ → ℝ)
    (f₁ f₂ g p : ℝ → ℝ → ℝ)
    (x₀ y₀ : ℝ) (low : C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) : Prop :=
  (∀ t : Icc (0 : ℝ) T, f₂ t.1 (low.2 t) ≠ 0) ∧
  (∀ t : Icc (0 : ℝ) T, 1 + b t.1 * |low.1 t| ≠ 0) ∧
  (∃ w : ℝ → ℝ, Continuous w ∧
    (∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (qfdeQuotient hT.le f₁ f₂ low.1 low.2) (w t.1) (Icc (0 : ℝ) T) t.1) ∧
    (∀ t : Icc (0 : ℝ) T,
      w t.1 + lam * qfdeQuotient hT.le f₁ f₂ low.1 low.2 t.1 ≤ g t.1 (low.2 t))) ∧
  (∀ t : Icc (0 : ℝ) T,
    low.2 t ≤ (1 + b t.1 * |low.1 t|)⁻¹ - p t.1 ((1 + b t.1 * |low.1 t|)⁻¹) +
      p t.1 (low.2 t)) ∧
  low.1 ⟨0, left_mem_Icc.2 hT.le⟩ ≤ x₀ ∧
  low.2 ⟨0, left_mem_Icc.2 hT.le⟩ ≤ y₀

/-- Definition 5.1 of `arXiv:2301.03336v1` (upper solution):
`(u', v') : C(J, ℝ) × C(J, ℝ)` (`J = [0, T]`, `T > 0`) is an upper solution of `(1.1)` if the
denominators `f₂(t, v'(t))` and `1 + b(t)|u'(t)|` are non-vanishing on `J` and it satisfies the
inequalities of `IsQFDELowerSolution` with all directions reversed. -/
@[expose] def IsQFDEUpperSolution {T : ℝ} (hT : 0 < T) (lam : ℝ) (b : ℝ → ℝ)
    (f₁ f₂ g p : ℝ → ℝ → ℝ)
    (x₀ y₀ : ℝ) (upp : C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) : Prop :=
  (∀ t : Icc (0 : ℝ) T, f₂ t.1 (upp.2 t) ≠ 0) ∧
  (∀ t : Icc (0 : ℝ) T, 1 + b t.1 * |upp.1 t| ≠ 0) ∧
  (∃ w : ℝ → ℝ, Continuous w ∧
    (∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (qfdeQuotient hT.le f₁ f₂ upp.1 upp.2) (w t.1) (Icc (0 : ℝ) T) t.1) ∧
    (∀ t : Icc (0 : ℝ) T,
      g t.1 (upp.2 t) ≤ w t.1 + lam * qfdeQuotient hT.le f₁ f₂ upp.1 upp.2 t.1)) ∧
  (∀ t : Icc (0 : ℝ) T,
    (1 + b t.1 * |upp.1 t|)⁻¹ - p t.1 ((1 + b t.1 * |upp.1 t|)⁻¹) + p t.1 (upp.2 t) ≤
      upp.2 t) ∧
  x₀ ≤ upp.1 ⟨0, left_mem_Icc.2 hT.le⟩ ∧
  y₀ ≤ upp.2 ⟨0, left_mem_Icc.2 hT.le⟩

/-- Hybrid functional integral system `(5.3)` of Remark 5.1 of `arXiv:2301.03336v1`
on `J = [0, T]` with `T > 0` and non-vanishing denominators `f₂(0, y₀)`, `f₂(t, y(t))`, and
`1 + b(t)|x(t)|`. -/
@[expose] def IsQFDEIntegralSolution {T : ℝ} (hT : 0 < T) (lam : ℝ) (b : ℝ → ℝ)
    (f₁ f₂ g p : ℝ → ℝ → ℝ)
    (x₀ y₀ : ℝ) (sol : C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) : Prop :=
  let c := (x₀ - f₁ 0 x₀) / f₂ 0 y₀
  f₂ 0 y₀ ≠ 0 ∧
  (∀ t : Icc (0 : ℝ) T, f₂ t.1 (sol.2 t) ≠ 0) ∧
  (∀ t : Icc (0 : ℝ) T, 1 + b t.1 * |sol.1 t| ≠ 0) ∧
  (∀ t : Icc (0 : ℝ) T,
    sol.1 t = f₁ t.1 (sol.1 t) + f₂ t.1 (sol.2 t) *
      (c * Real.exp (-lam * t.1) +
        Real.exp (-lam * t.1) * ∫ s in (0 : ℝ)..t.1,
          Real.exp (lam * s) * g s (extendIcc hT.le sol.2 s))) ∧
  (∀ t : Icc (0 : ℝ) T,
    sol.2 t = (1 + b t.1 * |sol.1 t|)⁻¹ - p t.1 ((1 + b t.1 * |sol.1 t|)⁻¹) +
      p t.1 (sol.2 t))

end QFDEDefinitions

section IntegratingFactorAndRemark51

/-- Integrating factor identity on `[0, T]`: if `HasDerivWithinAt q (w t) (Icc 0 T) t` for all
`t ∈ [0, T]` with `w` continuous, then
`e^(lam * t) * q t = q 0 + ∫ s in 0..t, e^(lam * s) * (w s + lam * q s)`. -/
theorem exp_mul_eq_add_integral_of_hasDerivWithinAt {T lam : ℝ} (hT : 0 ≤ T)
    {q w : ℝ → ℝ} (hw : Continuous w)
    (hq : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt q (w t) (Icc (0 : ℝ) T) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Real.exp (lam * t) * q t =
      q 0 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * (w s + lam * q s) := by
  have hq_cont : ContinuousOn q (Icc 0 T) := fun s hs ↦ (hq s hs).continuousWithinAt
  let qExt : ℝ → ℝ := fun s ↦ q (Set.projIcc 0 T hT s)
  have hqExt_cont : Continuous qExt :=
    hq_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 T hT s).2
  let integrand : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * (w s + lam * qExt s)
  have hint_cont : Continuous integrand :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hw.add (continuous_const.mul hqExt_cont))
  let H : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * q s - ∫ r in (0 : ℝ)..s, integrand r
  have hH_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt H 0 (Icc (0 : ℝ) T) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (lam * r)) (Real.exp (lam * s) * lam) s := by
      have h0 := (Real.hasDerivAt_exp (lam * s)).comp s ((hasDerivAt_id s).const_mul lam)
      simp only [mul_one] at h0
      exact h0
    have hmul : HasDerivWithinAt (fun r ↦ Real.exp (lam * r) * q r)
        (Real.exp (lam * s) * lam * q s + Real.exp (lam * s) * w s) (Icc (0 : ℝ) T) s :=
      hexp.hasDerivWithinAt.mul (hq s hs)
    have hint : HasDerivWithinAt (fun r ↦ ∫ u in (0 : ℝ)..r, integrand u)
        (integrand s) (Icc (0 : ℝ) T) s :=
      (hint_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt
    have hsub := hmul.sub hint
    have hval : Real.exp (lam * s) * lam * q s + Real.exp (lam * s) * w s - integrand s = 0 := by
      dsimp [integrand, qExt]
      rw [Set.projIcc_of_mem hT hs]
      ring
    rwa [hval] at hsub
  have hH_eq : H t = H 0 := by
    have hle := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hH_deriv (fun _ _ ↦ le_of_eq norm_zero) (left_mem_Icc.2 hT) ht
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hle
    exact hle
  have hint_congr : ∫ s in (0 : ℝ)..t, integrand s =
      ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * (w s + lam * q s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [integrand, qExt]
    rw [Set.projIcc_of_mem hT hs_mem]
  dsimp [H] at hH_eq
  rw [integral_same, sub_zero, mul_zero, Real.exp_zero, one_mul, hint_congr] at hH_eq
  linarith

/-- Remark 5.1 of `arXiv:2301.03336v1` (forward direction):
every solution of the QFDE `(1.1)` satisfies the hybrid functional integral system `(5.3)`. -/
theorem isQFDESolution_imp_integral {T lam : ℝ} (hT : 0 < T) {b : ℝ → ℝ}
    {f₁ f₂ g p : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g))
    {x₀ y₀ : ℝ} {sol : C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)}
    (hsol : IsQFDESolution hT lam b f₁ f₂ g p x₀ y₀ sol) :
    IsQFDEIntegralSolution hT lam b f₁ f₂ g p x₀ y₀ sol := by
  have hf₂_ne := hsol.1
  have hb_ne := hsol.2.1
  have hdiff := hsol.2.2.1
  have hy_eq := hsol.2.2.2.1
  have hx0 := hsol.2.2.2.2.1
  have hy0 := hsol.2.2.2.2.2
  have hf₂_0 : f₂ 0 y₀ ≠ 0 := by
    have h0 := hf₂_ne ⟨0, left_mem_Icc.2 hT.le⟩
    rwa [hy0] at h0
  refine ⟨hf₂_0, hf₂_ne, hb_ne, fun t ↦ ?_, hy_eq⟩
  have hq_cont : ContinuousOn (qfdeQuotient hT.le f₁ f₂ sol.1 sol.2) (Icc 0 T) :=
    fun s hs ↦ (hdiff ⟨s, hs⟩).continuousWithinAt
  let qExt : ℝ → ℝ := fun s ↦ qfdeQuotient hT.le f₁ f₂ sol.1 sol.2 (Set.projIcc 0 T hT.le s)
  have hqExt_cont : Continuous qExt :=
    hq_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 T hT.le s).2
  let wExt : ℝ → ℝ := fun s ↦ g s (extendIcc hT.le sol.2 s) - lam * qExt s
  have hwExt_cont : Continuous wExt :=
    (hg.comp (continuous_id.prodMk (continuous_extendIcc hT.le sol.2))).sub
      (continuous_const.mul hqExt_cont)
  have hq : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (qfdeQuotient hT.le f₁ f₂ sol.1 sol.2) (wExt s) (Icc (0 : ℝ) T) s := by
    intro s hs
    have hds := hdiff ⟨s, hs⟩
    have hw_eq : g s (sol.2 ⟨s, hs⟩) - lam * qfdeQuotient hT.le f₁ f₂ sol.1 sol.2 s = wExt s := by
      dsimp [wExt, qExt]
      rw [extendIcc_of_mem hT.le sol.2 hs, Set.projIcc_of_mem hT.le hs]
    rwa [hw_eq] at hds
  have hexp := exp_mul_eq_add_integral_of_hasDerivWithinAt (lam := lam) hT.le hwExt_cont hq t.2
  have hint_eq : ∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) *
      (wExt s + lam * qfdeQuotient hT.le f₁ f₂ sol.1 sol.2 s) =
      ∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) * g s (extendIcc hT.le sol.2 s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc (0 : ℝ) T := by
      rw [uIcc_of_le t.2.1] at hs
      exact ⟨hs.1, hs.2.trans t.2.2⟩
    dsimp [wExt, qExt]
    rw [Set.projIcc_of_mem hT.le hs_mem]
    ring
  rw [hint_eq] at hexp
  have hq0 : qfdeQuotient hT.le f₁ f₂ sol.1 sol.2 0 = (x₀ - f₁ 0 x₀) / f₂ 0 y₀ := by
    dsimp [qfdeQuotient]
    rw [extendIcc_of_mem hT.le sol.1 (left_mem_Icc.2 hT.le),
      extendIcc_of_mem hT.le sol.2 (left_mem_Icc.2 hT.le), hx0, hy0]
  rw [hq0] at hexp
  have hqt : qfdeQuotient hT.le f₁ f₂ sol.1 sol.2 t.1 =
      (sol.1 t - f₁ t.1 (sol.1 t)) / f₂ t.1 (sol.2 t) := by
    dsimp [qfdeQuotient]
    rw [extendIcc_of_mem hT.le sol.1 t.2, extendIcc_of_mem hT.le sol.2 t.2]
  rw [hqt] at hexp
  have hdiv : (sol.1 t - f₁ t.1 (sol.1 t)) / f₂ t.1 (sol.2 t) =
      ((x₀ - f₁ 0 x₀) / f₂ 0 y₀) * Real.exp (-lam * t.1) +
        Real.exp (-lam * t.1) * ∫ s in (0 : ℝ)..t.1,
          Real.exp (lam * s) * g s (extendIcc hT.le sol.2 s) := by
    have hexp_mul := congrArg (fun z ↦ Real.exp (-lam * t.1) * z) hexp
    have hexp1 : Real.exp (-lam * t.1) * Real.exp (lam * t.1) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rw [← mul_assoc, hexp1, one_mul,
      mul_add, mul_comm (Real.exp (-lam * t.1)) ((x₀ - f₁ 0 x₀) / f₂ 0 y₀)] at hexp_mul
    exact hexp_mul
  have hsub := (div_eq_iff (hf₂_ne t)).1 hdiv
  rw [mul_comm] at hsub
  exact (sub_eq_iff_eq_add.1 hsub).trans (add_comm _ _)

/-- Remark 5.1 of `arXiv:2301.03336v1` (converse direction):
every continuous solution of the hybrid functional integral system `(5.3)` is a
solution of the QFDE `(1.1)` whenever `(x₀, y₀)` is uniquely determined by the initial quotient
and algebraic `y`-equation at `t = 0`. -/
theorem isQFDEIntegralSolution_imp_solution {T lam : ℝ} (hT : 0 < T) {b : ℝ → ℝ}
    {f₁ f₂ g p : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g))
    {x₀ y₀ : ℝ} {sol : C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)}
    (hinit_uniq : ∀ x y : ℝ,
      y = (1 + b 0 * |x|)⁻¹ - p 0 ((1 + b 0 * |x|)⁻¹) + p 0 y →
      (x - f₁ 0 x) / f₂ 0 y = (x₀ - f₁ 0 x₀) / f₂ 0 y₀ → x = x₀ ∧ y = y₀)
    (hint : IsQFDEIntegralSolution hT lam b f₁ f₂ g p x₀ y₀ sol) :
    IsQFDESolution hT lam b f₁ f₂ g p x₀ y₀ sol := by
  have hf₂_ne := hint.2.1
  have hb_ne := hint.2.2.1
  have hx_int := hint.2.2.2.1
  have hy_eq := hint.2.2.2.2
  let c := (x₀ - f₁ 0 x₀) / f₂ 0 y₀
  let integrand : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * g s (extendIcc hT.le sol.2 s)
  have hint_cont : Continuous integrand :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg.comp (continuous_id.prodMk (continuous_extendIcc hT.le sol.2)))
  let rhs : ℝ → ℝ := fun t ↦ c * Real.exp (-lam * t) +
    Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, integrand s
  have hq_eq : EqOn (qfdeQuotient hT.le f₁ f₂ sol.1 sol.2) rhs (Icc 0 T) := by
    intro t ht
    dsimp [qfdeQuotient, rhs, c, integrand]
    rw [extendIcc_of_mem hT.le sol.1 ht, extendIcc_of_mem hT.le sol.2 ht]
    rw [div_eq_iff (hf₂_ne ⟨t, ht⟩)]
    have h1 := hx_int ⟨t, ht⟩
    linarith
  have hinit0 : sol.1 ⟨0, left_mem_Icc.2 hT.le⟩ = x₀ ∧ sol.2 ⟨0, left_mem_Icc.2 hT.le⟩ = y₀ := by
    apply hinit_uniq
    · exact hy_eq ⟨0, left_mem_Icc.2 hT.le⟩
    · have h0 := hx_int ⟨0, left_mem_Icc.2 hT.le⟩
      simp only [mul_zero, Real.exp_zero, mul_one, integral_same] at h0
      rw [div_eq_iff (hf₂_ne ⟨0, left_mem_Icc.2 hT.le⟩)]
      linarith
  refine ⟨hf₂_ne, hb_ne, fun t ↦ ?_, hy_eq, hinit0.1, hinit0.2⟩
  have hrhs_deriv : HasDerivAt rhs
      (g t.1 (sol.2 t) - lam * rhs t.1) t.1 := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-lam * r)) (Real.exp (-lam * t.1) * (-lam)) t.1 := by
      have h0 := (Real.hasDerivAt_exp (-lam * t.1)).comp t.1 ((hasDerivAt_id t.1).const_mul (-lam))
      simp only [mul_one] at h0
      exact h0
    have hI : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, integrand s) (integrand t.1) t.1 :=
      (hint_cont.integral_hasStrictDerivAt 0 t.1).hasDerivAt
    have hterm1 : HasDerivAt (fun r ↦ c * Real.exp (-lam * r))
        (c * (Real.exp (-lam * t.1) * (-lam))) t.1 :=
      hexp.const_mul c
    have hterm2 : HasDerivAt (fun r ↦ Real.exp (-lam * r) * ∫ s in (0 : ℝ)..r, integrand s)
        (Real.exp (-lam * t.1) * (-lam) * (∫ s in (0 : ℝ)..t.1, integrand s) +
          Real.exp (-lam * t.1) * integrand t.1) t.1 :=
      hexp.mul hI
    have hsum := hterm1.add hterm2
    have hval : c * (Real.exp (-lam * t.1) * (-lam)) +
        (Real.exp (-lam * t.1) * (-lam) * (∫ s in (0 : ℝ)..t.1, integrand s) +
          Real.exp (-lam * t.1) * integrand t.1) = g t.1 (sol.2 t) - lam * rhs t.1 := by
      dsimp [rhs, integrand]
      rw [extendIcc_of_mem hT.le sol.2 t.2]
      have hexp_cancel : Real.exp (-lam * t.1) * Real.exp (lam * t.1) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      have hterm_simp : Real.exp (-lam * t.1) * (Real.exp (lam * t.1) * g t.1 (sol.2 t)) =
          g t.1 (sol.2 t) := by
        rw [← mul_assoc, hexp_cancel, one_mul]
      rw [hterm_simp]
      ring
    rwa [hval] at hsum
  have hderiv_w : HasDerivWithinAt (qfdeQuotient hT.le f₁ f₂ sol.1 sol.2)
      (g t.1 (sol.2 t) - lam * qfdeQuotient hT.le f₁ f₂ sol.1 sol.2 t.1) (Icc 0 T) t.1 := by
    have h1 := hrhs_deriv.hasDerivWithinAt.congr hq_eq (hq_eq t.2)
    rwa [← hq_eq t.2] at h1
  exact hderiv_w

end IntegratingFactorAndRemark51

section QFDEOperators

/-- Operator `(A x)(t) = f₁(t, x(t))` on `C(Icc 0 T, ℝ)`. -/
def qfdeOpA {T : ℝ} (f₁ : ℝ → ℝ → ℝ) (hf₁ : Continuous (Function.uncurry f₁))
    (x : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) where
  toFun t := f₁ t.1 (x t)
  continuous_toFun := hf₁.comp (continuous_subtype_val.prodMk x.continuous)

/-- Operator `(B y)(t) = f₂(t, y(t))` on `C(Icc 0 T, ℝ)`. -/
def qfdeOpB {T : ℝ} (f₂ : ℝ → ℝ → ℝ) (hf₂ : Continuous (Function.uncurry f₂))
    (y : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) where
  toFun t := f₂ t.1 (y t)
  continuous_toFun := hf₂.comp (continuous_subtype_val.prodMk y.continuous)

/-- Operator `(C x)(t) = (1 + b(t)|x(t)|)⁻¹ - p(t, (1 + b(t)|x(t)|)⁻¹)` on `C(Icc 0 T, ℝ)`. -/
noncomputable def qfdeOpC {T : ℝ} (b : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hb : Continuous b) (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ b t)
    (hp : Continuous (Function.uncurry p))
    (x : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) where
  toFun t := (1 + b t.1 * |x t|)⁻¹ - p t.1 ((1 + b t.1 * |x t|)⁻¹)
  continuous_toFun := by
    have hdenom : Continuous fun t : Icc (0 : ℝ) T ↦ 1 + b t.1 * |x t| :=
      continuous_const.add ((hb.comp continuous_subtype_val).mul x.continuous.abs)
    have hinv : Continuous fun t : Icc (0 : ℝ) T ↦ (1 + b t.1 * |x t|)⁻¹ :=
      hdenom.inv₀ fun t ↦ by
        have := mul_nonneg (hb_nonneg t.1 t.2) (abs_nonneg (x t))
        linarith
    exact hinv.sub (hp.comp (continuous_subtype_val.prodMk hinv))

/-- Operator `(D y)(t) = p(t, y(t))` on `C(Icc 0 T, ℝ)`. -/
def qfdeOpD {T : ℝ} (p : ℝ → ℝ → ℝ) (hp : Continuous (Function.uncurry p))
    (y : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) where
  toFun t := p t.1 (y t)
  continuous_toFun := hp.comp (continuous_subtype_val.prodMk y.continuous)

/-- Operator `(B' y)(t) = c e^(-λ t) + e^(-λ t) ∫₀^t e^(λ s) g(s, y(s)) ds` on `C(Icc 0 T, ℝ)`. -/
noncomputable def qfdeOpB' {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) (c : ℝ)
    (y : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) where
  toFun t := c * Real.exp (-lam * t.1) +
    Real.exp (-lam * t.1) * ∫ s in (0 : ℝ)..t.1,
      Real.exp (lam * s) * g s (extendIcc hT y s)
  continuous_toFun := by
    let integrand : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * g s (extendIcc hT y s)
    have hint_cont : Continuous integrand :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hg.comp (continuous_id.prodMk (continuous_extendIcc hT y)))
    have hint_func_cont : Continuous fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, integrand s :=
      continuous_iff_continuousAt.2 fun u ↦
        (hint_cont.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
    have hexp_cont : Continuous fun t : Icc (0 : ℝ) T ↦ Real.exp (-lam * t.1) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
    exact (continuous_const.mul hexp_cont).add
      (hexp_cont.mul (hint_func_cont.comp continuous_subtype_val))

theorem qfdeOpA_apply {T : ℝ} (f₁ : ℝ → ℝ → ℝ) (hf₁ : Continuous (Function.uncurry f₁))
    (x : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    qfdeOpA f₁ hf₁ x t = f₁ t.1 (x t) := by rfl

theorem qfdeOpB_apply {T : ℝ} (f₂ : ℝ → ℝ → ℝ) (hf₂ : Continuous (Function.uncurry f₂))
    (y : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    qfdeOpB f₂ hf₂ y t = f₂ t.1 (y t) := by rfl

theorem qfdeOpC_apply {T : ℝ} (b : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (hb : Continuous b) (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ b t)
    (hp : Continuous (Function.uncurry p))
    (x : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    qfdeOpC b p hb hb_nonneg hp x t =
      (1 + b t.1 * |x t|)⁻¹ - p t.1 ((1 + b t.1 * |x t|)⁻¹) := by rfl

theorem qfdeOpD_apply {T : ℝ} (p : ℝ → ℝ → ℝ) (hp : Continuous (Function.uncurry p))
    (y : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    qfdeOpD p hp y t = p t.1 (y t) := by rfl

theorem qfdeOpB'_apply {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) (c : ℝ)
    (y : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    qfdeOpB' hT lam g hg c y t =
      c * Real.exp (-lam * t.1) +
        Real.exp (-lam * t.1) * ∫ s in (0 : ℝ)..t.1,
          Real.exp (lam * s) * g s (extendIcc hT y s) := by rfl

end QFDEOperators

section TheoremFiveOne

private theorem exp_neg_mul_exp (a : ℝ) : Real.exp (-a) * Real.exp a = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem continuous_exp_mul_g {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (y : C(Icc (0 : ℝ) T, ℝ)) :
    Continuous fun s : ℝ ↦ Real.exp (lam * s) * g s (extendIcc hT y s) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (hg.comp (continuous_id.prodMk (continuous_extendIcc hT y)))

private theorem inv_one_add_mul_abs_mem_Icc {a u : ℝ} (ha : 0 ≤ a) :
    (1 + a * |u|)⁻¹ ∈ Icc (0 : ℝ) 1 :=
  ⟨inv_nonneg.2 (by have := mul_nonneg ha (abs_nonneg u); linarith),
   inv_le_one_of_one_le₀ (by have := mul_nonneg ha (abs_nonneg u); linarith)⟩

private theorem inv_one_add_mul_abs_sub_le {a u₁ u₂ : ℝ} (ha : 0 ≤ a) :
    |(1 + a * |u₁|)⁻¹ - (1 + a * |u₂|)⁻¹| ≤ a * |u₁ - u₂| := by
  set d₁ : ℝ := 1 + a * |u₁|
  set d₂ : ℝ := 1 + a * |u₂|
  have hd₁ : 1 ≤ d₁ := by have := mul_nonneg ha (abs_nonneg u₁); linarith
  have hd₂ : 1 ≤ d₂ := by have := mul_nonneg ha (abs_nonneg u₂); linarith
  have hsub : d₁⁻¹ - d₂⁻¹ = a * (|u₂| - |u₁|) / (d₁ * d₂) := by
    have : d₁ ≠ 0 := by linarith
    have : d₂ ≠ 0 := by linarith
    field_simp; dsimp [d₁, d₂]; ring
  rw [hsub, abs_div, abs_mul, abs_of_nonneg ha,
    abs_of_pos (mul_pos (by linarith : 0 < d₁) (by linarith : 0 < d₂))]
  calc
    a * |(|u₂| - |u₁|)| / (d₁ * d₂) ≤ a * |(|u₂| - |u₁|)| :=
      div_le_self (mul_nonneg ha (abs_nonneg _)) (one_le_mul_of_one_le_of_one_le hd₁ hd₂)
    _ ≤ a * |u₂ - u₁| := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u₂ u₁) ha
    _ = a * |u₁ - u₂| := by rw [abs_sub_comm]

private theorem rat_bound_mono {L K d₁ d₂ : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hd₁ : 0 ≤ d₁) (h12 : d₁ ≤ d₂) :
    L * d₁ / (K + d₁) ≤ L * d₂ / (K + d₂) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hLK : 0 < L * K := mul_pos hL hK; nlinarith

private theorem abs_sub_le_rat_of_lip {f : ℝ → ℝ} {L K : ℝ}
    (hf : ∀ x y : ℝ, x ≥ y → 0 ≤ f x - f y ∧ f x - f y ≤ L * (x - y) / (K + (x - y)))
    (x y : ℝ) : |f x - f y| ≤ L * |x - y| / (K + |x - y|) := by
  rcases le_total y x with hle | hle
  · obtain ⟨h0, hup⟩ := hf x y hle
    rwa [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hle)]
  · obtain ⟨h0, hup⟩ := hf y x hle
    rwa [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hle)]

private theorem sub_psi_lower_bound {L K M B d : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hd : 0 ≤ d) (hsmall : L * (M * B + 1) ≤ K) :
    L * d ^ 2 / (K * (K + d)) ≤
      d - (L * d / (K + d) + M * (L * (B * d) / (K + B * d))) := by
  have hterm2 : M * (L * (B * d) / (K + B * d)) ≤ M * (L * (B * d) / K) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg hL.le (mul_nonneg hB hd)) hK
        (by have := mul_nonneg hB hd; linarith)) hM
  have hgap : L * d / K - L * d / (K + d) = L * d ^ 2 / (K * (K + d)) := by
    have : K + d ≠ 0 := by linarith
    have : K ≠ 0 := hK.ne'; field_simp; ring
  have hcoeff : 0 ≤ (1 - L * (M * B + 1) / K) * d :=
    mul_nonneg (sub_nonneg.2 ((div_le_one hK).2 hsmall)) hd
  have hid : d - (L * d / (K + d) + M * (L * (B * d) / K)) =
      (1 - L * (M * B + 1) / K) * d + (L * d / K - L * d / (K + d)) := by
    have : K ≠ 0 := hK.ne'; field_simp; ring
  linarith

private theorem lt_of_sub_psi_lt {L K M B d ε : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hd : 0 ≤ d) (hε : 0 < ε) (hsmall : L * (M * B + 1) ≤ K)
    (hlt : d - (L * d / (K + d) + M * (L * (B * d) / (K + B * d))) <
      L * ε ^ 2 / (K * (K + ε))) : d < ε := by
  by_contra hge
  push Not at hge
  have hlow := sub_psi_lower_bound hL hK hM hB hd hsmall
  have hmono : L * ε ^ 2 / (K * (K + ε)) ≤ L * d ^ 2 / (K * (K + d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ε ^ 2 * (K + d) ≤ d ^ 2 * (K + ε) := by
      have : 0 ≤ (d - ε) * (K * (d + ε) + ε * d) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h1 (mul_pos hL hK).le; linarith
  linarith

private theorem eq_of_contraction_fixed {p : ℝ → ℝ} {k w y : ℝ} (hk1 : k < 1)
    (hp : ∀ u v : ℝ, |p u - p v| ≤ k * |u - v|) (hy : y = w - p w + p y) : y = w := by
  have hdiff : |y - w| ≤ k * |y - w| :=
    (by rw [show y - w = p y - p w by linarith] : |y - w| = |p y - p w|).trans_le (hp y w)
  have habs0 : |y - w| = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith : (1 - k) * |y - w| ≤ 0) (sub_pos.2 hk1))
      (abs_nonneg _)
  exact sub_eq_zero.1 (abs_eq_zero.1 habs0)

/-- Initial-value uniqueness helper for Remark 5.1 under arbitrary nonnegative `b 0 ≥ 0`:
if `f₁ 0`, `f₂ 0` satisfy the rational Lipschitz condition, `f₂ 0 > 0`, `p 0` is a
`k`-contraction (`k < 1`), and `L * (|c| * b 0 + 1) ≤ K` where `c = (x₀ - f₁ 0 x₀) / f₂ 0 y₀`,
then any `(x, y)` matching `(x₀, y₀)` on the initial quotient and algebraic `y`-equation at
`t = 0` satisfies `x = x₀` and `y = y₀`. -/
theorem init_unique_of_smallness {b : ℝ → ℝ} {f₁ f₂ p : ℝ → ℝ → ℝ} {x₀ y₀ : ℝ}
    {L K k : ℝ}
    (hb0 : 0 ≤ b 0) (hL : 0 < L) (hK : 0 < K) (hk1 : k < 1)
    (hf₂_0_pos : ∀ y : ℝ, 0 < f₂ 0 y)
    (hf₁_0_lip : ∀ x y : ℝ, x ≥ y →
      0 ≤ f₁ 0 x - f₁ 0 y ∧ f₁ 0 x - f₁ 0 y ≤ L * (x - y) / (K + (x - y)))
    (hf₂_0_lip : ∀ x y : ℝ, x ≥ y →
      0 ≤ f₂ 0 x - f₂ 0 y ∧ f₂ 0 x - f₂ 0 y ≤ L * (x - y) / (K + (x - y)))
    (hp0_lip : ∀ u v : ℝ, |p 0 u - p 0 v| ≤ k * |u - v|)
    (hy₀_compat : y₀ = (1 + b 0 * |x₀|)⁻¹ - p 0 ((1 + b 0 * |x₀|)⁻¹) + p 0 y₀)
    (hsmall0 : L * (|(x₀ - f₁ 0 x₀) / f₂ 0 y₀| * b 0 + 1) ≤ K)
    {x y : ℝ}
    (hy : y = (1 + b 0 * |x|)⁻¹ - p 0 ((1 + b 0 * |x|)⁻¹) + p 0 y)
    (hq : (x - f₁ 0 x) / f₂ 0 y = (x₀ - f₁ 0 x₀) / f₂ 0 y₀) :
    x = x₀ ∧ y = y₀ := by
  have hy_val : y = (1 + b 0 * |x|)⁻¹ := eq_of_contraction_fixed hk1 hp0_lip hy
  have hy₀_val : y₀ = (1 + b 0 * |x₀|)⁻¹ := eq_of_contraction_fixed hk1 hp0_lip hy₀_compat
  set c : ℝ := (x₀ - f₁ 0 x₀) / f₂ 0 y₀
  have hx_eq : x = f₁ 0 x + f₂ 0 y * c := by
    have := (div_eq_iff (hf₂_0_pos y).ne').1 hq; linarith
  have hx₀_eq : x₀ = f₁ 0 x₀ + f₂ 0 y₀ * c := by
    have := (div_mul_cancel₀ (x₀ - f₁ 0 x₀) (hf₂_0_pos y₀).ne').symm; linarith
  have hx : x = x₀ := by
    by_contra hne
    set d : ℝ := |x - x₀|
    have hd_pos : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
    have h1 : |f₁ 0 x - f₁ 0 x₀| ≤ L * d / (K + d) := abs_sub_le_rat_of_lip hf₁_0_lip x x₀
    have h2 : |f₂ 0 y - f₂ 0 y₀| ≤ L * (b 0 * d) / (K + b 0 * d) :=
      (abs_sub_le_rat_of_lip hf₂_0_lip y y₀).trans
        (rat_bound_mono hL hK (abs_nonneg _)
          (by rw [hy_val, hy₀_val]; exact inv_one_add_mul_abs_sub_le hb0))
    have hd_le : d ≤ L * d / (K + d) + |c| * (L * (b 0 * d) / (K + b 0 * d)) := by
      calc
        d = |(f₁ 0 x - f₁ 0 x₀) + (f₂ 0 y - f₂ 0 y₀) * c| := by
          dsimp [d]; rw [show x - x₀ = (f₁ 0 x - f₁ 0 x₀) + (f₂ 0 y - f₂ 0 y₀) * c by linarith]
        _ ≤ |f₁ 0 x - f₁ 0 x₀| + |c| * |f₂ 0 y - f₂ 0 y₀| := by
          rw [mul_comm |c|, ← abs_mul]; exact abs_add_le _ _
        _ ≤ L * d / (K + d) + |c| * (L * (b 0 * d) / (K + b 0 * d)) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg c))
    have hlow := sub_psi_lower_bound hL hK (abs_nonneg c) hb0 hd_pos.le hsmall0
    have : 0 < L * d ^ 2 / (K * (K + d)) := by positivity
    linarith
  exact ⟨hx, by rw [hy_val, hy₀_val, hx]⟩

private theorem qfdeOpB'_continuousOn_unitBox {T lam : ℝ} (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (c : ℝ) :
    ContinuousOn (qfdeOpB' hT lam g hg c)
      {y : C(Icc (0 : ℝ) T, ℝ) | ∀ t : Icc (0 : ℝ) T, y t ∈ Icc (0 : ℝ) 1} := by
  have hg_uc := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  set η : ℝ := ε / (2 * (T + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 hg_uc η hη
  refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hnorm_le : ‖qfdeOpB' hT lam g hg c y - qfdeOpB' hT lam g hg c y₀‖ ≤ T * η := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, qfdeOpB'_apply, qfdeOpB'_apply]
    have hi1 : IntervalIntegrable
        (fun s ↦ Real.exp (lam * s) * g s (extendIcc hT y s)) volume 0 t.1 :=
      (continuous_exp_mul_g hT lam hg y).intervalIntegrable 0 t.1
    have hi2 : IntervalIntegrable
        (fun s ↦ Real.exp (lam * s) * g s (extendIcc hT y₀ s)) volume 0 t.1 :=
      (continuous_exp_mul_g hT lam hg y₀).intervalIntegrable 0 t.1
    have hsub : (c * Real.exp (-lam * t.1) + Real.exp (-lam * t.1) *
          ∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) * g s (extendIcc hT y s)) -
        (c * Real.exp (-lam * t.1) + Real.exp (-lam * t.1) *
          ∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) * g s (extendIcc hT y₀ s)) =
        Real.exp (-lam * t.1) * ∫ s in (0 : ℝ)..t.1,
          Real.exp (lam * s) * (g s (extendIcc hT y s) - g s (extendIcc hT y₀ s)) := by
      have h1 : (∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) * g s (extendIcc hT y s)) -
          (∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) * g s (extendIcc hT y₀ s)) =
          ∫ s in (0 : ℝ)..t.1,
            Real.exp (lam * s) * (g s (extendIcc hT y s) - g s (extendIcc hT y₀ s)) := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      linear_combination Real.exp (-lam * t.1) * h1
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs_int : |∫ s in (0 : ℝ)..t.1,
        Real.exp (lam * s) * (g s (extendIcc hT y s) - g s (extendIcc hT y₀ s))| ≤
        t.1 * (Real.exp (lam * t.1) * η) := by
      refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans ?_
      have hint := intervalIntegral.integral_mono_on (μ := volume) t.2.1
        (((continuous_exp_mul_g hT lam hg y).sub
          (continuous_exp_mul_g hT lam hg y₀)).abs.intervalIntegrable 0 t.1)
        (intervalIntegrable_const (c := Real.exp (lam * t.1) * η)) fun s hs ↦ ?_
      · simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub,
          Pi.sub_apply] using hint
      · have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
        dsimp only [Pi.sub_apply]
        rw [← mul_sub, extendIcc_of_mem hT y hs_mem, extendIcc_of_mem hT y₀ hs_mem,
          abs_mul, abs_of_pos (Real.exp_pos _)]
        have hpt : dist (s, y ⟨s, hs_mem⟩) (s, y₀ ⟨s, hs_mem⟩) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (by simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
            (y - y₀).norm_coe_le_norm ⟨s, hs_mem⟩ : |y ⟨s, hs_mem⟩ - y₀ ⟨s, hs_mem⟩| ≤
              ‖y - y₀‖).trans_lt
            (dist_eq_norm y y₀ ▸ hdist)
        exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hlam))
          (huc _ ⟨hs_mem, hy ⟨s, hs_mem⟩⟩ _ ⟨hs_mem, hy₀ ⟨s, hs_mem⟩⟩ hpt).le
          (abs_nonneg _) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left habs_int (Real.exp_pos (-lam * t.1)).le
    have hcancel : Real.exp (-lam * t.1) * (t.1 * (Real.exp (lam * t.1) * η)) = t.1 * η := by
      have h1 := exp_neg_mul_exp (lam * t.1); rw [← neg_mul] at h1
      calc
        Real.exp (-lam * t.1) * (t.1 * (Real.exp (lam * t.1) * η))
            = t.1 * (Real.exp (-lam * t.1) * Real.exp (lam * t.1)) * η := by ring
        _ = t.1 * η := by rw [h1, mul_one]
    exact (hcancel ▸ hmul).trans (mul_le_mul_of_nonneg_right t.2.2 hη.le)
  have h1 : T * η < (T + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη
  have h2 : (T + 1) * η = ε / 2 := by
    dsimp [η]
    have hT1 : T + 1 ≠ 0 := by linarith
    field_simp
  linarith

private theorem qfdeOpB'_bound_and_lipschitz {T lam : ℝ} (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g))
    (hg_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ, 0 ≤ g t y)
    (hg_mono : ∀ t ∈ Icc (0 : ℝ) T, Monotone (g t))
    {h_bound : ℝ} (hh_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ, ∫ s in (0 : ℝ)..t, g s y ≤ h_bound)
    (c : ℝ) {y : C(Icc (0 : ℝ) T, ℝ)}
    (hy : ∀ t : Icc (0 : ℝ) T, y t ∈ Icc (0 : ℝ) 1) :
    let G_max : ℝ := ‖(⟨fun t : Icc (0 : ℝ) T ↦ g t.1 1,
      hg.comp (continuous_subtype_val.prodMk continuous_const)⟩ : C(Icc (0 : ℝ) T, ℝ))‖
    ‖qfdeOpB' hT lam g hg c y‖ ≤ |c| + h_bound ∧
    (qfdeOpB' hT lam g hg c y) ⟨0, left_mem_Icc.2 hT⟩ = c ∧
    LipschitzWith (Real.toNNReal (G_max + lam * (|c| + h_bound))) (qfdeOpB' hT lam g hg c y) := by
  have hh0 : 0 ≤ h_bound := by simpa [integral_same] using hh_bdd 0 (left_mem_Icc.2 hT) 0
  set G_map : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ g t.1 1, hg.comp (continuous_subtype_val.prodMk continuous_const)⟩
  set G_max : ℝ := ‖G_map‖
  have hnorm : ‖qfdeOpB' hT lam g hg c y‖ ≤ |c| + h_bound := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
    rw [Real.norm_eq_abs, qfdeOpB'_apply]
    have hterm1 : |c * Real.exp (-lam * t.1)| ≤ |c| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg c) (Real.exp_le_one_iff.2 (by nlinarith [t.2.1]))
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) * g s (extendIcc hT y s) :=
      intervalIntegral.integral_nonneg t.2.1 fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
        rw [extendIcc_of_mem hT y hs_mem]
        exact mul_nonneg (Real.exp_pos _).le (hg_nonneg s hs_mem _)
    have hint_le : ∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) * g s (extendIcc hT y s) ≤
        Real.exp (lam * t.1) * ∫ s in (0 : ℝ)..t.1, g s 1 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on t.2.1
        ((continuous_exp_mul_g hT lam hg y).intervalIntegrable 0 t.1)
        ((continuous_const.mul
          (hg.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 t.1) fun s hs ↦ ?_
      have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [extendIcc_of_mem hT y hs_mem]
      exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hlam))
        (hg_mono s hs_mem (hy ⟨s, hs_mem⟩).2) (hg_nonneg s hs_mem _) (Real.exp_pos _).le
    have hterm2 : |Real.exp (-lam * t.1) *
        ∫ s in (0 : ℝ)..t.1, Real.exp (lam * s) * g s (extendIcc hT y s)| ≤ h_bound := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hint_nn]
      have h1 := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (-lam * t.1)).le
      have hc1 := exp_neg_mul_exp (lam * t.1); rw [← neg_mul] at hc1
      rw [← mul_assoc, hc1, one_mul] at h1
      exact h1.trans (hh_bdd t.1 t.2 1)
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hzero : (qfdeOpB' hT lam g hg c y) ⟨0, left_mem_Icc.2 hT⟩ = c := by simp [qfdeOpB'_apply]
  have hlip : LipschitzWith (Real.toNNReal (G_max + lam * (|c| + h_bound)))
      (qfdeOpB' hT lam g hg c y) := by
    let integrand : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * g s (extendIcc hT y s)
    let F : ℝ → ℝ := fun t ↦ c * Real.exp (-lam * t) +
      Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, integrand s
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt F (g t (extendIcc hT y t) - lam * F t) (Icc (0 : ℝ) T) t := by
      intro t _
      have hexp : HasDerivAt (fun r ↦ Real.exp (-lam * r)) (Real.exp (-lam * t) * (-lam)) t := by
        have h0 := (Real.hasDerivAt_exp (-lam * t)).comp t ((hasDerivAt_id t).const_mul (-lam))
        simp only [mul_one] at h0; exact h0
      have hI := ((continuous_exp_mul_g hT lam hg y).integral_hasStrictDerivAt 0 t).hasDerivAt
      have hsum := (hexp.const_mul c).add (hexp.mul hI)
      have hc1 := exp_neg_mul_exp (lam * t); rw [← neg_mul] at hc1
      have hterm : Real.exp (-lam * t) * (Real.exp (lam * t) * g t (extendIcc hT y t)) =
          g t (extendIcc hT y t) := by rw [← mul_assoc, hc1, one_mul]
      have hval : c * (Real.exp (-lam * t) * (-lam)) +
          (Real.exp (-lam * t) * (-lam) * (∫ s in (0 : ℝ)..t, integrand s) +
            Real.exp (-lam * t) * integrand t) = g t (extendIcc hT y t) - lam * F t := by
        dsimp [F, integrand]; rw [hterm]; ring
      exact (hval ▸ hsum).hasDerivWithinAt
    have hF_bound : ∀ t ∈ Icc (0 : ℝ) T,
        ‖g t (extendIcc hT y t) - lam * F t‖ ≤ G_max + lam * (|c| + h_bound) := by
      intro t ht
      rw [Real.norm_eq_abs, extendIcc_of_mem hT y ht]
      have hg_le : |g t (y ⟨t, ht⟩)| ≤ G_max := by
        rw [abs_of_nonneg (hg_nonneg t ht _)]
        have h2 : |G_map ⟨t, ht⟩| ≤ G_max := by
          simpa only [Real.norm_eq_abs] using G_map.norm_coe_le_norm ⟨t, ht⟩
        exact (hg_mono t ht (hy ⟨t, ht⟩).2).trans ((le_abs_self _).trans h2)
      have hFt_le : |F t| ≤ |c| + h_bound := by
        have h1 : |qfdeOpB' hT lam g hg c y ⟨t, ht⟩| ≤ ‖qfdeOpB' hT lam g hg c y‖ := by
          simpa only [Real.norm_eq_abs] using (qfdeOpB' hT lam g hg c y).norm_coe_le_norm ⟨t, ht⟩
        exact h1.trans hnorm
      calc
        |g t (y ⟨t, ht⟩) - lam * F t| ≤ |g t (y ⟨t, ht⟩)| + |lam * F t| := abs_sub _ _
        _ = |g t (y ⟨t, ht⟩)| + lam * |F t| := by rw [abs_mul, abs_of_nonneg hlam]
        _ ≤ G_max + lam * (|c| + h_bound) :=
          add_le_add hg_le (mul_le_mul_of_nonneg_left hFt_le hlam)
    rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ (by positivity)]
    intro t₁ t₂
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hF_deriv hF_bound t₂.2 t₁.2
  exact ⟨hnorm, hzero, hlip⟩

/-- Theorem 5.1 and Remark 5.2 of `arXiv:2301.03336v1` for arbitrary continuous
nonnegative coupling `b : ℝ → ℝ`: under continuity of `b, f₁, f₂, g`, positivity `f₂ > 0`, the
rational Lipschitz bounds on `f₁` and `f₂`, `k`-contractivity of `p` (`k < 1`), nonnegativity,
monotonicity, and uniform integral boundedness of `g`, initial compatibility of `y₀`, and the
smallness condition `L * ((|c| + h_bound) * ‖b‖_∞ + 1) ≤ K`, the coupled QFDE `(1.1)` admits a
continuous solution `(x, y) : C([0, T], ℝ) × C([0, T], ℝ)`. -/
theorem exists_qfde_solution {T lam : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam)
    {b : ℝ → ℝ} {f₁ f₂ g p : ℝ → ℝ → ℝ} {x₀ y₀ : ℝ}
    {L K k h_bound : ℝ}
    (hb : Continuous b) (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ b t)
    (hf₁ : Continuous (Function.uncurry f₁))
    (hf₂ : Continuous (Function.uncurry f₂))
    (hg : Continuous (Function.uncurry g))
    (hf₂_pos : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ, 0 < f₂ t y)
    (hL : 0 < L) (hK : 0 < K)
    (hf₁_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : ℝ, x ≥ y →
      0 ≤ f₁ t x - f₁ t y ∧ f₁ t x - f₁ t y ≤ L * (x - y) / (K + (x - y)))
    (hf₂_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : ℝ, x ≥ y →
      0 ≤ f₂ t x - f₂ t y ∧ f₂ t x - f₂ t y ≤ L * (x - y) / (K + (x - y)))
    (hk1 : k < 1)
    (hp_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ u v : ℝ, |p t u - p t v| ≤ k * |u - v|)
    (hg_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ, 0 ≤ g t y)
    (hg_mono : ∀ t ∈ Icc (0 : ℝ) T, Monotone (g t))
    (hh_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ, ∫ s in (0 : ℝ)..t, g s y ≤ h_bound)
    (hy₀_compat : y₀ = (1 + b 0 * |x₀|)⁻¹ - p 0 ((1 + b 0 * |x₀|)⁻¹) + p 0 y₀)
    (hsmall : let b_map : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ b t.1, hb.comp continuous_subtype_val⟩
      let c := (x₀ - f₁ 0 x₀) / f₂ 0 y₀
      L * ((|c| + h_bound) * ‖b_map‖ + 1) ≤ K) :
    ∃ sol : C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ),
      IsQFDESolution hT lam b f₁ f₂ g p x₀ y₀ sol := by
  classical
  have hh0 : 0 ≤ h_bound := by simpa [integral_same] using hh_bdd 0 (left_mem_Icc.2 hT.le) 0
  set c : ℝ := (x₀ - f₁ 0 x₀) / f₂ 0 y₀
  set M : ℝ := |c| + h_bound
  have hM : 0 ≤ M := by positivity
  set b_map : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ b t.1, hb.comp continuous_subtype_val⟩
  set B_norm : ℝ := ‖b_map‖
  have hB : 0 ≤ B_norm := norm_nonneg _
  have hb_le_B : ∀ t : Icc (0 : ℝ) T, b t.1 ≤ B_norm := fun t ↦ by
    have h1 : |b_map t| ≤ B_norm := by simpa only [Real.norm_eq_abs] using b_map.norm_coe_le_norm t
    change |b t.1| ≤ B_norm at h1
    rwa [abs_of_nonneg (hb_nonneg t.1 t.2)] at h1
  have hsmall' : L * (M * B_norm + 1) ≤ K := hsmall
  set K_z : Set C(Icc (0 : ℝ) T, ℝ) := closedBall 0 M
  have hz_le : ∀ {z : C(Icc (0 : ℝ) T, ℝ)}, z ∈ K_z → ∀ t : Icc (0 : ℝ) T, |z t| ≤ M :=
    fun {z} hz t ↦ (by simpa only [Real.norm_eq_abs] using z.norm_coe_le_norm t : |z t| ≤ ‖z‖).trans
      (by simpa only [K_z, mem_closedBall, dist_zero_right] using hz)
  let φ : ℝ → ℝ → ℝ → ℝ := fun t r u ↦ f₁ t u + f₂ t ((1 + b t * |u|)⁻¹) * r
  let ψ : ℝ → ℝ := fun d ↦ L * d / (K + d) + M * (L * (B_norm * d) / (K + B_norm * d))
  have hφ_lip : ∀ (t : Icc (0 : ℝ) T) {r : ℝ}, |r| ≤ M → ∀ u₁ u₂ : ℝ,
      |φ t.1 r u₁ - φ t.1 r u₂| ≤ ψ |u₁ - u₂| := by
    intro t r hr u₁ u₂
    have h1 := abs_sub_le_rat_of_lip (hf₁_lip t.1 t.2) u₁ u₂
    have h2 : |f₂ t.1 ((1 + b t.1 * |u₁|)⁻¹) - f₂ t.1 ((1 + b t.1 * |u₂|)⁻¹)| ≤
        L * (B_norm * |u₁ - u₂|) / (K + B_norm * |u₁ - u₂|) :=
      (abs_sub_le_rat_of_lip (hf₂_lip t.1 t.2) _ _).trans (rat_bound_mono hL hK (abs_nonneg _)
        ((inv_one_add_mul_abs_sub_le (hb_nonneg t.1 t.2)).trans
          (mul_le_mul_of_nonneg_right (hb_le_B t) (abs_nonneg _))))
    rw [show φ t.1 r u₁ - φ t.1 r u₂ = (f₁ t.1 u₁ - f₁ t.1 u₂) +
      (f₂ t.1 ((1 + b t.1 * |u₁|)⁻¹) - f₂ t.1 ((1 + b t.1 * |u₂|)⁻¹)) * r by dsimp [φ]; ring]
    calc
      |(f₁ t.1 u₁ - f₁ t.1 u₂) +
          (f₂ t.1 ((1 + b t.1 * |u₁|)⁻¹) - f₂ t.1 ((1 + b t.1 * |u₂|)⁻¹)) * r|
          ≤ |f₁ t.1 u₁ - f₁ t.1 u₂| +
            |f₂ t.1 ((1 + b t.1 * |u₁|)⁻¹) - f₂ t.1 ((1 + b t.1 * |u₂|)⁻¹)| * |r| := by
            rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ L * |u₁ - u₂| / (K + |u₁ - u₂|) +
            (L * (B_norm * |u₁ - u₂|) / (K + B_norm * |u₁ - u₂|)) * M :=
          add_le_add h1 (mul_le_mul h2 hr (abs_nonneg _) (by positivity))
      _ = ψ |u₁ - u₂| := by dsimp [ψ]; ring
  set F_map : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ f₁ t.1 0, hf₁.comp (continuous_subtype_val.prodMk continuous_const)⟩
  set B2_map : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ f₂ t.1 1, hf₂.comp (continuous_subtype_val.prodMk continuous_const)⟩
  set F_max : ℝ := ‖F_map‖
  set B2_max : ℝ := ‖B2_map‖
  have hB2_le : ∀ (t : Icc (0 : ℝ) T) {y : ℝ}, y ≤ 1 → |f₂ t.1 y| ≤ B2_max := fun t y hy1 ↦ by
    rw [abs_of_pos (hf₂_pos t.1 t.2 y)]
    have h2 : |B2_map t| ≤ B2_max := by
      simpa only [Real.norm_eq_abs] using B2_map.norm_coe_le_norm t
    exact (sub_nonneg.1 (hf₂_lip t.1 t.2 1 y hy1).1).trans ((le_abs_self _).trans h2)
  set R_x : ℝ := F_max + L + B2_max * M
  have hR_x : 0 ≤ R_x := by positivity
  have hφ_bdd : ∀ (t : Icc (0 : ℝ) T) {r : ℝ}, |r| ≤ M → ∀ u : ℝ, |φ t.1 r u| ≤ R_x := by
    intro t r hr u
    have hf1_diff : |f₁ t.1 u - f₁ t.1 0| ≤ L :=
      (abs_sub_le_rat_of_lip (hf₁_lip t.1 t.2) u 0).trans
        ((div_le_iff₀ (by linarith [abs_nonneg (u - 0)])).2 (by nlinarith [abs_nonneg (u - 0)]))
    have hf1_0 : |f₁ t.1 0| ≤ F_max := by
      have h1 : |F_map t| ≤ F_max := by simpa only [Real.norm_eq_abs] using F_map.norm_coe_le_norm t
      exact h1
    have hf1_le : |f₁ t.1 u| ≤ F_max + L := by
      have := abs_sub_le (f₁ t.1 u) (f₁ t.1 0) 0; simp only [sub_zero] at this; linarith
    have hf2_le := hB2_le t (inv_one_add_mul_abs_mem_Icc (u := u) (hb_nonneg t.1 t.2)).2
    calc
      |φ t.1 r u| ≤ |f₁ t.1 u| + |f₂ t.1 ((1 + b t.1 * |u|)⁻¹)| * |r| := by
        rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (F_max + L) + B2_max * M :=
        add_le_add hf1_le (mul_le_mul hf2_le hr (abs_nonneg _) (norm_nonneg _))
      _ = R_x := by ring
  have hex_S : ∀ (t : Icc (0 : ℝ) T) (r : ℝ), |r| ≤ M → ∃ u : ℝ, φ t.1 r u = u := by
    intro t r hr
    let h : ℝ → ℝ := fun u ↦ u - φ t.1 r u
    have hcont : Continuous h :=
      continuous_id.sub ((hf₁.comp (continuous_const.prodMk continuous_id)).add
        ((hf₂.comp (continuous_const.prodMk
          ((continuous_const.add (continuous_const.mul continuous_abs)).inv₀ fun u ↦ by
            change 1 + b t.1 * |u| ≠ 0
            have := mul_nonneg (hb_nonneg t.1 t.2) (abs_nonneg u); linarith))).mul
          continuous_const))
    have hmem0 : (0 : ℝ) ∈ Icc (h (-R_x)) (h R_x) :=
      ⟨by dsimp [h]; linarith [(abs_le.1 (hφ_bdd t hr (-R_x))).1],
       by dsimp [h]; linarith [(abs_le.1 (hφ_bdd t hr R_x)).2]⟩
    obtain ⟨u, _, hu⟩ :=
      intermediate_value_Icc (by linarith : -R_x ≤ R_x) hcont.continuousOn hmem0
    exact ⟨u, by dsimp [h] at hu; linarith⟩
  let S : Icc (0 : ℝ) T → ℝ → ℝ := fun t r ↦
    if hr : |r| ≤ M then Classical.choose (hex_S t r hr) else 0
  have hS_fix : ∀ (t : Icc (0 : ℝ) T) {r : ℝ}, |r| ≤ M → φ t.1 r (S t r) = S t r := by
    intro t r hr; simp only [S, hr, ↓reduceDIte]; exact Classical.choose_spec (hex_S t r hr)
  have hS_stab : ∀ (t₁ t₂ : Icc (0 : ℝ) T) {r₁ r₂ : ℝ} (_ : |r₁| ≤ M) (_ : |r₂| ≤ M),
      |S t₁ r₁ - S t₂ r₂| - ψ |S t₁ r₁ - S t₂ r₂| ≤
        |φ t₁.1 r₁ (S t₂ r₂) - φ t₂.1 r₂ (S t₂ r₂)| := by
    intro t₁ t₂ r₁ r₂ hr₁ hr₂
    have htri : |S t₁ r₁ - S t₂ r₂| ≤
        ψ |S t₁ r₁ - S t₂ r₂| + |φ t₁.1 r₁ (S t₂ r₂) - φ t₂.1 r₂ (S t₂ r₂)| :=
      calc
        |S t₁ r₁ - S t₂ r₂| = |(φ t₁.1 r₁ (S t₁ r₁) - φ t₁.1 r₁ (S t₂ r₂)) +
            (φ t₁.1 r₁ (S t₂ r₂) - φ t₂.1 r₂ (S t₂ r₂))| := by
          congr 1; linarith [hS_fix t₁ hr₁, hS_fix t₂ hr₂]
        _ ≤ |φ t₁.1 r₁ (S t₁ r₁) - φ t₁.1 r₁ (S t₂ r₂)| +
            |φ t₁.1 r₁ (S t₂ r₂) - φ t₂.1 r₂ (S t₂ r₂)| := abs_add_le _ _
        _ ≤ ψ |S t₁ r₁ - S t₂ r₂| + |φ t₁.1 r₁ (S t₂ r₂) - φ t₂.1 r₂ (S t₂ r₂)| :=
          add_le_add (hφ_lip t₁ hr₁ _ _) le_rfl
    linarith
  have hS_cont_t : ∀ z ∈ K_z, Continuous fun t : Icc (0 : ℝ) T ↦ S t (z t) := by
    intro z hz
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    set u₀ : ℝ := S t₀ (z t₀)
    have hφ_cont : Continuous fun t : Icc (0 : ℝ) T ↦ φ t.1 (z t) u₀ :=
      (hf₁.comp (continuous_subtype_val.prodMk continuous_const)).add
        ((hf₂.comp (continuous_subtype_val.prodMk
          ((continuous_const.add ((hb.comp continuous_subtype_val).mul continuous_const)).inv₀
            fun t ↦ by
              change 1 + b t.1 * |u₀| ≠ 0
              have := mul_nonneg (hb_nonneg t.1 t.2) (abs_nonneg u₀); linarith))).mul z.continuous)
    obtain ⟨η, hη, hη_lt⟩ := Metric.continuousAt_iff.1 hφ_cont.continuousAt
      (L * ε ^ 2 / (K * (K + ε))) (by positivity)
    exact ⟨η, hη, fun t ht ↦ Real.dist_eq _ _ ▸ lt_of_sub_psi_lt hL hK hM hB (abs_nonneg _) hε
      hsmall' ((hS_stab t t₀ (hz_le hz t) (hz_le hz t₀)).trans_lt
        (by simpa only [Real.dist_eq, u₀] using hη_lt ht))⟩
  let 𝓢 : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ) := fun z ↦
    if hz : z ∈ K_z then ⟨fun t ↦ S t (z t), hS_cont_t z hz⟩ else 0
  have h𝓢_apply : ∀ {z : C(Icc (0 : ℝ) T, ℝ)}, z ∈ K_z → ∀ t : Icc (0 : ℝ) T,
      𝓢 z t = S t (z t) := fun hz t ↦ by simp only [𝓢, hz, ↓reduceDIte]; rfl
  have h𝓢_cont : ContinuousOn 𝓢 K_z := by
    rw [Metric.continuousOn_iff]
    intro z₀ hz₀ ε hε
    set ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    set δ : ℝ := L * ε' ^ 2 / (K * (K + ε'))
    have hδ : 0 < δ := by positivity
    set η : ℝ := δ / (B2_max + 1)
    have hη : 0 < η := by positivity
    refine ⟨η, hη, fun z hz hdist ↦ ?_⟩
    rw [dist_eq_norm]
    refine ((ContinuousMap.norm_le _ hε'.le).2 fun t ↦ ?_).trans_lt (half_lt_self hε)
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, h𝓢_apply hz t, h𝓢_apply hz₀ t]
    have hφ_diff : |φ t.1 (z t) (S t (z₀ t)) - φ t.1 (z₀ t) (S t (z₀ t))| < δ := by
      rw [show φ t.1 (z t) (S t (z₀ t)) - φ t.1 (z₀ t) (S t (z₀ t)) =
          f₂ t.1 ((1 + b t.1 * |S t (z₀ t)|)⁻¹) * (z t - z₀ t) by dsimp [φ]; ring, abs_mul]
      have hzt : |z t - z₀ t| < η :=
        (by simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
          (z - z₀).norm_coe_le_norm t : |z t - z₀ t| ≤ ‖z - z₀‖).trans_lt
          (dist_eq_norm z z₀ ▸ hdist)
      calc
        |f₂ t.1 ((1 + b t.1 * |S t (z₀ t)|)⁻¹)| * |z t - z₀ t|
            ≤ B2_max * η := mul_le_mul
              (hB2_le t (inv_one_add_mul_abs_mem_Icc (hb_nonneg t.1 t.2)).2)
              hzt.le (abs_nonneg _) (norm_nonneg _)
        _ < (B2_max + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη
        _ = δ := mul_div_cancel₀ δ (by positivity)
    exact (lt_of_sub_psi_lt hL hK hM hB (abs_nonneg _) hε' hsmall'
      ((hS_stab t t (hz_le hz t) (hz_le hz₀ t)).trans_lt hφ_diff)).le
  let W : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ) := fun x ↦
    ⟨fun t ↦ (1 + b t.1 * |x t|)⁻¹,
      (continuous_const.add ((hb.comp continuous_subtype_val).mul x.continuous.abs)).inv₀
        fun t ↦ by
          change 1 + b t.1 * |x t| ≠ 0
          have := mul_nonneg (hb_nonneg t.1 t.2) (abs_nonneg (x t)); linarith⟩
  have hW_mem : ∀ x : C(Icc (0 : ℝ) T, ℝ), ∀ t : Icc (0 : ℝ) T, W x t ∈ Icc (0 : ℝ) 1 :=
    fun x t ↦ inv_one_add_mul_abs_mem_Icc (hb_nonneg t.1 t.2)
  have hW_cont : Continuous W := by
    have hlip : LipschitzWith (Real.toNNReal B_norm) W := by
      rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hB]
      intro x₁ x₂
      rw [dist_eq_norm, dist_eq_norm]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply]
      exact (inv_one_add_mul_abs_sub_le (hb_nonneg t.1 t.2)).trans
        (mul_le_mul (hb_le_B t)
          (by simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
            (x₁ - x₂).norm_coe_le_norm t) (abs_nonneg _) hB)
    exact hlip.continuous
  let 𝓕 : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ) :=
    fun z ↦ qfdeOpB' hT.le lam g hg c (W (𝓢 z))
  have h𝓕_maps : MapsTo 𝓕 K_z K_z := fun z _ ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact (qfdeOpB'_bound_and_lipschitz hT.le hlam hg hg_nonneg hg_mono hh_bdd c (hW_mem (𝓢 z))).1
  have h𝓕_cont : ContinuousOn 𝓕 K_z :=
    (qfdeOpB'_continuousOn_unitBox hT.le hlam hg c).comp
      (hW_cont.comp_continuousOn h𝓢_cont) fun z _ ↦ hW_mem (𝓢 z)
  have h𝓕_comp : IsCompact (closure (𝓕 '' K_z)) := by
    set C_lip : ℝ≥0 := Real.toNNReal (‖(⟨fun t : Icc (0 : ℝ) T ↦ g t.1 1,
      hg.comp (continuous_subtype_val.prodMk continuous_const)⟩ : C(Icc (0 : ℝ) T, ℝ))‖ +
      lam * (|c| + h_bound))
    set S_comp : Set C(Icc (0 : ℝ) T, ℝ) :=
      {f : C(Icc (0 : ℝ) T, ℝ) | LipschitzWith C_lip f ∧ f ⟨0, left_mem_Icc.2 hT.le⟩ = c}
    have hS_comp : IsCompact S_comp :=
      TauCeti.isCompact_setOf_lipschitzWith_apply_eq C_lip (⟨0,
        left_mem_Icc.2 hT.le⟩ : Icc (0 : ℝ) T) c
    have hsub : 𝓕 '' K_z ⊆ S_comp := by
      rintro _ ⟨z, _, rfl⟩
      obtain ⟨_, h0, hlip⟩ :=
        qfdeOpB'_bound_and_lipschitz hT.le hlam hg hg_nonneg hg_mono hh_bdd c (hW_mem (𝓢 z))
      exact ⟨hlip, h0⟩
    exact hS_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub hS_comp.isClosed)
  obtain ⟨zStar, hzStar_mem, hzStar_fix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn
      isClosed_closedBall (convex_closedBall 0 M) ⟨0, mem_closedBall_self hM⟩
      h𝓕_cont h𝓕_maps h𝓕_comp
  let xStar : C(Icc (0 : ℝ) T, ℝ) := 𝓢 zStar
  let yStar : C(Icc (0 : ℝ) T, ℝ) := W xStar
  have hsmall0 : L * (|c| * b 0 + 1) ≤ K := by
    have := mul_le_mul (by dsimp [M]; linarith : |c| ≤ M) (hb_le_B ⟨0, left_mem_Icc.2 hT.le⟩)
      (hb_nonneg 0 (left_mem_Icc.2 hT.le)) hM
    nlinarith
  have hinit_uniq : ∀ x y : ℝ,
      y = (1 + b 0 * |x|)⁻¹ - p 0 ((1 + b 0 * |x|)⁻¹) + p 0 y →
      (x - f₁ 0 x) / f₂ 0 y = (x₀ - f₁ 0 x₀) / f₂ 0 y₀ → x = x₀ ∧ y = y₀ :=
    fun _ _ ↦ init_unique_of_smallness (hb_nonneg 0 (left_mem_Icc.2 hT.le)) hL hK hk1
      (hf₂_pos 0 (left_mem_Icc.2 hT.le)) (hf₁_lip 0 (left_mem_Icc.2 hT.le))
      (hf₂_lip 0 (left_mem_Icc.2 hT.le)) (hp_lip 0 (left_mem_Icc.2 hT.le)) hy₀_compat hsmall0
  have hint_sol : IsQFDEIntegralSolution hT lam b f₁ f₂ g p x₀ y₀ (xStar, yStar) := by
    refine ⟨(hf₂_pos 0 (left_mem_Icc.2 hT.le) y₀).ne',
      fun t ↦ (hf₂_pos t.1 t.2 (yStar t)).ne', fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · have := mul_nonneg (hb_nonneg t.1 t.2) (abs_nonneg (xStar t))
      linarith
    · have hx_fix : φ t.1 (zStar t) (xStar t) = xStar t := by
        dsimp [xStar]; rw [h𝓢_apply hzStar_mem t]; exact hS_fix t (hz_le hzStar_mem t)
      have hz_eq : zStar t = qfdeOpB' hT.le lam g hg c yStar t :=
        (congrFun (congrArg DFunLike.coe hzStar_fix) t).symm
      dsimp [φ] at hx_fix; rw [hz_eq, qfdeOpB'_apply] at hx_fix; exact hx_fix.symm
    · have hy_eq : yStar t = (1 + b t.1 * |xStar t|)⁻¹ := rfl
      rw [← hy_eq]; ring
  exact ⟨(xStar, yStar), isQFDEIntegralSolution_imp_solution hT hg hinit_uniq hint_sol⟩

end TheoremFiveOne

end Papers.arxiv_2301_03336
