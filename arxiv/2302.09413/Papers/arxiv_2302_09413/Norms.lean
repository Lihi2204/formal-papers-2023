module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Igor Furtat, "New
   Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances",
   arXiv:2302.09413 (v1), https://arxiv.org/abs/2302.09413. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2302_09413.Defs
public import Papers.arxiv_2302_09413.Ellipsoids

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Trace/Max Dualities, System Norms, and Illustrative Example (`arXiv:2302.09413v1`)

Formalization of Section 2.2 (Remark 1, Propositions 1–2), Section 2.3 (Propositions 3–4,
Theorem 5), and Section 2.4 (illustrative example) of Alexey Peregudin and Igor Furtat,
*New Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances*
(`arXiv:2302.09413v1`, `main.tex`).

## Main declarations

- **Trace and maximum-eigenvalue dualities**:
  - `Papers.arxiv_2302_09413.trace_mul_eq_trace_of_isAlphaEq` (`\label{pr:trace}`, algebraic core)
  - `Papers.arxiv_2302_09413.existsUnique_alpha_gramians_and_trace_eq`
  - `Papers.arxiv_2302_09413.omegaNormSq_eq_omegaDualNormSq`
- **System gain estimates**:
  - `Papers.arxiv_2302_09413.gainInftyP_sq_le_maxEig_le_trace`
  - `Papers.arxiv_2302_09413.gainQImpulse_sq_le_maxEig_le_trace`
  - `Papers.arxiv_2302_09413.system_gain_estimates`
- **Section 2.4 illustrative example**:
  - `Papers.arxiv_2302_09413.exampleSystem24`,
    `Papers.arxiv_2302_09413.example_section_2_4_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.09413v1`), Sections 2.2–2.4
(lines 361–590) and Appendix A.1 (lines 1205–1257):
- `\label{remark1}`, `\label{pr:trace}`:
  `Papers.arxiv_2302_09413.trace_mul_eq_trace_of_isAlphaEq`,
  `Papers.arxiv_2302_09413.existsUnique_alpha_gramians_and_trace_eq`.
- `\label{pr:max}`: `Papers.arxiv_2302_09413.omegaNormSq_eq_omegaDualNormSq`.
- `\label{pr:Pinequality}`: `Papers.arxiv_2302_09413.gainInftyP_sq_le_maxEig_le_trace`.
- `\label{pr:Qinequality}`: `Papers.arxiv_2302_09413.gainQImpulse_sq_le_maxEig_le_trace`.
- `\label{thm:norms}`: `Papers.arxiv_2302_09413.system_gain_estimates`.
- `\label{example}`: `Papers.arxiv_2302_09413.exampleSystem24`,
  `Papers.arxiv_2302_09413.example_section_2_4_witness`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_09413

open MeasureTheory Set Filter
open scoped ENNReal Matrix InnerProductSpace

/-! ### 1. Remark 1 and Proposition 1: Trace Duality and Existence of $\alpha$-Gramians -/

section TraceDuality

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

/-- **Algebraic trace duality for $\alpha$-equations**:
for any $\alpha > 0$ and solutions $P, Q$ of `IsAlphaReachabilityEq S.A S.B α P` and
`IsAlphaObservabilityEq S.A S.C α Q`, $\mathrm{trace}(C P C^\top) = \mathrm{trace}(B^\top Q B)$. -/
theorem trace_mul_eq_trace_of_isAlphaEq (S : StrictProperLTI n m k) {α : ℝ}
    {P Q : Matrix n n ℝ} (hα : 0 < α)
    (hP : IsAlphaReachabilityEq S.A S.B α P) (hQ : IsAlphaObservabilityEq S.A S.C α Q) :
    (S.C * P * S.Cᵀ).trace = (S.Bᵀ * Q * S.B).trace := by
  have h1 : α⁻¹ • (S.B * S.Bᵀ) = -(S.A * P + P * S.Aᵀ + α • P) :=
    eq_neg_of_add_eq_zero_right hP.2
  have h2 : α⁻¹ • (S.Cᵀ * S.C) = -(Q * S.A + S.Aᵀ * Q + α • Q) :=
    eq_neg_of_add_eq_zero_right hQ.2
  have htr1 : α⁻¹ * (S.C * P * S.Cᵀ).trace =
      -((Q * S.A * P).trace + (S.Aᵀ * Q * P).trace + α * (Q * P).trace) := by
    calc α⁻¹ * (S.C * P * S.Cᵀ).trace
        = α⁻¹ * (S.Cᵀ * S.C * P).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = ((α⁻¹ • (S.Cᵀ * S.C)) * P).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (-(Q * S.A + S.Aᵀ * Q + α • Q) * P).trace := by rw [h2]
      _ = -((Q * S.A * P).trace + (S.Aᵀ * Q * P).trace + α * (Q * P).trace) := by
            simp only [Matrix.neg_mul, Matrix.trace_neg, Matrix.add_mul, Matrix.trace_add,
              Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htr2 : α⁻¹ * (S.Bᵀ * Q * S.B).trace =
      -((Q * S.A * P).trace + (S.Aᵀ * Q * P).trace + α * (Q * P).trace) := by
    have hcyc1 : (Q * P * S.Aᵀ).trace = (S.Aᵀ * Q * P).trace := by
      rw [Matrix.trace_mul_cycle]
    calc α⁻¹ * (S.Bᵀ * Q * S.B).trace
        = α⁻¹ * (Q * (S.B * S.Bᵀ)).trace := by
            rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
              Matrix.mul_assoc]
      _ = (Q * (α⁻¹ • (S.B * S.Bᵀ))).trace := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = (Q * -(S.A * P + P * S.Aᵀ + α • P)).trace := by rw [h1]
      _ = -((Q * S.A * P).trace + (S.Aᵀ * Q * P).trace + α * (Q * P).trace) := by
            simp only [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_add, Matrix.trace_add,
              Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc]
            rw [hcyc1]
  exact mul_left_cancel₀ (inv_ne_zero hα.ne') (htr1.trans htr2.symm)

private lemma re_star_dotProduct_map_pos {P : Matrix n n ℝ} (hP : P.PosDef)
    {w : n → ℂ} (hw : w ≠ 0) :
    0 < (star w ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  let u : n → ℝ := fun i ↦ (w i).re
  let y : n → ℝ := fun i ↦ (w i).im
  have hterm : ∀ i j : n,
      (star (w i) * ((P i j : ℂ) * w j)).re =
        (w i).re * (P i j * (w j).re) + (w i).im * (P i j * (w j).im) := fun i j ↦ by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdecomp : (star w ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ w)).re =
      u ⬝ᵥ (P *ᵥ u) + y ⬝ᵥ (P *ᵥ y) := by
    have hlhs : (star w ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ w)).re =
        ∑ i : n, ∑ j : n, (star (w i) * ((P i j : ℂ) * w j)).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply,
        Complex.coe_algebraMap, Finset.mul_sum, Complex.re_sum]
    rw [hlhs]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, u, y]
  rw [hdecomp]
  have huy_ne : u ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hw; ext i
    exact Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)
  have hu_nn : 0 ≤ u ⬝ᵥ (P *ᵥ u) := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg u
  have hy_nn : 0 ≤ y ⬝ᵥ (P *ᵥ y) := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg y
  rcases huy_ne with hu_ne | hy_ne
  · linarith [show 0 < u ⬝ᵥ (P *ᵥ u) by simpa [star_trivial] using hP.dotProduct_mulVec_pos hu_ne]
  · linarith [show 0 < y ⬝ᵥ (P *ᵥ y) by simpa [star_trivial] using hP.dotProduct_mulVec_pos hy_ne]

variable [DecidableEq n]

private lemma isRoot_map_charpoly_iff_exists_eigenvector (A : Matrix n n ℝ) (z : ℂ) :
    Polynomial.aeval z (A.charpoly.map (algebraMap ℝ ℂ)) = 0 ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
  have hmap : Polynomial.aeval z (A.charpoly.map (algebraMap ℝ ℂ)) =
      (A.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
    have hcomp : (algebraMap ℂ ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext x; simp
    rw [hcomp, ← Matrix.charpoly_map]
  rw [hmap, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

private lemma isHurwitzStable_add_smul_one_of_re_le {A : Matrix n n ℝ} {r α : ℝ}
    (hr : ∀ μ : ℂ, Polynomial.aeval μ (A.charpoly.map (algebraMap ℝ ℂ)) = 0 → μ.re ≤ r)
    (hα : α < -2 * r) :
    (A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hmap : (A + (α / 2) • (1 : Matrix n n ℝ)).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) + ((α / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
  have hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = (z - ((α / 2 : ℝ) : ℂ)) • v := by
    rw [sub_smul]; exact eq_sub_of_add_eq hmv
  have hroot := (isRoot_map_charpoly_iff_exists_eigenvector A (z - ((α / 2 : ℝ) : ℂ))).mpr
    ⟨v, hv, hAv⟩
  have hle := hr (z - ((α / 2 : ℝ) : ℂ)) hroot
  simp only [Complex.sub_re, Complex.ofReal_re] at hle
  linarith

private lemma isControllable_add_smul_one_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} (c : ℝ) :
    (A + c • (1 : Matrix n n ℝ)).IsControllable B ↔ A.IsControllable B := by
  rw [Matrix.isControllable_real_iff_pbh, Matrix.isControllable_real_iff_pbh]
  have hmap : (A + c • (1 : Matrix n n ℝ))ᵀ.map (algebraMap ℝ ℂ) =
      Aᵀ.map (algebraMap ℝ ℂ) + (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  constructor
  · intro h lam v hv hAv
    refine h (lam + (c : ℂ)) v hv ?_
    rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, add_smul]
  · intro h lam v hv hAv
    rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hAv
    refine h (lam - (c : ℂ)) v hv ?_
    rw [sub_smul]; exact eq_sub_of_add_eq hAv

private lemma isControllable_smul_right_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {c : ℝ} (hc : c ≠ 0) :
    A.IsControllable (c • B) ↔ A.IsControllable B := by
  rw [Matrix.isControllable_real_iff_pbh, Matrix.isControllable_real_iff_pbh]
  have hmap : (c • B)ᵀ.map (algebraMap ℝ ℂ) = (c : ℂ) • Bᵀ.map (algebraMap ℝ ℂ) := by
    ext i j; simp
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  constructor
  · intro h lam v hv hAv hBv
    refine h lam v hv hAv ?_
    rw [hmap, Matrix.smul_mulVec, hBv, smul_zero]
  · intro h lam v hv hAv hBv
    rw [hmap, Matrix.smul_mulVec, smul_eq_zero] at hBv
    exact h lam v hv hAv (hBv.resolve_left hc')

private lemma isAlphaReachabilityEq_iff_shifted_lyapunov {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {α : ℝ} (hα : 0 < α) (P : Matrix n n ℝ) :
    IsAlphaReachabilityEq A B α P ↔
      P.PosDef ∧
        (A + (α / 2) • 1) * P + P * (A + (α / 2) • 1)ᵀ =
          -(((Real.sqrt α)⁻¹ • B) * ((Real.sqrt α)⁻¹ • B)ᵀ) := by
  rw [isAlphaReachabilityEq_iff]
  refine and_congr_right fun _ ↦ ?_
  have htr : (A + (α / 2) • (1 : Matrix n n ℝ))ᵀ = Aᵀ + (α / 2) • 1 := by
    simp [Matrix.transpose_add, Matrix.transpose_smul]
  have hlhs : (A + (α / 2) • 1) * P + P * (A + (α / 2) • 1)ᵀ =
      A * P + P * Aᵀ + α • P := by
    rw [htr, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    have hhalf : (α / 2) • P + (α / 2) • P = α • P := by rw [← add_smul, add_halves]
    calc A * P + (α / 2) • P + (P * Aᵀ + (α / 2) • P)
        = A * P + P * Aᵀ + ((α / 2) • P + (α / 2) • P) := by abel
      _ = A * P + P * Aᵀ + α • P := by rw [hhalf]
  have hrhs : ((Real.sqrt α)⁻¹ • B) * ((Real.sqrt α)⁻¹ • B)ᵀ = α⁻¹ • (B * Bᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hα.le]
  rw [hlhs, hrhs, eq_neg_iff_add_eq_zero]

/-- **Remark 1 & Proposition 1**:
If every complex eigenvalue of $A$ has real part at most $r < 0$, $(A, B)$ is controllable,
$(A, C)$ is observable, and $\alpha \in (0, -2 r)$, then $A + \frac{\alpha}{2} I$ is Hurwitz
stable, both $\alpha$-reachability and $\alpha$-observability equations admit unique positive
definite solutions $P_\alpha, Q_\alpha$ given by the shifted controllability/observability
Gramians, and $\mathrm{trace}(C P_\alpha C^\top) = \mathrm{trace}(B^\top Q_\alpha B) =
\|\mathcal{S}\|_{\varepsilon(\alpha)}^2$. -/
theorem existsUnique_alpha_gramians_and_trace_eq (S : StrictProperLTI n m k) {r α : ℝ}
    (hr : ∀ μ : ℂ, Polynomial.aeval μ (S.A.charpoly.map (algebraMap ℝ ℂ)) = 0 → μ.re ≤ r)
    (hctrl : S.A.IsControllable S.B) (hobs : S.A.IsObservable S.C)
    (hα : α ∈ Ioo (0 : ℝ) (-2 * r)) :
    (S.A + (α / 2) • 1).IsHurwitzStable ∧
      (∃! P, IsAlphaReachabilityEq S.A S.B α P) ∧
      (∃! Q, IsAlphaObservabilityEq S.A S.C α Q) ∧
      ∀ P Q, IsAlphaReachabilityEq S.A S.B α P → IsAlphaObservabilityEq S.A S.C α Q →
        (S.C * P * S.Cᵀ).trace = (S.Bᵀ * Q * S.B).trace ∧
          epsAlphaNormSq S α = (S.C * P * S.Cᵀ).trace ∧
          epsAlphaNormSq S α = (S.Bᵀ * Q * S.B).trace := by
  have hα0 : 0 < α := hα.1
  have hHurw : (S.A + (α / 2) • 1).IsHurwitzStable :=
    isHurwitzStable_add_smul_one_of_re_le hr hα.2
  have hHurwT : (S.Aᵀ + (α / 2) • 1).IsHurwitzStable := by
    have htr : (S.A + (α / 2) • (1 : Matrix n n ℝ))ᵀ = S.Aᵀ + (α / 2) • 1 := by
      simp [Matrix.transpose_add, Matrix.transpose_smul]
    rw [← htr]
    exact hHurw.transpose
  have hsqrt_ne : (Real.sqrt α)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hα0).ne'
  have hctrl' : (S.A + (α / 2) • 1).IsControllable ((Real.sqrt α)⁻¹ • S.B) :=
    (isControllable_smul_right_iff hsqrt_ne).mpr
      ((isControllable_add_smul_one_iff (α / 2)).mpr hctrl)
  have hctrlT' : (S.Aᵀ + (α / 2) • 1).IsControllable ((Real.sqrt α)⁻¹ • S.Cᵀ) :=
    (isControllable_smul_right_iff hsqrt_ne).mpr
      ((isControllable_add_smul_one_iff (α / 2)).mpr
        (Matrix.isObservable_iff_isControllable_transpose_field.mp hobs))
  let P₀ : Matrix n n ℝ :=
    Matrix.infiniteControllabilityGramian (S.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S.B)
  let Q₀ : Matrix n n ℝ :=
    Matrix.infiniteControllabilityGramian (S.Aᵀ + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S.Cᵀ)
  have hP₀ : IsAlphaReachabilityEq S.A S.B α P₀ := by
    rw [isAlphaReachabilityEq_iff_shifted_lyapunov hα0]
    exact ⟨hHurw.posDef_infiniteControllabilityGramian hctrl',
      hHurw.mul_infiniteControllabilityGramian_add_mul_transpose _⟩
  have hQ₀ : IsAlphaObservabilityEq S.A S.C α Q₀ := by
    rw [isAlphaObservabilityEq_iff_reachability_transpose,
      isAlphaReachabilityEq_iff_shifted_lyapunov hα0]
    exact ⟨hHurwT.posDef_infiniteControllabilityGramian hctrlT',
      hHurwT.mul_infiniteControllabilityGramian_add_mul_transpose _⟩
  have hP_uniq : ∀ P, IsAlphaReachabilityEq S.A S.B α P → P = P₀ := fun P hP ↦ by
    rw [isAlphaReachabilityEq_iff_shifted_lyapunov hα0] at hP
    exact hHurw.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hP.2
  have hQ_uniq : ∀ Q, IsAlphaObservabilityEq S.A S.C α Q → Q = Q₀ := fun Q hQ ↦ by
    rw [isAlphaObservabilityEq_iff_reachability_transpose,
      isAlphaReachabilityEq_iff_shifted_lyapunov hα0] at hQ
    exact hHurwT.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hQ.2
  refine ⟨hHurw, ⟨P₀, hP₀, hP_uniq⟩, ⟨Q₀, hQ₀, hQ_uniq⟩, fun P Q hP hQ ↦ ?_⟩
  have htr := trace_mul_eq_trace_of_isAlphaEq S hα0 hP hQ
  have heps : epsAlphaNormSq S α = (S.C * P * S.Cᵀ).trace := by
    rw [hP_uniq P hP, epsAlphaNormSq_def]
  exact ⟨htr, heps, heps.trans htr⟩

private lemma exists_spectral_abscissa_neg {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    ∃ r < (0 : ℝ),
      ∀ μ : ℂ, Polynomial.aeval μ (A.charpoly.map (algebraMap ℝ ℂ)) = 0 → μ.re ≤ r := by
  let roots := (A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset
  have hne0 : A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero
  have haeval_to_root : ∀ μ : ℂ,
      Polynomial.aeval μ (A.charpoly.map (algebraMap ℝ ℂ)) = 0 →
      (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := fun μ hμ ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map] at hμ
    have hcomp : (algebraMap ℂ ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext x; simp
    rwa [hcomp] at hμ
  by_cases hne : roots.Nonempty
  · let r : ℝ := roots.sup' hne (fun μ ↦ μ.re)
    have hr_neg : r < 0 := (Finset.sup'_lt_iff hne).mpr fun μ hμ ↦ by
      have hroot : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ :=
        Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hμ)
      exact (Matrix.isHurwitzStable_iff.mp hA) μ
        (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hroot)
    refine ⟨r, hr_neg, fun μ hμ ↦ ?_⟩
    exact Finset.le_sup' (fun z : ℂ ↦ z.re)
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr (haeval_to_root μ hμ)))
  · refine ⟨-1, by norm_num, fun μ hμ ↦ ?_⟩
    exact absurd ⟨μ, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hne0).mpr (haeval_to_root μ hμ))⟩ hne

private lemma isHurwitzStable_shifted_of_isAlphaReachabilityEq {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {α : ℝ} {P : Matrix n n ℝ} (hα : 0 < α)
    (hctrl : A.IsControllable B) (hP : IsAlphaReachabilityEq A B α P) :
    (A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  let Aα : Matrix n n ℝ := A + (α / 2) • 1
  let Bα : Matrix n m ℝ := (Real.sqrt α)⁻¹ • B
  change Aα.IsHurwitzStable
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hroot : Polynomial.aeval z (Aα.charpoly.map (algebraMap ℝ ℂ)) = 0 :=
    (isRoot_map_charpoly_iff_exists_eigenvector Aα z).mpr ⟨v, hv, hmv⟩
  have hrootT : Polynomial.aeval z (Aαᵀ.charpoly.map (algebraMap ℝ ℂ)) = 0 := by
    rwa [Matrix.charpoly_transpose]
  obtain ⟨w, hw, hAw⟩ := (isRoot_map_charpoly_iff_exists_eigenvector Aαᵀ z).mp hrootT
  have hlyap : Aα * P + P * Aαᵀ = -(Bα * Bαᵀ) :=
    ((isAlphaReachabilityEq_iff_shifted_lyapunov hα P).mp hP).2
  have hlyapC : Aα.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) +
      P.map (algebraMap ℝ ℂ) * Aαᵀ.map (algebraMap ℝ ℂ) =
      -(Bα.map (algebraMap ℝ ℂ) * Bαᵀ.map (algebraMap ℝ ℂ)) := by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℝ ↦ algebraMap ℝ ℂ (M i j)) hlyap
    simpa only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.map_apply,
      map_add, map_neg, map_sum, map_mul] using hij
  have hquad_eq :
      (star w ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ w)) * (star z + z) =
        -(star (Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) ⬝ᵥ (Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w)) := by
    have hmul1 : star w ⬝ᵥ ((Aα.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ)) *ᵥ w) =
        star z * (star w ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ w)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvm : star w ᵥ* Aα.map (algebraMap ℝ ℂ) = star (Aαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) := by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvm, hAw, star_smul, smul_dotProduct, smul_eq_mul]
    have hmul2 : star w ⬝ᵥ ((P.map (algebraMap ℝ ℂ) * Aαᵀ.map (algebraMap ℝ ℂ)) *ᵥ w) =
        z * (star w ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ w)) := by
      rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hrhs : star w ⬝ᵥ ((Bα.map (algebraMap ℝ ℂ) * Bαᵀ.map (algebraMap ℝ ℂ)) *ᵥ w) =
        star (Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) ⬝ᵥ (Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvm : star w ᵥ* Bα.map (algebraMap ℝ ℂ) = star (Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) := by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvm]
    have hdot := congrArg (fun M ↦ star w ⬝ᵥ (M *ᵥ w)) hlyapC
    simp only [Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg] at hdot
    rw [hmul1, hmul2, hrhs] at hdot
    linear_combination hdot
  have hP_pos : 0 < (star w ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ w)).re :=
    re_star_dotProduct_map_pos hP.1 hw
  have hB_pos : 0 < (star (Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) ⬝ᵥ
      (Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
    have hctrl_α : Aα.IsControllable Bα :=
      (isControllable_smul_right_iff (inv_ne_zero (Real.sqrt_pos.mpr hα).ne')).mpr
        ((isControllable_add_smul_one_iff (α / 2)).mpr hctrl)
    have hBw_ne : Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w ≠ 0 :=
      Matrix.isControllable_real_iff_pbh.mp hctrl_α z w hw hAw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hBw_ne
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      have hne0 : ((Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) j).re ≠ 0 ∨
          ((Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) j).im ≠ 0 := by
        by_contra hboth; push Not at hboth; exact hj (Complex.ext hboth.1 hboth.2)
      rcases hne0 with hre | him
      · nlinarith [mul_self_pos.mpr hre, mul_self_nonneg ((Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) j).im]
      · nlinarith [mul_self_pos.mpr him, mul_self_nonneg ((Bαᵀ.map (algebraMap ℝ ℂ) *ᵥ w) j).re]
  have hre_eq := congrArg Complex.re hquad_eq
  have hzz : (star z + z : ℂ) = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hzz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re] at hre_eq
  nlinarith

end TraceDuality

/-! ### 2. Proposition 2: Maximum-Eigenvalue Duality ($\omega$-Norm) -/

section MaxDuality

private lemma inv_smul_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (lam • P)⁻¹ = lam⁻¹ • P⁻¹ := by
  let _ : Invertible lam := invertibleOfNonzero hlam.ne'
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [Matrix.inv_smul P lam hdet, invOf_eq_inv]

private lemma posSemidef_sub_mul_transpose_iff_dual {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {P : Matrix n n ℝ} (hP : P.PosDef)
    (B : Matrix n m ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (P - B * Bᵀ).PosSemidef ↔ (lam • (1 : Matrix m m ℝ) - Bᵀ * (lam • P⁻¹) * B).PosSemidef := by
  let _ : Invertible P := hP.isUnit.invertible
  let _ : Invertible (1 : Matrix m m ℝ) := invertibleOne
  have h1 : (P - B * Bᵀ).PosSemidef ↔
      (Matrix.fromBlocks P B Bᵀ (1 : Matrix m m ℝ)).PosSemidef := by
    have h := Matrix.PosDef.fromBlocks₂₂ (A := P) (B := B) (D := (1 : Matrix m m ℝ))
      Matrix.PosDef.one
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.symm
  have h2 : (Matrix.fromBlocks P B Bᵀ (1 : Matrix m m ℝ)).PosSemidef ↔
      ((1 : Matrix m m ℝ) - Bᵀ * P⁻¹ * B).PosSemidef := by
    have h := hP.fromBlocks₁₁ B (1 : Matrix m m ℝ)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [h1, h2]
  have hscale : lam • ((1 : Matrix m m ℝ) - Bᵀ * P⁻¹ * B) =
      lam • (1 : Matrix m m ℝ) - Bᵀ * (lam • P⁻¹) * B := by
    rw [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · intro h; simpa only [hscale] using h.smul hlam.le
  · intro h
    have h' := h.smul (inv_pos.mpr hlam).le
    rwa [← hscale, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at h'

private lemma l1Reachability_to_linfObservability {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix k n ℝ)
    {P : Matrix n n ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hP : IsL1ReachabilityIneq A B P) (hmax : maxEig (C * P * Cᵀ) ≤ lam) :
    IsLinfObservabilityIneq A C (lam • P⁻¹) ∧ maxEig (Bᵀ * (lam • P⁻¹) * B) ≤ lam := by
  have hPpd : P.PosDef := hP.1
  let _ : Invertible P := hPpd.isUnit.invertible
  let Q : Matrix n n ℝ := lam • P⁻¹
  have hQpd : Q.PosDef := hPpd.inv.smul hlam
  have hQlyap : (-(Q * A + Aᵀ * Q)).PosDef := by
    have hconj : -(Q * A + Aᵀ * Q) = lam • (P⁻¹ * (-(A * P + P * Aᵀ)) * P⁻¹) := by
      dsimp only [Q]
      calc -(lam • P⁻¹ * A + Aᵀ * (lam • P⁻¹))
          = -(lam • (P⁻¹ * A) + lam • (Aᵀ * P⁻¹)) := by rw [Matrix.smul_mul, Matrix.mul_smul]
        _ = lam • (-(P⁻¹ * A + Aᵀ * P⁻¹)) := by rw [← smul_add, smul_neg]
        _ = lam • (P⁻¹ * (-(A * P + P * Aᵀ)) * P⁻¹) := by
            congr 1
            rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
            have h1 : P⁻¹ * (A * P) * P⁻¹ = P⁻¹ * A := by
              rw [Matrix.mul_assoc P⁻¹ (A * P) P⁻¹, Matrix.mul_assoc A P P⁻¹,
                Matrix.mul_inv_of_invertible, Matrix.mul_one]
            have h2 : P⁻¹ * (P * Aᵀ) * P⁻¹ = Aᵀ * P⁻¹ := by
              rw [← Matrix.mul_assoc P⁻¹ P Aᵀ, Matrix.inv_mul_of_invertible, Matrix.one_mul]
            rw [h1, h2]
    have hPinv_sym : (P⁻¹)ᵀ = P⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPpd.inv.isHermitian.eq
    have hpd1 : (P⁻¹ * (-(A * P + P * Aᵀ)) * P⁻¹).PosDef := by
      have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff hPpd.inv.isUnit
        (x := -(A * P + P * Aᵀ))).mpr hP.2.1
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        hPinv_sym] using h
    rw [hconj]
    exact hpd1.smul hlam
  have hCPC_psd : (C * P * Cᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPpd.posSemidef.mul_mul_conjTranspose_same C
  have hC_lmi : (lam • (1 : Matrix k k ℝ) - C * P * Cᵀ).PosSemidef :=
    (maxEig_le_iff_posSemidef_smul_one_sub hCPC_psd hlam.le).mp hmax
  have hQ_ge_CtC : (Q - Cᵀ * C).PosSemidef := by
    have hdual := posSemidef_sub_mul_transpose_iff_dual hQpd Cᵀ hlam
    have hQinv : lam • Q⁻¹ = P := by
      dsimp only [Q]
      rw [inv_smul_posDef hPpd.inv hlam, Matrix.inv_inv_of_invertible, smul_smul,
        mul_inv_cancel₀ hlam.ne', one_smul]
    rw [hQinv, Matrix.transpose_transpose] at hdual
    exact hdual.mpr hC_lmi
  have hBQB_psd : (Bᵀ * Q * B).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQpd.posSemidef.conjTranspose_mul_mul_same B
  have hB_lmi : (lam • (1 : Matrix m m ℝ) - Bᵀ * Q * B).PosSemidef :=
    (posSemidef_sub_mul_transpose_iff_dual hPpd B hlam).mp hP.2.2
  exact ⟨⟨hQpd, hQlyap, hQ_ge_CtC⟩,
    (maxEig_le_iff_posSemidef_smul_one_sub hBQB_psd hlam.le).mpr hB_lmi⟩

private lemma l1Reachability_feasible_iff_linfObservability_feasible
    {n m k : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (S : StrictProperLTI n m k) {lam : ℝ} (hlam : 0 < lam) :
    (∃ P, IsL1ReachabilityIneq S.A S.B P ∧ maxEig (S.C * P * S.Cᵀ) ≤ lam) ↔
      (∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧ maxEig (S.Bᵀ * Q * S.B) ≤ lam) := by
  classical
  constructor
  · rintro ⟨P, hP, hmax⟩
    exact ⟨lam • P⁻¹, l1Reachability_to_linfObservability S.A S.B S.C hlam hP hmax⟩
  · rintro ⟨Q, hQ, hmax⟩
    have hQ' : IsL1ReachabilityIneq S.Aᵀ S.Cᵀ Q :=
      (isLinfObservabilityIneq_iff_l1Reachability_transpose S.A S.C Q).mp hQ
    have hmax' : maxEig (S.Bᵀ * Q * S.Bᵀᵀ) ≤ lam := by
      simpa [Matrix.transpose_transpose] using hmax
    have hres := l1Reachability_to_linfObservability S.Aᵀ S.Cᵀ S.Bᵀ hlam hQ' hmax'
    refine ⟨lam • Q⁻¹, ?_, ?_⟩
    · rw [isLinfObservabilityIneq_iff_l1Reachability_transpose, Matrix.transpose_transpose,
        Matrix.transpose_transpose] at hres
      exact hres.1
    · simpa [Matrix.transpose_transpose] using hres.2

/-- **Proposition 2**: The two formulations of the squared $\omega$-norm
coincide:
$\inf_{\tilde{P}} \lambda_{\max}(C \tilde{P} C^\top) =
\inf_{\tilde{Q}} \lambda_{\max}(B^\top \tilde{Q} B)$. -/
theorem omegaNormSq_eq_omegaDualNormSq {n m k : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (S : StrictProperLTI n m k) :
    omegaNormSq S = omegaDualNormSq S := by
  let S₁ : Set ℝ := { r : ℝ | ∃ P, IsL1ReachabilityIneq S.A S.B P ∧ r = maxEig (S.C * P * S.Cᵀ) }
  let S₂ : Set ℝ := { r : ℝ | ∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧ r = maxEig (S.Bᵀ * Q * S.B) }
  change sInf S₁ = sInf S₂
  have hS₁_nn : ∀ r ∈ S₁, 0 ≤ r := by
    rintro r ⟨P, hP, rfl⟩
    exact maxEig_nonneg_of_posSemidef (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hP.1.posSemidef.mul_mul_conjTranspose_same S.C)
  have hS₂_nn : ∀ r ∈ S₂, 0 ≤ r := by
    rintro r ⟨Q, hQ, rfl⟩
    exact maxEig_nonneg_of_posSemidef (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hQ.1.posSemidef.conjTranspose_mul_mul_same S.B)
  have hS₁_bdd : BddBelow S₁ := ⟨0, hS₁_nn⟩
  have hS₂_bdd : BddBelow S₂ := ⟨0, hS₂_nn⟩
  have hnonempty_iff : S₁.Nonempty ↔ S₂.Nonempty := by
    constructor
    · rintro ⟨r, P, hP, rfl⟩
      have hlam : 0 < maxEig (S.C * P * S.Cᵀ) + 1 := by linarith [hS₁_nn _ ⟨P, hP, rfl⟩]
      obtain ⟨Q, hQ, _⟩ := (l1Reachability_feasible_iff_linfObservability_feasible S hlam).mp
        ⟨P, hP, by linarith⟩
      exact ⟨maxEig (S.Bᵀ * Q * S.B), Q, hQ, rfl⟩
    · rintro ⟨r, Q, hQ, rfl⟩
      have hlam : 0 < maxEig (S.Bᵀ * Q * S.B) + 1 := by linarith [hS₂_nn _ ⟨Q, hQ, rfl⟩]
      obtain ⟨P, hP, _⟩ := (l1Reachability_feasible_iff_linfObservability_feasible S hlam).mpr
        ⟨Q, hQ, by linarith⟩
      exact ⟨maxEig (S.C * P * S.Cᵀ), P, hP, rfl⟩
  by_cases hne : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := hnonempty_iff.mp hne
    refine le_antisymm ?_ ?_
    · refine le_csInf hne₂ ?_
      rintro r ⟨Q, hQ, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlam : 0 < maxEig (S.Bᵀ * Q * S.B) + ε := by linarith [hS₂_nn _ ⟨Q, hQ, rfl⟩]
      obtain ⟨P, hP, hle⟩ := (l1Reachability_feasible_iff_linfObservability_feasible S hlam).mpr
        ⟨Q, hQ, by linarith⟩
      exact (csInf_le hS₁_bdd ⟨P, hP, rfl⟩).trans hle
    · refine le_csInf hne ?_
      rintro r ⟨P, hP, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlam : 0 < maxEig (S.C * P * S.Cᵀ) + ε := by linarith [hS₁_nn _ ⟨P, hP, rfl⟩]
      obtain ⟨Q, hQ, hle⟩ := (l1Reachability_feasible_iff_linfObservability_feasible S hlam).mp
        ⟨P, hP, by linarith⟩
      exact (csInf_le hS₂_bdd ⟨Q, hQ, rfl⟩).trans hle
  · have h1 : S₁ = ∅ := not_nonempty_iff_eq_empty.mp hne
    have h2 : S₂ = ∅ := not_nonempty_iff_eq_empty.mp (fun h ↦ hne (hnonempty_iff.mpr h))
    rw [h1, h2]

end MaxDuality

/-! ### 3. Propositions 3 & 4 and Theorem 5: System Gain Estimates -/

section GainEstimates

private lemma euclideanNorm_mulVec_sq_le_maxEig_mul_quadForm {n k : Type*} [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {P : Matrix n n ℝ} (hP : P.PosDef)
    (C : Matrix k n ℝ) (x : n → ℝ) :
    euclideanNorm (C *ᵥ x) ^ 2 ≤ maxEig (C * P * Cᵀ) * (x ⬝ᵥ (P⁻¹ *ᵥ x)) := by
  let _ : Invertible P := hP.isUnit.invertible
  let M : Matrix k k ℝ := C * P * Cᵀ
  have hM : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.posSemidef.mul_mul_conjTranspose_same C
  let lam : ℝ := maxEig M
  have hlam_nn : 0 ≤ lam := maxEig_nonneg_of_posSemidef hM
  have hlmi : (lam • (1 : Matrix k k ℝ) - M).PosSemidef :=
    (maxEig_le_iff_posSemidef_smul_one_sub hM hlam_nn).mp le_rfl
  by_cases hlam0 : lam = 0
  · have hneg : (-M).PosSemidef := by simpa [hlam0] using hlmi
    have hzero_vec : ∀ y : k → ℝ, y ⬝ᵥ (M *ᵥ y) = 0 := fun y ↦ by
      have h1 : 0 ≤ y ⬝ᵥ (M *ᵥ y) := by
        simpa [star_trivial] using hM.dotProduct_mulVec_nonneg y
      have h2 : 0 ≤ y ⬝ᵥ ((-M) *ᵥ y) := by
        simpa [star_trivial] using hneg.dotProduct_mulVec_nonneg y
      rw [Matrix.neg_mulVec, dotProduct_neg] at h2
      linarith
    have hC_zero : ∀ y : k → ℝ, Cᵀ *ᵥ y = 0 := fun y ↦ by
      have hq : (Cᵀ *ᵥ y) ⬝ᵥ (P *ᵥ (Cᵀ *ᵥ y)) = 0 := by
        have := hzero_vec y
        simpa [M, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose] using this
      by_contra hne
      have hpos := hP.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      linarith
    have hCy : C *ᵥ x = 0 := by
      ext r
      have hdot : (C *ᵥ x) r = (Cᵀ *ᵥ Pi.single r 1) ⬝ᵥ x := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
      rw [hdot, hC_zero (Pi.single r 1), zero_dotProduct]
      rfl
    change euclideanNorm (C *ᵥ x) ^ 2 ≤ lam * (x ⬝ᵥ (P⁻¹ *ᵥ x))
    rw [hlam0, zero_mul, hCy, euclideanNorm_zero]
    norm_num
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    have hdual : (lam • P⁻¹ - Cᵀ * C).PosSemidef := by
      have h1 := posSemidef_sub_mul_transpose_iff_dual (hP.inv.smul hlam_pos) Cᵀ hlam_pos
      have hQinv : lam • (lam • P⁻¹)⁻¹ = P := by
        rw [inv_smul_posDef hP.inv hlam_pos, Matrix.inv_inv_of_invertible, smul_smul,
          mul_inv_cancel₀ hlam_pos.ne', one_smul]
      rw [hQinv, Matrix.transpose_transpose] at h1
      exact h1.mpr hlmi
    have hnn := hdual.dotProduct_mulVec_nonneg x
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hnn
    have hCx : (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm]
    rwa [euclideanNorm_sq, hCx]

/-- **Proposition 3**: If $1 \le p$, $P \succ 0$, and
$\mathcal{R}_p \subseteq \{ x \mid x^\top P^{-1} x \le 1 \}$, then
$\|\mathcal{S}\|_{\infty, p} \le \sqrt{\lambda_{\max}(C P C^\top)}$ (in $\mathbb{R}_{\ge 0}^\infty$)
and $\|\mathcal{S}\|_{\infty, p}^2 \le \lambda_{\max}(C P C^\top) \le \mathrm{trace}(C P C^\top)$.
-/
theorem gainInftyP_sq_le_maxEig_le_trace {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] [DecidableEq k] (S : StrictProperLTI n m k) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {P : Matrix n n ℝ} (hP : P.PosDef) (hsub : easilyReachableSet S p ⊆ outerEllipsoid P) :
    gainInftyP S p ≤ ENNReal.ofReal (Real.sqrt (maxEig (S.C * P * S.Cᵀ))) ∧
      (gainInftyPReal S p) ^ 2 ≤ maxEig (S.C * P * S.Cᵀ) ∧
      maxEig (S.C * P * S.Cᵀ) ≤ (S.C * P * S.Cᵀ).trace := by
  have hCPC : (S.C * P * S.Cᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.posSemidef.mul_mul_conjTranspose_same S.C
  have hmax_nn : 0 ≤ maxEig (S.C * P * S.Cᵀ) := maxEig_nonneg_of_posSemidef hCPC
  have htr : maxEig (S.C * P * S.Cᵀ) ≤ (S.C * P * S.Cᵀ).trace :=
    maxEig_le_trace_of_posSemidef hCPC
  have hgain : gainInftyP S p ≤ ENNReal.ofReal (Real.sqrt (maxEig (S.C * P * S.Cᵀ))) := by
    rw [gainInftyP_def]
    refine iSup₂_le fun T hT ↦ iSup₂_le fun u hu ↦ ?_
    have hBu_int : IntervalIntegrable (fun s ↦ S.B *ᵥ u s) volume 0 T := by
      have hmemLp : MemLp (toEuclideanSignal u) p (volume.restrict (Icc 0 T)) :=
        hu.2.trans_lt ENNReal.one_lt_top
      have hint_eucl : Integrable (toEuclideanSignal u) (volume.restrict (Icc 0 T)) :=
        memLp_one_iff_integrable.mp (hmemLp.mono_exponent hp)
      let e : EuclideanSpace ℝ m →L[ℝ] (m → ℝ) :=
        (WithLp.linearEquiv 2 ℝ (m → ℝ)).toContinuousLinearMap
      have hu_int : IntervalIntegrable u volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (e.integrable_comp hint_eucl)
      let LB : (m → ℝ) →L[ℝ] (n → ℝ) := S.B.mulVecLin.toContinuousLinearMap
      exact ⟨LB.integrable_comp hu_int.1, LB.integrable_comp hu_int.2⟩
    have hcont_x : ContinuousOn (forcedState S.A S.B u) (Icc 0 T) := by
      have hc := Matrix.continuousOn_linearVariationOfConstants S.A (0 : n → ℝ) hT hBu_int
      refine hc.congr fun t _ ↦ ?_
      simp [Matrix.linearVariationOfConstants_def, forcedState_def]
    have hcont_y : ContinuousOn (toEuclideanSignal (fun t ↦ S.C *ᵥ forcedState S.A S.B u t))
        (Icc 0 T) :=
      (PiLp.continuous_toLp 2 (fun _ : k ↦ ℝ)).comp_continuousOn
        (continuous_const.matrix_mulVec continuous_id |>.comp_continuousOn hcont_x)
    have hmeas_y : AEStronglyMeasurable
        (toEuclideanSignal (fun t ↦ S.C *ᵥ forcedState S.A S.B u t))
        (volume.restrict (Icc 0 T)) :=
      hcont_y.aestronglyMeasurable measurableSet_Icc
    rw [eLpNorm_exponent_top hmeas_y]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← ofReal_norm, norm_toEuclideanSignal_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    have hreach : forcedState S.A S.B u t ∈ reachableSet S p t := ⟨u, hu.mono_time ht.2, rfl⟩
    have hell : forcedState S.A S.B u t ∈ outerEllipsoid P :=
      hsub (reachableSet_subset_easilyReachableSet S p ht.1 hreach)
    have hquad := euclideanNorm_mulVec_sq_le_maxEig_mul_quadForm hP S.C (forcedState S.A S.B u t)
    have hle : euclideanNorm (S.C *ᵥ forcedState S.A S.B u t) ^ 2 ≤ maxEig (S.C * P * S.Cᵀ) :=
      hquad.trans (by
        calc maxEig (S.C * P * S.Cᵀ) * (forcedState S.A S.B u t ⬝ᵥ
              (P⁻¹ *ᵥ forcedState S.A S.B u t))
            ≤ maxEig (S.C * P * S.Cᵀ) * 1 :=
              mul_le_mul_of_nonneg_left (mem_outerEllipsoid_iff P _ |>.mp hell) hmax_nn
          _ = maxEig (S.C * P * S.Cᵀ) := mul_one _)
    rw [← Real.sqrt_sq (euclideanNorm_nonneg _)]
    exact Real.sqrt_le_sqrt hle
  have hreal : gainInftyPReal S p ≤ Real.sqrt (maxEig (S.C * P * S.Cᵀ)) := by
    rw [gainInftyPReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgain).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  have hsq : (gainInftyPReal S p) ^ 2 ≤ maxEig (S.C * P * S.Cᵀ) := by
    have h1 := pow_le_pow_left₀ (gainInftyPReal_nonneg S p) hreal 2
    rwa [Real.sq_sqrt hmax_nn] at h1
  exact ⟨hgain, hsq, htr⟩

/-- **Proposition 4**: If $Q \succ 0$ and
$\{ x \mid x^\top Q x \le 1 \} \subseteq \mathcal{O}_q$, then
$\|\mathcal{S}\|_{q, i} \le \sqrt{\lambda_{\max}(B^\top Q B)}$ (in $\mathbb{R}_{\ge 0}^\infty$)
and $\|\mathcal{S}\|_{q, i}^2 \le \lambda_{\max}(B^\top Q B) \le \mathrm{trace}(B^\top Q B)$. -/
theorem gainQImpulse_sq_le_maxEig_le_trace {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] (S : StrictProperLTI n m k) {q : ℝ≥0∞}
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (hsub : innerEllipsoid Q ⊆ hardlyObservableSet S q) :
    gainQImpulse S q ≤ ENNReal.ofReal (Real.sqrt (maxEig (S.Bᵀ * Q * S.B))) ∧
      (gainQImpulseReal S q) ^ 2 ≤ maxEig (S.Bᵀ * Q * S.B) ∧
      maxEig (S.Bᵀ * Q * S.B) ≤ (S.Bᵀ * Q * S.B).trace := by
  have hBQB : (S.Bᵀ * Q * S.B).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.posSemidef.conjTranspose_mul_mul_same S.B
  have hmax_nn : 0 ≤ maxEig (S.Bᵀ * Q * S.B) := maxEig_nonneg_of_posSemidef hBQB
  have htr : maxEig (S.Bᵀ * Q * S.B) ≤ (S.Bᵀ * Q * S.B).trace :=
    maxEig_le_trace_of_posSemidef hBQB
  have hgain : gainQImpulse S q ≤ ENNReal.ofReal (Real.sqrt (maxEig (S.Bᵀ * Q * S.B))) := by
    rw [gainQImpulse_def]
    refine iSup₂_le fun T hT ↦ iSup₂_le fun u₀ hu₀ ↦ ?_
    set r : ℝ := Real.sqrt (maxEig (S.Bᵀ * Q * S.B))
    have hquad_le : (S.B *ᵥ u₀) ⬝ᵥ (Q *ᵥ (S.B *ᵥ u₀)) ≤ maxEig (S.Bᵀ * Q * S.B) := by
      have heq : (S.B *ᵥ u₀) ⬝ᵥ (Q *ᵥ (S.B *ᵥ u₀)) = u₀ ⬝ᵥ ((S.Bᵀ * Q * S.B) *ᵥ u₀) := by
        calc (S.B *ᵥ u₀) ⬝ᵥ (Q *ᵥ (S.B *ᵥ u₀))
            = (Q *ᵥ (S.B *ᵥ u₀)) ⬝ᵥ (S.B *ᵥ u₀) := dotProduct_comm _ _
          _ = (S.Bᵀ *ᵥ (Q *ᵥ (S.B *ᵥ u₀))) ⬝ᵥ u₀ := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = u₀ ⬝ᵥ ((S.Bᵀ * Q * S.B) *ᵥ u₀) := by
              rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [heq]
      have hray := dotProduct_mulVec_le_maxEig_mul_sq hBQB.isHermitian u₀
      have hu₀_sq : euclideanNorm u₀ ^ 2 ≤ 1 := by nlinarith [euclideanNorm_nonneg u₀]
      exact hray.trans (by
        calc maxEig (S.Bᵀ * Q * S.B) * euclideanNorm u₀ ^ 2
            ≤ maxEig (S.Bᵀ * Q * S.B) * 1 := mul_le_mul_of_nonneg_left hu₀_sq hmax_nn
          _ = maxEig (S.Bᵀ * Q * S.B) := mul_one _)
    by_cases hr0 : r = 0
    · have hmax0 : maxEig (S.Bᵀ * Q * S.B) = 0 := by
        have := congrArg (· ^ 2) hr0
        simpa [r, Real.sq_sqrt hmax_nn] using this
      have hBu₀_zero : S.B *ᵥ u₀ = 0 := by
        by_contra hne
        have hpos := hQ.dotProduct_mulVec_pos hne
        simp only [star_trivial] at hpos
        linarith
      have hzero_sig : toEuclideanSignal (freeOutput S.A S.C (S.B *ᵥ u₀)) = 0 := by
        funext t; simp [toEuclideanSignal_apply, hBu₀_zero]
      rw [hzero_sig, eLpNorm_zero]
      exact zero_le
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hmem : r⁻¹ • (S.B *ᵥ u₀) ∈ innerEllipsoid Q := by
        rw [mem_innerEllipsoid_iff, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul]
        have hr_sq : r ^ 2 = maxEig (S.Bᵀ * Q * S.B) := Real.sq_sqrt hmax_nn
        have hinv : r⁻¹ * (r⁻¹ * ((S.B *ᵥ u₀) ⬝ᵥ (Q *ᵥ (S.B *ᵥ u₀)))) =
            ((S.B *ᵥ u₀) ⬝ᵥ (Q *ᵥ (S.B *ᵥ u₀))) / maxEig (S.Bᵀ * Q * S.B) := by
          rw [← hr_sq, sq]; field_simp [hr_pos.ne']
        rw [hinv]
        exact div_le_one_of_le₀ hquad_le hmax_nn
      have hobs := (mem_hardlyObservableSet_iff S q _).mp (hsub hmem) T hT
      rw [mem_observableSet_iff] at hobs
      have hsmul_eq : toEuclideanSignal (freeOutput S.A S.C (S.B *ᵥ u₀)) =
          r • toEuclideanSignal (freeOutput S.A S.C (r⁻¹ • (S.B *ᵥ u₀))) := by
        funext t
        simp only [toEuclideanSignal_apply, Pi.smul_apply, freeOutput_smul_state,
          ← WithLp.toLp_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      rw [hsmul_eq, eLpNorm_const_smul]
      calc ‖r‖ₑ * eLpNorm (toEuclideanSignal (freeOutput S.A S.C (r⁻¹ • (S.B *ᵥ u₀)))) q
              (volume.restrict (Icc 0 T))
          ≤ ‖r‖ₑ * 1 := mul_le_mul_right hobs _
        _ = ENNReal.ofReal r := by
            rw [mul_one, ← ofReal_norm, Real.norm_of_nonneg hr_pos.le]
  have hreal : gainQImpulseReal S q ≤ Real.sqrt (maxEig (S.Bᵀ * Q * S.B)) := by
    rw [gainQImpulseReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgain).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  have hsq : (gainQImpulseReal S q) ^ 2 ≤ maxEig (S.Bᵀ * Q * S.B) := by
    have h1 := pow_le_pow_left₀ (gainQImpulseReal_nonneg S q) hreal 2
    rwa [Real.sq_sqrt hmax_nn] at h1
  exact ⟨hgain, hsq, htr⟩

private lemma exists_isL1ReachabilityIneq_of_isHurwitzStable {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    ∃ P : Matrix n n ℝ, IsL1ReachabilityIneq A B P := by
  classical
  let P₀ : Matrix n n ℝ := Matrix.infiniteControllabilityGramian A (1 : Matrix n n ℝ)
  have hctrl1 : A.IsControllable (1 : Matrix n n ℝ) := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv _ h1v
    have hmap : (1 : Matrix n n ℝ)ᵀ.map (algebraMap ℝ ℂ) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hmap, Matrix.one_mulVec] at h1v
    exact hv h1v
  have hP₀_pd : P₀.PosDef := hA.posDef_infiniteControllabilityGramian hctrl1
  have hP₀_lyap : A * P₀ + P₀ * Aᵀ = -(1 : Matrix n n ℝ) := by
    simpa [Matrix.transpose_one, Matrix.mul_one] using
      hA.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix n n ℝ)
  let _ : Invertible P₀ := hP₀_pd.isUnit.invertible
  let M : Matrix m m ℝ := Bᵀ * P₀⁻¹ * B
  have hM : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP₀_pd.inv.posSemidef.conjTranspose_mul_mul_same B
  let c : ℝ := maxEig M + 1
  have hc_pos : 0 < c := by linarith [maxEig_nonneg_of_posSemidef hM]
  refine ⟨c • P₀, hP₀_pd.smul hc_pos, ?_, ?_⟩
  · have hlyap : -(A * (c • P₀) + (c • P₀) * Aᵀ) = c • (1 : Matrix n n ℝ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hP₀_lyap, smul_neg, neg_neg]
    rw [hlyap]
    exact Matrix.PosDef.one.smul hc_pos
  · have hlmi : (c • (1 : Matrix m m ℝ) - M).PosSemidef :=
      (maxEig_le_iff_posSemidef_smul_one_sub hM hc_pos.le).mp (by dsimp [c]; linarith)
    have hdual := posSemidef_sub_mul_transpose_iff_dual (hP₀_pd.smul hc_pos) B hc_pos
    have hinv : c • (c • P₀)⁻¹ = P₀⁻¹ := by
      rw [inv_smul_posDef hP₀_pd hc_pos, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    rw [hinv] at hdual
    exact hdual.mpr hlmi

/-- **Theorem 5**: Under Hurwitz stability, controllability, and
observability of $\mathcal{S}$, all four pairs of system-gain / ellipsoidal-norm estimates hold
both in $\mathbb{R}_{\ge 0}^\infty$ (witnessing finiteness of the gains) and in $\mathbb{R}$:
- $\|\mathcal{S}\|_{\infty, \infty} \le \|\mathcal{S}\|_\ast \le \|\mathcal{S}\|_\varepsilon$,
- $\|\mathcal{S}\|_{1, i} \le \|\mathcal{S}\|_{\ast'} \le \|\mathcal{S}\|_\varepsilon$,
- $\|\mathcal{S}\|_{\infty, 1} \le \|\mathcal{S}\|_\omega \le \|\mathcal{S}\|_\circ$,
- $\|\mathcal{S}\|_{\infty, i} \le \|\mathcal{S}\|_\omega \le \|\mathcal{S}\|_{\circ'}$. -/
theorem system_gain_estimates {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] (S : StrictProperLTI n m k)
    (hHurw : S.A.IsHurwitzStable) (hctrl : S.A.IsControllable S.B)
    (hobs : S.A.IsObservable S.C) :
    (gainInftyP S ⊤ ≤ ENNReal.ofReal (starNorm S) ∧
      gainInftyPReal S ⊤ ≤ starNorm S ∧ starNorm S ≤ epsNorm S) ∧
    (gainQImpulse S 1 ≤ ENNReal.ofReal (starPrimeNorm S) ∧
      gainQImpulseReal S 1 ≤ starPrimeNorm S ∧ starPrimeNorm S ≤ epsNorm S) ∧
    (gainInftyP S 1 ≤ ENNReal.ofReal (omegaNorm S) ∧
      gainInftyPReal S 1 ≤ omegaNorm S ∧ omegaNorm S ≤ circNorm S) ∧
    (gainQImpulse S ⊤ ≤ ENNReal.ofReal (omegaNorm S) ∧
      gainQImpulseReal S ⊤ ≤ omegaNorm S ∧ omegaNorm S ≤ circPrimeNorm S) := by
  obtain ⟨r, hr_neg, hr⟩ := exists_spectral_abscissa_neg hHurw
  have hα₀ : -r ∈ Ioo (0 : ℝ) (-2 * r) := ⟨by linarith, by linarith⟩
  obtain ⟨_, ⟨P₀, hP₀, _⟩, ⟨Q₀, hQ₀, _⟩, _⟩ :=
    existsUnique_alpha_gramians_and_trace_eq S hr hctrl hobs hα₀
  have hS_star_ne : { x : ℝ | ∃ α > 0, ∃ P, IsAlphaReachabilityEq S.A S.B α P ∧
      x = maxEig (S.C * P * S.Cᵀ) }.Nonempty := ⟨_, -r, hα₀.1, P₀, hP₀, rfl⟩
  have hS_star_bdd : BddBelow { x : ℝ | ∃ α > 0, ∃ P, IsAlphaReachabilityEq S.A S.B α P ∧
      x = maxEig (S.C * P * S.Cᵀ) } :=
    ⟨0, by rintro x ⟨α, _, P, hP, rfl⟩; exact maxEig_nonneg_of_posSemidef (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hP.1.posSemidef.mul_mul_conjTranspose_same S.C)⟩
  have hS_eps_ne : { x : ℝ | ∃ α > 0, ∃ P, IsAlphaReachabilityEq S.A S.B α P ∧
      x = (S.C * P * S.Cᵀ).trace }.Nonempty := ⟨_, -r, hα₀.1, P₀, hP₀, rfl⟩
  have hS_starP_ne : { x : ℝ | ∃ α > 0, ∃ Q, IsAlphaObservabilityEq S.A S.C α Q ∧
      x = maxEig (S.Bᵀ * Q * S.B) }.Nonempty := ⟨_, -r, hα₀.1, Q₀, hQ₀, rfl⟩
  have hS_starP_bdd : BddBelow { x : ℝ | ∃ α > 0, ∃ Q, IsAlphaObservabilityEq S.A S.C α Q ∧
      x = maxEig (S.Bᵀ * Q * S.B) } :=
    ⟨0, by rintro x ⟨α, _, Q, hQ, rfl⟩; exact maxEig_nonneg_of_posSemidef (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hQ.1.posSemidef.conjTranspose_mul_mul_same S.B)⟩
  have hpart1 : gainInftyP S ⊤ ≤ ENNReal.ofReal (starNorm S) ∧
      gainInftyPReal S ⊤ ≤ starNorm S ∧ starNorm S ≤ epsNorm S := by
    have hsq1 : (gainInftyPReal S ⊤) ^ 2 ≤ starNormSq S := by
      rw [starNormSq_def]
      exact le_csInf hS_star_ne fun x ⟨α, hα, P, hP, hx⟩ ↦ hx ▸
        (gainInftyP_sq_le_maxEig_le_trace S le_top hP.1
          (easilyReachableSet_top_subset_outerEllipsoid S hα hP)).2.1
    have hsq2 : starNormSq S ≤ epsNormSq S := by
      rw [starNormSq_def, epsNormSq_def]
      exact le_csInf hS_eps_ne fun x ⟨α, hα, P, hP, hx⟩ ↦ hx ▸
        (csInf_le hS_star_bdd ⟨α, hα, P, hP, rfl⟩).trans
          (gainInftyP_sq_le_maxEig_le_trace S le_top hP.1
            (easilyReachableSet_top_subset_outerEllipsoid S hα hP)).2.2
    have hreal : gainInftyPReal S ⊤ ≤ starNorm S := by
      rw [starNorm_def, ← Real.sqrt_sq (gainInftyPReal_nonneg S ⊤)]
      exact Real.sqrt_le_sqrt hsq1
    have hfin : gainInftyP S ⊤ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (gainInftyP_sq_le_maxEig_le_trace S le_top hP₀.1
          (easilyReachableSet_top_subset_outerEllipsoid S hα₀.1 hP₀)).1
    have hgain : gainInftyP S ⊤ ≤ ENNReal.ofReal (starNorm S) := by
      rw [← ENNReal.ofReal_toReal hfin, ← gainInftyPReal_def]
      exact ENNReal.ofReal_le_ofReal hreal
    exact ⟨hgain, hreal, by rw [starNorm_def, epsNorm_def]; exact Real.sqrt_le_sqrt hsq2⟩
  have hpart2 : gainQImpulse S 1 ≤ ENNReal.ofReal (starPrimeNorm S) ∧
      gainQImpulseReal S 1 ≤ starPrimeNorm S ∧ starPrimeNorm S ≤ epsNorm S := by
    have hsq1 : (gainQImpulseReal S 1) ^ 2 ≤ starPrimeNormSq S := by
      rw [starPrimeNormSq_def]
      exact le_csInf hS_starP_ne fun x ⟨α, hα, Q, hQ, hx⟩ ↦ hx ▸
        (gainQImpulse_sq_le_maxEig_le_trace S hQ.1
          (innerEllipsoid_subset_hardlyObservableSet_one S hα hQ)).2.1
    have hsq2 : starPrimeNormSq S ≤ epsNormSq S := by
      rw [starPrimeNormSq_def, epsNormSq_def]
      refine le_csInf hS_eps_ne fun x ⟨α, hα, P, hP, hx⟩ ↦ hx ▸ ?_
      have hHurw_α := isHurwitzStable_shifted_of_isAlphaReachabilityEq hα hctrl hP
      have hHurw_αT : (S.Aᵀ + (α / 2) • 1).IsHurwitzStable := by
        have htr : (S.A + (α / 2) • (1 : Matrix n n ℝ))ᵀ = S.Aᵀ + (α / 2) • 1 := by
          simp [Matrix.transpose_add, Matrix.transpose_smul]
        rw [← htr]; exact hHurw_α.transpose
      have hctrlT' : (S.Aᵀ + (α / 2) • 1).IsControllable ((Real.sqrt α)⁻¹ • S.Cᵀ) :=
        (isControllable_smul_right_iff (inv_ne_zero (Real.sqrt_pos.mpr hα).ne')).mpr
          ((isControllable_add_smul_one_iff (α / 2)).mpr
            (Matrix.isObservable_iff_isControllable_transpose_field.mp hobs))
      let Q : Matrix n n ℝ :=
        Matrix.infiniteControllabilityGramian (S.Aᵀ + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S.Cᵀ)
      have hQ : IsAlphaObservabilityEq S.A S.C α Q := by
        rw [isAlphaObservabilityEq_iff_reachability_transpose,
          isAlphaReachabilityEq_iff_shifted_lyapunov hα]
        exact ⟨hHurw_αT.posDef_infiniteControllabilityGramian hctrlT',
          hHurw_αT.mul_infiniteControllabilityGramian_add_mul_transpose _⟩
      have htr_eq := trace_mul_eq_trace_of_isAlphaEq S hα hP hQ
      have hle_tr := (gainQImpulse_sq_le_maxEig_le_trace S hQ.1
        (innerEllipsoid_subset_hardlyObservableSet_one S hα hQ)).2.2
      exact (csInf_le hS_starP_bdd ⟨α, hα, Q, hQ, rfl⟩).trans (hle_tr.trans htr_eq.symm.le)
    have hreal : gainQImpulseReal S 1 ≤ starPrimeNorm S := by
      rw [starPrimeNorm_def, ← Real.sqrt_sq (gainQImpulseReal_nonneg S 1)]
      exact Real.sqrt_le_sqrt hsq1
    have hfin : gainQImpulse S 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (gainQImpulse_sq_le_maxEig_le_trace S hQ₀.1
          (innerEllipsoid_subset_hardlyObservableSet_one S hα₀.1 hQ₀)).1
    have hgain : gainQImpulse S 1 ≤ ENNReal.ofReal (starPrimeNorm S) := by
      rw [← ENNReal.ofReal_toReal hfin, ← gainQImpulseReal_def]
      exact ENNReal.ofReal_le_ofReal hreal
    exact ⟨hgain, hreal, by rw [starPrimeNorm_def, epsNorm_def]; exact Real.sqrt_le_sqrt hsq2⟩
  obtain ⟨P₁, hP₁⟩ := exists_isL1ReachabilityIneq_of_isHurwitzStable hHurw S.B
  obtain ⟨Q₁, hQ₁_raw⟩ := exists_isL1ReachabilityIneq_of_isHurwitzStable hHurw.transpose S.Cᵀ
  have hQ₁ : IsLinfObservabilityIneq S.A S.C Q₁ :=
    (isLinfObservabilityIneq_iff_l1Reachability_transpose S.A S.C Q₁).mpr hQ₁_raw
  have hS_om_ne : { x : ℝ | ∃ P, IsL1ReachabilityIneq S.A S.B P ∧
      x = maxEig (S.C * P * S.Cᵀ) }.Nonempty := ⟨_, P₁, hP₁, rfl⟩
  have hS_om_bdd : BddBelow { x : ℝ | ∃ P, IsL1ReachabilityIneq S.A S.B P ∧
      x = maxEig (S.C * P * S.Cᵀ) } :=
    ⟨0, by rintro x ⟨P, hP, rfl⟩; exact maxEig_nonneg_of_posSemidef (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hP.1.posSemidef.mul_mul_conjTranspose_same S.C)⟩
  have hS_circ_ne : { x : ℝ | ∃ P, IsL1ReachabilityIneq S.A S.B P ∧
      x = (S.C * P * S.Cᵀ).trace }.Nonempty := ⟨_, P₁, hP₁, rfl⟩
  have hS_omD_ne : { x : ℝ | ∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧
      x = maxEig (S.Bᵀ * Q * S.B) }.Nonempty := ⟨_, Q₁, hQ₁, rfl⟩
  have hS_omD_bdd : BddBelow { x : ℝ | ∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧
      x = maxEig (S.Bᵀ * Q * S.B) } :=
    ⟨0, by rintro x ⟨Q, hQ, rfl⟩; exact maxEig_nonneg_of_posSemidef (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hQ.1.posSemidef.conjTranspose_mul_mul_same S.B)⟩
  have hS_circP_ne : { x : ℝ | ∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧
      x = (S.Bᵀ * Q * S.B).trace }.Nonempty := ⟨_, Q₁, hQ₁, rfl⟩
  have hpart3 : gainInftyP S 1 ≤ ENNReal.ofReal (omegaNorm S) ∧
      gainInftyPReal S 1 ≤ omegaNorm S ∧ omegaNorm S ≤ circNorm S := by
    have hsq1 : (gainInftyPReal S 1) ^ 2 ≤ omegaNormSq S := by
      rw [omegaNormSq_def]
      exact le_csInf hS_om_ne fun x ⟨P, hP, hx⟩ ↦ hx ▸
        (gainInftyP_sq_le_maxEig_le_trace S le_rfl hP.1
          (easilyReachableSet_one_subset_outerEllipsoid S hP)).2.1
    have hsq2 : omegaNormSq S ≤ circNormSq S := by
      rw [omegaNormSq_def, circNormSq_def]
      exact le_csInf hS_circ_ne fun x ⟨P, hP, hx⟩ ↦ hx ▸
        (csInf_le hS_om_bdd ⟨P, hP, rfl⟩).trans
          (gainInftyP_sq_le_maxEig_le_trace S le_rfl hP.1
            (easilyReachableSet_one_subset_outerEllipsoid S hP)).2.2
    have hreal : gainInftyPReal S 1 ≤ omegaNorm S := by
      rw [omegaNorm_def, ← Real.sqrt_sq (gainInftyPReal_nonneg S 1)]
      exact Real.sqrt_le_sqrt hsq1
    have hfin : gainInftyP S 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (gainInftyP_sq_le_maxEig_le_trace S le_rfl hP₁.1
          (easilyReachableSet_one_subset_outerEllipsoid S hP₁)).1
    have hgain : gainInftyP S 1 ≤ ENNReal.ofReal (omegaNorm S) := by
      rw [← ENNReal.ofReal_toReal hfin, ← gainInftyPReal_def]
      exact ENNReal.ofReal_le_ofReal hreal
    exact ⟨hgain, hreal, by rw [omegaNorm_def, circNorm_def]; exact Real.sqrt_le_sqrt hsq2⟩
  have hpart4 : gainQImpulse S ⊤ ≤ ENNReal.ofReal (omegaNorm S) ∧
      gainQImpulseReal S ⊤ ≤ omegaNorm S ∧ omegaNorm S ≤ circPrimeNorm S := by
    have hsq1 : (gainQImpulseReal S ⊤) ^ 2 ≤ omegaDualNormSq S := by
      rw [omegaDualNormSq_def]
      exact le_csInf hS_omD_ne fun x ⟨Q, hQ, hx⟩ ↦ hx ▸
        (gainQImpulse_sq_le_maxEig_le_trace S hQ.1
          (innerEllipsoid_subset_hardlyObservableSet_top S hQ)).2.1
    have hsq2 : omegaDualNormSq S ≤ circPrimeNormSq S := by
      rw [omegaDualNormSq_def, circPrimeNormSq_def]
      exact le_csInf hS_circP_ne fun x ⟨Q, hQ, hx⟩ ↦ hx ▸
        (csInf_le hS_omD_bdd ⟨Q, hQ, rfl⟩).trans
          (gainQImpulse_sq_le_maxEig_le_trace S hQ.1
            (innerEllipsoid_subset_hardlyObservableSet_top S hQ)).2.2
    rw [← omegaNormSq_eq_omegaDualNormSq S] at hsq1 hsq2
    have hreal : gainQImpulseReal S ⊤ ≤ omegaNorm S := by
      rw [omegaNorm_def, ← Real.sqrt_sq (gainQImpulseReal_nonneg S ⊤)]
      exact Real.sqrt_le_sqrt hsq1
    have hfin : gainQImpulse S ⊤ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (gainQImpulse_sq_le_maxEig_le_trace S hQ₁.1
          (innerEllipsoid_subset_hardlyObservableSet_top S hQ₁)).1
    have hgain : gainQImpulse S ⊤ ≤ ENNReal.ofReal (omegaNorm S) := by
      rw [← ENNReal.ofReal_toReal hfin, ← gainQImpulseReal_def]
      exact ENNReal.ofReal_le_ofReal hreal
    exact ⟨hgain, hreal, by rw [omegaNorm_def, circPrimeNorm_def]; exact Real.sqrt_le_sqrt hsq2⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end GainEstimates

/-! ### 4. Section 2.4 Illustrative Example Witness -/

section IllustrativeExample

/-- The 2-state SISO illustrative system from Section 2.4:
$A = \begin{bmatrix} 0 & 1 \\ -2 & -3 \end{bmatrix}$,
$B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$,
$C = \begin{bmatrix} 1 & -1 \end{bmatrix}$. -/
def exampleSystem24 : StrictProperLTI (Fin 2) (Fin 1) (Fin 1) where
  A := Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (0 : ℝ)
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => -2
    | ⟨1, _⟩, ⟨1, _⟩ => -3
  B := Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
    match i with
    | ⟨0, _⟩ => (0 : ℝ)
    | ⟨1, _⟩ => 1
  C := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
    match j with
    | ⟨0, _⟩ => (1 : ℝ)
    | ⟨1, _⟩ => -1

/-- Definitional unfolding of `Papers.arxiv_2302_09413.exampleSystem24`. -/
theorem exampleSystem24_def :
    exampleSystem24 =
      { A := Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => (0 : ℝ)
          | ⟨0, _⟩, ⟨1, _⟩ => 1
          | ⟨1, _⟩, ⟨0, _⟩ => -2
          | ⟨1, _⟩, ⟨1, _⟩ => -3
        B := Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
          match i with
          | ⟨0, _⟩ => (0 : ℝ)
          | ⟨1, _⟩ => 1
        C := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
          match j with
          | ⟨0, _⟩ => (1 : ℝ)
          | ⟨1, _⟩ => -1 } := rfl

/-- **Section 2.4 witness**: The illustrative system `exampleSystem24` is
Hurwitz stable (eigenvalues $-1, -2$), completely controllable, and completely observable, so
Theorem 5 (`system_gain_estimates`) applies non-vacuously to it. -/
theorem example_section_2_4_witness :
    exampleSystem24.A.IsHurwitzStable ∧
    exampleSystem24.A.IsControllable exampleSystem24.B ∧
    exampleSystem24.A.IsObservable exampleSystem24.C ∧
    (gainInftyP exampleSystem24 ⊤ ≤ ENNReal.ofReal (starNorm exampleSystem24) ∧
      gainInftyPReal exampleSystem24 ⊤ ≤ starNorm exampleSystem24 ∧
      starNorm exampleSystem24 ≤ epsNorm exampleSystem24) ∧
    (gainQImpulse exampleSystem24 1 ≤ ENNReal.ofReal (starPrimeNorm exampleSystem24) ∧
      gainQImpulseReal exampleSystem24 1 ≤ starPrimeNorm exampleSystem24 ∧
      starPrimeNorm exampleSystem24 ≤ epsNorm exampleSystem24) ∧
    (gainInftyP exampleSystem24 1 ≤ ENNReal.ofReal (omegaNorm exampleSystem24) ∧
      gainInftyPReal exampleSystem24 1 ≤ omegaNorm exampleSystem24 ∧
      omegaNorm exampleSystem24 ≤ circNorm exampleSystem24) ∧
    (gainQImpulse exampleSystem24 ⊤ ≤ ENNReal.ofReal (omegaNorm exampleSystem24) ∧
      gainQImpulseReal exampleSystem24 ⊤ ≤ omegaNorm exampleSystem24 ∧
      omegaNorm exampleSystem24 ≤ circPrimeNorm exampleSystem24) := by
  have hHurw : exampleSystem24.A.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [exampleSystem24, Matrix.of_apply]
    norm_num
  have hctrl : exampleSystem24.A.IsControllable exampleSystem24.B := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    have hv1 : v 1 = 0 := by
      have h0 := congrFun hBv 0
      simp only [exampleSystem24, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Pi.zero_apply] at h0
      simpa using h0
    have hAv1 := congrFun hAv 1
    simp only [exampleSystem24, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, hv1] at hAv1
    have hv0 : v 0 = 0 := by simpa using hAv1
    apply hv; ext i; fin_cases i <;> assumption
  have hobs : exampleSystem24.A.IsObservable exampleSystem24.C := by
    rw [Matrix.isObservable_real_iff_pbh]
    intro lam v hv hAv hCv
    have hCv0 := congrFun hCv 0
    simp only [exampleSystem24, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Fin.sum_univ_two, Pi.zero_apply] at hCv0
    have hv_eq : v 0 = v 1 := by
      have h1 : v 0 + (-1 : ℂ) * v 1 = 0 := by simpa using hCv0
      linear_combination h1
    have hAv0 := congrFun hAv 0
    have hAv1 := congrFun hAv 1
    simp only [exampleSystem24, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hAv0 hAv1
    have hlam1 : v 1 = lam * v 0 := by simpa using hAv0
    have hlam2 : (-2 : ℂ) * v 0 + (-3 : ℂ) * v 1 = lam * v 1 := by simpa using hAv1
    have hv0 : v 0 = 0 := by
      rw [← hv_eq] at hlam1 hlam2
      by_cases h0 : v 0 = 0
      · exact h0
      · exfalso
        have hlam_eq : lam = 1 := by
          have : (lam - 1) * v 0 = 0 := by linear_combination -hlam1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
        rw [hlam_eq] at hlam2
        have : (6 : ℂ) * v 0 = 0 := by linear_combination -hlam2
        have h6 : (6 : ℂ) ≠ 0 := by norm_num
        exact h0 ((mul_eq_zero.mp this).resolve_left h6)
    have hv1 : v 1 = 0 := by rw [← hv_eq, hv0]
    apply hv; ext i; fin_cases i <;> assumption
  obtain ⟨h1, h2, h3, h4⟩ := system_gain_estimates exampleSystem24 hHurw hctrl hobs
  exact ⟨hHurw, hctrl, hobs, h1, h2, h3, h4⟩

end IllustrativeExample

end Papers.arxiv_2302_09413
