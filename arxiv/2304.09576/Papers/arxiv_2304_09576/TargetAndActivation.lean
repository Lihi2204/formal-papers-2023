module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v1), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Constant Targets and Sigmoid-Like Activations (`arXiv:2304.09576`)

Piecewise-constant target function class $\mathcal{F}_{n, \Delta v, \Delta f, M}$ and rescaled
$C^2$ sigmoid-like activations for Pierre Marion and Raphaël Berthier, *"Leveraging the
two-timescale regime to demonstrate convergence of neural networks"* (`arXiv:2304.09576v1`):

1. **Piecewise-constant target class** (`IsPiecewiseConstantSpec`, `piecewiseConstantClass`,
   `targetBreakpoints`, `targetPieceVal`): Definition 1,
   uniqueness of breakpoints and piece values when $\Delta f > 0$, almost-everywhere step-function
   representation on $[0, 1]$, integrability, and parameter bounds $n \Delta v \le 1$,
   $\Delta f \le 2 M$.
2. **Admissible sigmoid-like activations** (`IsAdmissibleActivation`, `quinticSigmoid`, `sigma0`,
   `sigmaEta`): $C^2$ monotone activations clamped outside $[-1/2, 1/2]$ with $\sigma - 1/2$ odd,
   explicit $C^2$ quintic spline witness, Heaviside limit $\sigma_0$, rescaled family
   $\sigma_\eta$, derivatives, and Fundamental-Theorem-of-Calculus integral bounds.

## Main declarations

* `Papers.arxiv_2304_09576.piecewiseConstantClass`
* `Papers.arxiv_2304_09576.IsAdmissibleActivation`, `Papers.arxiv_2304_09576.quinticSigmoid`
* `Papers.arxiv_2304_09576.sigma0`, `Papers.arxiv_2304_09576.sigmaEta`

## Source correspondence

- `main.tex` (`arXiv:2304.09576v1`): Section 2
  (`\label{def:piecewise-constant}`, `main.tex:174-206`), Section 4.2 (`\sigma_0`,
  `main.tex:314-318`), and Appendix A (`\sigma_\eta`, `main.tex:623-670`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Topology

/-! ## 1. Piecewise-Constant Target Functions -/

/-- Explicit subdivision specification witnessing $f^* \in \mathcal{F}_{n, \Delta v, \Delta f, M}$:
$0 = v_0 < v_1 < \dots < v_n = 1$, $f^*(x) = f^*_i$ on $(v_i, v_{i+1})$, $v_{i+1} - v_i \ge
\Delta v$, $|f^*_{i+1} - f^*_i| \ge \Delta f$, and $|f^*_i| \le M$. -/
def IsPiecewiseConstantSpec (n : ℕ) (Δv Δf M : ℝ) (fStar : ℝ → ℝ)
    (v : Fin (n + 1) → ℝ) (fVal : Fin n → ℝ) : Prop :=
  v 0 = 0 ∧ v (Fin.last n) = 1 ∧ StrictMono v ∧
    (∀ (i : Fin n) (x : ℝ), x ∈ Ioo (v i.castSucc) (v i.succ) → fStar x = fVal i) ∧
    (∀ i : Fin n, Δv ≤ v i.succ - v i.castSucc) ∧
    (∀ (i : Fin n) (h : i.1 + 1 < n), Δf ≤ |fVal ⟨i.1 + 1, h⟩ - fVal i|) ∧
    (∀ i : Fin n, |fVal i| ≤ M)

/-- Defining equality for `IsPiecewiseConstantSpec`. -/
theorem isPiecewiseConstantSpec_def (n : ℕ) (Δv Δf M : ℝ) (fStar : ℝ → ℝ)
    (v : Fin (n + 1) → ℝ) (fVal : Fin n → ℝ) :
    IsPiecewiseConstantSpec n Δv Δf M fStar v fVal =
      (v 0 = 0 ∧ v (Fin.last n) = 1 ∧ StrictMono v ∧
        (∀ (i : Fin n) (x : ℝ), x ∈ Ioo (v i.castSucc) (v i.succ) → fStar x = fVal i) ∧
        (∀ i : Fin n, Δv ≤ v i.succ - v i.castSucc) ∧
        (∀ (i : Fin n) (h : i.1 + 1 < n), Δf ≤ |fVal ⟨i.1 + 1, h⟩ - fVal i|) ∧
        (∀ i : Fin n, |fVal i| ≤ M)) := by rfl

/-- The class $\mathcal{F}_{n, \Delta v, \Delta f, M}$ of piecewise-constant functions on $[0, 1]$
with $n$ pieces of minimum width $\Delta v$, minimum jump $\Delta f$, and uniform bound $M$. -/
def piecewiseConstantClass (n : ℕ) (Δv Δf M : ℝ) : Set (ℝ → ℝ) :=
  {fStar | ∃ (v : Fin (n + 1) → ℝ) (fVal : Fin n → ℝ),
    IsPiecewiseConstantSpec n Δv Δf M fStar v fVal}

/-- Defining equality for `piecewiseConstantClass`. -/
theorem piecewiseConstantClass_def (n : ℕ) (Δv Δf M : ℝ) :
    piecewiseConstantClass n Δv Δf M =
      {fStar | ∃ (v : Fin (n + 1) → ℝ) (fVal : Fin n → ℝ),
        IsPiecewiseConstantSpec n Δv Δf M fStar v fVal} := by rfl

@[simp]
theorem mem_piecewiseConstantClass_iff {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} :
    fStar ∈ piecewiseConstantClass n Δv Δf M ↔
      ∃ (v : Fin (n + 1) → ℝ) (fVal : Fin n → ℝ),
        IsPiecewiseConstantSpec n Δv Δf M fStar v fVal := by rfl

private lemma spec_breakpoints_step_impossible {n : ℕ} {Δv₁ Δf₁ M₁ Δv₂ Δf₂ M₂ : ℝ}
    {fStar : ℝ → ℝ} {v₁ v₂ : Fin (n + 1) → ℝ} {fVal₁ fVal₂ : Fin n → ℝ}
    (hΔf₁ : 0 < Δf₁) (h₁ : IsPiecewiseConstantSpec n Δv₁ Δf₁ M₁ fStar v₁ fVal₁)
    (h₂ : IsPiecewiseConstantSpec n Δv₂ Δf₂ M₂ fStar v₂ fVal₂)
    {k : ℕ} (hk : k + 1 < n)
    (heq : v₁ ⟨k, by omega⟩ = v₂ ⟨k, by omega⟩)
    (hlt : v₁ ⟨k + 1, by omega⟩ < v₂ ⟨k + 1, by omega⟩) : False := by
  rcases h₁ with ⟨_, _, hmono₁, hval₁, _, hjump₁, _⟩
  rcases h₂ with ⟨_, _, hmono₂, hval₂, _, _, _⟩
  let ik : Fin n := ⟨k, by omega⟩
  let ik1 : Fin n := ⟨k + 1, hk⟩
  have hab : v₁ ik.castSucc < v₁ ik.succ := hmono₁ Fin.castSucc_lt_succ
  have hbc1 : v₁ ik1.castSucc < v₁ ik1.succ := hmono₁ Fin.castSucc_lt_succ
  have hik_succ : ik.succ = ik1.castSucc := by ext; simp [ik, ik1]
  set a := v₁ ik.castSucc with ha_def
  set b := v₁ ik.succ with hb_def
  set c := min (v₁ ik1.succ) (v₂ ik.succ) with hc_def
  have hb_eq : v₁ ik1.castSucc = b := by rw [← hik_succ]
  have ha_eq : v₂ ik.castSucc = a := heq.symm
  have hb_lt : b < v₂ ik.succ := hlt
  have hbc : b < c := lt_min (hb_eq ▸ hbc1) hb_lt
  set x₁ := (a + b) / 2 with hx₁_def
  set x₂ := (b + c) / 2 with hx₂_def
  have hx₁_1 : x₁ ∈ Ioo (v₁ ik.castSucc) (v₁ ik.succ) := ⟨by linarith, by linarith⟩
  have hx₁_2 : x₁ ∈ Ioo (v₂ ik.castSucc) (v₂ ik.succ) := ⟨by linarith, by linarith⟩
  have hc_le1 : c ≤ v₁ ik1.succ := min_le_left _ _
  have hc_le2 : c ≤ v₂ ik.succ := min_le_right _ _
  have hx₂_1 : x₂ ∈ Ioo (v₁ ik1.castSucc) (v₁ ik1.succ) := ⟨by linarith, by linarith⟩
  have hx₂_2 : x₂ ∈ Ioo (v₂ ik.castSucc) (v₂ ik.succ) := ⟨by linarith, by linarith⟩
  have hf1 : fVal₁ ik = fVal₂ ik := (hval₁ ik x₁ hx₁_1).symm.trans (hval₂ ik x₁ hx₁_2)
  have hf2 : fVal₁ ik1 = fVal₂ ik := (hval₁ ik1 x₂ hx₂_1).symm.trans (hval₂ ik x₂ hx₂_2)
  have hdiff : fVal₁ ik1 - fVal₁ ik = 0 := by linarith
  have hge := hjump₁ ik hk
  change Δf₁ ≤ |fVal₁ ik1 - fVal₁ ik| at hge
  rw [hdiff, abs_zero] at hge
  linarith

/-- If $\Delta f > 0$, the breakpoint vector $v$ and piece-value vector $f^*_{\mathrm{val}}$ of a
function in $\mathcal{F}_{n, \Delta v, \Delta f, M}$ are uniquely determined. -/
theorem IsPiecewiseConstantSpec.unique {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {v₁ v₂ : Fin (n + 1) → ℝ} {fVal₁ fVal₂ : Fin n → ℝ} (hΔf : 0 < Δf)
    (h₁ : IsPiecewiseConstantSpec n Δv Δf M fStar v₁ fVal₁)
    (h₂ : IsPiecewiseConstantSpec n Δv Δf M fStar v₂ fVal₂) :
    v₁ = v₂ ∧ fVal₁ = fVal₂ := by
  have hv_nat : ∀ k : ℕ, (hk : k ≤ n) → v₁ ⟨k, Nat.lt_succ_of_le hk⟩ =
      v₂ ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact h₁.1.trans h₂.1.symm
    | succ k ih =>
      intro hk
      by_cases hkn : k + 1 = n
      · have hlast₁ : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = Fin.last n := by
          ext; exact hkn
        rw [hlast₁, h₁.2.1, h₂.2.1]
      · have hklt : k + 1 < n := by omega
        have hprev := ih (by omega)
        rcases lt_trichotomy (v₁ ⟨k + 1, by omega⟩) (v₂ ⟨k + 1, by omega⟩) with hlt | heq | hgt
        · exact False.elim (spec_breakpoints_step_impossible hΔf h₁ h₂ hklt hprev hlt)
        · exact heq
        · exact False.elim (spec_breakpoints_step_impossible hΔf h₂ h₁ hklt hprev.symm hgt)
  have hv : v₁ = v₂ := by
    ext ⟨k, hk⟩
    exact hv_nat k (Nat.le_of_lt_succ hk)
  refine ⟨hv, ?_⟩
  ext i
  subst hv
  have hlt : v₁ i.castSucc < v₁ i.succ := h₁.2.2.1 Fin.castSucc_lt_succ
  set xm := (v₁ i.castSucc + v₁ i.succ) / 2 with hxm_def
  have hxm : xm ∈ Ioo (v₁ i.castSucc) (v₁ i.succ) := ⟨by linarith, by linarith⟩
  exact (h₁.2.2.2.1 i xm hxm).symm.trans (h₂.2.2.2.1 i xm hxm)

/-- Breakpoint vector $0 = v_0 < v_1 < \dots < v_n = 1$ associated with a witness
`hf : fStar ∈ piecewiseConstantClass n Δv Δf M`. -/
noncomputable def targetBreakpoints {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : Fin (n + 1) → ℝ :=
  hf.choose

/-- Piece values $(f^*_0, \dots, f^*_{n-1})$ associated with
`hf : fStar ∈ piecewiseConstantClass n Δv Δf M`. -/
noncomputable def targetPieceVal {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : Fin n → ℝ :=
  hf.choose_spec.choose

/-- `targetBreakpoints hf` and `targetPieceVal hf` satisfy `IsPiecewiseConstantSpec`. -/
theorem targetSpec {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    IsPiecewiseConstantSpec n Δv Δf M fStar (targetBreakpoints hf) (targetPieceVal hf) :=
  hf.choose_spec.choose_spec

/-- Canonical uniqueness of `targetBreakpoints` when $\Delta f > 0$. -/
theorem targetBreakpoints_eq_of_spec {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hΔf : 0 < Δf)
    {v : Fin (n + 1) → ℝ} {fVal : Fin n → ℝ}
    (hspec : IsPiecewiseConstantSpec n Δv Δf M fStar v fVal) :
    targetBreakpoints hf = v :=
  ((targetSpec hf).unique hΔf hspec).1

/-- Canonical uniqueness of `targetPieceVal` when $\Delta f > 0$. -/
theorem targetPieceVal_eq_of_spec {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hΔf : 0 < Δf)
    {v : Fin (n + 1) → ℝ} {fVal : Fin n → ℝ}
    (hspec : IsPiecewiseConstantSpec n Δv Δf M fStar v fVal) :
    targetPieceVal hf = fVal :=
  ((targetSpec hf).unique hΔf hspec).2

@[simp]
theorem targetBreakpoints_zero {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    targetBreakpoints hf 0 = 0 := (targetSpec hf).1

@[simp]
theorem targetBreakpoints_last {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    targetBreakpoints hf (Fin.last n) = 1 := (targetSpec hf).2.1

theorem strictMono_targetBreakpoints {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    StrictMono (targetBreakpoints hf) := (targetSpec hf).2.2.1

theorem targetBreakpoints_mem_Icc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (i : Fin (n + 1)) :
    targetBreakpoints hf i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← targetBreakpoints_zero hf]
    exact (strictMono_targetBreakpoints hf).monotone (Fin.zero_le i)
  · rw [← targetBreakpoints_last hf]
    exact (strictMono_targetBreakpoints hf).monotone (Fin.le_last i)

theorem targetBreakpoints_sub_ge {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (i : Fin n) :
    Δv ≤ targetBreakpoints hf i.succ - targetBreakpoints hf i.castSucc :=
  (targetSpec hf).2.2.2.2.1 i

theorem abs_targetPieceVal_le {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (i : Fin n) :
    |targetPieceVal hf i| ≤ M :=
  (targetSpec hf).2.2.2.2.2.2 i

theorem abs_targetPieceVal_sub_ge {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (i : Fin n) (hi : i.1 + 1 < n) :
    Δf ≤ |targetPieceVal hf ⟨i.1 + 1, hi⟩ - targetPieceVal hf i| :=
  (targetSpec hf).2.2.2.2.2.1 i hi

theorem apply_eq_targetPieceVal {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (i : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (targetBreakpoints hf i.castSucc) (targetBreakpoints hf i.succ)) :
    fStar x = targetPieceVal hf i :=
  (targetSpec hf).2.2.2.1 i x hx

private lemma sum_sub_castSucc_eq_last_sub_zero :
    ∀ {k : ℕ} (g : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (g i.succ - g i.castSucc) = g (Fin.last k) - g 0
  | 0, g => by simp
  | k + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_sub_castSucc_eq_last_sub_zero (fun j : Fin (k + 1) ↦ g j.castSucc)
    simp only [Fin.castSucc_zero] at ih
    have h1 : (∑ i : Fin k, (g i.castSucc.succ - g i.castSucc.castSucc)) =
        ∑ i : Fin k, (g i.succ.castSucc - g i.castSucc.castSucc) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.succ_castSucc]
    rw [h1, ih]
    simp only [Fin.succ_last]
    ring

/-- For $f^* \in \mathcal{F}_{n, \Delta v, \Delta f, M}$, the $n$ subintervals of length at least
$\Delta v$ partition $[0, 1]$, giving $n \Delta v \le 1$. -/
theorem mul_deltaV_le_one {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : (n : ℝ) * Δv ≤ 1 := by
  have hsum : ∑ i : Fin n, (targetBreakpoints hf i.succ - targetBreakpoints hf i.castSucc) =
      targetBreakpoints hf (Fin.last n) - targetBreakpoints hf 0 :=
    sum_sub_castSucc_eq_last_sub_zero (targetBreakpoints hf)
  have hle : ∑ _i : Fin n, Δv ≤
      ∑ i : Fin n, (targetBreakpoints hf i.succ - targetBreakpoints hf i.castSucc) :=
    Finset.sum_le_sum fun i _ ↦ targetBreakpoints_sub_ge hf i
  have hle' := hle.trans_eq hsum
  simpa [Finset.sum_const, nsmul_eq_mul, targetBreakpoints_last hf, targetBreakpoints_zero hf]
    using hle'

/-- When $n \ge 2$ and $f^* \in \mathcal{F}_{n, \Delta v, \Delta f, M}$, $\Delta f \le 2 M$. -/
theorem deltaF_le_two_mul {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} (hn : 2 ≤ n)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : Δf ≤ 2 * M := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hjump := abs_targetPieceVal_sub_ge hf i₀ (by simp [i₀]; omega)
  have h0 := abs_targetPieceVal_le hf i₀
  have h1 := abs_targetPieceVal_le hf ⟨1, by omega⟩
  have htri : |targetPieceVal hf ⟨1, by omega⟩ - targetPieceVal hf i₀| ≤
      |targetPieceVal hf ⟨1, by omega⟩| + |targetPieceVal hf i₀| := abs_sub _ _
  linarith

/-- Every point of $[0, 1]$ outside the finite set of breakpoints lies in a unique open piece
$(v_i, v_{i+1})$. -/
theorem exists_mem_Ioo_of_not_mem_range_targetBreakpoints {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hnot : x ∉ range (targetBreakpoints hf)) :
    ∃ i : Fin n, x ∈ Ioo (targetBreakpoints hf i.castSucc) (targetBreakpoints hf i.succ) := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ targetBreakpoints hf j ≤ x
  have h0S : (0 : Fin (n + 1)) ∈ S := by
    simp [S, targetBreakpoints_zero hf, hx.1]
  let jmax := S.max' ⟨0, h0S⟩
  have hjmax_le : targetBreakpoints hf jmax ≤ x := (Finset.mem_filter.mp (S.max'_mem _)).2
  have hjmax_lt : targetBreakpoints hf jmax < x :=
    lt_of_le_of_ne hjmax_le fun heq ↦ hnot ⟨jmax, heq⟩
  have hjmax_ne_last : jmax ≠ Fin.last n := by
    intro hlast
    rw [hlast, targetBreakpoints_last hf] at hjmax_lt
    linarith [hx.2]
  obtain ⟨i, hi_eq⟩ := Fin.exists_castSucc_eq.mpr hjmax_ne_last
  rw [← hi_eq] at hjmax_lt
  refine ⟨i, hjmax_lt, ?_⟩
  by_contra hge
  push Not at hge
  have hmem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  have hle : i.succ ≤ i.castSucc := hi_eq ▸ S.le_max' i.succ hmem
  exact absurd hle (not_le_of_gt Fin.castSucc_lt_succ)

/-- Step-function model $\sum_{i=0}^{n-1} f^*_i \mathbf{1}_{(v_i, v_{i+1})}$ matching $f^*$ off the
finite breakpoint set. -/
noncomputable def targetStepModel {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (x : ℝ) : ℝ :=
  ∑ i : Fin n, (Ioo (targetBreakpoints hf i.castSucc) (targetBreakpoints hf i.succ)).indicator
    (fun _ ↦ targetPieceVal hf i) x

theorem eq_targetStepModel_of_not_mem_range {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hnot : x ∉ range (targetBreakpoints hf)) :
    fStar x = targetStepModel hf x := by
  obtain ⟨i₀, hi₀⟩ := exists_mem_Ioo_of_not_mem_range_targetBreakpoints hf hx hnot
  rw [(targetSpec hf).2.2.2.1 i₀ x hi₀, targetStepModel]
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro j _ hji
    rw [indicator_of_notMem]
    intro hxj
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hle : targetBreakpoints hf j.succ ≤ targetBreakpoints hf i₀.castSucc :=
        (strictMono_targetBreakpoints hf).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [hxj.2, hi₀.1]
    · have hle : targetBreakpoints hf i₀.succ ≤ targetBreakpoints hf j.castSucc :=
        (strictMono_targetBreakpoints hf).monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [hxj.1, hi₀.2]
  · intro hi₀_univ; exact absurd (Finset.mem_univ i₀) hi₀_univ

theorem ae_eq_targetStepModel_Icc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    fStar =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] targetStepModel hf := by
  have hnull : volume (range (targetBreakpoints hf)) = 0 :=
    (finite_range (targetBreakpoints hf)).measure_zero volume
  change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), fStar x = targetStepModel hf x
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun x hnot hx ↦ ?_
  exact eq_targetStepModel_of_not_mem_range hf hx hnot

theorem ae_abs_le_of_mem_piecewiseConstantClass {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 → |fStar x| ≤ M := by
  have hnull : volume (range (targetBreakpoints hf)) = 0 :=
    (finite_range (targetBreakpoints hf)).measure_zero volume
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun x hnot hx ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_Ioo_of_not_mem_range_targetBreakpoints hf hx hnot
  rw [(targetSpec hf).2.2.2.1 i x hi]
  exact abs_targetPieceVal_le hf i

theorem integrableOn_of_mem_piecewiseConstantClass {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    IntegrableOn fStar (Icc (0 : ℝ) 1) volume := by
  have hterm : ∀ i : Fin n, IntegrableOn
      ((Ioo (targetBreakpoints hf i.castSucc) (targetBreakpoints hf i.succ)).indicator
        (fun _ ↦ targetPieceVal hf i)) (Icc (0 : ℝ) 1) volume := fun i ↦
    (integrableOn_const (C := targetPieceVal hf i) (hs := measure_Icc_lt_top.ne)).indicator
      measurableSet_Ioo
  have hstep : IntegrableOn (targetStepModel hf) (Icc (0 : ℝ) 1) volume := by
    unfold targetStepModel
    change Integrable (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)),
      (Ioo (targetBreakpoints hf i.castSucc) (targetBreakpoints hf i.succ)).indicator
        (fun _ ↦ targetPieceVal hf i) x) (volume.restrict (Icc (0 : ℝ) 1))
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun i s hi ih ↦ ?_
    exact ((hterm i).add ih).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert hi])
  exact hstep.congr_fun_ae (ae_eq_targetStepModel_Icc hf).symm

theorem intervalIntegrable_of_mem_piecewiseConstantClass {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    IntervalIntegrable fStar volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact integrableOn_of_mem_piecewiseConstantClass hf

/-! ## 2. Admissible Sigmoid-Like Activations and Rescaled $\sigma_\eta$ -/

/-- Standing hypotheses on the activation $\sigma : \mathbb{R} \to \mathbb{R}$ from Section 2:
increasing (`Monotone`), $C^2$, equal to $0$ on $(-\infty, -1/2]$, equal to $1$ on $[1/2, \infty)$,
and $\sigma - 1/2$ odd (`main.tex:201`). -/
structure IsAdmissibleActivation (σ : ℝ → ℝ) : Prop where
  /-- $\sigma$ is increasing (non-decreasing) on $\mathbb{R}$. -/
  mono : Monotone σ
  /-- $\sigma$ is twice continuously differentiable on $\mathbb{R}$. -/
  contDiff : ContDiff ℝ 2 σ
  /-- $\sigma(x) = 0$ for $x \le -1/2$. -/
  eq_zero_of_le : ∀ x : ℝ, x ≤ -(1 / 2 : ℝ) → σ x = 0
  /-- $\sigma(x) = 1$ for $x \ge 1/2$. -/
  eq_one_of_ge : ∀ x : ℝ, (1 / 2 : ℝ) ≤ x → σ x = 1
  /-- $\sigma - 1/2$ is odd: $\sigma(-x) - 1/2 = -(\sigma(x) - 1/2)$. -/
  sub_half_odd : ∀ x : ℝ, σ (-x) - 1 / 2 = -(σ x - 1 / 2)

namespace IsAdmissibleActivation

theorem apply_neg {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (x : ℝ) : σ (-x) = 1 - σ x := by
  linarith [hσ.sub_half_odd x]

theorem apply_zero {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) : σ 0 = 1 / 2 := by
  have h := hσ.apply_neg 0; simp only [neg_zero] at h; linarith

theorem nonneg {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (x : ℝ) : 0 ≤ σ x := by
  rcases le_total x (-(1 / 2 : ℝ)) with hx | hx
  · rw [hσ.eq_zero_of_le x hx]
  · rw [← hσ.eq_zero_of_le (-(1 / 2)) le_rfl]; exact hσ.mono hx

theorem le_one {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (x : ℝ) : σ x ≤ 1 := by
  rcases le_total (1 / 2 : ℝ) x with hx | hx
  · rw [hσ.eq_one_of_ge x hx]
  · rw [← hσ.eq_one_of_ge (1 / 2) le_rfl]; exact hσ.mono hx

theorem deriv_nonneg {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (x : ℝ) : 0 ≤ deriv σ x :=
  hσ.mono.deriv_nonneg

theorem continuous {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) : Continuous σ :=
  hσ.contDiff.continuous

theorem differentiable {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) : Differentiable ℝ σ :=
  hσ.contDiff.differentiable (by decide)

theorem contDiff_deriv {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) : ContDiff ℝ 1 (deriv σ) := by
  have hcd := hσ.contDiff
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hcd
  exact hcd.2.2

end IsAdmissibleActivation

/-- Explicit $C^2$ quintic spline sigmoid $\sigma(x) = \frac{1}{2} + \frac{15}{8} x - 5 x^3 + 6 x^5$
clamped to $0$ on $(-\infty, -1/2]$ and $1$ on $[1/2, \infty)$. -/
noncomputable def quinticSigmoid (x : ℝ) : ℝ :=
  if x ≤ -(1 / 2 : ℝ) then 0
  else if (1 / 2 : ℝ) ≤ x then 1
  else 1 / 2 + (15 / 8 : ℝ) * x - 5 * x ^ 3 + 6 * x ^ 5

theorem quinticSigmoid_apply (x : ℝ) :
    quinticSigmoid x =
      (if x ≤ -(1 / 2 : ℝ) then 0
       else if (1 / 2 : ℝ) ≤ x then 1
       else 1 / 2 + (15 / 8 : ℝ) * x - 5 * x ^ 3 + 6 * x ^ 5) := by rfl

private noncomputable def quinticPoly (x : ℝ) : ℝ :=
  1 / 2 + (15 / 8 : ℝ) * x - 5 * x ^ 3 + 6 * x ^ 5

private lemma hasDerivAt_quinticPoly (x : ℝ) :
    HasDerivAt quinticPoly ((15 / 8 : ℝ) * (1 - 4 * x ^ 2) ^ 2) x := by
  unfold quinticPoly
  have hd : HasDerivAt (fun y : ℝ ↦ 1 / 2 + (15 / 8 : ℝ) * y - 5 * y ^ 3 + 6 * y ^ 5)
      (0 + (15 / 8 : ℝ) * 1 - 5 * (3 * x ^ 2) + 6 * (5 * x ^ 4)) x := by
    exact (((hasDerivAt_const x (1 / 2 : ℝ)).add ((hasDerivAt_id x).const_mul (15 / 8 : ℝ))).sub
      ((hasDerivAt_pow 3 x).const_mul 5)).add ((hasDerivAt_pow 5 x).const_mul 6)
  convert hd using 1
  ring

private lemma mono_quinticSigmoid : Monotone quinticSigmoid := by
  have hpoly_mono : Monotone quinticPoly :=
    monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_quinticPoly x).differentiableAt) fun x ↦ by
      rw [(hasDerivAt_quinticPoly x).deriv]
      positivity
  have hval_neg : quinticPoly (-(1 / 2 : ℝ)) = 0 := by unfold quinticPoly; norm_num
  have hval_pos : quinticPoly (1 / 2 : ℝ) = 1 := by unfold quinticPoly; norm_num
  have hclamp : quinticSigmoid = fun x ↦ max 0 (min 1 (quinticPoly x)) := by
    ext x
    unfold quinticSigmoid
    split_ifs with h1 h2
    · symm
      have hle : quinticPoly x ≤ 0 := hval_neg ▸ hpoly_mono h1
      rw [min_eq_right (by linarith), max_eq_left hle]
    · symm
      have hge : 1 ≤ quinticPoly x := hval_pos ▸ hpoly_mono h2
      rw [min_eq_left hge, max_eq_right zero_le_one]
    · push Not at h1 h2
      have h0 : 0 ≤ quinticPoly x := hval_neg ▸ hpoly_mono h1.le
      have h1' : quinticPoly x ≤ 1 := hval_pos ▸ hpoly_mono h2.le
      symm
      rw [min_eq_right h1', max_eq_right h0]
      rfl
  rw [hclamp]
  intro x y hxy
  exact max_le_max le_rfl (min_le_min le_rfl (hpoly_mono hxy))

private lemma hasDerivAt_clamped {F g g' : ℝ → ℝ} {cL cR : ℝ}
    (hL : ∀ x ≤ -(1 / 2 : ℝ), F x = cL)
    (hM : ∀ x, -(1 / 2 : ℝ) ≤ x → x ≤ (1 / 2 : ℝ) → F x = g x)
    (hR : ∀ x, (1 / 2 : ℝ) ≤ x → F x = cR)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg'L : g' (-(1 / 2 : ℝ)) = 0) (hg'R : g' (1 / 2 : ℝ) = 0) (x : ℝ) :
    HasDerivAt F (if x ≤ -(1 / 2 : ℝ) then 0 else if (1 / 2 : ℝ) ≤ x then 0 else g' x) x := by
  rcases lt_trichotomy x (-(1 / 2 : ℝ)) with hxL | rfl | hxgt
  · simp only [hxL.le, ↓reduceIte]
    have hev : F =ᶠ[𝓝 x] fun _ ↦ cL := by
      filter_upwards [gt_mem_nhds hxL] with y hy using hL y hy.le
    exact (hasDerivAt_const x cL).congr_of_eventuallyEq hev
  · simp only [le_refl, ↓reduceIte]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := -(1 / 2 : ℝ))]
    have hdL : HasDerivWithinAt F 0 (Iic (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) :=
      (hasDerivWithinAt_const (-(1 / 2 : ℝ)) (Iic (-(1 / 2 : ℝ))) cL).congr
        (fun y hy ↦ hL y hy) (hL _ le_rfl)
    have hevR : F =ᶠ[𝓝[≥] (-(1 / 2 : ℝ))] g := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1 / 2))] with y hy1 hy2
      exact hM y hy1 (le_of_lt hy2)
    have hdR : HasDerivWithinAt F 0 (Ici (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) := by
      have hg0 : HasDerivWithinAt g 0 (Ici (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) :=
        hg'L ▸ (hg (-(1 / 2 : ℝ))).hasDerivWithinAt
      exact hg0.congr_of_eventuallyEq hevR (hM _ le_rfl (by norm_num))
    exact hdL.union hdR
  · rcases lt_trichotomy x (1 / 2 : ℝ) with hxM | rfl | hxR
    · simp only [not_le_of_gt hxgt, not_le_of_gt hxM, ↓reduceIte]
      have hev : F =ᶠ[𝓝 x] g := by
        filter_upwards [lt_mem_nhds hxgt, gt_mem_nhds hxM] with y hy1 hy2
        exact hM y hy1.le hy2.le
      exact (hg x).congr_of_eventuallyEq hev
    · have hnot : ¬ (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) := by norm_num
      simp only [hnot, le_refl, ↓reduceIte]
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 / 2 : ℝ))]
      have hevL : F =ᶠ[𝓝[≤] (1 / 2 : ℝ)] g := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1 / 2))] with y hy1 hy2
        exact hM y (le_of_lt hy2) hy1
      have hdL : HasDerivWithinAt F 0 (Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
        have hg0 : HasDerivWithinAt g 0 (Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
          hg'R ▸ (hg (1 / 2 : ℝ)).hasDerivWithinAt
        exact hg0.congr_of_eventuallyEq hevL (hM _ (by norm_num) le_rfl)
      have hdR : HasDerivWithinAt F 0 (Ici (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
        (hasDerivWithinAt_const (1 / 2 : ℝ) (Ici (1 / 2 : ℝ)) cR).congr
          (fun y hy ↦ hR y hy) (hR _ le_rfl)
      exact hdL.union hdR
    · have hnot : ¬ x ≤ -(1 / 2 : ℝ) := by linarith
      simp only [hnot, hxR.le, ↓reduceIte]
      have hev : F =ᶠ[𝓝 x] fun _ ↦ cR := by
        filter_upwards [lt_mem_nhds hxR] with y hy using hR y hy.le
      exact (hasDerivAt_const x cR).congr_of_eventuallyEq hev

/-- `quinticSigmoid` satisfies all standing activation assumptions (`IsAdmissibleActivation`). -/
theorem isAdmissibleActivation_quinticSigmoid : IsAdmissibleActivation quinticSigmoid := by
  refine ⟨mono_quinticSigmoid, ?_, ?_, ?_, ?_⟩
  · let g₁ : ℝ → ℝ := fun x ↦ (15 / 8 : ℝ) * (1 - 4 * x ^ 2) ^ 2
    let g₂ : ℝ → ℝ := fun x ↦ -30 * x * (1 - 4 * x ^ 2)
    let d₁ : ℝ → ℝ := fun x ↦
      if x ≤ -(1 / 2 : ℝ) then 0 else if (1 / 2 : ℝ) ≤ x then 0 else g₁ x
    let d₂ : ℝ → ℝ := fun x ↦
      if x ≤ -(1 / 2 : ℝ) then 0 else if (1 / 2 : ℝ) ≤ x then 0 else g₂ x
    have hg₁_deriv : ∀ x, HasDerivAt g₁ (g₂ x) x := fun x ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ (15 / 8 : ℝ) * (1 - 4 * y ^ 2) ^ 2)
          ((15 / 8 : ℝ) * (2 * (1 - 4 * x ^ 2) ^ 1 * (0 - 4 * (2 * x ^ 1)))) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 4)).pow 2).const_mul
          (15 / 8 : ℝ)
      convert hd using 1
      simp only [g₂]; ring
    have hd₁ : ∀ x, HasDerivAt quinticSigmoid (d₁ x) x := by
      refine hasDerivAt_clamped (cL := 0) (cR := 1)
        (fun x hx ↦ by unfold quinticSigmoid; split_ifs <;> linarith)
        (fun x hx1 hx2 ↦ ?_)
        (fun x hx ↦ by unfold quinticSigmoid; split_ifs <;> linarith)
        hasDerivAt_quinticPoly
        (by simp only [g₁]; norm_num) (by simp only [g₁]; norm_num)
      unfold quinticSigmoid quinticPoly
      split_ifs with h1 h2
      · have hxeq : x = -(1 / 2 : ℝ) := le_antisymm h1 hx1
        subst hxeq; norm_num
      · have hxeq : x = (1 / 2 : ℝ) := le_antisymm hx2 h2
        subst hxeq; norm_num
      · rfl
    have hd₂ : ∀ x, HasDerivAt d₁ (d₂ x) x := by
      refine hasDerivAt_clamped (cL := 0) (cR := 0)
        (fun x hx ↦ by dsimp only [d₁]; split_ifs; linarith)
        (fun x hx1 hx2 ↦ ?_)
        (fun x hx ↦ by dsimp only [d₁]; split_ifs <;> linarith)
        hg₁_deriv
        (by simp only [g₂]; norm_num) (by simp only [g₂]; norm_num)
      dsimp only [d₁, g₁]
      split_ifs with h1 h2
      · have hxeq : x = -(1 / 2 : ℝ) := le_antisymm h1 hx1
        subst hxeq; norm_num
      · have hxeq : x = (1 / 2 : ℝ) := le_antisymm hx2 h2
        subst hxeq; norm_num
      · rfl
    have hcont_inner : Continuous (fun x : ℝ ↦ if (1 / 2 : ℝ) ≤ x then (0 : ℝ) else g₂ x) := by
      refine Continuous.if_le continuous_const (by unfold g₂; fun_prop) continuous_const
        continuous_id fun x hx ↦ ?_
      subst hx; simp only [g₂]; norm_num
    have hcont_d₂ : Continuous d₂ := by
      refine Continuous.if_le continuous_const hcont_inner continuous_id continuous_const
        fun x hx ↦ ?_
      subst hx; simp only [g₂]; norm_num
    have hderiv_q : deriv quinticSigmoid = d₁ := funext fun x ↦ (hd₁ x).deriv
    have hderiv_d₁ : deriv d₁ = d₂ := funext fun x ↦ (hd₂ x).deriv
    have hcd1 : ContDiff ℝ 1 d₁ := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨fun x ↦ (hd₂ x).differentiableAt, by simp, hderiv_d₁ ▸ contDiff_zero.mpr hcont_d₂⟩
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hd₁ x).differentiableAt, by simp, hderiv_q ▸ hcd1⟩
  · intro x hx
    unfold quinticSigmoid; split_ifs <;> linarith
  · intro x hx
    unfold quinticSigmoid; split_ifs <;> linarith
  · intro x
    unfold quinticSigmoid
    split_ifs <;> linarith

/-- Heaviside limit non-linearity $\sigma_0(x)$ from Section 4.2 (`main.tex:316`):
$0$ for $x < 0$, $1/2$ for $x = 0$, and $1$ for $x > 0$. -/
noncomputable def sigma0 (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x = 0 then 1 / 2 else 1

theorem sigma0_apply (x : ℝ) :
    sigma0 x = (if x < 0 then 0 else if x = 0 then 1 / 2 else 1) := by rfl

@[simp]
theorem sigma0_of_lt_zero {x : ℝ} (hx : x < 0) : sigma0 x = 0 := by simp [sigma0, hx]

@[simp]
theorem sigma0_zero : sigma0 0 = 1 / 2 := by simp [sigma0]

@[simp]
theorem sigma0_of_gt_zero {x : ℝ} (hx : 0 < x) : sigma0 x = 1 := by
  simp [sigma0, not_lt_of_gt hx, ne_of_gt hx]

theorem sigma0_nonneg (x : ℝ) : 0 ≤ sigma0 x := by
  unfold sigma0; split_ifs <;> norm_num

theorem sigma0_le_one (x : ℝ) : sigma0 x ≤ 1 := by
  unfold sigma0; split_ifs <;> norm_num

theorem monotone_sigma0 : Monotone sigma0 := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp_all <;> linarith

theorem measurable_sigma0 : Measurable sigma0 := by
  unfold sigma0
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

/-- Rescaled non-linearity $\sigma_\eta(x) = \sigma(\eta^{-1} x)$ for $\eta \ne 0$, extended by
$\sigma_0(x)$ at $\eta = 0$ (`main.tex:204,623`). -/
noncomputable def sigmaEta (σ : ℝ → ℝ) (η x : ℝ) : ℝ :=
  if η = 0 then sigma0 x else σ (η⁻¹ * x)

theorem sigmaEta_apply (σ : ℝ → ℝ) (η x : ℝ) :
    sigmaEta σ η x = (if η = 0 then sigma0 x else σ (η⁻¹ * x)) := by rfl

@[simp]
theorem sigmaEta_zero (σ : ℝ → ℝ) (x : ℝ) : sigmaEta σ 0 x = sigma0 x := by simp [sigmaEta]

theorem sigmaEta_of_ne_zero (σ : ℝ → ℝ) {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    sigmaEta σ η x = σ (η⁻¹ * x) := by simp [sigmaEta, hη]

theorem sigmaEta_of_pos (σ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    sigmaEta σ η x = σ (η⁻¹ * x) := sigmaEta_of_ne_zero σ hη.ne' x

theorem sigmaEta_nonneg {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η x : ℝ) :
    0 ≤ sigmaEta σ η x := by
  by_cases h : η = 0 <;> simp [sigmaEta, h, sigma0_nonneg, hσ.nonneg]

theorem sigmaEta_le_one {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η x : ℝ) :
    sigmaEta σ η x ≤ 1 := by
  by_cases h : η = 0 <;> simp [sigmaEta, h, sigma0_le_one, hσ.le_one]

theorem monotone_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η) :
    Monotone (sigmaEta σ η) := by
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · intro x y hxy; simpa using monotone_sigma0 hxy
  · intro x y hxy
    simp only [sigmaEta_of_pos σ hη_pos]
    exact hσ.mono (mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hη))

theorem sigmaEta_eq_zero_of_le {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η x : ℝ}
    (hη : 0 < η) (hx : x ≤ -η / 2) : sigmaEta σ η x = 0 := by
  rw [sigmaEta_of_pos σ hη]
  apply hσ.eq_zero_of_le
  have h2 := mul_le_mul_of_nonneg_left (by linarith : 2 * x ≤ -η) (by positivity : 0 ≤ (2 * η)⁻¹)
  field_simp [hη.ne'] at h2 ⊢; linarith

theorem sigmaEta_eq_one_of_ge {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η x : ℝ}
    (hη : 0 < η) (hx : η / 2 ≤ x) : sigmaEta σ η x = 1 := by
  rw [sigmaEta_of_pos σ hη]
  apply hσ.eq_one_of_ge
  have h2 := mul_le_mul_of_nonneg_left (by linarith : η ≤ 2 * x) (by positivity : 0 ≤ (2 * η)⁻¹)
  field_simp [hη.ne'] at h2 ⊢; linarith

theorem sigmaEta_neg {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    sigmaEta σ η (-x) = 1 - sigmaEta σ η x := by
  rw [sigmaEta_of_pos σ hη, sigmaEta_of_pos σ hη, mul_neg, hσ.apply_neg]

theorem measurable_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η : ℝ) :
    Measurable (sigmaEta σ η) := by
  unfold sigmaEta; split_ifs
  · exact measurable_sigma0
  · exact hσ.continuous.measurable.comp (measurable_const.mul measurable_id)

theorem contDiff_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ 2 (sigmaEta σ η) := by
  rw [show sigmaEta σ η = fun x ↦ σ (η⁻¹ * x) from funext (sigmaEta_of_pos σ hη)]
  exact hσ.contDiff.comp (contDiff_const.mul contDiff_id)

theorem continuous_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) :
    Continuous (sigmaEta σ η) :=
  (contDiff_sigmaEta hσ hη).continuous

theorem hasDerivAt_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (x : ℝ) : HasDerivAt (sigmaEta σ η) (η⁻¹ * deriv σ (η⁻¹ * x)) x := by
  rw [show sigmaEta σ η = σ ∘ HMul.hMul η⁻¹ from funext (sigmaEta_of_pos σ hη)]
  have hd := (hσ.differentiable (η⁻¹ * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul η⁻¹)
  convert hd using 1; ring

theorem deriv_sigmaEta_of_pos {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (x : ℝ) : deriv (sigmaEta σ η) x = η⁻¹ * deriv σ (η⁻¹ * x) :=
  (hasDerivAt_sigmaEta hσ hη x).deriv

theorem deriv_sigmaEta_nonneg {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (x : ℝ) : 0 ≤ deriv (sigmaEta σ η) x := by
  rw [deriv_sigmaEta_of_pos hσ hη]
  exact mul_nonneg (inv_nonneg.mpr hη.le) (hσ.deriv_nonneg _)

theorem contDiff_deriv_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ 1 (deriv (sigmaEta σ η)) := by
  have hcd := contDiff_sigmaEta hσ hη
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hcd
  exact hcd.2.2

theorem continuous_deriv_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 < η) : Continuous (deriv (sigmaEta σ η)) :=
  (contDiff_deriv_sigmaEta hσ hη).continuous

theorem deriv_sigmaEta_eq_zero_of_le {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η x : ℝ}
    (hη : 0 < η) (hx : x ≤ -η / 2) : deriv (sigmaEta σ η) x = 0 := by
  have hlt_zero : ∀ y < -η / 2, deriv (sigmaEta σ η) y = 0 := fun y hy ↦ by
    have hev : sigmaEta σ η =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hy] with z hz using sigmaEta_eq_zero_of_le hσ hη hz.le
    exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact hlt_zero x hlt
  · have hlim : Tendsto (deriv (sigmaEta σ η)) (𝓝[<] (-η / 2))
        (𝓝 (deriv (sigmaEta σ η) (-η / 2))) :=
      ((continuous_deriv_sigmaEta hσ hη).tendsto _).mono_left nhdsWithin_le_nhds
    have hev0 : deriv (sigmaEta σ η) =ᶠ[𝓝[<] (-η / 2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy using hlt_zero y hy
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)

theorem deriv_sigmaEta_eq_zero_of_ge {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η x : ℝ}
    (hη : 0 < η) (hx : η / 2 ≤ x) : deriv (sigmaEta σ η) x = 0 := by
  have hgt_zero : ∀ y > η / 2, deriv (sigmaEta σ η) y = 0 := fun y hy ↦ by
    have hev : sigmaEta σ η =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hy] with z hz using sigmaEta_eq_one_of_ge hσ hη hz.le
    exact ((hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq hev).deriv
  rcases lt_or_eq_of_le hx with hgt | rfl
  · exact hgt_zero x hgt
  · have hlim : Tendsto (deriv (sigmaEta σ η)) (𝓝[>] (η / 2))
        (𝓝 (deriv (sigmaEta σ η) (η / 2))) :=
      ((continuous_deriv_sigmaEta hσ hη).tendsto _).mono_left nhdsWithin_le_nhds
    have hev0 : deriv (sigmaEta σ η) =ᶠ[𝓝[>] (η / 2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy using hgt_zero y hy
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)

theorem integral_deriv_sigmaEta_sub {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 < η) (a b c : ℝ) :
    ∫ x in a..b, deriv (sigmaEta σ η) (x - c) =
      sigmaEta σ η (b - c) - sigmaEta σ η (a - c) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (sigmaEta σ η ∘ fun y ↦ id y - c)
      (deriv (sigmaEta σ η) (x - c)) x := fun x _ ↦ by
    have hc1 := (hasDerivAt_sigmaEta hσ hη (x - c)).comp x ((hasDerivAt_id x).sub_const c)
    convert hc1 using 1
    rw [deriv_sigmaEta_of_pos hσ hη (x - c), mul_one]
  have hint : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c)) volume a b :=
    ((continuous_deriv_sigmaEta hσ hη).comp (continuous_id.sub continuous_const)).intervalIntegrable
      a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

theorem integral_deriv_sigmaEta_Icc_le_one {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 < η) (c : ℝ) :
    ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) ≤ 1 := by
  rw [integral_deriv_sigmaEta_sub hσ hη 0 1 c]
  linarith [sigmaEta_le_one hσ η (1 - c), sigmaEta_nonneg hσ η (0 - c)]

end Papers.arxiv_2304_09576
