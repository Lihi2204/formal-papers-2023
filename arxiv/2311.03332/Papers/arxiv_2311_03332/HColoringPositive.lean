module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Alkis Kalavasis, Anthimos
   Vardis Kandiros, "Learning Hard-Constrained Models with One Sample", arXiv:2311.03332 (v1),
   https://arxiv.org/abs/2311.03332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03332.HColoringDefs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive Parameter-Estimation Results for $H$-Coloring Models (`arXiv:2311.03332v1`)

This module formalizes the positive single-sample parameter-estimation theory for $H$-coloring
models under the 2-Rainbow Condition from Andreas Galanis, Alkis Kalavasis, and Anthimos Vardis
Kandiros, *"Learning Hard-Constrained Models with One Sample"* (`arXiv:2311.03332v1`), under
standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2311.03332».hasDerivAt_hcolNPL_line`,
  `Papers.«arxiv-2311.03332».hasDerivAt_directional_hcolNPLGrad_line`,
  `Papers.«arxiv-2311.03332».hcolNPLGrad_directional_nonpos_of_mem_paramBox`: directional first and
  second derivative bridges for `hcolNPL` and first-order optimality on `hcolParamBox`.
- `Papers.«arxiv-2311.03332».hcolNPLGrad_l2_sq_expectation_le`: direct single-site Glauber
  exchangeable-pair second-moment bound $\mathbb{E}[\|\phi_1(\bm\beta; \sigma)\|_2^2] \le L n$
  (Bhattacharya–Ramanan 2021, Lemma 5.1) under standard Lean axioms.
- `Papers.«arxiv-2311.03332».hcolSiteHess_quadForm_nonneg`,
  `Papers.«arxiv-2311.03332».hcolSiteHess_quadForm_ge_of_canRecolor_last`,
  `Papers.«arxiv-2311.03332».hcolNPLHess_quadForm_ge_of_twoRainbow`: single-site directional
  curvature lower bound and Hessian strong convexity under the 2-Rainbow lower count condition.
- `Papers.«arxiv-2311.03332».hcol_parameter_estimation_of_twoRainbow_prob`,
  `Papers.«arxiv-2311.03332».hcol_parameter_estimation_of_small_n`,
  `Papers.«arxiv-2311.03332».hcol_parameter_estimation`: main $O(1/\sqrt{n})$ consistency theorem
  for `hcolMPLEstimator` under `SatisfiesTwoRainbow`, with uniform constant
  $M(q, d, \delta, B, \varepsilon)$.

## Source correspondence

- `output.tex` (`arXiv:2311.03332v1`):
  - Section 4 & C.1 (`output.tex:1637-1650`, `1712`, `1725-1727`):
    `hasDerivAt_hcolNPL_line`, `hasDerivAt_directional_hcolNPLGrad_line`,
    `hcolNPLGrad_directional_nonpos_of_mem_paramBox`.
  - `\label{lemma:proper coloring first derivative}` (`output.tex:1642-1645`):
    `hcolNPLGrad_l2_sq_expectation_le`.
  - `\label{l:eigenvalue}` (`output.tex:839-846`, `1652-1669`):
    `hcolSiteHess_quadForm_nonneg`, `hcolSiteHess_quadForm_ge_of_canRecolor_last`.
  - `\label{l:strong_conv}` (`output.tex:1674-1701`):
    `hcolNPLHess_quadForm_ge_of_twoRainbow`.
  - Theorem 3 (`theorem:positive result h-colorings`, `output.tex:555-569`, `1710-1735`):
    `hcol_parameter_estimation`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_03332

section LocalProbBasics

variable {V : Type*} {q : ℕ}

private lemma continuous_sum_finset' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_fin_q_eq_add_last {hq : 1 ≤ q} (f : Fin q → ℝ) :
    (∑ s : Fin q, f s) = (∑ r : Fin (q - 1), f ⟨r.1, by omega⟩) + f ⟨q - 1, by omega⟩ := by
  let q0 : Fin q := ⟨q - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ q0), add_comm]
  congr 1; symm
  refine Finset.sum_bij (fun (r : Fin (q - 1)) _ ↦ (⟨r.1, by omega⟩ : Fin q))
    (fun r _ ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [q0] at hv
        exact (by omega : r.1 ≠ q - 1) hv,
       Finset.mem_univ _⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  rcases Finset.mem_erase.mp hs with ⟨hne, _⟩
  have hs_lt : s.1 < q := s.2
  have hneq : s.1 ≠ q - 1 := fun heq ↦ hne (Fin.ext heq)
  exact ⟨⟨s.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma hcolLocalProb_nonneg (G : SimpleGraph V) (H : Digraph (Fin q))
    (β : Fin q → ℝ) (σ : V → Fin q) (v : V) (r : Fin q) :
    0 ≤ hcolLocalProb G H β σ v r := by
  rw [hcolLocalProb_def]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (recolorInd_nonneg G H σ v r))
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (Real.exp_pos _).le (recolorInd_nonneg G H σ v s))

private lemma hcolLocalProb_le_one (G : SimpleGraph V) (H : Digraph (Fin q))
    (β : Fin q → ℝ) (σ : V → Fin q) (v : V) (r : Fin q) :
    hcolLocalProb G H β σ v r ≤ 1 := by
  rw [hcolLocalProb_def]
  have hnn : ∀ s : Fin q, 0 ≤ Real.exp (β s) * recolorInd G H σ v s :=
    fun s ↦ mul_nonneg (Real.exp_pos _).le (recolorInd_nonneg G H σ v s)
  by_cases hden : (∑ s : Fin q, Real.exp (β s) * recolorInd G H σ v s) = 0
  · simp [hden]
  · rw [div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ hnn s) (Ne.symm hden))]
    exact Finset.single_le_sum (fun s _ ↦ hnn s) (Finset.mem_univ r)

private lemma hcolLocalDen_pos_of_isHColoring {G : SimpleGraph V} {H : Digraph (Fin q)}
    {σ : V → Fin q} (hσ : IsHColoring G H σ) (β : Fin q → ℝ) (v : V) :
    0 < ∑ s : Fin q, Real.exp (β s) * recolorInd G H σ v s := by
  have hle := Finset.single_le_sum
    (f := fun s : Fin q ↦ Real.exp (β s) * recolorInd G H σ v s)
    (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (recolorInd_nonneg G H σ v s))
    (Finset.mem_univ (σ v))
  rw [recolorInd_of_canRecolor (canRecolor_self hσ v), mul_one] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma sum_hcolLocalProb_eq_one {G : SimpleGraph V} {H : Digraph (Fin q)}
    {σ : V → Fin q} (hσ : IsHColoring G H σ) (β : Fin q → ℝ) (v : V) :
    (∑ s : Fin q, hcolLocalProb G H β σ v s) = 1 := by
  simp_rw [hcolLocalProb_def, ← Finset.sum_div]
  exact div_self (hcolLocalDen_pos_of_isHColoring hσ β v).ne'

private lemma continuous_hcolLocalProb_line {G : SimpleGraph V} {H : Digraph (Fin q)}
    {σ : V → Fin q} (hσ : IsHColoring G H σ) (θ₀ θ₁ : Fin (q - 1) → ℝ) (v : V) (k : Fin q) :
    Continuous fun t : ℝ ↦
      hcolLocalProb G H (embedReducedParam ((1 - t) • θ₀ + t • θ₁)) σ v k := by
  have hcoord : ∀ s : Fin q, Continuous fun t : ℝ ↦
      embedReducedParam ((1 - t) • θ₀ + t • θ₁) s := fun s ↦ by
    simp only [embedReducedParam_def]
    split_ifs with hs
    · exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    · exact continuous_const
  simp_rw [hcolLocalProb_def]
  refine Continuous.div ((Real.continuous_exp.comp (hcoord k)).mul continuous_const)
    (continuous_sum_finset' Finset.univ fun s _ ↦
      (Real.continuous_exp.comp (hcoord s)).mul continuous_const)
    fun t ↦ (hcolLocalDen_pos_of_isHColoring hσ _ v).ne'

end LocalProbBasics

section CalculusBridges

variable {V : Type*} {q : ℕ}

private noncomputable def lineDirExt {q : ℕ} (Δ : Fin (q - 1) → ℝ) (s : Fin q) : ℝ :=
  if h : s.1 < q - 1 then Δ ⟨s.1, h⟩ else 0

private lemma hasDerivAt_embedReducedParam_line (θ₀ θ₁ : Fin (q - 1) → ℝ) (s : Fin q) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ embedReducedParam ((1 - u) • θ₀ + u • θ₁) s)
      (lineDirExt (fun r ↦ θ₁ r - θ₀ r) s) t := by
  simp only [embedReducedParam_def, lineDirExt]
  split_ifs with hs
  · have hlin : (fun u : ℝ ↦ ((1 - u) • θ₀ + u • θ₁) ⟨s.1, hs⟩) =
        fun u : ℝ ↦ θ₀ ⟨s.1, hs⟩ + u * (θ₁ ⟨s.1, hs⟩ - θ₀ ⟨s.1, hs⟩) := by
      ext u; simp [smul_eq_mul]; ring
    rw [hlin]
    simpa using (hasDerivAt_const t (θ₀ ⟨s.1, hs⟩)).fun_add
      ((hasDerivAt_id t).mul_const (θ₁ ⟨s.1, hs⟩ - θ₀ ⟨s.1, hs⟩))
  · simpa using hasDerivAt_const t (0 : ℝ)

private lemma sum_lineDirExt_mul {hq : 1 ≤ q} (Δ : Fin (q - 1) → ℝ) (f : Fin q → ℝ) :
    (∑ s : Fin q, lineDirExt Δ s * f s) = ∑ r : Fin (q - 1), Δ r * f ⟨r.1, by omega⟩ := by
  rw [sum_fin_q_eq_add_last (hq := hq)]
  have hlast : lineDirExt Δ ⟨q - 1, by omega⟩ = 0 := by simp [lineDirExt]
  rw [hlast, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [lineDirExt, r.2]

private lemma hasDerivAt_hcolLocalProb_line {hq : 1 ≤ q} {G : SimpleGraph V} {H : Digraph (Fin q)}
    {σ : V → Fin q} (hσ : IsHColoring G H σ) (θ₀ θ₁ : Fin (q - 1) → ℝ) (v : V) (k : Fin q)
    (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ hcolLocalProb G H (embedReducedParam ((1 - u) • θ₀ + u • θ₁)) σ v k)
      (hcolLocalProb G H (embedReducedParam ((1 - t) • θ₀ + t • θ₁)) σ v k *
        (lineDirExt (fun r ↦ θ₁ r - θ₀ r) k -
          ∑ r : Fin (q - 1), (θ₁ r - θ₀ r) *
            hcolLocalProb G H (embedReducedParam ((1 - t) • θ₀ + t • θ₁)) σ v ⟨r.1, by omega⟩))
      t := by
  let Δ : Fin (q - 1) → ℝ := fun r ↦ θ₁ r - θ₀ r
  let β : ℝ → Fin q → ℝ := fun u ↦ embedReducedParam ((1 - u) • θ₀ + u • θ₁)
  let N : Fin q → ℝ → ℝ := fun s u ↦ Real.exp (β u s) * recolorInd G H σ v s
  let D : ℝ → ℝ := fun u ↦ ∑ s : Fin q, N s u
  have hN : ∀ s : Fin q, HasDerivAt (N s) (lineDirExt Δ s * N s t) t := fun s ↦ by
    convert ((hasDerivAt_embedReducedParam_line θ₀ θ₁ s t).exp).mul_const
      (recolorInd G H σ v s) using 1
    dsimp [N, β]; ring
  have hD : HasDerivAt D (∑ s : Fin q, lineDirExt Δ s * N s t) t :=
    HasDerivAt.fun_sum fun s _ ↦ hN s
  have hD_pos : 0 < D t := hcolLocalDen_pos_of_isHColoring hσ (β t) v
  have hdiv : HasDerivAt (fun u ↦ N k u / D u)
      ((lineDirExt Δ k * N k t * D t - N k t * ∑ s : Fin q, lineDirExt Δ s * N s t) / D t ^ 2) t :=
    (hN k).fun_div hD hD_pos.ne'
  have heq_fn : (fun u ↦ N k u / D u) = fun u ↦ hcolLocalProb G H (β u) σ v k := by
    ext u; rw [hcolLocalProb_def]
  rw [heq_fn] at hdiv
  convert hdiv using 1
  have hsum_prob : (∑ s : Fin q, lineDirExt Δ s * N s t) / D t =
      ∑ r : Fin (q - 1), Δ r * hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩ := by
    rw [Finset.sum_div]
    have hcongr : (∑ s : Fin q, lineDirExt Δ s * N s t / D t) =
        ∑ s : Fin q, lineDirExt Δ s * hcolLocalProb G H (β t) σ v s :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hcolLocalProb_def, mul_div_assoc]
    rw [hcongr, sum_lineDirExt_mul (hq := hq)]
  rw [← hsum_prob, hcolLocalProb_def]
  change (N k t / D t) * (lineDirExt Δ k - (∑ s : Fin q, lineDirExt Δ s * N s t) / D t) =
    (lineDirExt Δ k * N k t * D t - N k t * ∑ s : Fin q, lineDirExt Δ s * N s t) / D t ^ 2
  field_simp [hD_pos.ne']

/-- Directional first derivative of `hcolNPL` along the reduced-parameter line
$u \mapsto \mathrm{embedReducedParam}((1 - u)\theta_0 + u\theta_1)$. -/
theorem hasDerivAt_hcolNPL_line [Fintype V] {hq : 1 ≤ q} {G : SimpleGraph V}
    {H : Digraph (Fin q)} {σ : V → Fin q} (hσ : IsHColoring G H σ)
    (θ₀ θ₁ : Fin (q - 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ hcolNPL G H (embedReducedParam ((1 - u) • θ₀ + u • θ₁)) σ)
      (∑ r : Fin (q - 1), (θ₁ r - θ₀ r) *
        hcolNPLGrad G H (embedReducedParam ((1 - t) • θ₀ + t • θ₁)) σ r) t := by
  classical
  let Δ : Fin (q - 1) → ℝ := fun r ↦ θ₁ r - θ₀ r
  let β : ℝ → Fin q → ℝ := fun u ↦ embedReducedParam ((1 - u) • θ₀ + u • θ₁)
  let D : V → ℝ → ℝ := fun v u ↦ ∑ s : Fin q, Real.exp (β u s) * recolorInd G H σ v s
  have hterm : ∀ v : V, HasDerivAt (fun u : ℝ ↦ Real.log (D v u) - β u (σ v))
      ((∑ r : Fin (q - 1), Δ r * hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩) -
        lineDirExt Δ (σ v)) t := fun v ↦ by
    have hD : HasDerivAt (D v)
        (∑ s : Fin q, lineDirExt Δ s * (Real.exp (β t s) * recolorInd G H σ v s)) t :=
      HasDerivAt.fun_sum fun s _ ↦ by
        convert ((hasDerivAt_embedReducedParam_line θ₀ θ₁ s t).exp).mul_const
          (recolorInd G H σ v s) using 1
        ring
    have hD_pos : 0 < D v t := hcolLocalDen_pos_of_isHColoring hσ (β t) v
    have hlog : HasDerivAt (fun u ↦ Real.log (D v u))
        (∑ r : Fin (q - 1), Δ r * hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩) t := by
      convert hD.log hD_pos.ne' using 1
      rw [Finset.sum_div]
      have hcongr : (∑ s : Fin q,
            lineDirExt Δ s * (Real.exp (β t s) * recolorInd G H σ v s) / D v t) =
          ∑ s : Fin q, lineDirExt Δ s * hcolLocalProb G H (β t) σ v s :=
        Finset.sum_congr rfl fun s _ ↦ by rw [hcolLocalProb_def, mul_div_assoc]
      rw [hcongr, sum_lineDirExt_mul (hq := hq)]
    exact hlog.fun_sub (hasDerivAt_embedReducedParam_line θ₀ θ₁ (σ v) t)
  have hsum := HasDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) ↦ hterm v
  have hfn_eq : (fun u : ℝ ↦ ∑ v : V, (Real.log (D v u) - β u (σ v))) =
      fun u : ℝ ↦ hcolNPL G H (β u) σ := by
    ext u
    rw [hcolNPL_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hself : recolorInd G H σ v (σ v) = 1 := recolorInd_of_canRecolor (canRecolor_self hσ v)
    rw [hcolLocalProb_def, hself, mul_one,
      Real.log_div (Real.exp_pos _).ne' (hcolLocalDen_pos_of_isHColoring hσ (β u) v).ne',
      Real.log_exp]
    dsimp [D]; ring
  rw [hfn_eq] at hsum
  convert hsum using 1
  have hcount_sum : (∑ v : V, lineDirExt Δ (σ v)) =
      ∑ r : Fin (q - 1), Δ r * (colorCount σ ⟨r.1, by omega⟩ : ℝ) := by
    rw [← sum_mul_colorCount σ (lineDirExt Δ), sum_lineDirExt_mul (hq := hq)]
  rw [Finset.sum_sub_distrib, hcount_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hcolNPLGrad_apply, mul_sub]
  rw [Finset.sum_sub_distrib]

/-- Directional derivative of `∑ r, (θ₁ r - θ₀ r) * hcolNPLGrad G H (β u) σ r` along the
reduced-parameter line equals the quadratic form of `hcolNPLHess G H (β t) σ`. -/
theorem hasDerivAt_directional_hcolNPLGrad_line [Fintype V] {hq : 1 ≤ q} {G : SimpleGraph V}
    {H : Digraph (Fin q)} {σ : V → Fin q} (hσ : IsHColoring G H σ)
    (θ₀ θ₁ : Fin (q - 1) → ℝ) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ r : Fin (q - 1), (θ₁ r - θ₀ r) *
        hcolNPLGrad G H (embedReducedParam ((1 - u) • θ₀ + u • θ₁)) σ r)
      (∑ r : Fin (q - 1), ∑ s : Fin (q - 1), (θ₁ r - θ₀ r) *
        hcolNPLHess G H (embedReducedParam ((1 - t) • θ₀ + t • θ₁)) σ r s * (θ₁ s - θ₀ s))
      t := by
  let Δ : Fin (q - 1) → ℝ := fun r ↦ θ₁ r - θ₀ r
  let β : ℝ → Fin q → ℝ := fun u ↦ embedReducedParam ((1 - u) • θ₀ + u • θ₁)
  have hr : ∀ r : Fin (q - 1), HasDerivAt (fun u : ℝ ↦ hcolNPLGrad G H (β u) σ r)
      (∑ v : V, hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩ *
        (Δ r - ∑ s : Fin (q - 1), Δ s * hcolLocalProb G H (β t) σ v ⟨s.1, by omega⟩)) t := by
    intro r
    have hsum := (HasDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) ↦
      hasDerivAt_hcolLocalProb_line (hq := hq) hσ θ₀ θ₁ v ⟨r.1, by omega⟩ t).sub_const
      (colorCount σ ⟨r.1, by omega⟩ : ℝ)
    have hfn : (fun u : ℝ ↦ (∑ v : V, hcolLocalProb G H (β u) σ v ⟨r.1, by omega⟩) -
          (colorCount σ ⟨r.1, by omega⟩ : ℝ)) = fun u : ℝ ↦ hcolNPLGrad G H (β u) σ r :=
      funext fun u ↦ (hcolNPLGrad_apply G H (β u) σ r).symm
    rw [hfn] at hsum
    simpa [lineDirExt, r.2] using hsum
  have htot := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ (hr r).const_mul (Δ r)
  convert htot using 1
  simp_rw [hcolNPLHess_apply]
  have hswap1 : (∑ r : Fin (q - 1), ∑ s : Fin (q - 1),
        (θ₁ r - θ₀ r) * (∑ v : V, hcolSiteHess G H (β t) σ v r s) * (θ₁ s - θ₀ s)) =
      ∑ r : Fin (q - 1), ∑ v : V, ∑ s : Fin (q - 1),
        Δ r * hcolSiteHess G H (β t) σ v r s * Δ s := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [hcolSiteHess_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hdiag : (∑ s : Fin (q - 1),
        Δ r * (if r = s then hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩ else 0) * Δ s) =
      Δ r * hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩ * Δ r := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hrest : (∑ s ∈ Finset.univ.erase r,
        Δ r * (if r = s then hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩ else 0) * Δ s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.mem_erase.mp hs).1),
          mul_zero, zero_mul]
    rw [hrest, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hfact : (∑ s : Fin (q - 1),
        Δ r * (hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩ *
          hcolLocalProb G H (β t) σ v ⟨s.1, by omega⟩) * Δ s) =
      Δ r * (hcolLocalProb G H (β t) σ v ⟨r.1, by omega⟩ *
        ∑ s : Fin (q - 1), Δ s * hcolLocalProb G H (β t) σ v ⟨s.1, by omega⟩) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hdiag, hfact]; ring

/-- First-order convex optimality of `hcolMPLEstimator` on `hcolParamBox q B`: for any valid
$H$-coloring `σ` and any `βStar ∈ hcolParamBox q B`, the directional derivative from `βHat` toward
`βStar` is nonnegative, equivalently `⟨βHat - βStar, hcolNPLGrad G H βHat σ⟩ ≤ 0`. -/
theorem hcolNPLGrad_directional_nonpos_of_mem_paramBox [Fintype V] {q : ℕ} (hq : 1 ≤ q)
    {B : ℝ} (hB : 0 ≤ B) {G : SimpleGraph V} {H : Digraph (Fin q)} {σ : V → Fin q}
    (hσ : IsHColoring G H σ) {βStar : Fin q → ℝ} (hβStar : βStar ∈ hcolParamBox q B) :
    ∑ r : Fin (q - 1),
      (hcolMPLEstimator B G H σ ⟨r.1, by omega⟩ - βStar ⟨r.1, by omega⟩) *
        hcolNPLGrad G H (hcolMPLEstimator B G H σ) σ r ≤ 0 := by
  let βHat : Fin q → ℝ := hcolMPLEstimator B G H σ
  have hβHat : βHat ∈ hcolParamBox q B := hcolMPLEstimator_mem_paramBox hB hσ
  let θHat : Fin (q - 1) → ℝ := fun r ↦ βHat ⟨r.1, by omega⟩
  let θStar : Fin (q - 1) → ℝ := fun r ↦ βStar ⟨r.1, by omega⟩
  let β : ℝ → Fin q → ℝ := fun u ↦ embedReducedParam ((1 - u) • θHat + u • θStar)
  have hβ_eq : ∀ u : ℝ, β u = (1 - u) • βHat + u • βStar := fun u ↦ by
    ext s
    by_cases hs : s.1 < q - 1
    · simp [β, embedReducedParam_def, hs, θHat, θStar, smul_eq_mul]
    · have hs_lt : s.1 < q := s.2
      have hs_eq : s.1 = q - 1 := by omega
      have hseq : s = ⟨q - 1, by omega⟩ := Fin.ext hs_eq
      have hlast : β u ⟨q - 1, by omega⟩ = 0 := by
        simp [β, embedReducedParam_def]
      rw [hseq, hlast, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        (mem_hcolParamBox_iff.mp hβHat).2 hq, (mem_hcolParamBox_iff.mp hβStar).2 hq,
        mul_zero, mul_zero, add_zero]
  have hβ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, β u ∈ hcolParamBox q B := fun u hu ↦ by
    rw [hβ_eq u, mem_hcolParamBox_iff]
    have h0u : 0 ≤ u := hu.1
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    refine ⟨fun i ↦ ?_, fun hq' ↦ ?_⟩
    · have hi1 := (mem_hcolParamBox_iff.mp hβHat).1 i
      have hi2 := (mem_hcolParamBox_iff.mp hβStar).1 i
      simp only [Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hi1.1, hi2.1], by nlinarith [hi1.2, hi2.2]⟩
    · simp [(mem_hcolParamBox_iff.mp hβHat).2 hq', (mem_hcolParamBox_iff.mp hβStar).2 hq']
  have hβ0_res : embedReducedParam θHat = βHat :=
    embedReducedParam_restrict_eq (hq := hq) ((mem_hcolParamBox_iff.mp hβHat).2 hq)
  have hβ0 : β 0 = βHat := by rw [hβ_eq 0]; ext i; simp
  have hd : HasDerivAt (fun u : ℝ ↦ hcolNPL G H (β u) σ)
      (∑ r : Fin (q - 1), (θStar r - θHat r) * hcolNPLGrad G H βHat σ r) 0 := by
    simpa [hβ0_res] using hasDerivAt_hcolNPL_line (hq := hq) hσ θHat θStar 0
  have htend : Tendsto (fun u : ℝ ↦ u⁻¹ * (hcolNPL G H (β u) σ - hcolNPL G H βHat σ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ r : Fin (q - 1), (θStar r - θHat r) * hcolNPLGrad G H βHat σ r)) := by
    simpa [hβ0, smul_eq_mul] using hd.tendsto_slope_zero_right
  have hnonneg : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ u⁻¹ * (hcolNPL G H (β u) σ - hcolNPL G H βHat σ) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
    exact mul_nonneg (inv_nonneg.mpr hu.1.le)
      (sub_nonneg.mpr (hcolNPL_hcolMPLEstimator_le hB hσ (hβ_mem u ⟨hu.1.le, hu.2⟩)))
  have hderiv_nonneg := ge_of_tendsto htend hnonneg
  have hneg : (∑ r : Fin (q - 1), (θHat r - θStar r) * hcolNPLGrad G H βHat σ r) =
      -(∑ r : Fin (q - 1), (θStar r - θHat r) * hcolNPLGrad G H βHat σ r) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  linarith

end CalculusBridges

section FirstDerivSecondMoment

variable {V : Type*} {q : ℕ}

private lemma hcolPMF_toReal_sum_eq_one [Fintype (V → Fin q)]
    (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) [Fintype V] :
    (∑ σ : V → Fin q, (hcolPMF G H hΩ β σ).toReal) = 1 := by
  have hsum_enn : (∑ σ : V → Fin q, hcolPMF G H hΩ β σ) = 1 :=
    (tsum_fintype (hcolPMF G H hΩ β)).symm.trans (hcolPMF G H hΩ β).hasSum_coe_one.tsum_eq
  rw [← ENNReal.toReal_sum fun σ _ ↦ (PMF.apply_lt_top _ σ).ne, hsum_enn, ENNReal.toReal_one]

private lemma hcolPMF_mul_localProb_comm [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) (σ : V → Fin q) (v : V) (t : Fin q) :
    (hcolPMF G H hΩ β σ).toReal * hcolLocalProb G H β σ v t =
      (hcolPMF G H hΩ β (updateCoord σ v t)).toReal *
        hcolLocalProb G H β (updateCoord σ v t) v (σ v) := by
  let τ : V → Fin q := updateCoord σ v t
  have hτ_self : updateCoord τ v (σ v) = σ := by
    dsimp [τ]; rw [updateCoord_idem, updateCoord_self]
  by_cases hσ : IsHColoring G H σ
  · by_cases hτ : IsHColoring G H τ
    · have hp : ∀ x, hcolLocalProb G H β x v =
          fun s ↦ siteCondProb (hcolPMF G H hΩ β) v (updateCoord x v s) :=
        fun x ↦ funext fun s ↦ hcolLocalProb_eq_siteCondProb hΩ β x v s
      rw [hp σ, hp τ]
      dsimp only
      rw [siteCondProb_def, siteCondProb_def, hτ_self]
      have hupd : ∀ x : Fin q, updateCoord τ v x = updateCoord σ v x :=
        fun x ↦ updateCoord_idem σ v t x
      have hsum : (∑ x : Fin q, (hcolPMF G H hΩ β (updateCoord τ v x)).toReal) =
          ∑ x : Fin q, (hcolPMF G H hΩ β (updateCoord σ v x)).toReal :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hupd x]
      rw [hsum]; ring
    · have hnot : ¬ CanRecolor G H σ v t := mt canRecolor_iff.mp hτ
      rw [hcolPMF_apply_of_not_isHColoring hΩ β hτ, ENNReal.toReal_zero, zero_mul,
        hcolLocalProb_def, recolorInd_of_not_canRecolor hnot, mul_zero, zero_div, mul_zero]
  · have hnot : ¬ CanRecolor G H τ v (σ v) := by rw [canRecolor_iff, hτ_self]; exact hσ
    rw [hcolPMF_apply_of_not_isHColoring hΩ β hσ, ENNReal.toReal_zero, zero_mul,
      hcolLocalProb_def, recolorInd_of_not_canRecolor hnot, mul_zero, zero_div, mul_zero]

private lemma canRecolor_updateCoord_iff_of_ne_not_adj {G : SimpleGraph V} {H : Digraph (Fin q)}
    {σ : V → Fin q} (hσ : IsHColoring G H σ) {v u : V} {t s : Fin q}
    (hτ : IsHColoring G H (updateCoord σ v t)) (huv : u ≠ v) (hnadj : ¬ G.Adj v u) :
    CanRecolor G H (updateCoord σ v t) u s ↔ CanRecolor G H σ u s := by
  have h1 : ∀ {σ₁ σ₂ : V → Fin q}, IsHColoring G H σ₂ →
      (∀ w : V, w ≠ v → σ₂ w = σ₁ w) → CanRecolor G H σ₁ u s → CanRecolor G H σ₂ u s := by
    intro σ₁ σ₂ hσ₂ heq hc
    rw [canRecolor_iff, isHColoring_iff] at hc ⊢
    rw [isHColoring_iff] at hσ₂
    intro a b hab
    by_cases hav : a = v
    · subst hav
      have hbu : b ≠ u := fun hbu_eq ↦ hnadj (hbu_eq ▸ hab)
      rw [updateCoord_of_ne huv.symm, updateCoord_of_ne hbu]
      exact hσ₂ hab
    · by_cases hbv : b = v
      · subst hbv
        have hau : a ≠ u := fun hau_eq ↦ hnadj (hau_eq ▸ hab.symm)
        rw [updateCoord_of_ne hau, updateCoord_of_ne huv.symm]
        exact hσ₂ hab
      · have ha : updateCoord σ₂ u s a = updateCoord σ₁ u s a := by
          rcases eq_or_ne a u with rfl | hau
          · simp [updateCoord_same]
          · rw [updateCoord_of_ne hau, updateCoord_of_ne hau, heq a hav]
        have hb : updateCoord σ₂ u s b = updateCoord σ₁ u s b := by
          rcases eq_or_ne b u with rfl | hbu
          · simp [updateCoord_same]
          · rw [updateCoord_of_ne hbu, updateCoord_of_ne hbu, heq b hbv]
        rw [ha, hb]; exact hc hab
  exact ⟨fun hc ↦ h1 hσ (fun w hw ↦ (updateCoord_of_ne hw).symm) hc,
    fun hc ↦ h1 hτ (fun w hw ↦ updateCoord_of_ne hw) hc⟩

private lemma hcolLocalProb_updateCoord_eq_of_not_adj {G : SimpleGraph V} {H : Digraph (Fin q)}
    (β : Fin q → ℝ) {σ : V → Fin q} (hσ : IsHColoring G H σ) {v u : V} {t : Fin q}
    (hτ : IsHColoring G H (updateCoord σ v t)) (hnadj : ¬ G.Adj v u) (r : Fin q) :
    hcolLocalProb G H β (updateCoord σ v t) u r = hcolLocalProb G H β σ u r := by
  have hrecol : ∀ s : Fin q,
      recolorInd G H (updateCoord σ v t) u s = recolorInd G H σ u s := fun s ↦ by
    rcases eq_or_ne u v with rfl | huv
    · have hiff : CanRecolor G H (updateCoord σ u t) u s ↔ CanRecolor G H σ u s := by
        rw [canRecolor_iff, canRecolor_iff, updateCoord_idem]
      by_cases hc : CanRecolor G H σ u s
      · rw [recolorInd_of_canRecolor (hiff.mpr hc), recolorInd_of_canRecolor hc]
      · rw [recolorInd_of_not_canRecolor (mt hiff.mp hc), recolorInd_of_not_canRecolor hc]
    · have hiff := canRecolor_updateCoord_iff_of_ne_not_adj hσ hτ huv hnadj (s := s)
      by_cases hc : CanRecolor G H σ u s
      · rw [recolorInd_of_canRecolor (hiff.mpr hc), recolorInd_of_canRecolor hc]
      · rw [recolorInd_of_not_canRecolor (mt hiff.mp hc), recolorInd_of_not_canRecolor hc]
  simp_rw [hcolLocalProb_def, hrecol]

private lemma abs_colorCount_updateCoord_sub_le_one [Fintype V] (σ : V → Fin q) (v : V)
    (t r : Fin q) : |(colorCount (updateCoord σ v t) r : ℝ) - (colorCount σ r : ℝ)| ≤ 1 := by
  classical
  have hcast : ∀ τ : V → Fin q,
      (colorCount τ r : ℝ) = ∑ u : V, if τ u = r then (1 : ℝ) else 0 := fun τ ↦ by
    rw [colorCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
  rw [hcast, hcast, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hrest : (∑ u ∈ Finset.univ.erase v,
      ((if updateCoord σ v t u = r then (1 : ℝ) else 0) - if σ u = r then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      rw [updateCoord_of_ne (Finset.mem_erase.mp hu).1, sub_self]
  rw [hrest, add_zero, updateCoord_same]
  split_ifs <;> norm_num

private lemma abs_hcolNPLGrad_updateCoord_sub_le [Fintype V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ d) {H : Digraph (Fin q)}
    (β : Fin q → ℝ) {σ : V → Fin q} (hσ : IsHColoring G H σ) {v : V} {t : Fin q}
    (hτ : IsHColoring G H (updateCoord σ v t)) (r : Fin (q - 1)) :
    |hcolNPLGrad G H β (updateCoord σ v t) r - hcolNPLGrad G H β σ r| ≤ (d : ℝ) + 1 := by
  classical
  let r' : Fin q := ⟨r.1, by omega⟩
  let τ : V → Fin q := updateCoord σ v t
  rw [hcolNPLGrad_apply, hcolNPLGrad_apply,
    show (∑ u : V, hcolLocalProb G H β τ u r') - (colorCount τ r' : ℝ) -
        ((∑ u : V, hcolLocalProb G H β σ u r') - (colorCount σ r' : ℝ)) =
      ((∑ u : V, hcolLocalProb G H β τ u r') - ∑ u : V, hcolLocalProb G H β σ u r') -
        ((colorCount τ r' : ℝ) - (colorCount σ r' : ℝ)) by ring,
    ← Finset.sum_sub_distrib]
  have hsum_eq : (∑ u : V, (hcolLocalProb G H β τ u r' - hcolLocalProb G H β σ u r')) =
      ∑ u ∈ G.neighborFinset v, (hcolLocalProb G H β τ u r' - hcolLocalProb G H β σ u r') := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    rw [hcolLocalProb_updateCoord_eq_of_not_adj β hσ hτ
      (fun hadj ↦ hu ((G.mem_neighborFinset v u).mpr hadj)) r', sub_self]
  have hnhd_bound :
      |∑ u ∈ G.neighborFinset v, (hcolLocalProb G H β τ u r' - hcolLocalProb G H β σ u r')| ≤
        (d : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ u ∈ G.neighborFinset v,
        |hcolLocalProb G H β τ u r' - hcolLocalProb G H β σ u r'| ≤ 1 := fun u _ ↦
      abs_sub_le_iff.mpr
        ⟨by linarith [hcolLocalProb_le_one G H β τ u r', hcolLocalProb_nonneg G H β σ u r'],
         by linarith [hcolLocalProb_nonneg G H β τ u r', hcolLocalProb_le_one G H β σ u r']⟩
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
    exact_mod_cast (G.degree_le_maxDegree v).trans hdeg
  calc |∑ u : V, (hcolLocalProb G H β τ u r' - hcolLocalProb G H β σ u r') -
          ((colorCount τ r' : ℝ) - (colorCount σ r' : ℝ))|
      ≤ |∑ u : V, (hcolLocalProb G H β τ u r' - hcolLocalProb G H β σ u r')| +
          |(colorCount τ r' : ℝ) - (colorCount σ r' : ℝ)| := abs_sub _ _
    _ ≤ (d : ℝ) + 1 := by
        rw [hsum_eq]; linarith [abs_colorCount_updateCoord_sub_le_one σ v t r']

private lemma sum_prod_updateCoord_eq [Fintype V] [DecidableEq V] (v : V)
    (F : (V → Fin q) × (V → Fin q) → ℝ) :
    (∑ σ : V → Fin q, ∑ t : Fin q, F (σ, updateCoord σ v t)) =
      ∑ σ : V → Fin q, ∑ t : Fin q, F (updateCoord σ v t, σ) := by
  let e : (V → Fin q) × Fin q ≃ (V → Fin q) × Fin q :=
    { toFun := fun x ↦ (updateCoord x.1 v x.2, x.1 v)
      invFun := fun x ↦ (updateCoord x.1 v x.2, x.1 v)
      left_inv := fun ⟨σ, t⟩ ↦ Prod.ext (by dsimp only; rw [updateCoord_idem, updateCoord_self])
        (by dsimp only; rw [updateCoord_same])
      right_inv := fun ⟨σ, t⟩ ↦ Prod.ext (by dsimp only; rw [updateCoord_idem, updateCoord_self])
        (by dsimp only; rw [updateCoord_same]) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨σ, t⟩ _ ↦ ?_
  dsimp [e]
  rw [show updateCoord (updateCoord σ v t) v (σ v) = σ by rw [updateCoord_idem, updateCoord_self]]

private lemma sum_hcolPMF_mul_grad_sq_le [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ d) {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) (r : Fin (q - 1)) :
    (∑ σ : V → Fin q, (hcolPMF G H hΩ β σ).toReal * (hcolNPLGrad G H β σ r) ^ 2) ≤
      (((d : ℝ) + 1) / 2) * (Fintype.card V : ℝ) := by
  let r' : Fin q := ⟨r.1, by omega⟩
  let p : (V → Fin q) → ℝ := fun σ ↦ (hcolPMF G H hΩ β σ).toReal
  let g : (V → Fin q) → ℝ := fun σ ↦ hcolNPLGrad G H β σ r
  let c : (V → Fin q) → ℝ := fun σ ↦ (colorCount σ r' : ℝ)
  have hcast : ∀ σ : V → Fin q, c σ = ∑ v : V, if σ v = r' then (1 : ℝ) else 0 := fun σ ↦ by
    dsimp [c]
    rw [colorCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  have hstep_sum : ∀ σ : V → Fin q, IsHColoring G H σ →
      (∑ v : V, ∑ t : Fin q,
        hcolLocalProb G H β σ v t * (c σ - c (updateCoord σ v t))) = -g σ := fun σ hσ ↦ by
    have hinner : ∀ v : V, (∑ t : Fin q,
        hcolLocalProb G H β σ v t * (c σ - c (updateCoord σ v t))) =
        (if σ v = r' then (1 : ℝ) else 0) - hcolLocalProb G H β σ v r' := fun v ↦ by
      have hdiff : ∀ t : Fin q, c σ - c (updateCoord σ v t) =
          (if σ v = r' then (1 : ℝ) else 0) - (if t = r' then (1 : ℝ) else 0) := fun t ↦ by
        rw [hcast σ, hcast (updateCoord σ v t), ← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        have hrest : (∑ u ∈ Finset.univ.erase v,
            ((if σ u = r' then (1 : ℝ) else 0) -
              if updateCoord σ v t u = r' then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            rw [updateCoord_of_ne (Finset.mem_erase.mp hu).1, sub_self]
        rw [hrest, add_zero, updateCoord_same]
      simp_rw [hdiff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_hcolLocalProb_eq_one hσ β v, one_mul]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r')]
      have hzero : (∑ t ∈ Finset.univ.erase r',
          hcolLocalProb G H β σ v t * if t = r' then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1]
      rw [hzero, add_zero]; simp
    simp_rw [hinner, Finset.sum_sub_distrib, ← hcast σ]
    dsimp [g]; rw [hcolNPLGrad_apply]; ring
  have hlhs_eq : (∑ σ : V → Fin q, p σ * (g σ) ^ 2) =
      -∑ v : V, ∑ σ : V → Fin q, ∑ t : Fin q,
        p σ * hcolLocalProb G H β σ v t * g σ * (c σ - c (updateCoord σ v t)) := by
    have hper : ∀ σ : V → Fin q, p σ * (g σ) ^ 2 =
        -∑ v : V, ∑ t : Fin q,
          p σ * hcolLocalProb G H β σ v t * g σ * (c σ - c (updateCoord σ v t)) := fun σ ↦ by
      by_cases hσ : IsHColoring G H σ
      · calc p σ * (g σ) ^ 2 = -(p σ * g σ * (-g σ)) := by ring
          _ = -(p σ * g σ * ∑ v : V, ∑ t : Fin q,
                hcolLocalProb G H β σ v t * (c σ - c (updateCoord σ v t))) := by
              rw [hstep_sum σ hσ]
          _ = -∑ v : V, ∑ t : Fin q,
                p σ * hcolLocalProb G H β σ v t * g σ * (c σ - c (updateCoord σ v t)) := by
              congr 1; simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · have hp0 : p σ = 0 := by
          dsimp [p]; rw [hcolPMF_apply_of_not_isHColoring hΩ β hσ, ENNReal.toReal_zero]
        simp [hp0]
    simp_rw [hper, Finset.sum_neg_distrib]
    exact congrArg Neg.neg Finset.sum_comm
  have hrev_v : ∀ v : V,
      (∑ σ : V → Fin q, ∑ t : Fin q,
        p σ * hcolLocalProb G H β σ v t * g σ * (c σ - c (updateCoord σ v t))) =
      -∑ σ : V → Fin q, ∑ t : Fin q,
        p σ * hcolLocalProb G H β σ v t * g (updateCoord σ v t) *
          (c σ - c (updateCoord σ v t)) := fun v ↦ by
    have hswap := sum_prod_updateCoord_eq v (q := q)
      (fun xy ↦ p xy.1 * hcolLocalProb G H β xy.1 v (xy.2 v) * g xy.1 * (c xy.1 - c xy.2))
    simp_rw [updateCoord_same] at hswap
    rw [hswap, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hcolPMF_mul_localProb_comm G H hΩ β σ v t]; ring
  have hrhs_eq : (∑ σ : V → Fin q, p σ * (g σ) ^ 2) =
      ∑ v : V, ∑ σ : V → Fin q, ∑ t : Fin q,
        p σ * hcolLocalProb G H β σ v t * g (updateCoord σ v t) *
          (c σ - c (updateCoord σ v t)) := by
    rw [hlhs_eq]; simp_rw [hrev_v, Finset.sum_neg_distrib, neg_neg]
  have htwo_eq : 2 * (∑ σ : V → Fin q, p σ * (g σ) ^ 2) =
      ∑ v : V, ∑ σ : V → Fin q, ∑ t : Fin q,
        p σ * hcolLocalProb G H β σ v t * (g (updateCoord σ v t) - g σ) *
          (c σ - c (updateCoord σ v t)) := by
    have hsub : 2 * (∑ σ : V → Fin q, p σ * (g σ) ^ 2) =
        (∑ v : V, ∑ σ : V → Fin q, ∑ t : Fin q,
          p σ * hcolLocalProb G H β σ v t * g (updateCoord σ v t) *
            (c σ - c (updateCoord σ v t))) -
        (∑ v : V, ∑ σ : V → Fin q, ∑ t : Fin q,
          p σ * hcolLocalProb G H β σ v t * g σ * (c σ - c (updateCoord σ v t))) := by
      linarith [hlhs_eq, hrhs_eq]
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hterm_le : ∀ (v : V) (σ : V → Fin q) (t : Fin q),
      p σ * hcolLocalProb G H β σ v t * (g (updateCoord σ v t) - g σ) *
        (c σ - c (updateCoord σ v t)) ≤
        p σ * hcolLocalProb G H β σ v t * ((d : ℝ) + 1) := fun v σ t ↦ by
    have hp_nn : 0 ≤ p σ := ENNReal.toReal_nonneg
    have hθ_nn : 0 ≤ hcolLocalProb G H β σ v t := hcolLocalProb_nonneg G H β σ v t
    have hw_nn : 0 ≤ p σ * hcolLocalProb G H β σ v t := mul_nonneg hp_nn hθ_nn
    by_cases hw0 : p σ * hcolLocalProb G H β σ v t = 0
    · simp [hw0]
    · have hp_pos : 0 < p σ := lt_of_le_of_ne hp_nn fun h ↦ hw0 (by simp [← h])
      have hθ_pos : 0 < hcolLocalProb G H β σ v t :=
        lt_of_le_of_ne hθ_nn fun h ↦ hw0 (by simp [← h])
      have hσ : IsHColoring G H σ := by
        by_contra hnot
        have hp0 : p σ = 0 := by
          dsimp [p]; rw [hcolPMF_apply_of_not_isHColoring hΩ β hnot, ENNReal.toReal_zero]
        linarith
      have hτ : IsHColoring G H (updateCoord σ v t) := by
        by_contra hnot
        have hnot' : ¬ CanRecolor G H σ v t := mt canRecolor_iff.mp hnot
        have hθ0 : hcolLocalProb G H β σ v t = 0 := by
          rw [hcolLocalProb_def, recolorInd_of_not_canRecolor hnot', mul_zero, zero_div]
        linarith
      have hprod_le : (g (updateCoord σ v t) - g σ) * (c σ - c (updateCoord σ v t)) ≤
          (d : ℝ) + 1 :=
        (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
          (mul_le_mul (abs_hcolNPLGrad_updateCoord_sub_le hdeg β hσ hτ r)
            (by simpa [abs_sub_comm] using abs_colorCount_updateCoord_sub_le_one σ v t r')
            (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      rw [mul_assoc (p σ * hcolLocalProb G H β σ v t)]
      exact mul_le_mul_of_nonneg_left hprod_le hw_nn
  have hsum_w : (∑ v : V, ∑ σ : V → Fin q, ∑ t : Fin q,
      p σ * hcolLocalProb G H β σ v t * ((d : ℝ) + 1)) =
      ((d : ℝ) + 1) * (Fintype.card V : ℝ) := by
    have hinner_σ : ∀ (v : V) (σ : V → Fin q),
        (∑ t : Fin q, p σ * hcolLocalProb G H β σ v t * ((d : ℝ) + 1)) =
          p σ * ((d : ℝ) + 1) := fun v σ ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      by_cases hσ : IsHColoring G H σ
      · rw [sum_hcolLocalProb_eq_one hσ β v, mul_one]
      · have hp0 : p σ = 0 := by
          dsimp [p]; rw [hcolPMF_apply_of_not_isHColoring hΩ β hσ, ENNReal.toReal_zero]
        rw [hp0, zero_mul, zero_mul]
    have hsum_p : (∑ σ : V → Fin q, p σ) = 1 := by
      simpa [p] using hcolPMF_toReal_sum_eq_one G H hΩ β
    simp_rw [hinner_σ, ← Finset.sum_mul]
    have hconst : (∑ _ : V, ∑ σ : V → Fin q, p σ) = (Fintype.card V : ℝ) := by
      simp [hsum_p]
    rw [hconst]; ring
  have hle2 : 2 * (∑ σ : V → Fin q, p σ * (g σ) ^ 2) ≤ ((d : ℝ) + 1) * (Fintype.card V : ℝ) := by
    rw [htwo_eq, ← hsum_w]
    exact Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun σ _ ↦
      Finset.sum_le_sum fun t _ ↦ hterm_le v σ t
  linarith

/-- Direct second-moment bound on the $H$-coloring NPL gradient via single-site Glauber
exchangeable pairs (Bhattacharya–Ramanan 2021, Lemma 5.1) under standard Lean axioms. -/
theorem hcolNPLGrad_l2_sq_expectation_le [Fintype V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ d) {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) :
    ∫ σ, ‖WithLp.toLp 2 (hcolNPLGrad G H β σ)‖ ^ 2 ∂(hcolMeasure G H hΩ β) ≤
      (((q - 1 : ℕ) * ((d : ℝ) + 1)) / 2) * (Fintype.card V : ℝ) := by
  classical
  let _instCountV : Countable V := Finite.to_countable
  have hreal_eq : ∀ σ : V → Fin q,
      (hcolMeasure G H hΩ β).real {σ} = (hcolPMF G H hΩ β σ).toReal := fun σ ↦ by
    rw [hcolMeasure_def, measureReal_def,
      PMF.toMeasure_apply_singleton (hcolPMF G H hΩ β) σ (MeasurableSet.singleton σ)]
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  have hsum_eq : (∑ σ : V → Fin q,
        (hcolMeasure G H hΩ β).real {σ} • ‖WithLp.toLp 2 (hcolNPLGrad G H β σ)‖ ^ 2) =
      ∑ σ : V → Fin q, (hcolPMF G H hΩ β σ).toReal *
        ∑ r : Fin (q - 1), (hcolNPLGrad G H β σ r) ^ 2 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_eq_mul, hreal_eq, EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun r _ ↦ sum_hcolPMF_mul_grad_sq_le hdeg hΩ β r).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FirstDerivSecondMoment

section HessianCurvature

variable {V : Type*} {q : ℕ}

private lemma hcolSiteHess_quadForm_eq (G : SimpleGraph V) (H : Digraph (Fin q))
    (β : Fin q → ℝ) (σ : V → Fin q) (v : V) (x : Fin (q - 1) → ℝ) :
    (∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolSiteHess G H β σ v r s * x s) =
      (∑ r : Fin (q - 1), hcolLocalProb G H β σ v ⟨r.1, by omega⟩ * (x r) ^ 2) -
        (∑ r : Fin (q - 1), hcolLocalProb G H β σ v ⟨r.1, by omega⟩ * x r) ^ 2 := by
  simp_rw [hcolSiteHess_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Finset.sum_ite_eq, Finset.mem_univ]; ring
  · simp_rw [show ∀ r s : Fin (q - 1),
        x r * (hcolLocalProb G H β σ v ⟨r.1, by omega⟩ *
          hcolLocalProb G H β σ v ⟨s.1, by omega⟩) * x s =
        (hcolLocalProb G H β σ v ⟨r.1, by omega⟩ * x r) *
          (hcolLocalProb G H β σ v ⟨s.1, by omega⟩ * x s) by intro r s; ring]
    rw [← Finset.sum_mul_sum, sq]

private lemma sum_mul_sq_le_sum_mul_sum_sq {ι : Type*} (s : Finset ι) {θ x : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) :
    (∑ i ∈ s, θ i * x i) ^ 2 ≤ (∑ i ∈ s, θ i) * ∑ i ∈ s, θ i * (x i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (θ i))
    (fun i ↦ Real.sqrt (θ i) * x i)
  have h1 : (∑ i ∈ s, Real.sqrt (θ i) * (Real.sqrt (θ i) * x i)) = ∑ i ∈ s, θ i * x i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hθ i)]
  have h2 : (∑ i ∈ s, (Real.sqrt (θ i)) ^ 2) = ∑ i ∈ s, θ i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hθ i)
  have h3 : (∑ i ∈ s, (Real.sqrt (θ i) * x i) ^ 2) = ∑ i ∈ s, θ i * (x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hθ i)]
  rwa [h1, h2, h3] at hcs

/-- Positive semidefiniteness of every single-site covariance block `hcolSiteHess G H β σ v`. -/
theorem hcolSiteHess_quadForm_nonneg (G : SimpleGraph V) (H : Digraph (Fin q))
    (β : Fin q → ℝ) (σ : V → Fin q) (v : V) (x : Fin (q - 1) → ℝ) :
    0 ≤ ∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolSiteHess G H β σ v r s * x s := by
  rw [hcolSiteHess_quadForm_eq]
  let θ : Fin (q - 1) → ℝ := fun r ↦ hcolLocalProb G H β σ v ⟨r.1, by omega⟩
  have hθ_nn : ∀ r : Fin (q - 1), 0 ≤ θ r := fun r ↦ hcolLocalProb_nonneg G H β σ v _
  have hcs := sum_mul_sq_le_sum_mul_sum_sq Finset.univ hθ_nn (x := x)
  have hsum_le_one : (∑ r : Fin (q - 1), θ r) ≤ 1 := by
    by_cases hq : 1 ≤ q
    · have hsum_q : (∑ s : Fin q, hcolLocalProb G H β σ v s) ≤ 1 := by
        simp_rw [hcolLocalProb_def, ← Finset.sum_div]
        by_cases hden : (∑ s : Fin q, Real.exp (β s) * recolorInd G H σ v s) = 0
        · simp [hden]
        · rw [div_self hden]
      have hsub := sum_fin_q_eq_add_last (hq := hq) (fun s ↦ hcolLocalProb G H β σ v s)
      have hlast_nn := hcolLocalProb_nonneg G H β σ v ⟨q - 1, by omega⟩
      change (∑ r : Fin (q - 1), θ r) ≤ 1; linarith
    · have hq0 : q = 0 := by omega
      subst hq0; simp
  have hquad_nn : 0 ≤ ∑ r : Fin (q - 1), θ r * (x r) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hθ_nn r) (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hsum_le_one hquad_nn]

/-- Directional eigenvalue lower bound (`\label{l:eigenvalue}`): whenever color `q - 1` is
available at `v` in `σ`, the quadratic form of `hcolSiteHess G H β σ v` retains at least the
square of the minimum Boltzmann weight ratio on every available color `r ∈ [q - 1]`. -/
theorem hcolSiteHess_quadForm_ge_of_canRecolor_last {hq : 2 ≤ q} {G : SimpleGraph V}
    {H : Digraph (Fin q)} {σ : V → Fin q} (hσ : IsHColoring G H σ) {v : V}
    (hvq : CanRecolor G H σ v ⟨q - 1, by omega⟩) (β : Fin q → ℝ) (x : Fin (q - 1) → ℝ) :
    ((Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun s : Fin q ↦ Real.exp (β s)) /
        ∑ s : Fin q, Real.exp (β s)) ^ 2 *
        (∑ r : Fin (q - 1), recolorInd G H σ v ⟨r.1, by omega⟩ * (x r) ^ 2) ≤
      ∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolSiteHess G H β σ v r s * x s := by
  have hq1 : 1 ≤ q := by omega
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne fun s : Fin q ↦ Real.exp (β s)
  let Z0 : ℝ := ∑ s : Fin q, Real.exp (β s)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun s _ ↦ Real.exp_pos (β s)
  have hZ0_pos : 0 < Z0 := Finset.sum_pos (fun s _ ↦ Real.exp_pos (β s)) hne
  let c : ℝ := m / Z0
  have hc_pos : 0 < c := div_pos hm_pos hZ0_pos
  have hden_le : (∑ s : Fin q, Real.exp (β s) * recolorInd G H σ v s) ≤ Z0 :=
    Finset.sum_le_sum fun s _ ↦ mul_le_of_le_one_right (Real.exp_pos _).le
      (recolorInd_le_one G H σ v s)
  have hden_pos : 0 < ∑ s : Fin q, Real.exp (β s) * recolorInd G H σ v s :=
    hcolLocalDen_pos_of_isHColoring hσ β v
  have hc_le_prob : ∀ s : Fin q, CanRecolor G H σ v s → c ≤ hcolLocalProb G H β σ v s := by
    intro s hs
    rw [hcolLocalProb_def, recolorInd_of_canRecolor hs, mul_one]
    exact (div_le_div_iff₀ hZ0_pos hden_pos).mpr
      (mul_le_mul (Finset.inf'_le _ (Finset.mem_univ s)) hden_le hden_pos.le (Real.exp_pos _).le)
  let θ : Fin (q - 1) → ℝ := fun r ↦ hcolLocalProb G H β σ v ⟨r.1, by omega⟩
  have hθ_nn : ∀ r : Fin (q - 1), 0 ≤ θ r := fun r ↦ hcolLocalProb_nonneg G H β σ v _
  have hcs := sum_mul_sq_le_sum_mul_sum_sq Finset.univ hθ_nn (x := x)
  have hsum_split := sum_fin_q_eq_add_last (hq := hq1) (fun s ↦ hcolLocalProb G H β σ v s)
  rw [sum_hcolLocalProb_eq_one hσ β v] at hsum_split
  have hone_sub : 1 - ∑ r : Fin (q - 1), θ r = hcolLocalProb G H β σ v ⟨q - 1, by omega⟩ := by
    change 1 - ∑ r : Fin (q - 1), hcolLocalProb G H β σ v ⟨r.1, by omega⟩ = _; linarith
  have hquad_nn : 0 ≤ ∑ r : Fin (q - 1), θ r * (x r) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hθ_nn r) (sq_nonneg _)
  have hstep1 : c * (∑ r : Fin (q - 1), θ r * (x r) ^ 2) ≤
      ∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolSiteHess G H β σ v r s * x s := by
    rw [hcolSiteHess_quadForm_eq]
    have hq_ge : c ≤ 1 - ∑ r : Fin (q - 1), θ r := hone_sub ▸ hc_le_prob ⟨q - 1, by omega⟩ hvq
    calc c * (∑ r : Fin (q - 1), θ r * (x r) ^ 2)
        ≤ (1 - ∑ r : Fin (q - 1), θ r) * (∑ r : Fin (q - 1), θ r * (x r) ^ 2) :=
          mul_le_mul_of_nonneg_right hq_ge hquad_nn
      _ = (∑ r : Fin (q - 1), θ r * (x r) ^ 2) -
            (∑ r : Fin (q - 1), θ r) * (∑ r : Fin (q - 1), θ r * (x r) ^ 2) := by ring
      _ ≤ (∑ r : Fin (q - 1), θ r * (x r) ^ 2) - (∑ r : Fin (q - 1), θ r * x r) ^ 2 :=
          sub_le_sub_left hcs _
  have hstep2 : c * (∑ r : Fin (q - 1), recolorInd G H σ v ⟨r.1, by omega⟩ * (x r) ^ 2) ≤
      ∑ r : Fin (q - 1), θ r * (x r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hr : CanRecolor G H σ v ⟨r.1, by omega⟩
    · rw [recolorInd_of_canRecolor hr, one_mul]
      exact mul_le_mul_of_nonneg_right (hc_le_prob ⟨r.1, by omega⟩ hr) (sq_nonneg _)
    · rw [recolorInd_of_not_canRecolor hr, zero_mul, mul_zero]
      exact mul_nonneg (hθ_nn r) (sq_nonneg _)
  calc c ^ 2 * (∑ r : Fin (q - 1), recolorInd G H σ v ⟨r.1, by omega⟩ * (x r) ^ 2)
      = c * (c * (∑ r : Fin (q - 1), recolorInd G H σ v ⟨r.1, by omega⟩ * (x r) ^ 2)) := by ring
    _ ≤ c * (∑ r : Fin (q - 1), θ r * (x r) ^ 2) := mul_le_mul_of_nonneg_left hstep2 hc_pos.le
    _ ≤ ∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolSiteHess G H β σ v r s * x s := hstep1

/-- Strong convexity of `hcolNPLHess` (`\label{l:strong_conv}`): if every color `r ∈ [q - 1]` has
at least `δ * |V|` 2-rainbow vertices with color `q - 1`, then `hcolNPLHess G H β σ` is bounded
below in Loewner order by `δ * |V| * c(β)^2 * I_{q - 1}`. -/
theorem hcolNPLHess_quadForm_ge_of_twoRainbow [Fintype V] {hq : 2 ≤ q} {G : SimpleGraph V}
    {H : Digraph (Fin q)} {σ : V → Fin q} (hσ : IsHColoring G H σ) {δ : ℝ}
    (h2R : ∀ r : Fin (q - 1),
      δ * (Fintype.card V : ℝ) ≤
        (twoRainbowCount G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ))
    (β : Fin q → ℝ) (x : Fin (q - 1) → ℝ) :
    δ * (Fintype.card V : ℝ) *
        ((Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun s : Fin q ↦ Real.exp (β s)) /
          ∑ s : Fin q, Real.exp (β s)) ^ 2 *
        (∑ r : Fin (q - 1), (x r) ^ 2) ≤
      ∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolNPLHess G H β σ r s * x s := by
  let q0 : Fin q := ⟨q - 1, by omega⟩
  let c : ℝ :=
    (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun s : Fin q ↦ Real.exp (β s)) /
      ∑ s : Fin q, Real.exp (β s)
  have hsum_eq : (∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolNPLHess G H β σ r s * x s) =
      ∑ v : V, ∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolSiteHess G H β σ v r s * x s := by
    simp_rw [hcolNPLHess_apply, Finset.mul_sum, Finset.sum_mul]
    calc (∑ r : Fin (q - 1), ∑ s : Fin (q - 1), ∑ v : V, x r * hcolSiteHess G H β σ v r s * x s)
        = ∑ r : Fin (q - 1), ∑ v : V, ∑ s : Fin (q - 1),
            x r * hcolSiteHess G H β σ v r s * x s :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ v : V, ∑ r : Fin (q - 1), ∑ s : Fin (q - 1),
            x r * hcolSiteHess G H β σ v r s * x s := Finset.sum_comm
  have hsite_ge : ∀ v : V,
      c ^ 2 * (∑ r : Fin (q - 1),
          recolorInd G H σ v ⟨r.1, by omega⟩ * recolorInd G H σ v q0 * (x r) ^ 2) ≤
        ∑ r : Fin (q - 1), ∑ s : Fin (q - 1), x r * hcolSiteHess G H β σ v r s * x s := by
    intro v
    by_cases hvq : CanRecolor G H σ v q0
    · have hrecq : recolorInd G H σ v q0 = 1 := recolorInd_of_canRecolor hvq
      have hfactor : (∑ r : Fin (q - 1),
            recolorInd G H σ v ⟨r.1, by omega⟩ * recolorInd G H σ v q0 * (x r) ^ 2) =
          ∑ r : Fin (q - 1), recolorInd G H σ v ⟨r.1, by omega⟩ * (x r) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hrecq, mul_one]
      rw [hfactor]
      exact hcolSiteHess_quadForm_ge_of_canRecolor_last (hq := hq) hσ hvq β x
    · have hrecq : recolorInd G H σ v q0 = 0 := recolorInd_of_not_canRecolor hvq
      simp only [hrecq, mul_zero, zero_mul, Finset.sum_const_zero]
      exact hcolSiteHess_quadForm_nonneg G H β σ v x
  rw [hsum_eq]
  have htot := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hsite_ge v
  have hswap : (∑ v : V, c ^ 2 * (∑ r : Fin (q - 1),
        recolorInd G H σ v ⟨r.1, by omega⟩ * recolorInd G H σ v q0 * (x r) ^ 2)) =
      c ^ 2 * ∑ r : Fin (q - 1),
        (twoRainbowCount G H σ ⟨r.1, by omega⟩ q0 : ℝ) * (x r) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_mul, twoRainbowCount_cast_eq_sum]
  rw [hswap] at htot
  have hlow := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_right (h2R r) (sq_nonneg (x r))
  have hfin : δ * (Fintype.card V : ℝ) * c ^ 2 * (∑ r : Fin (q - 1), (x r) ^ 2) =
      c ^ 2 * (∑ r : Fin (q - 1), δ * (Fintype.card V : ℝ) * (x r) ^ 2) := by
    rw [← Finset.mul_sum]; ring
  rw [hfin]
  exact (mul_le_mul_of_nonneg_left hlow (sq_nonneg c)).trans htot

end HessianCurvature

section MainPositiveTheorem

private lemma hcolLocalProb_exp_ratio_ge {q : ℕ} (hq : 1 ≤ q) {B : ℝ}
    {β : Fin q → ℝ} (hβ : ∀ i : Fin q, β i ∈ Set.Icc (-B) B) :
    Real.exp (-B) / ((q : ℝ) * Real.exp B) ≤
      (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun s : Fin q ↦ Real.exp (β s)) /
        ∑ s : Fin q, Real.exp (β s) := by
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hm_ge : Real.exp (-B) ≤ Finset.univ.inf' hne fun s : Fin q ↦ Real.exp (β s) :=
    Finset.le_inf' hne _ fun s _ ↦ Real.exp_le_exp.mpr (hβ s).1
  have hZ_le : (∑ s : Fin q, Real.exp (β s)) ≤ (q : ℝ) * Real.exp B := by
    refine (Finset.sum_le_sum fun s _ ↦ Real.exp_le_exp.mpr (hβ s).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hZ_pos : 0 < ∑ s : Fin q, Real.exp (β s) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
  have hqB_pos : 0 < (q : ℝ) * Real.exp B :=
    mul_pos (by exact_mod_cast (by omega : 0 < q)) (Real.exp_pos B)
  exact (div_le_div_iff₀ hqB_pos hZ_pos).mpr
    (mul_le_mul hm_ge hZ_le hZ_pos.le ((Real.exp_pos _).le.trans hm_ge))

private lemma norm_toLp_sub_sq_eq_sum_reduced {q : ℕ} (hq : 1 ≤ q) {B : ℝ}
    {β₁ β₂ : Fin q → ℝ} (h₁ : β₁ ∈ hcolParamBox q B) (h₂ : β₂ ∈ hcolParamBox q B) :
    ‖WithLp.toLp 2 (β₁ - β₂)‖ ^ 2 =
      ∑ r : Fin (q - 1), (β₁ ⟨r.1, by omega⟩ - β₂ ⟨r.1, by omega⟩) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : (∑ s : Fin q, (WithLp.toLp 2 (β₁ - β₂) s) ^ 2) =
      ∑ s : Fin q, (β₁ s - β₂ s) ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ by rw [PiLp.toLp_apply, Pi.sub_apply]
  rw [hterm, sum_fin_q_eq_add_last (hq := hq) (fun s ↦ (β₁ s - β₂ s) ^ 2),
    (mem_hcolParamBox_iff.mp h₁).2 hq, (mem_hcolParamBox_iff.mp h₂).2 hq,
    sub_self, zero_pow two_ne_zero, add_zero]

private lemma norm_toLp_sub_le_of_paramBox {q : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {β₁ β₂ : Fin q → ℝ} (h₁ : β₁ ∈ hcolParamBox q B) (h₂ : β₂ ∈ hcolParamBox q B) :
    ‖WithLp.toLp 2 (β₁ - β₂)‖ ≤ 2 * B * Real.sqrt (q : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  have hsq : (∑ i : Fin q, ‖(WithLp.toLp 2 (β₁ - β₂)) i‖ ^ 2) ≤
      (2 * B * Real.sqrt (q : ℝ)) ^ 2 := by
    have hterm : ∀ i : Fin q, ‖(WithLp.toLp 2 (β₁ - β₂)) i‖ ^ 2 ≤ (2 * B) ^ 2 := fun i ↦ by
      rw [PiLp.toLp_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      have hi1 := (mem_hcolParamBox_iff.mp h₁).1 i
      have hi2 := (mem_hcolParamBox_iff.mp h₂).1 i
      have habs : |β₁ i - β₂ i| ≤ 2 * B :=
        abs_sub_le_iff.mpr ⟨by linarith [hi1.2, hi2.1], by linarith [hi1.1, hi2.2]⟩
      rw [← sq_abs (β₁ i - β₂ i)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma deterministic_mpl_error_bound {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {B δ T : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hT : 0 ≤ T)
    {G : SimpleGraph (Fin n)} {H : Digraph (Fin q)} {σ : Fin n → Fin q}
    (hσ : IsHColoring G H σ) {βStar : Fin q → ℝ} (hβStar : βStar ∈ hcolParamBox q B)
    (hgrad : ‖WithLp.toLp 2 (hcolNPLGrad G H βStar σ)‖ ^ 2 ≤ T)
    (h2R : ∀ r : Fin (q - 1),
      δ * (n : ℝ) ≤ (twoRainbowCount G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ)) :
    ‖WithLp.toLp 2 (hcolMPLEstimator B G H σ - βStar)‖ ≤
      Real.sqrt T / (δ * (n : ℝ) * (Real.exp (-B) / ((q : ℝ) * Real.exp B)) ^ 2) := by
  have hq1 : 1 ≤ q := by omega
  let βHat : Fin q → ℝ := hcolMPLEstimator B G H σ
  have hβHat : βHat ∈ hcolParamBox q B := hcolMPLEstimator_mem_paramBox hB.le hσ
  let θStar : Fin (q - 1) → ℝ := fun r ↦ βStar ⟨r.1, by omega⟩
  let θHat : Fin (q - 1) → ℝ := fun r ↦ βHat ⟨r.1, by omega⟩
  let Δ : Fin (q - 1) → ℝ := fun r ↦ θHat r - θStar r
  let β : ℝ → Fin q → ℝ := fun t ↦ embedReducedParam ((1 - t) • θStar + t • θHat)
  let h : ℝ → ℝ := fun t ↦ ∑ r : Fin (q - 1), Δ r * hcolNPLGrad G H (β t) σ r
  let h' : ℝ → ℝ := fun t ↦
    ∑ r : Fin (q - 1), ∑ s : Fin (q - 1), Δ r * hcolNPLHess G H (β t) σ r s * Δ s
  let cB : ℝ := Real.exp (-B) / ((q : ℝ) * Real.exp B)
  have hcB_pos : 0 < cB := div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.exp_pos _))
  have hβ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i : Fin q, β t i ∈ Set.Icc (-B) B := fun t ht i ↦ by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    by_cases hi : i.1 < q - 1
    · have hi1 := (mem_hcolParamBox_iff.mp hβStar).1 ⟨i.1, by omega⟩
      have hi2 := (mem_hcolParamBox_iff.mp hβHat).1 ⟨i.1, by omega⟩
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h0t : 0 ≤ t := ht.1
      simp only [β, embedReducedParam_def, hi, ↓reduceDIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, θStar, θHat]
      exact ⟨by nlinarith [hi1.1, hi2.1], by nlinarith [hi1.2, hi2.2]⟩
    · simp only [β, embedReducedParam_def, hi, ↓reduceDIte]
      exact ⟨by linarith, by linarith⟩
  have hcont_h' : Continuous h' := by
    refine continuous_sum_finset' Finset.univ fun r _ ↦
      continuous_sum_finset' Finset.univ fun s _ ↦ ?_
    simp_rw [hcolNPLHess_apply, hcolSiteHess_apply]
    refine (continuous_const.mul (continuous_sum_finset' Finset.univ fun v _ ↦ ?_)).mul
      continuous_const
    refine Continuous.sub ?_ ((continuous_hcolLocalProb_line hσ θStar θHat v _).mul
      (continuous_hcolLocalProb_line hσ θStar θHat v _))
    split_ifs
    · exact continuous_hcolLocalProb_line hσ θStar θHat v _
    · exact continuous_const
  have hint : IntervalIntegrable h' volume 0 1 := hcont_h'.intervalIntegrable 0 1
  have hftc : (∫ t in (0 : ℝ)..1, h' t) = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_directional_hcolNPLGrad_line (hq := hq1) hσ θStar θHat t) hint
  let K : ℝ := δ * (n : ℝ) * cB ^ 2 * ∑ r : Fin (q - 1), (Δ r) ^ 2
  have hK_le_int : K ≤ ∫ t in (0 : ℝ)..1, h' t := by
    have hconst : (∫ _ in (0 : ℝ)..1, K) = K := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint fun t ht ↦ ?_
    have hsc := hcolNPLHess_quadForm_ge_of_twoRainbow (hq := hq) hσ
      (fun r ↦ by simpa [Fintype.card_fin] using h2R r) (β t) Δ
    have hc_le := hcolLocalProb_exp_ratio_ge hq1
      (hβ_mem t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
    have hfac_nn : 0 ≤ δ * (n : ℝ) * ∑ r : Fin (q - 1), (Δ r) ^ 2 :=
      mul_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc K = (δ * (n : ℝ) * ∑ r : Fin (q - 1), (Δ r) ^ 2) * cB ^ 2 := by dsimp [K]; ring
      _ ≤ (δ * (n : ℝ) * ∑ r : Fin (q - 1), (Δ r) ^ 2) *
            ((Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                fun s : Fin q ↦ Real.exp (β t s)) /
              ∑ s : Fin q, Real.exp (β t s)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcB_pos.le hc_le 2) hfac_nn
      _ ≤ h' t := by convert hsc using 1; rw [Fintype.card_fin]; ring
  have hβ0 : β 0 = βStar := by
    simpa [β, θStar] using embedReducedParam_restrict_eq (hq := hq1)
      ((mem_hcolParamBox_iff.mp hβStar).2 hq1)
  have hβ1 : β 1 = βHat := by
    simpa [β, θHat] using embedReducedParam_restrict_eq (hq := hq1)
      ((mem_hcolParamBox_iff.mp hβHat).2 hq1)
  have hh1 : h 1 ≤ 0 := by
    simpa [h, hβ1, Δ, θHat, θStar] using
      hcolNPLGrad_directional_nonpos_of_mem_paramBox hq1 hB.le hσ hβStar
  have hh0_bound : -h 0 ≤ ‖WithLp.toLp 2 (βHat - βStar)‖ * Real.sqrt T := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (q - 1)))
      (fun r ↦ -Δ r) (fun r ↦ hcolNPLGrad G H βStar σ r)
    have hΔ_eq : (∑ r : Fin (q - 1), (-Δ r) ^ 2) = ‖WithLp.toLp 2 (βHat - βStar)‖ ^ 2 := by
      simp_rw [neg_sq]
      exact (norm_toLp_sub_sq_eq_sum_reduced hq1 hβHat hβStar).symm
    have hg_eq : (∑ r : Fin (q - 1), (hcolNPLGrad G H βStar σ r) ^ 2) ≤ T := by
      rw [EuclideanSpace.norm_sq_eq] at hgrad
      simpa [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using hgrad
    have hnegh0 : -h 0 = ∑ r : Fin (q - 1), (-Δ r) * hcolNPLGrad G H βStar σ r := by
      dsimp [h]; rw [hβ0, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [← hnegh0, hΔ_eq] at hcs
    have hsq_le : (-h 0) ^ 2 ≤ (‖WithLp.toLp 2 (βHat - βStar)‖ * Real.sqrt T) ^ 2 :=
      hcs.trans ((mul_le_mul_of_nonneg_left hg_eq (sq_nonneg _)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hT]))
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  have hK_eq : K = δ * (n : ℝ) * cB ^ 2 * ‖WithLp.toLp 2 (βHat - βStar)‖ ^ 2 := by
    dsimp [K]
    exact congrArg (δ * (n : ℝ) * cB ^ 2 * ·)
      (norm_toLp_sub_sq_eq_sum_reduced hq1 hβHat hβStar).symm
  have hcomb : δ * (n : ℝ) * cB ^ 2 * ‖WithLp.toLp 2 (βHat - βStar)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (βHat - βStar)‖ * Real.sqrt T := by
    rw [← hK_eq]; linarith [hK_le_int, hftc, hh1, hh0_bound]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : 0 < δ * (n : ℝ) * cB ^ 2 := mul_pos (mul_pos hδ hn_pos) (sq_pos_of_pos hcB_pos)
  by_cases hzero : ‖WithLp.toLp 2 (βHat - βStar)‖ = 0
  · rw [hzero]; positivity
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hmul : δ * (n : ℝ) * cB ^ 2 * ‖WithLp.toLp 2 (βHat - βStar)‖ ≤ Real.sqrt T :=
      le_of_mul_le_mul_left (by linarith [hcomb]) hpos
    exact (le_div_iff₀ hden_pos).mpr (by linarith)

/-- Single-graph $O(1/\sqrt{n})$ consistency bound for `hcolMPLEstimator` whenever the 2-Rainbow
event holds with probability at least `1 - ε / 2`. -/
theorem hcol_parameter_estimation_of_twoRainbow_prob {q d n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {B ε δ : ℝ} (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (hdeg : G.maxDegree ≤ d) {βStar : Fin q → ℝ}
    (hβStar : βStar ∈ hcolParamBox q B)
    (h2R : 1 - ε / 2 ≤ (hcolMeasure G H hΩ βStar).real
      {σ : Fin n → Fin q | ∀ r : Fin (q - 1),
        δ * (n : ℝ) ≤ (twoRainbowCount G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ)}) :
    let L : ℝ := ((q - 1 : ℕ) * ((d : ℝ) + 1)) / 2 + 1
    let cB : ℝ := Real.exp (-B) / ((q : ℝ) * Real.exp B)
    let M : ℝ := Real.sqrt (2 * L / ε) / (δ * cB ^ 2)
    1 - ε ≤ (hcolMeasure G H hΩ βStar).real
      {σ : Fin n → Fin q |
        ‖WithLp.toLp 2 (hcolMPLEstimator B G H σ - βStar)‖ ≤ M / Real.sqrt n} := by
  intro L cB M
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hcB_pos : 0 < cB := div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.exp_pos _))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let μ : Measure (Fin n → Fin q) := hcolMeasure G H hΩ βStar
  have hmeas_all : ∀ s : Set (Fin n → Fin q), MeasurableSet s := fun s ↦ s.toFinite.measurableSet
  have hvalid_one : μ.real {σ : Fin n → Fin q | IsHColoring G H σ} = 1 := by
    have hcompl0 : μ.real {σ : Fin n → Fin q | ¬ IsHColoring G H σ} = 0 := by
      dsimp only [μ]
      rw [measureReal_def, hcolMeasure_def,
        PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hmeas_all _),
        PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum fun σ _ ↦
          ((Set.indicator_le_self _ _ σ).trans_lt ((hcolPMF G H hΩ βStar).apply_lt_top σ)).ne]
      exact Finset.sum_eq_zero fun σ _ ↦ by
        by_cases hσ : IsHColoring G H σ
        · simp [hσ]
        · simp [hσ, hcolPMF_apply_of_not_isHColoring hΩ βStar hσ]
    have hc : {σ : Fin n → Fin q | IsHColoring G H σ} =
        {σ : Fin n → Fin q | ¬ IsHColoring G H σ}ᶜ := by ext σ; simp
    rw [hc, probReal_compl_eq_one_sub (hmeas_all _), hcompl0, sub_zero]
  let T : ℝ := 2 * L * (n : ℝ) / ε
  have hT_pos : 0 < T := by positivity
  let A₁ : Set (Fin n → Fin q) := {σ | ‖WithLp.toLp 2 (hcolNPLGrad G H βStar σ)‖ ^ 2 ≤ T}
  let A₂ : Set (Fin n → Fin q) :=
    {σ | ∀ r : Fin (q - 1),
      δ * (n : ℝ) ≤ (twoRainbowCount G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ)}
  let A₃ : Set (Fin n → Fin q) := {σ | IsHColoring G H σ}
  have hmarkov : μ.real A₁ᶜ ≤ ε / 2 := by
    have hexp := hcolNPLGrad_l2_sq_expectation_le hdeg hΩ βStar
    rw [Fintype.card_fin] at hexp
    have hle_L : ∫ σ, ‖WithLp.toLp 2 (hcolNPLGrad G H βStar σ)‖ ^ 2 ∂μ ≤ L * (n : ℝ) :=
      hexp.trans (by dsimp [L]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun σ ↦ ‖WithLp.toLp 2 (hcolNPLGrad G H βStar σ)‖ ^ 2)
      (ae_of_all _ fun _ ↦ sq_nonneg _) Integrable.of_finite T
    have hsub : A₁ᶜ ⊆ {σ | T ≤ ‖WithLp.toLp 2 (hcolNPLGrad G H βStar σ)‖ ^ 2} := fun σ hσ ↦ by
      simp only [A₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hσ ⊢; exact hσ.le
    have h1 : T * μ.real A₁ᶜ ≤ L * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hT_pos.le).trans (hm.trans hle_L)
    refine ((le_div_iff₀' hT_pos).mpr h1).trans_eq ?_
    dsimp [T]; field_simp [hL_pos.ne', hn_pos.ne', hε.ne']
  have hA₂_compl : μ.real A₂ᶜ ≤ ε / 2 := by
    rw [probReal_compl_eq_one_sub (hmeas_all _)]; linarith [h2R]
  have hA₃_compl : μ.real A₃ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (hmeas_all _), hvalid_one, sub_self]
  have hgood_sub : A₁ ∩ A₂ ∩ A₃ ⊆
      {σ : Fin n → Fin q |
        ‖WithLp.toLp 2 (hcolMPLEstimator B G H σ - βStar)‖ ≤ M / Real.sqrt n} := by
    rintro σ ⟨⟨hσ₁, hσ₂⟩, hσ₃⟩
    have hd_err := deterministic_mpl_error_bound hq hn hB hδ hT_pos.le hσ₃ hβStar hσ₁ hσ₂
    have hsqrt_pos : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsqrtT : Real.sqrt T / (δ * (n : ℝ) * cB ^ 2) = M / Real.sqrt n := by
      have hT_eq : T = (2 * L / ε) * (n : ℝ) := by dsimp [T]; ring
      rw [hT_eq, Real.sqrt_mul (by positivity)]
      calc Real.sqrt (2 * L / ε) * Real.sqrt (n : ℝ) / (δ * (n : ℝ) * cB ^ 2)
          = (Real.sqrt (2 * L / ε) * Real.sqrt (n : ℝ)) /
              (δ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * cB ^ 2) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = M / Real.sqrt n := by dsimp [M, cB]; field_simp [hδ.ne', hcB_pos.ne', hsqrt_pos]
    exact hd_err.trans_eq hsqrtT
  have hunion_compl : (A₁ ∩ A₂ ∩ A₃)ᶜ = A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ := by ext σ; simp [or_assoc]
  have hcompl_le : μ.real (A₁ ∩ A₂ ∩ A₃)ᶜ ≤ ε := by
    rw [hunion_compl]
    linarith [measureReal_union_le (μ := μ) (A₁ᶜ ∪ A₂ᶜ) A₃ᶜ,
      measureReal_union_le (μ := μ) A₁ᶜ A₂ᶜ, hmarkov, hA₂_compl, hA₃_compl]
  rw [probReal_compl_eq_one_sub (hmeas_all _)] at hcompl_le
  exact (by linarith : 1 - ε ≤ μ.real (A₁ ∩ A₂ ∩ A₃)).trans (measureReal_mono hgood_sub)

/-- Finite-`n` box-diameter bound for `hcolMPLEstimator`: for `1 ≤ n < N₀`, any constant
`M ≥ 2 B √(q (N₀ + 1)) + 1` covers the estimation error bound with probability `1 ≥ 1 - ε`. -/
theorem hcol_parameter_estimation_of_small_n {q n N₀ : ℕ} (hn : 1 ≤ n) (hn_lt : n < N₀)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    {G : SimpleGraph (Fin n)} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ)
    {βStar : Fin q → ℝ} (hβStar : βStar ∈ hcolParamBox q B) {M : ℝ}
    (hM : 2 * B * Real.sqrt ((q : ℝ) * ((N₀ : ℝ) + 1)) + 1 ≤ M) :
    1 - ε ≤ (hcolMeasure G H hΩ βStar).real
      {σ : Fin n → Fin q |
        ‖WithLp.toLp 2 (hcolMPLEstimator B G H σ - βStar)‖ ≤ M / Real.sqrt n} := by
  let μ : Measure (Fin n → Fin q) := hcolMeasure G H hΩ βStar
  have hmeas_all : ∀ s : Set (Fin n → Fin q), MeasurableSet s := fun s ↦ s.toFinite.measurableSet
  have hvalid_one : μ.real {σ : Fin n → Fin q | IsHColoring G H σ} = 1 := by
    have hcompl0 : μ.real {σ : Fin n → Fin q | ¬ IsHColoring G H σ} = 0 := by
      dsimp only [μ]
      rw [measureReal_def, hcolMeasure_def,
        PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hmeas_all _),
        PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum fun σ _ ↦
          ((Set.indicator_le_self _ _ σ).trans_lt ((hcolPMF G H hΩ βStar).apply_lt_top σ)).ne]
      exact Finset.sum_eq_zero fun σ _ ↦ by
        by_cases hσ : IsHColoring G H σ
        · simp [hσ]
        · simp [hσ, hcolPMF_apply_of_not_isHColoring hΩ βStar hσ]
    have hc : {σ : Fin n → Fin q | IsHColoring G H σ} =
        {σ : Fin n → Fin q | ¬ IsHColoring G H σ}ᶜ := by ext σ; simp
    rw [hc, probReal_compl_eq_one_sub (hmeas_all _), hcompl0, sub_zero]
  have hn_lt_r : (n : ℝ) < (N₀ : ℝ) + 1 := by exact_mod_cast (by omega : n < N₀ + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsub : {σ : Fin n → Fin q | IsHColoring G H σ} ⊆
      {σ : Fin n → Fin q |
        ‖WithLp.toLp 2 (hcolMPLEstimator B G H σ - βStar)‖ ≤ M / Real.sqrt n} := by
    intro σ hσ
    have hnorm := norm_toLp_sub_le_of_paramBox hB.le
      (hcolMPLEstimator_mem_paramBox hB.le hσ) hβStar
    have h1 : 2 * B * Real.sqrt (q : ℝ) ≤ M / Real.sqrt n := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      calc 2 * B * Real.sqrt (q : ℝ) * Real.sqrt (n : ℝ)
          ≤ 2 * B * Real.sqrt (q : ℝ) * Real.sqrt ((N₀ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_lt_r.le) (by positivity)
        _ = 2 * B * Real.sqrt ((q : ℝ) * ((N₀ : ℝ) + 1)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg q)]; ring
        _ ≤ M := by linarith
    exact hnorm.trans h1
  exact (by rw [hvalid_one]; linarith [hε] :
    1 - ε ≤ μ.real {σ : Fin n → Fin q | IsHColoring G H σ}).trans (measureReal_mono hsub)

/-- Main positive single-sample parameter-estimation theorem for $H$-coloring models under the
2-Rainbow Condition (`\label{theorem:positive result h-colorings}`): there exists a uniform
constant `M > 0` depending only on `q, d, δ, B, ε` (independent of `H`, `βStar`, and the
2-Rainbow threshold) such that for every model satisfying `SatisfiesTwoRainbow H hq d βStar δ`
and all sufficiently large `n`, `hcolMPLEstimator` achieves `M / √n` error with probability at
least `1 - ε` (`output.tex:554-569`). -/
theorem hcol_parameter_estimation {q d : ℕ} (hq : 2 ≤ q)
    {B ε δ : ℝ} (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ M > 0, ∀ (H : Digraph (Fin q)) {βStar : Fin q → ℝ},
      βStar ∈ hcolParamBox q B → SatisfiesTwoRainbow H hq d βStar δ →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΩ : ∃ σ, IsHColoring G H σ),
          G.maxDegree ≤ d →
            1 - ε ≤ (hcolMeasure G H hΩ βStar).real
              {σ : Fin n → Fin q |
                ‖WithLp.toLp 2 (hcolMPLEstimator B G H σ - βStar)‖ ≤ M / Real.sqrt n} := by
  let L : ℝ := ((q - 1 : ℕ) * ((d : ℝ) + 1)) / 2 + 1
  have hL_pos : 0 < L := by positivity
  let cB : ℝ := Real.exp (-B) / ((q : ℝ) * Real.exp B)
  have hcB_pos : 0 < cB := div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.exp_pos _))
  let M : ℝ := Real.sqrt (2 * L / ε) / (δ * cB ^ 2)
  have hM_pos : 0 < M := div_pos (Real.sqrt_pos.mpr (by positivity))
    (mul_pos hδ (sq_pos_of_pos hcB_pos))
  refine ⟨M, hM_pos, fun H {βStar} hβStar h2R ↦ ?_⟩
  rw [satisfiesTwoRainbow_iff] at h2R
  obtain ⟨N₀, hN₀⟩ := h2R (ε / 2) (half_pos hε)
  exact ⟨max 1 N₀, le_max_left 1 N₀, fun n hn G _ hΩ hdeg ↦
    hcol_parameter_estimation_of_twoRainbow_prob hq (le_trans (le_max_left 1 N₀) hn)
      hB hε hδ hΩ hdeg hβStar (hN₀ (le_trans (le_max_right 1 N₀) hn) G hΩ hdeg)⟩

end MainPositiveTheorem

end Papers.arxiv_2311_03332
