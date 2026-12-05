module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03658.StatisticalLowerBounds
public import Papers.arxiv_2302_03658.AlgorithmicRegimes
public import Papers.arxiv_2302_03658.LowDegreeUpperBounds
public import Papers.arxiv_2302_03658.LowDegreeConverse

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Phase Diagrams and Statistical-Computational Regimes for Planted Bipartite Detection

Polynomial-scale phase diagrams and statistical-computational threshold specializations for
$\mathsf{PDBS}(n, k_{\mathrm{R}}, k_{\mathrm{L}}, p, q)$ in `arXiv:2302.03658` (Rotenberg,
Huleihel, and Shayevitz; `namespace Papers.arxiv_2302_03658`) under standard Lean axioms:

1. **Polynomial-scale regime (`IsPolyScaledPDBS`) & realization**: `IsPolyScaledPDBS`, derived
   scaling laws (`add_isLittleO_nat`, `p_isTheta`, `eventually_q_mem_Ioo`,
   `exists_eventually_q_le`, `bernoulliChiSq_isTheta`), and `exists_isPolyScaledPDBS`.
2. **Master sparse phase transitions**: `phaseDiagram_impossible`, `phaseDiagram_easy_count`,
   `phaseDiagram_easy_maxDeg`, `phaseDiagram_easy`, and `phaseDiagram_hard`.
3. **Canonical regimes & dense complete-bipartite transitions**: balanced (`βL = β`), lightly
   unbalanced (`βL = (2 / 3) * β`, including `counterexample_figure4_hard_region`), moderately
   unbalanced (`βL = (1 / 2) * β`), extremely unbalanced (`βL = 0`), and dense complete-bipartite
   (`p = 1`, fixed `q₀ ∈ (0, 1)`).

## Source correspondence

`main.tex` (`arXiv:2302.03658`):
- Table 1 (`\label{table:detection thresholds}`, lines 166–181) and Figure 2
  (`\label{fig:planted bipartite}`, lines 252–300): `phaseDiagram_*`, `denseCompleteBipartite_*`.
- Section 3 Phase Diagrams and Figures 3–6 (`\label{fig:sparse bipartite 1}`–`4`, lines 522–699):
  `IsPolyScaledPDBS`, `exists_isPolyScaledPDBS`, `balanced_*`, `lightlyUnbalanced_*`,
  `moderatelyUnbalanced_*`, `extremelyUnbalanced_*`.

## Formalization Notes

- **Figure 4 hard-region upper boundary (`main.tex` lines 601–602, `arXiv:2302.03658`)**:
  For $k_{\mathrm{R}} = \Theta(n^\beta)$ and $k_{\mathrm{L}} = \Theta(n^{(2/3)\beta})$, Figure 4
  shades the Hard/Impossible boundary along $(0, 0)$–$(2/3, 1/3)$ ($\alpha = \frac{1}{2}\beta$)
  and $(2/3, 1/3)$–$(1, 1)$ ($\alpha = 2\beta - 1$), whereas the scan threshold yields
  $\alpha < \frac{2}{3}\beta$ meeting $\alpha = 2\beta - 1$ and $\alpha = \frac{10}{3}\beta - 2$ at
  $(3/4, 1/2)$ (`lightlyUnbalanced_triplePoint`). At $(\beta, \alpha) = (7/10, 43/100)$,
  `counterexample_figure4_hard_region` exhibits genuine $\mathsf{PDBS}$ sequences where `scanTest`
  achieves strong detection while low-degree polynomials fail.
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Asymptotics
open SimpleGraph MeasureTheory Asymptotics

/-! ### 1. Polynomial-Scale PDBS Regime and Concrete Realization -/

/-- Polynomial-scale parameter regime for $\mathsf{PDBS}(n, k_{\mathrm{R}}, k_{\mathrm{L}}, p, q)$:
`0 ≤ βL ≤ β < 1`, `α ∈ (0, 2]`, `1 ≤ kR n, kL n` eventually, `kR n = Θ(n^β)`, `kL n = Θ(n^{βL})`,
`q n = Θ(n^{-α})`, `p n - q n = Θ(n^{-α})`, and `q n ≤ p n` eventually. -/
def IsPolyScaledPDBS (β βL α : ℝ) (kR kL : ℕ → ℕ) (p q : ℕ → unitInterval) : Prop :=
  (0 ≤ βL ∧ βL ≤ β ∧ β < 1) ∧ α ∈ Set.Ioc (0 : ℝ) 2 ∧
    (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) ∧
    ((fun n : ℕ ↦ (kR n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ β)) ∧
    ((fun n : ℕ ↦ (kL n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ βL)) ∧
    ((fun n : ℕ ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α))) ∧
    ((fun n : ℕ ↦ (p n : ℝ) - (q n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α))) ∧
    (∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ (p n : ℝ))

/-- Definitional expansion of `IsPolyScaledPDBS`. -/
theorem isPolyScaledPDBS_def (β βL α : ℝ) (kR kL : ℕ → ℕ) (p q : ℕ → unitInterval) :
    IsPolyScaledPDBS β βL α kR kL p q =
      ((0 ≤ βL ∧ βL ≤ β ∧ β < 1) ∧ α ∈ Set.Ioc (0 : ℝ) 2 ∧
        (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) ∧
        ((fun n : ℕ ↦ (kR n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ β)) ∧
        ((fun n : ℕ ↦ (kL n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ βL)) ∧
        ((fun n : ℕ ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α))) ∧
        ((fun n : ℕ ↦ (p n : ℝ) - (q n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α))) ∧
        (∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ (p n : ℝ))) := by rfl

/-- Equivalence characterization of `IsPolyScaledPDBS`. -/
@[simp, grind =]
theorem isPolyScaledPDBS_iff {β βL α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval} :
    IsPolyScaledPDBS β βL α kR kL p q ↔
      (0 ≤ βL ∧ βL ≤ β ∧ β < 1) ∧ α ∈ Set.Ioc (0 : ℝ) 2 ∧
        (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) ∧
        ((fun n : ℕ ↦ (kR n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ β)) ∧
        ((fun n : ℕ ↦ (kL n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ βL)) ∧
        ((fun n : ℕ ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α))) ∧
        ((fun n : ℕ ↦ (p n : ℝ) - (q n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α))) ∧
        (∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ (p n : ℝ)) := Iff.rfl

section PolyScaledProperties

variable {β βL α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}

/-- Under `IsPolyScaledPDBS`, the planted part sizes satisfy `kR n + kL n = o(n)`. -/
theorem IsPolyScaledPDBS.add_isLittleO_nat (h : IsPolyScaledPDBS β βL α kR kL p q) :
    (fun n : ℕ ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rcases h with ⟨⟨_, hβLβ, hβ1⟩, _, _, hkR, hkL, _⟩
  have hL_le_R : (fun n : ℕ ↦ (n : ℝ) ^ βL) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ β) :=
    IsBigO.of_bound 1 ((Filter.eventually_ge_atTop 1).mono fun n hn1 ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hβLβ)
  have hPowPoly : IsPolyLess (fun n : ℕ ↦ (n : ℝ) ^ β) (fun n : ℕ ↦ (n : ℝ)) := by
    refine isPolyLess_iff.mpr ⟨1 - β, sub_pos.mpr hβ1, IsBigO.of_bound 1 ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← Real.rpow_add_one hn0.ne', show -(1 - β) + 1 = β by ring]
  exact (hkR.isBigO.add (hkL.isBigO.trans hL_le_R)).trans_isLittleO hPowPoly.isLittleO

/-- Under `IsPolyScaledPDBS`, the planted edge density satisfies `p n = Θ(n^{-α})`. -/
theorem IsPolyScaledPDBS.p_isTheta (h : IsPolyScaledPDBS β βL α kR kL p q) :
    (fun n : ℕ ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
  rcases h with ⟨_, _, _, _, _, hq, hpq, hqle⟩
  refine ⟨(hpq.isBigO.add hq.isBigO).congr'
    (Filter.Eventually.of_forall fun n ↦ sub_add_cancel (p n : ℝ) (q n : ℝ)) .rfl,
    hq.isBigO_symm.trans (IsBigO.of_bound 1 (hqle.mono fun n hn ↦ by
      rw [one_mul, Real.norm_of_nonneg (q n).2.1, Real.norm_of_nonneg (p n).2.1]; exact hn))⟩

/-- Under `IsPolyScaledPDBS`, eventually `q n ∈ (0, 1)`. -/
theorem IsPolyScaledPDBS.eventually_q_mem_Ioo (h : IsPolyScaledPDBS β βL α kR kL p q) :
    ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  (bernoulliChiSq_isBigO_of_isTheta h.2.1.1 le_rfl h.p_isTheta.isBigO h.2.2.2.2.2.1).1

/-- Under `IsPolyScaledPDBS`, eventually `0 < q n` and `q n ≤ p n`. -/
theorem IsPolyScaledPDBS.eventually_q_pos_and_le_p (h : IsPolyScaledPDBS β βL α kR kL p q) :
    ∀ᶠ n in Filter.atTop, 0 < (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ) :=
  (h.eventually_q_mem_Ioo.and h.2.2.2.2.2.2.2).mono fun _ ⟨hq, hle⟩ ↦ ⟨hq.1, hle⟩

/-- Under `IsPolyScaledPDBS`, `q n` is eventually bounded away from `1`. -/
theorem IsPolyScaledPDBS.exists_eventually_q_le (h : IsPolyScaledPDBS β βL α kR kL p q) :
    ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ c :=
  ⟨1 / 2, by norm_num, (h.2.2.2.2.2.1.isBigO.trans_tendsto
    ((tendsto_rpow_neg_atTop h.2.1.1).comp tendsto_natCast_atTop_atTop)).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))⟩

/-- Under `IsPolyScaledPDBS`, `p n - q n = O(q n)`. -/
theorem IsPolyScaledPDBS.diff_isBigO_q (h : IsPolyScaledPDBS β βL α kR kL p q) :
    (fun n : ℕ ↦ (p n : ℝ) - (q n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (q n : ℝ)) :=
  h.2.2.2.2.2.2.1.isBigO.trans h.2.2.2.2.2.1.isBigO_symm

/-- Under `IsPolyScaledPDBS`, `bernoulliChiSq (p n) (q n) = Θ(n^{-α})`. -/
theorem IsPolyScaledPDBS.bernoulliChiSq_isTheta (h : IsPolyScaledPDBS β βL α kR kL p q) :
    (fun n : ℕ ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
  have hUp : (fun n : ℕ ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-α)) :=
    (bernoulliChiSq_isBigO_of_isTheta h.2.1.1 le_rfl h.p_isTheta.isBigO
      h.2.2.2.2.2.1).2.congr' .rfl
      (Filter.Eventually.of_forall fun n ↦ by dsimp only; congr 1; ring)
  rcases isBigO_iff'.mp h.2.2.2.2.2.1.isBigO with ⟨Cq, hCq, hqU⟩
  rcases isBigO_iff'.mp h.2.2.2.2.2.2.1.isBigO_symm with ⟨CΔ, _, hΔL⟩
  refine ⟨hUp, IsBigO.of_bound (CΔ ^ 2 * Cq) ?_⟩
  filter_upwards [h.eventually_q_mem_Ioo, h.2.2.2.2.2.2.2, hqU, hΔL,
    Filter.eventually_ge_atTop 1] with n hqn hqle hqu hδl hn1
  have hrpowPos : 0 < (n : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by exact_mod_cast hn1) (-α)
  rw [Real.norm_of_nonneg (q n).2.1, Real.norm_of_nonneg hrpowPos.le] at hqu
  rw [Real.norm_of_nonneg hrpowPos.le, Real.norm_of_nonneg (sub_nonneg.mpr hqle)] at hδl
  rw [Real.norm_of_nonneg hrpowPos.le, Real.norm_of_nonneg (bernoulliChiSq_nonneg _ hqn),
    bernoulliChiSq_def, mul_div_assoc', le_div_iff₀ (mul_pos hqn.1 (sub_pos.mpr hqn.2))]
  have hDenLe : (q n : ℝ) * (1 - (q n : ℝ)) ≤ Cq * (n : ℝ) ^ (-α) :=
    (mul_le_of_le_one_right hqn.1.le (by linarith [hqn.1])).trans hqu
  have hSq : ((n : ℝ) ^ (-α)) ^ 2 ≤ CΔ ^ 2 * ((p n : ℝ) - (q n : ℝ)) ^ 2 :=
    (pow_le_pow_left₀ hrpowPos.le hδl 2).trans_eq (mul_pow _ _ 2)
  calc
    (n : ℝ) ^ (-α) * ((q n : ℝ) * (1 - (q n : ℝ)))
      ≤ (n : ℝ) ^ (-α) * (Cq * (n : ℝ) ^ (-α)) := mul_le_mul_of_nonneg_left hDenLe hrpowPos.le
    _ = Cq * ((n : ℝ) ^ (-α)) ^ 2 := by ring
    _ ≤ Cq * (CΔ ^ 2 * ((p n : ℝ) - (q n : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hSq hCq.le
    _ = CΔ ^ 2 * Cq * ((p n : ℝ) - (q n : ℝ)) ^ 2 := by ring

private lemma isTheta_max_one_floor_rpow {γ : ℝ} (hγ : 0 ≤ γ) :
    (fun n : ℕ ↦ ((max 1 ⌊(n : ℝ) ^ γ⌋₊ : ℕ) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ γ) := by
  refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 2 ?_⟩ <;>
    (filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
     have hfl1 : 1 ≤ ⌊(n : ℝ) ^ γ⌋₊ :=
       Nat.le_floor (by exact_mod_cast Real.one_le_rpow (by exact_mod_cast hn1) hγ))
  · rw [one_mul, max_eq_right hfl1, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    exact Nat.floor_le (by positivity)
  · have hfl1R : (1 : ℝ) ≤ (⌊(n : ℝ) ^ γ⌋₊ : ℝ) := by exact_mod_cast hfl1
    have hlt : (n : ℝ) ^ γ < (⌊(n : ℝ) ^ γ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [max_eq_right hfl1, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith

/-- Universal concrete realization of `IsPolyScaledPDBS`: for every valid `(β, βL, α)` and `c > 1`,
there exist genuine parameter sequences `(kR, kL, p, q)` with `p n = c * q n` eventually satisfying
`IsPolyScaledPDBS β βL α kR kL p q`. -/
theorem exists_isPolyScaledPDBS {β βL α c : ℝ} (hβL0 : 0 ≤ βL) (hβLβ : βL ≤ β) (hβ1 : β < 1)
    (hα : α ∈ Set.Ioc (0 : ℝ) 2) (hc : 1 < c) :
    ∃ (kR kL : ℕ → ℕ) (p q : ℕ → unitInterval),
      IsPolyScaledPDBS β βL α kR kL p q ∧
        ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c * (q n : ℝ) := by
  classical
  let kR : ℕ → ℕ := fun n ↦ max 1 ⌊(n : ℝ) ^ β⌋₊
  let kL : ℕ → ℕ := fun n ↦ max 1 ⌊(n : ℝ) ^ βL⌋₊
  let cond : ℕ → Prop := fun n ↦ 1 ≤ n ∧ c * (n : ℝ) ^ (-α) ≤ 1
  have hqMem : ∀ n, (if cond n then (n : ℝ) ^ (-α) else 1 / (2 * c)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n; split_ifs with hn
    · exact ⟨Real.rpow_nonneg (Nat.cast_nonneg n) _,
        (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hc.le).trans hn.2⟩
    · exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hpMem : ∀ n, (if cond n then c * (n : ℝ) ^ (-α) else 1 / 2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n; split_ifs with hn
    · exact ⟨mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) _), hn.2⟩
    · norm_num
  let q : ℕ → unitInterval := fun n ↦ ⟨_, hqMem n⟩
  let p : ℕ → unitInterval := fun n ↦ ⟨_, hpMem n⟩
  have hEvCond : ∀ᶠ n : ℕ in Filter.atTop, cond n := by
    have hT : Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hα.1).comp tendsto_natCast_atTop_atTop).const_mul c
    exact (Filter.eventually_ge_atTop 1).and (hT.eventually (ge_mem_nhds (by norm_num)))
  have hqEq : (fun n : ℕ ↦ (q n : ℝ)) =ᶠ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α)) :=
    hEvCond.mono fun n hn ↦ by dsimp only [q]; simp [hn]
  have hpEq : (fun n : ℕ ↦ (p n : ℝ)) =ᶠ[Filter.atTop] (fun n : ℕ ↦ c * (n : ℝ) ^ (-α)) :=
    hEvCond.mono fun n hn ↦ by dsimp only [p]; simp [hn]
  have hDiffEq : (fun n : ℕ ↦ (p n : ℝ) - (q n : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ (c - 1) * (n : ℝ) ^ (-α)) :=
    (hpEq.and hqEq).mono fun n ⟨hp1, hq1⟩ ↦ by dsimp only at hp1 hq1 ⊢; rw [hp1, hq1]; ring
  refine ⟨kR, kL, p, q, ⟨⟨hβL0, hβLβ, hβ1⟩, hα,
    Filter.Eventually.of_forall fun _ ↦ ⟨le_max_left _ _, le_max_left _ _⟩,
    isTheta_max_one_floor_rpow (hβL0.trans hβLβ), isTheta_max_one_floor_rpow hβL0, hqEq.isTheta,
    hDiffEq.trans_isTheta (isTheta_rfl.const_mul_left (sub_ne_zero.mpr hc.ne')), ?_⟩, ?_⟩
  · filter_upwards [hpEq, hqEq] with n hp1 hq1
    rw [hp1, hq1]; exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hc.le
  · filter_upwards [hpEq, hqEq] with n hp1 hq1
    rw [hp1, hq1]

end PolyScaledProperties

/-! ### 2. Master Sparse Phase-Transition Theorems -/

section MasterPhaseDiagram

private lemma max_natCast_sq_eq (a b : ℕ) :
    max ((a : ℝ) ^ 2) ((b : ℝ) ^ 2) = (max a b : ℝ) ^ 2 := by
  rcases le_total (a : ℝ) (b : ℝ) with h | h
  · rw [max_eq_right (pow_le_pow_left₀ (Nat.cast_nonneg a) h 2), max_eq_right h]
  · rw [max_eq_left (pow_le_pow_left₀ (Nat.cast_nonneg b) h 2), max_eq_left h]

private lemma isPolyLess_of_isTheta_rpow_neg {a b : ℕ → ℝ} {γ₁ γ₂ : ℝ} (hlt : γ₂ < γ₁)
    (ha : a =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-γ₁)))
    (hb : b =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-γ₂))) : IsPolyLess a b := by
  refine isPolyLess_iff.mpr ⟨γ₁ - γ₂, sub_pos.mpr hlt, ?_⟩
  have hEq : (fun n : ℕ ↦ (n : ℝ) ^ (-γ₁)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(γ₁ - γ₂)) * (n : ℝ) ^ (-γ₂)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    rw [← Real.rpow_add (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ))]; congr 1; ring
  exact (ha.isBigO.trans_eventuallyEq hEq).trans ((isBigO_refl _ _).mul hb.isBigO_symm)

private lemma isTheta_min_rpow_neg {f g : ℕ → ℝ} {e₁ e₂ : ℝ}
    (hf0 : ∀ᶠ n in Filter.atTop, 0 ≤ f n) (hg0 : ∀ᶠ n in Filter.atTop, 0 ≤ g n)
    (hf : f =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-e₁)))
    (hg : g =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-e₂))) :
    (fun n ↦ min (f n) (g n)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-max e₁ e₂)) := by
  have hMinPow : ∀ {n : ℕ}, 1 ≤ n →
      min ((n : ℝ) ^ (-e₁)) ((n : ℝ) ^ (-e₂)) = (n : ℝ) ^ (-max e₁ e₂) := fun hn1 ↦ by
    rcases le_total e₁ e₂ with h | h
    · rw [max_eq_right h, min_eq_right
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (neg_le_neg h))]
    · rw [max_eq_left h, min_eq_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (neg_le_neg h))]
  rcases isBigO_iff'.mp hf.isBigO with ⟨Cf, hCf, hfU⟩
  rcases isBigO_iff'.mp hg.isBigO with ⟨Cg, _, hgU⟩
  rcases isBigO_iff'.mp hf.isBigO_symm with ⟨cf, hcf, hfL⟩
  rcases isBigO_iff'.mp hg.isBigO_symm with ⟨cg, _, hgL⟩
  refine ⟨IsBigO.of_bound (max Cf Cg) ?_, IsBigO.of_bound (max cf cg) ?_⟩
  · filter_upwards [hf0, hg0, hfU, hgU, Filter.eventually_ge_atTop 1] with n hfn0 hgn0 hfu hgu hn1
    rw [Real.norm_of_nonneg hfn0, Real.norm_of_nonneg (by positivity)] at hfu
    rw [Real.norm_of_nonneg hgn0, Real.norm_of_nonneg (by positivity)] at hgu
    rw [Real.norm_of_nonneg (le_min hfn0 hgn0), Real.norm_of_nonneg (by positivity),
      ← hMinPow hn1, mul_min_of_nonneg _ _ (le_max_of_le_left hCf.le)]
    exact min_le_min (hfu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (hgu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · filter_upwards [hf0, hg0, hfL, hgL, Filter.eventually_ge_atTop 1] with n hfn0 hgn0 hfl hgl hn1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hfn0] at hfl
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hgn0] at hgl
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_min hfn0 hgn0),
      ← hMinPow hn1, mul_min_of_nonneg _ _ (le_max_of_le_left hcf.le)]
    exact min_le_min (hfl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfn0))
      (hgl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hgn0))

private lemma IsPolyScaledPDBS.inv_min_isTheta {β βL α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β βL α kR kL p q) :
    (fun n : ℕ ↦ 1 / (min (kR n) (kL n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-βL)) := by
  rcases h with ⟨⟨_, hβLβ, _⟩, _, _, hkR, hkL, _⟩
  rcases isBigO_iff'.mp hkR.isBigO_symm with ⟨cr, hcr, hrL⟩
  rcases isBigO_iff'.mp hkL.isBigO_symm with ⟨cl, _, hlL⟩
  have hMinTheta : (fun n : ℕ ↦ (min (kR n) (kL n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ βL) := by
    refine ⟨(IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact min_le_right _ _)).trans hkL.isBigO, IsBigO.of_bound (max cr cl) ?_⟩
    filter_upwards [hrL, hlL, Filter.eventually_ge_atTop 1] with n hrn hln hn1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hrn hln
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      mul_min_of_nonneg _ _ (le_max_of_le_left hcr.le)]
    exact le_min ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hβLβ).trans
      (hrn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))))
      (hln.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
  exact ((isTheta_rfl (f := fun _ : ℕ ↦ (1 : ℝ))).div hMinTheta).trans_eventuallyEq
    (Filter.Eventually.of_forall fun n ↦ by
      simp only [one_div, ← Real.rpow_neg (Nat.cast_nonneg n)])

private lemma IsPolyScaledPDBS.count_rate_isTheta {β βL α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β βL α kR kL p q) :
    (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * β + 2 * βL - 2))) := by
  rcases h with ⟨_, _, _, hkR, hkL, _⟩
  refine ((isTheta_rfl (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).div
    ((hkR.pow 2).mul (hkL.pow 2))).trans_eventuallyEq ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast ((n : ℝ) ^ β) 2,
    ← Real.rpow_natCast ((n : ℝ) ^ βL) 2, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le,
    ← Real.rpow_add hn0, ← Real.rpow_sub hn0]
  congr 1; push_cast; ring

private lemma IsPolyScaledPDBS.maxDeg_rate_isTheta {β βL α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β βL α kR kL p q) :
    (fun n : ℕ ↦ (n : ℝ) / (max (kR n) (kL n) : ℝ) ^ 2) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * β - 1))) := by
  rcases h with ⟨⟨_, hβLβ, _⟩, _, _, hkR, hkL, _⟩
  rcases isBigO_iff'.mp hkR.isBigO with ⟨Cr, _, hrU⟩
  rcases isBigO_iff'.mp hkL.isBigO with ⟨Cl, hCl, hlU⟩
  have hMaxTheta : (fun n : ℕ ↦ (max (kR n) (kL n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ β) := by
    refine ⟨IsBigO.of_bound (max Cr Cl) ?_, hkR.isBigO_symm.trans (IsBigO.of_bound 1
      (Filter.Eventually.of_forall fun n ↦ by
        rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
        exact le_max_left _ _))⟩
    filter_upwards [hrU, hlU, Filter.eventually_ge_atTop 1] with n hrn hln hn1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hrn hln
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact max_le (hrn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      ((hln.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hβLβ) hCl.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  refine ((isTheta_rfl (f := fun n : ℕ ↦ (n : ℝ))).div (hMaxTheta.pow 2)).trans_eventuallyEq ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [← Real.rpow_natCast ((n : ℝ) ^ β) 2, ← Real.rpow_mul hn0.le]
  nth_rw 1 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_sub hn0]; congr 1; push_cast; ring

private lemma IsPolyScaledPDBS.min_count_maxDeg_isTheta {β βL α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β βL α kR kL p q) :
    (fun n : ℕ ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
      ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-max (2 * β + 2 * βL - 2) (2 * β - 1))) :=
  Filter.EventuallyEq.trans_isTheta
    (Filter.Eventually.of_forall fun n : ℕ ↦ by simp only [max_natCast_sq_eq])
    (isTheta_min_rpow_neg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      h.count_rate_isTheta h.maxDeg_rate_isTheta)

/-- Master sparse impossibility theorem: when `max βL (max (2β + 2βL - 2) (2β - 1)) < α`,
eventually `1 / 2 < optimalTestRisk` and strong detection is statistically impossible. -/
theorem phaseDiagram_impossible {β βL α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (h : IsPolyScaledPDBS β βL α kR kL p q)
    (hImp : max βL (max (2 * β + 2 * βL - 2) (2 * β - 1)) < α) :
    (∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
      StrongDetectionImpossible (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
  rcases sparse_impossibility_of_bigO with ⟨c₀, hc₀, hThm⟩
  have hMin3 := isTheta_min_rpow_neg (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.Eventually.of_forall fun _ ↦ le_min (by positivity) (by positivity)) h.inv_min_isTheta
    (isTheta_min_rpow_neg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      h.count_rate_isTheta h.maxDeg_rate_isTheta)
  have hLit := (isPolyLess_of_isTheta_rpow_neg hImp h.bernoulliChiSq_isTheta hMin3).isLittleO
  refine hThm h.2.2.1 h.add_isLittleO_nat h.eventually_q_mem_Ioo ?_
  filter_upwards [h.eventually_q_mem_Ioo, hLit.bound hc₀] with n hqn hn
  rwa [Real.norm_of_nonneg (bernoulliChiSq_nonneg _ hqn),
    Real.norm_of_nonneg (le_min (by positivity) (le_min (by positivity) (by positivity)))] at hn

/-- Master sparse Easy-Count theorem: when `α < 2β + 2βL - 2`, `countTest` achieves strong
detection and a constant-degree likelihood ratio has diverging norm. -/
theorem phaseDiagram_easy_count {β βL α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (h : IsPolyScaledPDBS β βL α kR kL p q) (hEasy : α < 2 * β + 2 * βL - 2) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ countTest (Fin n) (countThreshold n (kR n) (kL n) (p n) (q n))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop :=
  ⟨sparse_countTest_strongDetection_of_isPolyLess h.2.2.1 h.add_isLittleO_nat
    h.eventually_q_pos_and_le_p h.exists_eventually_q_le h.diff_isBigO_q
    (isPolyLess_of_isTheta_rpow_neg hEasy h.count_rate_isTheta h.bernoulliChiSq_isTheta),
   theorem_gap_sparse_converse h.2.2.1 h.add_isLittleO_nat h.2.1 h.p_isTheta h.2.2.2.2.2.1
    (isPolyLess_of_isTheta_rpow_neg (hEasy.trans_le (le_max_left _ _))
      h.min_count_maxDeg_isTheta h.bernoulliChiSq_isTheta)⟩

/-- Master sparse Easy-Degree theorem: when `α < 2β - 1`, `maxDegTest` achieves strong detection
and a constant-degree likelihood ratio has diverging norm. -/
theorem phaseDiagram_easy_maxDeg {β βL α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (h : IsPolyScaledPDBS β βL α kR kL p q) (hEasy : α < 2 * β - 1) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop :=
  ⟨sparse_maxDegTest_strongDetection_of_isPolyLess h.2.2.1 h.add_isLittleO_nat
    h.eventually_q_pos_and_le_p h.exists_eventually_q_le h.diff_isBigO_q
    (isPolyLess_of_isTheta_rpow_neg hEasy h.maxDeg_rate_isTheta h.bernoulliChiSq_isTheta),
   theorem_gap_sparse_converse h.2.2.1 h.add_isLittleO_nat h.2.1 h.p_isTheta h.2.2.2.2.2.1
    (isPolyLess_of_isTheta_rpow_neg (hEasy.trans_le (le_max_right _ _))
      h.min_count_maxDeg_isTheta h.bernoulliChiSq_isTheta)⟩

/-- Master sparse Easy theorem: when `α < max (2β + 2βL - 2) (2β - 1)`, either `countTest` or
`maxDegTest` achieves deterministic strong detection and a constant-degree likelihood ratio has
diverging norm. -/
theorem phaseDiagram_easy {β βL α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (h : IsPolyScaledPDBS β βL α kR kL p q)
    (hEasy : α < max (2 * β + 2 * βL - 2) (2 * β - 1)) :
    (AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ countTest (Fin n) (countThreshold n (kR n) (kL n) (p n) (q n))) ∨
      AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n)))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop := by
  rcases lt_max_iff.mp hEasy with hC | hD
  · exact (phaseDiagram_easy_count h hC).imp_left Or.inl
  · exact (phaseDiagram_easy_maxDeg h hD).imp_left Or.inr

/-- Master sparse Hard theorem: when `max (2β + 2βL - 2) (2β - 1) < α < βL`, `scanTest` achieves
deterministic strong detection while `IsLowDegreeHard` holds for all subpolynomial degrees. -/
theorem phaseDiagram_hard {β βL α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (h : IsPolyScaledPDBS β βL α kR kL p q)
    (hHardLow : max (2 * β + 2 * βL - 2) (2 * β - 1) < α) (hHardUp : α < βL) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) ∧
      ∀ D : ℕ → ℕ, IsSubpolySeq (fun n ↦ (D n : ℝ)) →
        IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D :=
  ⟨sparse_scanTest_strongDetection_of_isPolyLess h.2.2.1 h.add_isLittleO_nat
    h.eventually_q_pos_and_le_p h.exists_eventually_q_le h.diff_isBigO_q
    (isPolyLess_of_isTheta_rpow_neg hHardUp h.inv_min_isTheta h.bernoulliChiSq_isTheta),
   fun _ hD ↦ theorem_gap_sparse_upper h.2.1 h.p_isTheta h.2.2.2.2.2.1 h.add_isLittleO_nat
    (isPolyLess_of_isTheta_rpow_neg hHardLow h.bernoulliChiSq_isTheta h.min_count_maxDeg_isTheta)
    hD⟩

end MasterPhaseDiagram

/-! ### 3. Canonical Regime Specializations -/

section CanonicalRegimes

/-- Balanced threshold geometry (`βL = β`): for all `β < 1`, `2 * β - 1 < max β (4 * β - 2)`,
and the scan and count lines meet at `(2 / 3, 2 / 3)`. -/
theorem balanced_maxDeg_redundant {β : ℝ} (hβ : β < 1) :
    2 * β - 1 < max β (4 * β - 2) ∧ (β = 4 * β - 2 ↔ β = 2 / 3) := by
  refine ⟨?_, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  rcases le_or_gt β (2 / 3) with _ | _
  · exact lt_max_of_lt_left (by linarith)
  · exact lt_max_of_lt_right (by linarith)

/-- Balanced Impossible specialization (`βL = β`): `max β (4 * β - 2) < α` implies impossibility. -/
theorem balanced_phaseDiagram_impossible {β α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (h : IsPolyScaledPDBS β β α kR kL p q) (hImp : max β (4 * β - 2) < α) :
    (∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
      StrongDetectionImpossible (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) :=
  phaseDiagram_impossible h (max_lt ((le_max_left _ _).trans_lt hImp)
    (max_lt (by linarith [(le_max_right β (4 * β - 2)).trans_lt hImp])
      ((balanced_maxDeg_redundant h.1.2.2).1.trans hImp)))

/-- Balanced Hard specialization (`βL = β`): `max 0 (4 * β - 2) < α < β` yields strong detection
via `scanTest` and low-degree hardness. -/
theorem balanced_phaseDiagram_hard {β α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (h : IsPolyScaledPDBS β β α kR kL p q) (hLow : max 0 (4 * β - 2) < α) (hUp : α < β) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) ∧
      ∀ D : ℕ → ℕ, IsSubpolySeq (fun n ↦ (D n : ℝ)) →
        IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  refine phaseDiagram_hard h (max_lt (by linarith [(le_max_right 0 (4 * β - 2)).trans_lt hLow]) ?_)
    hUp
  rcases le_or_gt β (1 / 2) with _ | _
  · linarith [(le_max_left 0 (4 * β - 2)).trans_lt hLow]
  · linarith [(le_max_right 0 (4 * β - 2)).trans_lt hLow]

/-- Balanced Easy specialization (`βL = β`): `α < 4 * β - 2` yields strong detection via
`countTest` and constant-degree norm divergence. -/
theorem balanced_phaseDiagram_easy {β α : ℝ} {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (h : IsPolyScaledPDBS β β α kR kL p q) (hEasy : α < 4 * β - 2) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ countTest (Fin n) (countThreshold n (kR n) (kL n) (p n) (q n))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop :=
  phaseDiagram_easy_count h (by linarith)

/-- Lightly unbalanced threshold geometry (`βL = (2 / 3) * β`): the scan, count, and degree lines
meet at `(3 / 4, 1 / 2)`, with Degree strictly above Count on `(1 / 2, 3 / 4)` and Count strictly
above Degree on `(3 / 4, 1)`. -/
theorem lightlyUnbalanced_triplePoint :
    (∀ β : ℝ, ((2 / 3 : ℝ) * β = (10 / 3) * β - 2 ∧ (2 / 3 : ℝ) * β = 2 * β - 1) ↔
      β = 3 / 4) ∧ (2 / 3 : ℝ) * (3 / 4) = 1 / 2 ∧
    (∀ β ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4), (10 / 3 : ℝ) * β - 2 < 2 * β - 1 ∧ 0 < 2 * β - 1) ∧
    (∀ β ∈ Set.Ioo (3 / 4 : ℝ) 1, 2 * β - 1 < (10 / 3 : ℝ) * β - 2) :=
  ⟨fun _ ↦ ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩, by norm_num,
    fun _ hβ ↦ ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, fun _ hβ ↦ by linarith [hβ.1]⟩

/-- Lightly unbalanced Impossible specialization (`βL = (2 / 3) * β`):
`max ((2 / 3) * β) ((10 / 3) * β - 2) < α` implies statistical impossibility. -/
theorem lightlyUnbalanced_phaseDiagram_impossible {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β ((2 / 3) * β) α kR kL p q)
    (hImp : max ((2 / 3) * β) ((10 / 3) * β - 2) < α) :
    (∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
      StrongDetectionImpossible (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
  refine phaseDiagram_impossible h (max_lt ((le_max_left _ _).trans_lt hImp) (max_lt ?_ ?_))
  · linarith [(le_max_right ((2 / 3) * β) ((10 / 3) * β - 2)).trans_lt hImp]
  · rcases le_or_gt β (3 / 4) with _ | _
    · linarith [(le_max_left ((2 / 3) * β) ((10 / 3) * β - 2)).trans_lt hImp]
    · linarith [(le_max_right ((2 / 3) * β) ((10 / 3) * β - 2)).trans_lt hImp]

/-- Lightly unbalanced Hard specialization (`βL = (2 / 3) * β`):
`max 0 (2 * β - 1) < α < (2 / 3) * β` yields strong detection via `scanTest` and low-degree
hardness. -/
theorem lightlyUnbalanced_phaseDiagram_hard {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β ((2 / 3) * β) α kR kL p q)
    (hLow : max 0 (2 * β - 1) < α) (hUp : α < (2 / 3) * β) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) ∧
      ∀ D : ℕ → ℕ, IsSubpolySeq (fun n ↦ (D n : ℝ)) →
        IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  have h2β : 2 * β - 1 < α := (le_max_right 0 (2 * β - 1)).trans_lt hLow
  exact phaseDiagram_hard h (max_lt (by linarith) h2β) hUp

/-- Lightly unbalanced Easy Count specialization (`βL = (2 / 3) * β`): `α < (10 / 3) * β - 2`
yields deterministic strong detection via `countTest` and constant-degree norm divergence. -/
theorem lightlyUnbalanced_phaseDiagram_easy_count {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β ((2 / 3) * β) α kR kL p q)
    (hEasy : α < (10 / 3) * β - 2) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ countTest (Fin n) (countThreshold n (kR n) (kL n) (p n) (q n))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop :=
  phaseDiagram_easy_count h (by linarith)

/-- Lightly unbalanced Easy Degree specialization (`βL = (2 / 3) * β`): `α < 2 * β - 1` yields
deterministic strong detection via `maxDegTest` and constant-degree norm divergence. -/
theorem lightlyUnbalanced_phaseDiagram_easy_maxDeg {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β ((2 / 3) * β) α kR kL p q)
    (hEasy : α < 2 * β - 1) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop :=
  phaseDiagram_easy_maxDeg h hEasy

/-- Lightly unbalanced Easy specialization (`βL = (2 / 3) * β`):
`α < max ((10 / 3) * β - 2) (2 * β - 1)` implies that either `countTest` or `maxDegTest` achieves
deterministic strong detection and a constant-degree likelihood ratio has diverging norm. -/
theorem lightlyUnbalanced_phaseDiagram_easy {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β ((2 / 3) * β) α kR kL p q)
    (hEasy : α < max ((10 / 3) * β - 2) (2 * β - 1)) :
    (AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ countTest (Fin n) (countThreshold n (kR n) (kL n) (p n) (q n))) ∨
      AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n)))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop := by
  refine phaseDiagram_easy h ?_
  rcases lt_max_iff.mp hEasy with h1 | h2
  · exact lt_max_of_lt_left (by linarith)
  · exact lt_max_of_lt_right h2

/-- Concrete lightly unbalanced witness at `(β, α) = (7 / 10, 43 / 100)` (`βL = 7 / 15`): although
`43 / 100 > (1 / 2) * (7 / 10)` and `43 / 100 > 2 * (7 / 10) - 1` lie strictly above the segment
`(0, 0)–(2 / 3, 1 / 3)–(1, 1)`, genuine polynomial-scaled $\mathsf{PDBS}$ sequences exist for which
`scanTest` achieves strong detection (`¬ StrongDetectionImpossible`) while `IsLowDegreeHard` holds
for all subpolynomial degrees. -/
theorem counterexample_figure4_hard_region :
    (1 / 2 : ℝ) * (7 / 10) < 43 / 100 ∧ 2 * (7 / 10 : ℝ) - 1 < 43 / 100 ∧
      ∃ (kR kL : ℕ → ℕ) (p q : ℕ → unitInterval),
        IsPolyScaledPDBS (7 / 10) ((2 / 3) * (7 / 10)) (43 / 100) kR kL p q ∧
          AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
            (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
            (fun n ↦ scanTest (Fin n) (kR n) (kL n)
              (scanThreshold (kR n) (kL n) (p n) (q n))) ∧
          ¬ StrongDetectionImpossible (fun n ↦ binomialRandomMeasure (Fin n) (q n))
            (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) ∧
          ∀ D : ℕ → ℕ, IsSubpolySeq (fun n ↦ (D n : ℝ)) →
            IsLowDegreeHard q
              (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rcases exists_isPolyScaledPDBS (β := 7 / 10) (βL := (2 / 3) * (7 / 10)) (α := 43 / 100)
    (c := 2) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    with ⟨kR, kL, p, q, hPoly, _⟩
  rcases lightlyUnbalanced_phaseDiagram_hard hPoly (by norm_num) (by norm_num) with ⟨hScan, hHard⟩
  exact ⟨kR, kL, p, q, hPoly, hScan,
    fun hImp ↦ hImp.not_achievesStrongDetection hScan.achievesStrongDetection, hHard⟩

/-- Moderately unbalanced threshold geometry (`βL = (1 / 2) * β`): for all `β < 1`,
`3 * β - 2 < 2 * β - 1` (Count is redundant), and scan and degree meet at `(2 / 3, 1 / 3)`. -/
theorem moderatelyUnbalanced_count_redundant :
    (∀ {β : ℝ}, β < 1 → 3 * β - 2 < 2 * β - 1) ∧
      (∀ β : ℝ, (1 / 2 : ℝ) * β = 2 * β - 1 ↔ β = 2 / 3) ∧ (1 / 2 : ℝ) * (2 / 3) = 1 / 3 :=
  ⟨fun hβ ↦ by linarith, fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, by norm_num⟩

/-- Moderately unbalanced Impossible specialization (`βL = (1 / 2) * β`):
`max ((1 / 2) * β) (2 * β - 1) < α` implies statistical impossibility. -/
theorem moderatelyUnbalanced_phaseDiagram_impossible {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β ((1 / 2) * β) α kR kL p q)
    (hImp : max ((1 / 2) * β) (2 * β - 1) < α) :
    (∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
      StrongDetectionImpossible (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) :=
  phaseDiagram_impossible h (max_lt ((le_max_left _ _).trans_lt hImp)
    (max_lt (by linarith [h.1.2.2, (le_max_right ((1 / 2) * β) (2 * β - 1)).trans_lt hImp])
      ((le_max_right ((1 / 2) * β) (2 * β - 1)).trans_lt hImp)))

/-- Moderately unbalanced Hard specialization (`βL = (1 / 2) * β`):
`max 0 (2 * β - 1) < α < (1 / 2) * β` yields strong detection via `scanTest` and low-degree
hardness. -/
theorem moderatelyUnbalanced_phaseDiagram_hard {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β ((1 / 2) * β) α kR kL p q)
    (hLow : max 0 (2 * β - 1) < α) (hUp : α < (1 / 2) * β) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) (p n) (q n))) ∧
      ∀ D : ℕ → ℕ, IsSubpolySeq (fun n ↦ (D n : ℝ)) →
        IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D :=
  phaseDiagram_hard h (max_lt (by linarith [h.1.2.2, (le_max_right 0 (2 * β - 1)).trans_lt hLow])
    ((le_max_right 0 (2 * β - 1)).trans_lt hLow)) hUp

/-- Moderately unbalanced Easy specialization (`βL = (1 / 2) * β`): `α < 2 * β - 1` yields strong
detection via `maxDegTest` and constant-degree norm divergence. -/
theorem moderatelyUnbalanced_phaseDiagram_easy {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β ((1 / 2) * β) α kR kL p q)
    (hEasy : α < 2 * β - 1) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop :=
  phaseDiagram_easy_maxDeg h hEasy

/-- Extremely unbalanced regime (`βL = 0`): the Hard condition is empty for all `α ∈ (0, 2]`. -/
theorem extremelyUnbalanced_hard_region_empty (β : ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 2) :
    ¬ (max (2 * β + 2 * 0 - 2) (2 * β - 1) < α ∧ α < 0) :=
  fun ⟨_, hlt0⟩ ↦ by linarith [hα.1]

/-- Extremely unbalanced Impossible specialization (`βL = 0`): `2 * β - 1 < α` implies statistical
impossibility. -/
theorem extremelyUnbalanced_phaseDiagram_impossible {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β 0 α kR kL p q) (hImp : 2 * β - 1 < α) :
    (∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
      StrongDetectionImpossible (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) :=
  phaseDiagram_impossible h (max_lt h.2.1.1 (max_lt (by linarith) hImp))

/-- Extremely unbalanced Easy specialization (`βL = 0`): `α < 2 * β - 1` yields strong detection
via `maxDegTest` and constant-degree norm divergence. -/
theorem extremelyUnbalanced_phaseDiagram_easy {β α : ℝ} {kR kL : ℕ → ℕ}
    {p q : ℕ → unitInterval} (h : IsPolyScaledPDBS β 0 α kR kL p q) (hEasy : α < 2 * β - 1) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))
        (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) (p n) (q n))) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop :=
  phaseDiagram_easy_maxDeg h hEasy

end CanonicalRegimes

/-! ### 4. Dense Complete-Bipartite Phase Transitions (`p = 1`, Fixed `q₀ ∈ (0, 1)`) -/

section DenseCompleteBipartite

private lemma dense_complete_chiSq_aux {q₀ : unitInterval} (hq₀ : (q₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ((fun _ : ℕ ↦ ((1 : unitInterval) : ℝ) - (q₀ : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (q₀ : ℝ))) ∧ 0 < bernoulliChiSq ((1 : unitInterval) : ℝ) (q₀ : ℝ) :=
  ⟨IsBigO.of_bound ((1 - (q₀ : ℝ)) / (q₀ : ℝ)) (Filter.Eventually.of_forall fun _ ↦ by
      change ‖(1 : ℝ) - (q₀ : ℝ)‖ ≤ ((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * ‖(q₀ : ℝ)‖
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hq₀.2.le), Real.norm_of_nonneg hq₀.1.le,
        div_mul_cancel₀ _ hq₀.1.ne']),
   by change 0 < bernoulliChiSq 1 (q₀ : ℝ); rw [bernoulliChiSq_def]
      exact div_pos (sq_pos_of_pos (sub_pos.mpr hq₀.2)) (mul_pos hq₀.1 (sub_pos.mpr hq₀.2))⟩

/-- Dense complete-bipartite Impossible region (`p = 1`, `q₀ ∈ (0, 1)`): for every polynomial gap
`ε > 0`, there exists `c₀ > 0` depending only on `(q₀, ε)` such that whenever
`max(kR^2, kL^2) = O(n^(1 - ε))` and `min(kR, kL) ≤ c₀ * log n` eventually, eventual
`1 / 2 < optimalTestRisk` holds and strong detection is impossible. -/
theorem denseCompleteBipartite_impossible {q₀ : unitInterval}
    (hq₀ : (q₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ > (0 : ℝ), ∀ {kR kL : ℕ → ℕ},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))
        (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)) →
      (∀ᶠ n : ℕ in Filter.atTop, (min (kR n) (kL n) : ℝ) ≤ c₀ * Real.log (n : ℝ)) →
      (∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < optimalTestRisk (binomialRandomMeasure (Fin n) q₀)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) 1 q₀)) ∧
        StrongDetectionImpossible (fun n ↦ binomialRandomMeasure (Fin n) q₀)
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) 1 q₀) := by
  rcases dense_impossibility_of_polyLess hε (dense_complete_chiSq_aux hq₀).2 with ⟨c₀, hc₀, hImp⟩
  exact ⟨c₀, hc₀, fun hkPos hSmallK hMinLog ↦
    hImp hkPos (Filter.Eventually.of_forall fun _ ↦ hq₀) hSmallK
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hMinLog⟩

/-- Dense complete-bipartite Hard region (`p = 1`, `q₀ ∈ (0, 1)`): there exists `C₀ > 0` depending
only on `q₀` such that whenever `kR + kL = o(n)`, `max(kR^2, kL^2) ≪ n`, and
`min(kR, kL) ≥ C₀ * log n` eventually, `scanTest` achieves deterministic strong detection while
`IsLowDegreeHard` holds for all degree schedules `D(n) ≤ C * (log n)^(1 + ε)` (`ε ∈ (0, 1)`). -/
theorem denseCompleteBipartite_hard {q₀ : unitInterval}
    (hq₀ : (q₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₀ > (0 : ℝ), ∀ {kR kL : ℕ → ℕ},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) →
      IsPolyLess (fun n : ℕ ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))
        (fun n : ℕ ↦ (n : ℝ)) →
      (∀ᶠ n : ℕ in Filter.atTop, C₀ * Real.log (n : ℝ) ≤ (min (kR n) (kL n) : ℝ)) →
      AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) q₀)
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) 1 q₀)
          (fun n ↦ scanTest (Fin n) (kR n) (kL n) (scanThreshold (kR n) (kL n) 1 q₀)) ∧
        ∀ (D : ℕ → ℕ) {ε C : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → 0 < C →
          (∀ᶠ n : ℕ in Filter.atTop, (D n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 + ε)) →
          IsLowDegreeHard (fun _ ↦ q₀)
            (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) 1 q₀) D := by
  have hM : (0 : ℝ) ≤ (1 - (q₀ : ℝ)) / (q₀ : ℝ) :=
    div_nonneg (sub_nonneg.mpr hq₀.2.le) hq₀.1.le
  rcases dense_scanTest_strongDetection hM hq₀.2 (dense_complete_chiSq_aux hq₀).2 with
    ⟨C₀, hC₀, hScan⟩
  refine ⟨C₀, hC₀, fun hkPos hSmall hSmallK hMinLog ↦ ⟨?_, ?_⟩⟩
  · refine hScan hkPos hSmall (Filter.Eventually.of_forall fun _ ↦ ⟨hq₀.1, hq₀.2.le⟩)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      (Filter.Eventually.of_forall fun _ ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hMinLog
    change (1 : ℝ) - (q₀ : ℝ) ≤ ((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (q₀ : ℝ)
    rw [div_mul_cancel₀ _ hq₀.1.ne']
  · exact fun D _ _ hε hC hD ↦ theorem_gap_dense_upper_polylog hq₀.1 hq₀.2
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩) hSmallK hε hC hD

/-- Dense complete-bipartite Easy region (`p = 1`, `q₀ ∈ (0, 1)`): when `kR + kL = o(n)` and
`n ≪ max(kR^2, kL^2)`, `maxDegTest` achieves strong detection and a constant-degree likelihood
ratio has diverging norm. -/
theorem denseCompleteBipartite_easy {kR kL : ℕ → ℕ} {q₀ : unitInterval}
    (hq₀ : (q₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hLargeK : IsPolyLess (fun n : ℕ ↦ (n : ℝ))
      (fun n : ℕ ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))) :
    AchievesStrongDetectionDet (fun n ↦ binomialRandomMeasure (Fin n) q₀)
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) 1 q₀)
        (fun n ↦ maxDegTest (Fin n) (maxDegThreshold n (kR n) (kL n) 1 q₀)) ∧
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) q₀)
        (lowDegreeLikelihoodRatio q₀
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) 1 q₀) D))
        Filter.atTop Filter.atTop := by
  rcases dense_complete_chiSq_aux hq₀ with ⟨hDiffO, hChiPos⟩
  rcases isPolyLess_iff.mp hLargeK with ⟨ε, hε, hO⟩
  exact ⟨dense_maxDegTest_strongDetection_of_isPolyLess hkPos hSmall
    (Filter.Eventually.of_forall fun _ ↦ ⟨hq₀.1, hq₀.2.le⟩)
    ⟨(q₀ : ℝ), hq₀.2, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩ hDiffO
    ⟨_, hChiPos, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
    (isPolyLess_iff.mpr ⟨ε, hε, hO.congr' .rfl
      (Filter.Eventually.of_forall fun n ↦ by dsimp only; rw [max_natCast_sq_eq])⟩),
    theorem_gap_dense_converse_of_bounds hq₀.1 hq₀.2 (sub_pos.mpr hq₀.2) hkPos hSmall
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl, by simp⟩) hLargeK⟩

end DenseCompleteBipartite

end Papers.arxiv_2302_03658
