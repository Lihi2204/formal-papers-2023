module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2303_09196.Distortion

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Empirical CVaR Order-Statistic Representation, Biased CVaR, and Calibration Bound

Rockafellar–Uryasev empirical CVaR order-statistic identity (Lemma 3, `lem:cvar-rewritten`,
Appendix A), $\bar{\mathrm{CVaR}}$ weight vector `cvarWeights` (`eq:cvar-weights`), affine CVaR
identity (`preliminaries.tex`), finite-sample chance bound (`eq:calibration-cvar`), and the
counterexample showing that `cvarWeights` leaves the simplex when the omitted upper bound
$\gamma \le 1$ fails.

## Source correspondence

- `content/preliminaries.tex`, Appendix A, `\label{app:cvar}` (lines 57–110):
  - `\label{eq:cvar-definition}` and Lemma 3 (`\label{lem:cvar-rewritten}`): `empiricalCVaRObj`,
    `empiricalCVaR`, `empiricalCVaR_eq_of_Ioo`, `empiricalCVaR_zero`,
    `one_sub_mul_empiricalCVaR_eq`, `biasedCVaR_eq_affine_cvar`.
- `content/statistics.tex`, Section `\label{sec:calibration}`:
  - `\label{eq:cvar-weights}`, `\label{eq:biased-cvar}`, and `\label{eq:calibration-cvar}`
    (lines 310–326): `cvarInnerWeights`, `cvarWeights`,
    `cvarWeights_mem_simplex_inter_monotoneCone`, `biasedCVaR`, `biasedCVaR_chance_bound`.

## Formalization note

In `content/statistics.tex` (lines 311–325), `\label{eq:cvar-weights}` and
`\label{eq:calibration-cvar}` assume only $\gamma \ge 1/(n-1)$, omitting the upper bound
$\gamma \le 1$. For $n = 3$ and $\gamma = 3/2 \ge 1/2$, `cvarWeights 2 (3 / 2)` puts mass `3 / 2`
at its last coordinate and fails to belong to `simplex 3` (`cvarWeights_not_mem_simplex_of_one_lt`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set Topology

namespace Papers.arxiv_2303_09196

/-! ### Empirical CVaR order-statistic identity (Lemma 3, `lem:cvar-rewritten`, Appendix A) -/

section EmpiricalCVaR

/-- Rockafellar–Uryasev threshold objective for empirical CVaR (`eq:cvar-definition`):
`τ + ((1 - γ) * n)⁻¹ * ∑ i, max (x i - τ) 0`. -/
def empiricalCVaRObj (n : ℕ) (γ : ℝ) (x : Fin n → ℝ) (τ : ℝ) : ℝ :=
  τ + ((1 - γ) * n)⁻¹ * ∑ i : Fin n, max (x i - τ) 0

/-- Definitional unfolding of `empiricalCVaRObj`. -/
lemma empiricalCVaRObj_def (n : ℕ) (γ : ℝ) (x : Fin n → ℝ) :
    empiricalCVaRObj n γ x = fun τ ↦ τ + ((1 - γ) * n)⁻¹ * ∑ i : Fin n, max (x i - τ) 0 := rfl

/-- Pointwise evaluation of `empiricalCVaRObj`. -/
@[simp]
lemma empiricalCVaRObj_apply (n : ℕ) (γ : ℝ) (x : Fin n → ℝ) (τ : ℝ) :
    empiricalCVaRObj n γ x τ = τ + ((1 - γ) * n)⁻¹ * ∑ i : Fin n, max (x i - τ) 0 := rfl

/-- Empirical conditional value-at-risk (`eq:cvar-definition`):
$\mathrm{CVaR}_n^\gamma[x] = \inf_\tau \{\tau + \frac{1}{(1 - \gamma)n} \sum_{i=1}^n [x_i -
\tau]_+\}$. -/
def empiricalCVaR (n : ℕ) (γ : ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf (Set.range (empiricalCVaRObj n γ x))

/-- Definitional unfolding of `empiricalCVaR`. -/
lemma empiricalCVaR_def (n : ℕ) (γ : ℝ) (x : Fin n → ℝ) :
    empiricalCVaR n γ x = sInf (Set.range (empiricalCVaRObj n γ x)) := rfl

private lemma mul_le_max_zero {α u : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : α * u ≤ max u 0 := by
  rcases le_total u 0 with hu | hu
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 hu).trans (le_max_right u 0)
  · exact (mul_le_of_le_one_left hu h1).trans (le_max_left u 0)

private lemma sum_ite_gt_const {m : ℕ} (d : ℕ) (hd : d ≤ m + 1) :
    (∑ i : Fin (m + 1), if d ≤ i.1 then (1 : ℝ) else 0) = ((m + 1 : ℕ) : ℝ) - (d : ℝ) := by
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun i : Fin (m + 1) ↦ d ≤ i.1).card = (m + 1) - d := by
    rw [← Nat.card_Ico d (m + 1)]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hr).1⟩, rfl⟩)
  rw [hcard, Nat.cast_sub hd]

private lemma sum_comp_orderStatistic_cvar {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ j : Fin n, f (x j) = ∑ j : Fin n, f (TauCeti.orderStatistic j x) := by
  simp only [TauCeti.orderStatistic_def]
  exact (Equiv.sum_comp (Tuple.sort x) (fun j ↦ f (x j))).symm

/-- **Lemma 3 (`lem:cvar-rewritten`, positive-level form)**: for `n = m + 1` and
`γ ∈ Set.Ioo (0 : ℝ) 1`, with `d = Nat.ceil ((m + 1 : ℝ) * γ)` (`1 ≤ d ≤ m + 1` and
`k = ⟨d - 1, _⟩ : Fin (m + 1)`),
$\mathrm{CVaR}_{m+1}^\gamma[x] = \frac{1}{1-\gamma}\left(\left(\frac{d}{m+1}-\gamma\right)
x_{(d)} + \sum_{i = d+1}^{m+1} \frac{x_{(i)}}{m+1}\right)$. -/
theorem empiricalCVaR_eq_of_Ioo {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (x : Fin (m + 1) → ℝ) :
    let d : ℕ := Nat.ceil (((m + 1 : ℕ) : ℝ) * γ)
    have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (mul_pos (by positivity) hγ0)).ne'
    have hd_le : d ≤ m + 1 := Nat.ceil_le.mpr (by
      have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      simpa using mul_le_of_le_one_right hm hγ1.le)
    let k : Fin (m + 1) := ⟨d - 1, by omega⟩
    (1 - γ) * empiricalCVaR (m + 1) γ x =
      ((d : ℝ) / ((m + 1 : ℕ) : ℝ) - γ) * TauCeti.orderStatistic k x +
        ∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x / ((m + 1 : ℕ) : ℝ)
          else 0 := by
  intro d hd_pos hd_le k
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by positivity
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  let α : ℝ := (d : ℝ) - n * γ
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.le_ceil _)
  have hα1 : α ≤ 1 := by
    have hlt : (d : ℝ) < n * γ + 1 := Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hγ0.le)
    linarith
  let rhs : ℝ :=
    ((d : ℝ) / n - γ) * TauCeti.orderStatistic k x +
      ∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x / n else 0
  have hobj_ge : ∀ τ : ℝ, rhs ≤ (1 - γ) * empiricalCVaRObj (m + 1) γ x τ := fun τ ↦ by
    have hterm_sum : α * (TauCeti.orderStatistic k x - τ) +
          (∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x - τ else 0) ≤
        ∑ i : Fin (m + 1), max (x i - τ) 0 := by
      rw [sum_comp_orderStatistic_cvar x (fun v ↦ max (v - τ) 0)]
      have hsing : α * (TauCeti.orderStatistic k x - τ) =
          ∑ i : Fin (m + 1), if i = k then α * (TauCeti.orderStatistic k x - τ) else 0 := by
        simp
      have hpoint : ∀ i : Fin (m + 1),
          (if i = k then α * (TauCeti.orderStatistic k x - τ) else 0) +
            (if d ≤ i.1 then TauCeti.orderStatistic i x - τ else 0) ≤
            max (TauCeti.orderStatistic i x - τ) 0 := fun i ↦ by
        by_cases hik : i = k
        · subst hik
          have hk_lt : ¬ (d ≤ k.1) := by dsimp [k]; omega
          simp only [↓reduceIte, hk_lt, add_zero]
          exact mul_le_max_zero hα0 hα1
        · by_cases hdi : d ≤ i.1
          · simp only [hik, ↓reduceIte, zero_add, hdi]
            exact le_max_left _ _
          · simp only [hik, ↓reduceIte, hdi, add_zero]
            exact le_max_right _ _
      rw [hsing, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hpoint i
    have hsplit : ∑ i : Fin (m + 1), (if d ≤ i.1 then TauCeti.orderStatistic i x - τ else 0) =
        (∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x else 0) -
          (n - (d : ℝ)) * τ := by
      have hsub : (fun i : Fin (m + 1) ↦ if d ≤ i.1 then TauCeti.orderStatistic i x - τ else 0) =
          fun i ↦ (if d ≤ i.1 then TauCeti.orderStatistic i x else 0) -
            (if d ≤ i.1 then τ else 0) := by
        ext i; split_ifs <;> ring
      rw [hsub, Finset.sum_sub_distrib]
      congr 1
      have hconst : (∑ i : Fin (m + 1), if d ≤ i.1 then τ else 0) =
          (∑ i : Fin (m + 1), if d ≤ i.1 then (1 : ℝ) else 0) * τ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hconst, sum_ite_gt_const d hd_le]
    have hmul : (1 - γ) * empiricalCVaRObj (m + 1) γ x τ =
        (1 - γ) * τ + n⁻¹ * ∑ i : Fin (m + 1), max (x i - τ) 0 := by
      simp only [empiricalCVaRObj, n]
      field_simp [h1γ_pos.ne', hn_pos.ne']
    have hge_rhs : rhs = (1 - γ) * τ + n⁻¹ * (α * (TauCeti.orderStatistic k x - τ) +
        ((∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x else 0) -
          (n - (d : ℝ)) * τ)) := by
      have hrhs_rew : rhs = n⁻¹ * (α * TauCeti.orderStatistic k x +
          ∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x else 0) := by
        dsimp only [rhs, α]
        have h1 : ((d : ℝ) / n - γ) * TauCeti.orderStatistic k x =
            n⁻¹ * (((d : ℝ) - n * γ) * TauCeti.orderStatistic k x) := by
          field_simp [hn_pos.ne']
        have h2 : (∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x / n else 0) =
            n⁻¹ * ∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [h1, h2, mul_add]
      rw [hrhs_rew]
      dsimp only [α]
      field_simp [hn_pos.ne']
      ring
    rw [hmul, hge_rhs]
    refine add_le_add_right ?_ _
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
    rw [← hsplit]
    exact hterm_sum
  have hatt : (1 - γ) * empiricalCVaRObj (m + 1) γ x (TauCeti.orderStatistic k x) = rhs := by
    let s := TauCeti.orderStatistic k x
    have hsum_att : ∑ i : Fin (m + 1), max (x i - s) 0 =
        ∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x - s else 0 := by
      rw [sum_comp_orderStatistic_cvar x (fun v ↦ max (v - s) 0)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hdi : d ≤ i.1
      · have hki : k ≤ i := by rw [Fin.le_iff_val_le_val]; dsimp [k]; omega
        have hle : s ≤ TauCeti.orderStatistic i x := by
          simp only [s, TauCeti.orderStatistic_def]
          exact Tuple.monotone_sort x hki
        simp [hdi, max_eq_left (sub_nonneg.mpr hle)]
      · have hik : i ≤ k := by rw [Fin.le_iff_val_le_val]; dsimp [k]; omega
        have hle : TauCeti.orderStatistic i x ≤ s := by
          simp only [s, TauCeti.orderStatistic_def]
          exact Tuple.monotone_sort x hik
        simp [hdi, max_eq_right (sub_nonpos.mpr hle)]
    have hsplit : ∑ i : Fin (m + 1), (if d ≤ i.1 then TauCeti.orderStatistic i x - s else 0) =
        (∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x else 0) -
          (n - (d : ℝ)) * s := by
      have hsub : (fun i : Fin (m + 1) ↦ if d ≤ i.1 then TauCeti.orderStatistic i x - s else 0) =
          fun i ↦ (if d ≤ i.1 then TauCeti.orderStatistic i x else 0) -
            (if d ≤ i.1 then s else 0) := by
        ext i; split_ifs <;> ring
      rw [hsub, Finset.sum_sub_distrib]
      congr 1
      have hconst : (∑ i : Fin (m + 1), if d ≤ i.1 then s else 0) =
          (∑ i : Fin (m + 1), if d ≤ i.1 then (1 : ℝ) else 0) * s := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hconst, sum_ite_gt_const d hd_le]
    have hmul : (1 - γ) * empiricalCVaRObj (m + 1) γ x s =
        (1 - γ) * s + n⁻¹ * ∑ i : Fin (m + 1), max (x i - s) 0 := by
      simp only [empiricalCVaRObj, n]
      field_simp [h1γ_pos.ne', hn_pos.ne']
    rw [hmul, hsum_att, hsplit]
    dsimp only [rhs]
    have hsum_div : (∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x / n else 0) =
        n⁻¹ * ∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_div]
    field_simp [hn_pos.ne']
    ring
  have hinf_eq : empiricalCVaR (m + 1) γ x =
      empiricalCVaRObj (m + 1) γ x (TauCeti.orderStatistic k x) := by
    apply le_antisymm
    · refine csInf_le (s := Set.range (empiricalCVaRObj (m + 1) γ x)) ⟨rhs / (1 - γ), ?_⟩
        ⟨TauCeti.orderStatistic k x, rfl⟩
      rintro _ ⟨τ, rfl⟩
      exact (div_le_iff₀ h1γ_pos).mpr (by rw [mul_comm]; exact hobj_ge τ)
    · refine le_csInf (s := Set.range (empiricalCVaRObj (m + 1) γ x))
        ⟨_, TauCeti.orderStatistic k x, rfl⟩ ?_
      rintro _ ⟨τ, rfl⟩
      have hdiv : empiricalCVaRObj (m + 1) γ x (TauCeti.orderStatistic k x) ≤
          empiricalCVaRObj (m + 1) γ x τ :=
        le_of_mul_le_mul_left (hatt.trans_le (hobj_ge τ)) h1γ_pos
      exact hdiv
  rw [hinf_eq, hatt]

/-- **Lemma 3 (`lem:cvar-rewritten`, zero-level form)**: at `γ = 0`, `empiricalCVaR (m + 1) 0 x`
recovers the sample average $\frac{1}{m + 1} \sum_{i} x_i$. -/
theorem empiricalCVaR_zero {m : ℕ} (x : Fin (m + 1) → ℝ) :
    empiricalCVaR (m + 1) 0 x = (∑ i : Fin (m + 1), x i) / ((m + 1 : ℕ) : ℝ) := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by positivity
  let s : ℝ := TauCeti.orderStatistic 0 x
  have hge : ∀ τ : ℝ, (∑ i : Fin (m + 1), x i) / n ≤ empiricalCVaRObj (m + 1) 0 x τ := fun τ ↦ by
    simp only [empiricalCVaRObj, sub_zero, one_mul]
    have hsum : ∑ i : Fin (m + 1), (x i - τ) ≤ ∑ i : Fin (m + 1), max (x i - τ) 0 :=
      Finset.sum_le_sum fun i _ ↦ le_max_left _ _
    have hlin : ∑ i : Fin (m + 1), (x i - τ) = (∑ i : Fin (m + 1), x i) - n * τ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, n]
    rw [hlin] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    have hcancel : n⁻¹ * ((∑ i : Fin (m + 1), x i) - n * τ) = (∑ i : Fin (m + 1), x i) / n - τ := by
      field_simp [hn_pos.ne']
    linarith
  have hatt : empiricalCVaRObj (m + 1) 0 x s = (∑ i : Fin (m + 1), x i) / n := by
    simp only [empiricalCVaRObj, sub_zero, one_mul]
    have hsum : ∑ i : Fin (m + 1), max (x i - s) 0 = ∑ i : Fin (m + 1), (x i - s) := by
      rw [sum_comp_orderStatistic_cvar x (fun v ↦ max (v - s) 0),
        sum_comp_orderStatistic_cvar x (fun v ↦ v - s)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : s ≤ TauCeti.orderStatistic i x := by
        simp only [s, TauCeti.orderStatistic_def]
        exact Tuple.monotone_sort x (Fin.zero_le i)
      exact max_eq_left (sub_nonneg.mpr hle)
    rw [hsum]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    change s + n⁻¹ * ((∑ i : Fin (m + 1), x i) - n * s) = (∑ i : Fin (m + 1), x i) / n
    field_simp [hn_pos.ne']
    ring
  apply le_antisymm
  · exact (csInf_le (s := Set.range (empiricalCVaRObj (m + 1) 0 x))
      ⟨(∑ i, x i) / n, by rintro _ ⟨τ, rfl⟩; exact hge τ⟩ ⟨s, rfl⟩).trans_eq hatt
  · exact le_csInf (s := Set.range (empiricalCVaRObj (m + 1) 0 x))
      ⟨_, s, rfl⟩ (by rintro _ ⟨τ, rfl⟩; exact hge τ)

/-- At `γ = 1`, the Rockafellar–Uryasev formula `empiricalCVaRObj n 1 x τ = τ` has range `Set.univ`,
so its real `sInf` equals `0`. -/
theorem empiricalCVaR_one (n : ℕ) (x : Fin n → ℝ) :
    empiricalCVaR n 1 x = 0 := by
  have hrange : Set.range (empiricalCVaRObj n 1 x) = Set.univ := by
    ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ⟨y, ?_⟩⟩
    simp [empiricalCVaRObj_apply]
  rw [empiricalCVaR_def, hrange, Real.sInf_univ]

/-- **Lemma 3 (`lem:cvar-rewritten`, unified `[0, 1]` identity)**: for `γ ∈ Set.Icc (0 : ℝ) 1`,
$(1 - \gamma) \mathrm{CVaR}_{m+1}^\gamma[x]$ equals the distortion-risk representation
$\left(\frac{d}{m+1} - \gamma\right) x_{(d)} + \sum_{i = d+1}^{m+1} \frac{x_{(i)}}{m+1}$ with
$d = \lceil (m+1)\gamma \rceil$ (at $\gamma = 1$, both sides equal $0$). -/
theorem one_sub_mul_empiricalCVaR_eq {m : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin (m + 1) → ℝ) :
    let d : ℕ := Nat.ceil (((m + 1 : ℕ) : ℝ) * γ)
    (1 - γ) * empiricalCVaR (m + 1) γ x =
      (if h : 0 < d then
        ((d : ℝ) / ((m + 1 : ℕ) : ℝ) - γ) * TauCeti.orderStatistic ⟨d - 1, by
          have hd_le : d ≤ m + 1 := Nat.ceil_le.mpr (by
            have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
            simpa using mul_le_of_le_one_right hm hγ.2)
          omega⟩ x
      else 0) +
        ∑ i : Fin (m + 1), if d ≤ i.1 then TauCeti.orderStatistic i x / ((m + 1 : ℕ) : ℝ)
          else 0 := by
  intro d
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · have hd0 : d = 0 := by simp [d]
    simp only [hd0, lt_self_iff_false, ↓reduceDIte, Nat.zero_le, ↓reduceIte, zero_add,
      sub_zero, one_mul, empiricalCVaR_zero, Finset.sum_div]
    exact sum_comp_orderStatistic_cvar x (fun v ↦ v / ((m + 1 : ℕ) : ℝ))
  · rcases eq_or_lt_of_le hγ.2 with rfl | hγ1
    · have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd_eq : d = m + 1 := by simp only [d, mul_one]; exact Nat.ceil_natCast (m + 1)
      have hsum0 : (∑ i : Fin (m + 1),
          if d ≤ i.1 then TauCeti.orderStatistic i x / ((m + 1 : ℕ) : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : ¬ (d ≤ i.1) := by rw [hd_eq]; exact Nat.not_le.mpr i.2
        simp [hnot]
      have hzero : (d : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 0 := by
        rw [hd_eq, div_self hm_ne, sub_self]
      rw [hsum0, add_zero, sub_self, zero_mul]
      split_ifs
      · rw [hzero, zero_mul]
      · rfl
    · have hd_pos : 0 < d := Nat.ceil_pos.mpr (mul_pos (by positivity) hγ_pos)
      simpa only [hd_pos, ↓reduceDIte] using empiricalCVaR_eq_of_Ioo hγ_pos hγ1 x

/-- **Bridge to `ProbabilityTheory.rockafellarUryasevObj`**: `empiricalCVaRObj (m + 1) γ x τ`
equals the Rockafellar–Uryasev objective of the empirical pushforward under the uniform measure
`uniformOn Set.univ` on `Fin (m + 1)`. -/
theorem empiricalCVaRObj_eq_rockafellarUryasevObj (m : ℕ) (γ : ℝ) (x : Fin (m + 1) → ℝ)
    (τ : ℝ) :
    empiricalCVaRObj (m + 1) γ x τ =
      ProbabilityTheory.rockafellarUryasevObj
        ((uniformOn (Set.univ : Set (Fin (m + 1)))).map x) γ τ := by
  have hcont : Continuous fun y : ℝ ↦ max (y - τ) 0 :=
    (continuous_id.sub continuous_const).max continuous_const
  have hmap : ∫ y, max (y - τ) 0 ∂((uniformOn (Set.univ : Set (Fin (m + 1)))).map x) =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), max (x i - τ) 0 := by
    rw [integral_map (measurable_of_finite x).aemeasurable hcont.aestronglyMeasurable,
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
  rw [empiricalCVaRObj_apply, ProbabilityTheory.rockafellarUryasevObj_apply, hmap, mul_inv]
  ring

/-- **Bridge to `ProbabilityTheory.rvExpectedShortfall`**: for `γ ∈ Set.Ico (0 : ℝ) 1`,
`empiricalCVaR (m + 1) γ x` equals `rvExpectedShortfall` of `x` under `uniformOn Set.univ`. -/
theorem empiricalCVaR_eq_rvExpectedShortfall {m : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (x : Fin (m + 1) → ℝ) :
    empiricalCVaR (m + 1) γ x =
      ProbabilityTheory.rvExpectedShortfall (uniformOn (Set.univ : Set (Fin (m + 1)))) γ x := by
  let P : Measure (Fin (m + 1)) := uniformOn (Set.univ : Set (Fin (m + 1)))
  have hP_eq : P = Measure.uniformOfFinset Finset.univ := by
    dsimp only [P]; rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  have hP_prob : IsProbabilityMeasure P := by rw [hP_eq]; infer_instance
  have hx_aem : AEMeasurable x P := (measurable_of_finite x).aemeasurable
  have hPx_prob : IsProbabilityMeasure (P.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx_aem).mpr hP_prob
  have hPx_int : Integrable id (P.map x) :=
    (integrable_map_measure aestronglyMeasurable_id hx_aem).mpr Integrable.of_finite
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · have hid : ∫ y : ℝ, y ∂(P.map x) = ∫ i, x i ∂P :=
      integral_map hx_aem aestronglyMeasurable_id
    rw [empiricalCVaR_zero, ProbabilityTheory.rvExpectedShortfall_apply,
      ProbabilityTheory.expectedShortfall_zero]
    change (∑ i, x i) / ((m + 1 : ℕ) : ℝ) = ∫ y : ℝ, y ∂(P.map x)
    rw [hid, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
      inv_mul_eq_div]
  · have hrange : Set.range (empiricalCVaRObj (m + 1) γ x) =
        Set.range (ProbabilityTheory.rockafellarUryasevObj (P.map x) γ) := by
      ext y; simp only [Set.mem_range]
      exact exists_congr fun τ ↦ by rw [empiricalCVaRObj_eq_rockafellarUryasevObj]
    rw [empiricalCVaR_def, hrange,
      (ProbabilityTheory.isLeast_range_rockafellarUryasevObj hPx_int ⟨hγ_pos, hγ.2⟩).csInf_eq,
      ProbabilityTheory.rvExpectedShortfall_apply]

/-- **Bridge to `ProbabilityTheory.finCVaR`**: for `γ ∈ Set.Ico (0 : ℝ) 1`,
`empiricalCVaR (m + 1) γ x` equals `finCVaR` with uniform probability weights on `Fin (m + 1)`. -/
theorem empiricalCVaR_eq_finCVaR {m : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (x : Fin (m + 1) → ℝ) :
    empiricalCVaR (m + 1) γ x =
      ProbabilityTheory.finCVaR (fun _ : Fin (m + 1) ↦ ((m + 1 : ℕ) : ℝ)⁻¹) γ x := by
  let q : Fin (m + 1) → ℝ := fun _ ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  have hq : ProbabilityTheory.IsProbDist q :=
    mem_simplex_iff_isProbDist.mp (barycenter_mem_simplex (Nat.succ_pos m))
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · rw [empiricalCVaR_zero, ProbabilityTheory.finCVaR_of_nonpos q le_rfl x,
      ← Finset.mul_sum, inv_mul_eq_div]
  · have hrange : Set.range (empiricalCVaRObj (m + 1) γ x) =
        Set.range (fun η : ℝ ↦ η + (1 - γ)⁻¹ * ∑ ω : Fin (m + 1), q ω * max (x ω - η) 0) := by
      ext y; simp only [Set.mem_range, empiricalCVaRObj_apply]
      refine exists_congr fun η ↦ ?_
      simp only [q, ← Finset.mul_sum, mul_inv, mul_comm ((1 - γ)⁻¹) _, mul_assoc]
    rw [empiricalCVaR_def, hrange,
      ← ProbabilityTheory.finCVaR_eq_sInf_rockafellarUryasev hq ⟨hγ_pos, hγ.2⟩ x]

/-- Closed-interval `[0, 1]` scaled bridge between `empiricalCVaR` and `ProbabilityTheory.finCVaR`
(at `γ = 1`, both sides vanish). -/
theorem one_sub_mul_empiricalCVaR_eq_finCVaR {m : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin (m + 1) → ℝ) :
    (1 - γ) * empiricalCVaR (m + 1) γ x =
      (1 - γ) * ProbabilityTheory.finCVaR (fun _ : Fin (m + 1) ↦ ((m + 1 : ℕ) : ℝ)⁻¹) γ x := by
  rcases eq_or_lt_of_le hγ.2 with rfl | hγ1
  · simp
  · rw [empiricalCVaR_eq_finCVaR ⟨hγ.1, hγ1⟩ x]

/-- **Grid bridge to `ProbabilityTheory.discreteCVaR`**: for `k : Fin (m + 1)`, at confidence
level `γ = (k.1 : ℝ) / ((m + 1 : ℕ) : ℝ)`, `empiricalCVaR (m + 1) γ x` equals
`ProbabilityTheory.discreteCVaR k x`. -/
theorem empiricalCVaR_div_eq_discreteCVaR {m : ℕ} (k : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    empiricalCVaR (m + 1) ((k.1 : ℝ) / ((m + 1 : ℕ) : ℝ)) x =
      ProbabilityTheory.discreteCVaR k x := by
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hscale : (1 - (k.1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) - (k.1 : ℝ) := by field_simp [hm_ne]
  have hrange : Set.range (empiricalCVaRObj (m + 1) ((k.1 : ℝ) / ((m + 1 : ℕ) : ℝ)) x) =
      Set.range (ProbabilityTheory.discreteRUObj k x) := by
    ext y
    simp only [Set.mem_range, empiricalCVaRObj_apply, ProbabilityTheory.discreteRUObj_apply, hscale]
  rw [empiricalCVaR_def, hrange, (ProbabilityTheory.isLeast_range_discreteRUObj k x).csInf_eq]

/-- **General `[0, 1]` bridge to `ProbabilityTheory.discreteCVaR`**: expresses
`(1 - γ) * empiricalCVaR (m + 1) γ x` in terms of `ProbabilityTheory.discreteCVaR` for all
`γ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem one_sub_mul_empiricalCVaR_eq_discreteCVaR {m : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin (m + 1) → ℝ) :
    let d : ℕ := Nat.ceil (((m + 1 : ℕ) : ℝ) * γ)
    (1 - γ) * empiricalCVaR (m + 1) γ x =
      if hd : d < m + 1 then
        (if h0 : 0 < d then
          ((d : ℝ) / ((m + 1 : ℕ) : ℝ) - γ) * TauCeti.orderStatistic ⟨d - 1, by omega⟩ x
        else 0) +
          (1 - (d : ℝ) / ((m + 1 : ℕ) : ℝ)) * ProbabilityTheory.discreteCVaR ⟨d, hd⟩ x
      else (1 - γ) * ProbabilityTheory.discreteCVaR (Fin.last m) x := by
  intro d
  have hd_le : d ≤ m + 1 := Nat.ceil_le.mpr (by
    have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    simpa using mul_le_of_le_one_right hm hγ.2)
  by_cases hd : d < m + 1
  · simp only [hd, ↓reduceDIte]
    rw [one_sub_mul_empiricalCVaR_eq hγ x]
    congr 1
    have hdiff : ((m + 1 : ℕ) : ℝ) - (d : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hd).ne'
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [ProbabilityTheory.discreteCVaR_apply]
    have hcoeff : (1 - (d : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) - (d : ℝ))⁻¹ =
        ((m + 1 : ℕ) : ℝ)⁻¹ := by field_simp [hm_ne, hdiff]
    rw [← mul_assoc, hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.le_def]
    split_ifs <;> ring
  · simp only [hd, ↓reduceDIte]
    rw [one_sub_mul_empiricalCVaR_eq hγ x]
    have hdeq : d = m + 1 := by omega
    have hpos : 0 < d := by omega
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum0 : (∑ i : Fin (m + 1),
        if d ≤ i.1 then TauCeti.orderStatistic i x / ((m + 1 : ℕ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : ¬ (d ≤ i.1) := by have := i.2; omega
      simp [this]
    have hdisc_last : ProbabilityTheory.discreteCVaR (Fin.last m) x =
        TauCeti.orderStatistic (Fin.last m) x := by
      rw [ProbabilityTheory.discreteCVaR_apply, Fin.val_last, Nat.cast_add, Nat.cast_one]
      have hdenom : ((m : ℝ) + 1 - (m : ℝ))⁻¹ = 1 := by rw [add_sub_cancel_left, inv_one]
      rw [hdenom, one_mul, Finset.sum_eq_single (Fin.last m)]
      · simp
      · intro j _ hj
        have hnot : ¬ (Fin.last m ≤ j) := fun h ↦ hj (le_antisymm (Fin.le_last j) h)
        simp [hnot]
      · simp
    have hidx : (⟨d - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [hdeq]
    have hleft : (if h : 0 < d then
        ((d : ℝ) / ((m + 1 : ℕ) : ℝ) - γ) * TauCeti.orderStatistic ⟨d - 1, by omega⟩ x
        else 0) = (1 - γ) * TauCeti.orderStatistic (Fin.last m) x := by
      simp only [hpos, ↓reduceDIte]
      have h1 : (d : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 := by rw [hdeq, div_self hm_ne]
      rw [h1, hidx]
    rw [hleft, hsum0, add_zero, hdisc_last]

end EmpiricalCVaR

/-! ### Biased CVaR weights, chance bound, and counterexample -/

section BiasedCVaR

/-- Inner weight vector on `Fin m` for $\bar{\mathrm{CVaR}}$ (`eq:cvar-weights`). -/
def cvarInnerWeights (m : ℕ) (γ : ℝ) (r : Fin m) : ℝ :=
  let d : ℕ := Nat.ceil ((m : ℝ) * γ)
  if r.1 + 1 < d then 0
  else if r.1 + 1 = d then (d : ℝ) / m - γ
  else (m : ℝ)⁻¹

/-- Weight vector $\mu^{(\gamma)} \in \mathbb{R}^{m+1}$ for $\bar{\mathrm{CVaR}}$
(`eq:cvar-weights`): $(0, \dots, 0, \frac{\lceil m \gamma \rceil}{m} - \gamma, \frac{1}{m}, \dots,
\frac{1}{m}, \gamma)$. -/
def cvarWeights (m : ℕ) (γ : ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (cvarInnerWeights m γ) γ

/-- Definitional unfolding of `cvarWeights`. -/
lemma cvarWeights_def (m : ℕ) (γ : ℝ) :
    cvarWeights m γ = Fin.snoc (cvarInnerWeights m γ) γ := rfl

/-- When `1 ≤ m` and `1 / m ≤ γ ≤ 1`, `cvarWeights m γ` belongs to
`simplex (m + 1) ∩ monotoneCone (m + 1)`. -/
theorem cvarWeights_mem_simplex_inter_monotoneCone {m : ℕ} (hm : 1 ≤ m) {γ : ℝ}
    (hγ_low : (m : ℝ)⁻¹ ≤ γ) (hγ_high : γ ≤ 1) :
    cvarWeights m γ ∈ simplex (m + 1) ∩ monotoneCone (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_pos : 0 < γ := (inv_pos.mpr hm_pos).trans_le hγ_low
  let d : ℕ := Nat.ceil ((m : ℝ) * γ)
  have hd_eq : Nat.ceil ((m : ℝ) * γ) = d := rfl
  have hd_pos : 1 ≤ d := by
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hm_pos hγ_pos)).ne'
  have hd_le : d ≤ m := Nat.ceil_le.mpr (by simpa using mul_le_of_le_one_right hm_pos.le hγ_high)
  have hd_ge : 0 ≤ (d : ℝ) / m - γ := by
    rw [sub_nonneg, le_div_iff₀ hm_pos, mul_comm]
    exact Nat.le_ceil _
  have hd_le_inv : (d : ℝ) / m - γ ≤ (m : ℝ)⁻¹ := by
    have hlt : (d : ℝ) < (m : ℝ) * γ + 1 := Nat.ceil_lt_add_one (mul_nonneg hm_pos.le hγ_pos.le)
    rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]
    have hmul : (γ + (m : ℝ)⁻¹) * (m : ℝ) = (m : ℝ) * γ + 1 := by
      rw [add_mul, mul_comm γ _, inv_mul_cancel₀ hm_pos.ne']
    linarith
  have hinner_nn : ∀ r : Fin m, 0 ≤ cvarInnerWeights m γ r := fun r ↦ by
    dsimp only [cvarInnerWeights]
    rw [hd_eq]
    split_ifs
    · exact le_rfl
    · exact hd_ge
    · exact inv_nonneg.mpr hm_pos.le
  have hinner_mono : Monotone (cvarInnerWeights m γ) := by
    intro a b hab
    have hab' : a.1 + 1 ≤ b.1 + 1 := Nat.add_le_add_right hab 1
    dsimp only [cvarInnerWeights]
    rw [hd_eq]
    split_ifs <;> first | exact le_rfl | exact hd_ge | exact hd_le_inv |
      exact inv_nonneg.mpr hm_pos.le | omega
  have hinner_sum : ∑ r : Fin m, cvarInnerWeights m γ r = 1 - γ := by
    let k0 : Fin m := ⟨d - 1, by omega⟩
    have hsum_split : (∑ r : Fin m, cvarInnerWeights m γ r) =
        cvarInnerWeights m γ k0 + ∑ r ∈ Finset.univ.erase k0, cvarInnerWeights m γ r :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)).symm
    have hk0_val : k0.1 + 1 = d := by dsimp [k0]; omega
    have hk0_eq : cvarInnerWeights m γ k0 = (d : ℝ) / m - γ := by
      dsimp only [cvarInnerWeights]
      rw [hd_eq]
      split_ifs <;> first | rfl | omega
    have hrest_eq : ∑ r ∈ Finset.univ.erase k0, cvarInnerWeights m γ r =
        ((m - d : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
      have hsub : ∀ r ∈ Finset.univ.erase k0,
          cvarInnerWeights m γ r = if d < r.1 + 1 then (m : ℝ)⁻¹ else 0 := fun r hr ↦ by
        have hne : r ≠ k0 := (Finset.mem_erase.mp hr).1
        have hne_val : r.1 + 1 ≠ d := fun heq ↦ hne (Fin.ext (by dsimp [k0]; omega))
        dsimp only [cvarInnerWeights]
        rw [hd_eq]
        split_ifs <;> first | rfl | omega
      rw [Finset.sum_congr rfl hsub]
      let g : Fin m → ℝ := fun r ↦ if d < r.1 + 1 then (m : ℝ)⁻¹ else 0
      have hzero_k0 : g k0 = 0 := by dsimp [g]; split_ifs <;> first | rfl | omega
      have hadd := Finset.add_sum_erase Finset.univ g (Finset.mem_univ k0)
      change g k0 + ∑ r ∈ Finset.univ.erase k0, g r = ∑ r, g r at hadd
      rw [hzero_k0, zero_add] at hadd
      change ∑ r ∈ Finset.univ.erase k0, g r = _
      rw [hadd]
      have hfilt : (Finset.univ.filter fun r : Fin m ↦ d < r.1 + 1).card = m - d := by
        rw [← Nat.card_Ico d m]
        refine Finset.card_bij (fun r _ ↦ r.1)
          (fun r hr ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hr).2; omega, r.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun u hu ↦ ⟨⟨u, (Finset.mem_Ico.mp hu).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.lt_succ_of_le (Finset.mem_Ico.mp hu).1⟩, rfl⟩)
      simp only [g, Finset.sum_ite, Finset.sum_const, hfilt, nsmul_eq_mul, mul_zero, add_zero]
    rw [hsum_split, hk0_eq, hrest_eq, Nat.cast_sub hd_le]
    field_simp [hm_pos.ne']
    ring
  rw [Set.mem_inter_iff, mem_simplex_iff]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun a b hab ↦ ?_⟩
  · induction i using Fin.lastCases with
    | last => simp [cvarWeights, hγ_pos.le]
    | cast r => simp [cvarWeights, hinner_nn r]
  · simp [cvarWeights, Fin.sum_univ_castSucc, hinner_sum]
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_rfl
      | cast r =>
        simp only [cvarWeights, Fin.snoc_castSucc, Fin.snoc_last]
        have hr_le : r ≤ ⟨m - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        refine (hinner_mono hr_le).trans ?_
        have hlast_val : (⟨m - 1, by omega⟩ : Fin m).1 + 1 = m := by simp; omega
        dsimp only [cvarInnerWeights]
        rw [hd_eq, hlast_val]
        split_ifs with h1 h2
        · omega
        · have hdm : d = m := h2.symm
          have hhalf : 1 / 2 ≤ γ := by
            rcases eq_or_lt_of_le hm with rfl | hm2
            · have : (1 : ℝ) ≤ γ := by simpa using hγ_low
              linarith
            · have hlt : (m : ℝ) - 1 < (m : ℝ) * γ := by
                have hlt_nat : m - 1 < Nat.ceil ((m : ℝ) * γ) := by
                  rw [hd_eq, hdm]; exact Nat.sub_lt hm zero_lt_one
                have hlt_real := Nat.lt_ceil.mp hlt_nat
                rwa [Nat.cast_sub hm, Nat.cast_one] at hlt_real
              have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
              nlinarith
          rw [hdm, div_self hm_pos.ne']
          linarith
        · exact hγ_low
    | cast rb =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last rb))
      | cast ra =>
        simp only [cvarWeights, Fin.snoc_castSucc]
        exact hinner_mono (Fin.castSucc_le_castSucc_iff.mp hab)

/-- At `γ = 1` and `1 ≤ m`, `cvarWeights m 1` reduces to `Pi.single (Fin.last m) 1`. -/
theorem cvarWeights_one {m : ℕ} (hm : 1 ≤ m) :
    cvarWeights m 1 = Pi.single (Fin.last m) (1 : ℝ) := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_eq : Nat.ceil ((m : ℝ) * 1) = m := by rw [mul_one]; exact Nat.ceil_natCast m
  ext i
  induction i using Fin.lastCases with
  | last => simp [cvarWeights_def]
  | cast r =>
    simp only [cvarWeights_def, Fin.snoc_castSucc, Pi.single_eq_of_ne (Fin.castSucc_lt_last r).ne]
    dsimp only [cvarInnerWeights]
    rw [hd_eq]
    split_ifs with h1 h2
    · rfl
    · rw [div_self hm_ne, sub_self]
    · exfalso; have := r.2; omega

/-- Closed-form prefix sum of `cvarWeights m γ` for `1 ≤ m` and `γ ∈ Set.Icc (1 / (m : ℝ)) 1`:
$\sum_{i=1}^{r+1} \mu_i^{(\gamma)} = \max\left(\frac{r+1}{m} - \gamma, 0\right)$ for all
`r : Fin m`. -/
theorem sum_Iic_cvarWeights_castSucc {m : ℕ} (hm : 1 ≤ m) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (1 / (m : ℝ)) 1) (r : Fin m) :
    ∑ i ∈ Finset.Iic r.castSucc, cvarWeights m γ i =
      max (((r.1 + 1 : ℕ) : ℝ) / (m : ℝ) - γ) 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_pos : 0 < γ := (div_pos one_pos hm_pos).trans_le hγ.1
  let d : ℕ := Nat.ceil ((m : ℝ) * γ)
  have hd_eq : Nat.ceil ((m : ℝ) * γ) = d := rfl
  have hd_pos : 1 ≤ d :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hm_pos hγ_pos)).ne'
  have hd_le : d ≤ m := Nat.ceil_le.mpr (by simpa using mul_le_of_le_one_right hm_pos.le hγ.2)
  have hIic : Finset.Iic r.castSucc = (Finset.Iic r).map Fin.castSuccEmb := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · intro hi
      have hlt : i.1 < m := lt_of_le_of_lt hi r.2
      exact ⟨⟨i.1, hlt⟩, Fin.mk_le_mk.mpr hi, by ext; rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
  have hsum_cast : (∑ i ∈ Finset.Iic r.castSucc, cvarWeights m γ i) =
      ∑ j ∈ Finset.Iic r, cvarInnerWeights m γ j := by
    rw [hIic, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [cvarWeights_def]
  rw [hsum_cast]
  by_cases hrd : r.1 + 1 < d
  · have hlt_real : ((r.1 + 1 : ℕ) : ℝ) < (m : ℝ) * γ := by
      have := Nat.lt_ceil.mp (hd_eq.symm ▸ hrd); exact this
    have hneg : ((r.1 + 1 : ℕ) : ℝ) / (m : ℝ) - γ ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hm_pos, mul_comm]; exact hlt_real.le
    rw [max_eq_right hneg]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j.1 ≤ r.1 := Fin.le_def.mp (Finset.mem_Iic.mp hj)
    have hj_lt : j.1 + 1 < d := lt_of_le_of_lt (Nat.add_le_add_right hj_le 1) hrd
    dsimp only [cvarInnerWeights]
    rw [hd_eq, ite_eq_left_iff.mpr fun h ↦ absurd hj_lt h]
  · have hdr : d ≤ r.1 + 1 := Nat.le_of_not_lt hrd
    have hge_real : (m : ℝ) * γ ≤ ((r.1 + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hd_eq ▸ hdr)
    have hnn : 0 ≤ ((r.1 + 1 : ℕ) : ℝ) / (m : ℝ) - γ := by
      rw [sub_nonneg, le_div_iff₀ hm_pos, mul_comm]; exact hge_real
    rw [max_eq_left hnn]
    let k0 : Fin m := ⟨d - 1, by omega⟩
    have hk0_mem : k0 ∈ Finset.Iic r := Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (by omega))
    have hsplit := (Finset.add_sum_erase (Finset.Iic r) (cvarInnerWeights m γ) hk0_mem).symm
    have hk0_eq : cvarInnerWeights m γ k0 = (d : ℝ) / (m : ℝ) - γ := by
      have hk0_val : k0.1 + 1 = d := by dsimp [k0]; omega
      dsimp only [cvarInnerWeights]
      rw [hd_eq]
      split_ifs <;> first | rfl | omega
    let g : Fin m → ℝ := fun j ↦ if d < j.1 + 1 then (m : ℝ)⁻¹ else 0
    have hrest_congr : ∀ j ∈ (Finset.Iic r).erase k0, cvarInnerWeights m γ j = g j := fun j hj ↦ by
      have hne_val : j.1 + 1 ≠ d := fun heq ↦
        (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp [k0]; omega))
      dsimp only [cvarInnerWeights, g]
      rw [hd_eq]
      split_ifs <;> first | rfl | omega
    have hzero_k0 : g k0 = 0 := by dsimp [g, k0]; split_ifs <;> first | rfl | omega
    have hadd_g := Finset.add_sum_erase (Finset.Iic r) g hk0_mem
    have hfilt : ((Finset.Iic r).filter fun j : Fin m ↦ d < j.1 + 1).card = r.1 + 1 - d := by
      rw [← Nat.card_Ico d (r.1 + 1)]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_filter.mp hj).2; omega,
            Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp (Finset.mem_filter.mp hj).1))⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun u hu ↦ ⟨⟨u, lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 (Nat.succ_le_of_lt r.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr
            (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hu).2)),
            Nat.lt_succ_of_le (Finset.mem_Ico.mp hu).1⟩, rfl⟩)
    have hsum_g : ∑ j ∈ Finset.Iic r, g j = ((r.1 + 1 - d : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
      simp only [g, Finset.sum_ite, Finset.sum_const, hfilt, nsmul_eq_mul, mul_zero, add_zero]
    have hsum_erase : ∑ j ∈ (Finset.Iic r).erase k0, g j = ∑ j ∈ Finset.Iic r, g j := by
      linarith [hadd_g, hzero_k0]
    rw [hsplit, hk0_eq, Finset.sum_congr rfl hrest_congr, hsum_erase, hsum_g, Nat.cast_sub hdr]
    field_simp [hm_pos.ne']
    ring

/-- Biased CVaR risk measure (`eq:biased-cvar`, `preliminaries.tex` line 103):
$\bar{\mathrm{CVaR}}_{m+1}^\gamma[z] = \left(\frac{d}{m} - \gamma\right) z_{(d)} +
\sum_{i = d+1}^m \frac{z_{(i)}}{m} + \gamma z_{(m+1)}$ with $d = \lceil m \gamma \rceil$. -/
def biasedCVaR (m : ℕ) (γ : ℝ) (z : Fin (m + 1) → ℝ) : ℝ :=
  ProbabilityTheory.discreteOrderSRM (cvarWeights m γ) z

/-- Definitional unfolding of `biasedCVaR`. -/
lemma biasedCVaR_def (m : ℕ) (γ : ℝ) (z : Fin (m + 1) → ℝ) :
    biasedCVaR m γ z = ProbabilityTheory.discreteOrderSRM (cvarWeights m γ) z := rfl

/-- At `γ = 1` and `1 ≤ m`, `biasedCVaR m 1 z` reduces to the maximum order statistic
`TauCeti.orderStatistic (Fin.last m) z`. -/
theorem biasedCVaR_one {m : ℕ} (hm : 1 ≤ m) (z : Fin (m + 1) → ℝ) :
    biasedCVaR m 1 z = TauCeti.orderStatistic (Fin.last m) z := by
  classical
  rw [biasedCVaR_def, ProbabilityTheory.discreteOrderSRM_apply, cvarWeights_one hm,
    Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

/-- When `1 ≤ m` and `γ ∈ Set.Icc (1 / (m : ℝ)) 1`, `biasedCVaR m γ z` coincides with the affine
combination $(1 - \gamma) \mathrm{CVaR}_m^\gamma[(z_{(i)})_{i=1}^m] + \gamma z_{(m+1)}$
(`preliminaries.tex`, line 103; at $\gamma = 1$, both sides equal $z_{(m+1)}$). -/
theorem biasedCVaR_eq_affine_cvar {m : ℕ} (hm : 1 ≤ m) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (1 / (m : ℝ)) 1) (z : Fin (m + 1) → ℝ) :
    biasedCVaR m γ z =
      (1 - γ) * empiricalCVaR m γ (fun r : Fin m ↦ TauCeti.orderStatistic r.castSucc z) +
        γ * TauCeti.orderStatistic (Fin.last m) z := by
  rcases eq_or_lt_of_le hγ.2 with rfl | hγ_high
  · rw [biasedCVaR_one hm z]; simp
  · have hγ_low : (m : ℝ)⁻¹ ≤ γ := by simpa [one_div] using hγ.1
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hγ_pos : 0 < γ := (inv_pos.mpr hm_pos).trans_le hγ_low
    let x : Fin (k + 1) → ℝ := fun r ↦ TauCeti.orderStatistic r.castSucc z
    have hx_mono : Monotone x := fun a b hab ↦ by
      simp only [x, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort z (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hx_os : ∀ r : Fin (k + 1), TauCeti.orderStatistic r x = x r := fun r ↦ by
      have hsort : x ∘ Tuple.sort x = x ∘ Equiv.refl (Fin (k + 1)) :=
        Tuple.unique_monotone (Tuple.monotone_sort x) hx_mono
      simp only [TauCeti.orderStatistic_def]
      exact congrFun hsort r
    have hcvar := empiricalCVaR_eq_of_Ioo hγ_pos hγ_high x
    let d : ℕ := Nat.ceil (((k + 1 : ℕ) : ℝ) * γ)
    have hd_eq' : Nat.ceil ((↑k.succ : ℝ) * γ) = d := by rw [Nat.succ_eq_add_one]
    have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (mul_pos hm_pos hγ_pos)).ne'
    have hd_le : d ≤ k + 1 := Nat.ceil_le.mpr (by
      have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      simpa using mul_le_of_le_one_right hk hγ_high.le)
    let kd : Fin (k + 1) := ⟨d - 1, by omega⟩
    rw [biasedCVaR_def, ProbabilityTheory.discreteOrderSRM_apply, cvarWeights_def,
      Fin.sum_univ_castSucc, Fin.snoc_last]
    simp_rw [Fin.snoc_castSucc]
    congr 1
    rw [hcvar]
    simp_rw [hx_os]
    have hsplit_sum : (∑ r : Fin (k + 1), cvarInnerWeights (k + 1) γ r * x r) =
        cvarInnerWeights (k + 1) γ kd * x kd +
          ∑ r ∈ Finset.univ.erase kd, cvarInnerWeights (k + 1) γ r * x r :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kd)).symm
    have hkd_val : cvarInnerWeights (k + 1) γ kd = (d : ℝ) / ((k + 1 : ℕ) : ℝ) - γ := by
      have h1 : kd.1 + 1 = d := by dsimp [kd]; omega
      dsimp only [cvarInnerWeights]
      rw [hd_eq']
      split_ifs <;> first | (push_cast; rfl) | omega
    have hrest_sum : (∑ r ∈ Finset.univ.erase kd, cvarInnerWeights (k + 1) γ r * x r) =
        ∑ r : Fin (k + 1), if d ≤ r.1 then x r / ((k + 1 : ℕ) : ℝ) else 0 := by
      have hcongr : ∀ r ∈ Finset.univ.erase kd,
          cvarInnerWeights (k + 1) γ r * x r = if d ≤ r.1 then x r / ((k + 1 : ℕ) : ℝ) else 0 :=
        fun r hr ↦ by
          have hne_val : r.1 + 1 ≠ d := fun heq ↦
            (Finset.mem_erase.mp hr).1 (Fin.ext (by dsimp [kd]; omega))
          dsimp only [cvarInnerWeights]
          rw [hd_eq']
          split_ifs <;> first | (simp; omega) | (push_cast; ring)
      rw [Finset.sum_congr rfl hcongr]
      let g : Fin (k + 1) → ℝ := fun r ↦ if d ≤ r.1 then x r / ((k + 1 : ℕ) : ℝ) else 0
      have hzero_kd : g kd = 0 := by dsimp [g, kd]; split_ifs <;> first | rfl | omega
      have hadd := Finset.add_sum_erase Finset.univ g (Finset.mem_univ kd)
      change g kd + ∑ r ∈ Finset.univ.erase kd, g r = ∑ r, g r at hadd
      rwa [hzero_kd, zero_add] at hadd
    rw [hsplit_sum, hkd_val, hrest_sum]

/-- **Bridge of `biasedCVaR` to `ProbabilityTheory.finCVaR`**: for
`γ ∈ Set.Icc (1 / (m + 1 : ℝ)) 1`, `biasedCVaR (m + 1) γ z` equals the affine combination of
`finCVaR` on the first `m + 1` order statistics and the top order statistic `z_{(m+2)}`. -/
theorem biasedCVaR_eq_affine_finCVaR {m : ℕ} {γ : ℝ}
    (hγ : γ ∈ Set.Icc (1 / ((m + 1 : ℕ) : ℝ)) 1) (z : Fin (m + 2) → ℝ) :
    biasedCVaR (m + 1) γ z =
      (1 - γ) * ProbabilityTheory.finCVaR (fun _ : Fin (m + 1) ↦ ((m + 1 : ℕ) : ℝ)⁻¹) γ
          (fun r : Fin (m + 1) ↦ TauCeti.orderStatistic r.castSucc z) +
        γ * TauCeti.orderStatistic (Fin.last (m + 1)) z := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hγ0 : 0 ≤ γ := (div_pos one_pos hm_pos).le.trans hγ.1
  rw [biasedCVaR_eq_affine_cvar (Nat.le_add_left 1 m) hγ z,
    one_sub_mul_empiricalCVaR_eq_finCVaR ⟨hγ0, hγ.2⟩]

/-- **Biased CVaR chance bound (`eq:calibration-cvar`)**: for `1 ≤ m` and `(m : ℝ)⁻¹ ≤ γ ≤ 1`,
`biasedCVaR m γ (Fin.snoc Z zMax)` upper bounds `∫ x, x ∂law` with probability at least
$\mathbb{P}[\sum_{i=1}^k \mu_i^{(\gamma)} \le U_{(k)}, \forall k]$. -/
theorem biasedCVaR_chance_bound {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ_low : (m : ℝ)⁻¹ ≤ γ)
    (hγ_high : γ ≤ 1) {Ω ΩU : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩU]
    {P : Measure Ω} [IsProbabilityMeasure P] {PU : Measure ΩU} [IsProbabilityMeasure PU]
    {law : Measure ℝ} [IsProbabilityMeasure law] (hInt : Integrable id law) {zMax : ℝ}
    (hZmax : ∀ᵐ x ∂law, x ≤ zMax) {Z : Fin m → Ω → ℝ} (hindepZ : iIndepFun Z P)
    (hlawZ : ∀ i, HasLaw (Z i) law P) {U : Fin m → ΩU → ℝ} (hindepU : iIndepFun U PU)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) PU) :
    PU.real {ω' | ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, cvarWeights m γ i) ≤
        (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i (fun j ↦ U j ω')) 1 :
          Fin (m + 1) → ℝ) k} ≤
      P.real {ω | ∫ x, x ∂law ≤ biasedCVaR m γ (Fin.snoc (fun i ↦ Z i ω) zMax)} := by
  have hmem := cvarWeights_mem_simplex_inter_monotoneCone hm hγ_low hγ_high
  exact simple_distortion_bound hInt hZmax hindepZ hlawZ hindepU hlawU hmem.2 hmem.1

/-- Feasible parameter set for the $\bar{\mathrm{CVaR}}$ calibration problem
(`eq:calibration-cvar`, repaired with $\gamma \le 1$):
$\{\gamma \in [1/m, 1] : \mathbb{P}[\sum_{i=1}^k \mu_i^{(\gamma)} \le U_{(k)}, \, \forall k]
\ge 1 - \delta\}$. -/
def cvarCalibrationSet (m : ℕ) (δ : ℝ) : Set ℝ :=
  {γ ∈ Set.Icc (1 / (m : ℝ)) 1 |
    1 - δ ≤ (uniformOrderStatMeasure m).real {y : Fin m → ℝ | ∀ k : Fin (m + 1),
      (∑ i ∈ Finset.Iic k, cvarWeights m γ i) ≤ (Fin.snoc y 1 : Fin (m + 1) → ℝ) k}}

/-- Calibrated $\bar{\mathrm{CVaR}}$ parameter infimum (`eq:calibration-cvar`, repaired with
$\gamma \le 1$):
$\inf\{\gamma \in [1/m, 1] : \mathbb{P}[\sum_{i=1}^k \mu_i^{(\gamma)} \le U_{(k)}, \, \forall k]
\ge 1 - \delta\}$. -/
def cvarCalibrationInf (m : ℕ) (δ : ℝ) : ℝ :=
  sInf (cvarCalibrationSet m δ)

/-- Definitional unfolding of `cvarCalibrationInf`. -/
lemma cvarCalibrationInf_def (m : ℕ) (δ : ℝ) :
    cvarCalibrationInf m δ = sInf (cvarCalibrationSet m δ) := rfl

private lemma uniformOrderStat_event_eq_univ_iff {m : ℕ} (hm : 1 ≤ m) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (1 / (m : ℝ)) 1) (y : Fin m → ℝ) :
    (∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, cvarWeights m γ i) ≤
        (Fin.snoc y 1 : Fin (m + 1) → ℝ) k) ↔
      ∀ r : Fin m, max (((r.1 + 1 : ℕ) : ℝ) / (m : ℝ) - γ) 0 ≤ y r := by
  have hmem := cvarWeights_mem_simplex_inter_monotoneCone hm
    (by simpa [one_div] using hγ.1) hγ.2
  constructor
  · intro h r
    simpa only [Fin.snoc_castSucc, sum_Iic_cvarWeights_castSucc hm hγ r] using h r.castSucc
  · intro h k
    induction k using Fin.lastCases with
    | last =>
      have huniv : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
      rw [huniv, (mem_simplex_iff.mp hmem.1).2, Fin.snoc_last]
    | cast r =>
      simpa only [Fin.snoc_castSucc, sum_Iic_cvarWeights_castSucc hm hγ r] using h r

private lemma measurableSet_uniformOrderStat_event {m : ℕ} (μ : Fin (m + 1) → ℝ) :
    MeasurableSet {y : Fin m → ℝ | ∀ k : Fin (m + 1),
      (∑ i ∈ Finset.Iic k, μ i) ≤ (Fin.snoc y 1 : Fin (m + 1) → ℝ) k} := by
  have heq : {y : Fin m → ℝ | ∀ k : Fin (m + 1),
        (∑ i ∈ Finset.Iic k, μ i) ≤ (Fin.snoc y 1 : Fin (m + 1) → ℝ) k} =
      ⋂ k : Fin (m + 1), {y : Fin m → ℝ | (∑ i ∈ Finset.Iic k, μ i) ≤
        (Fin.snoc y 1 : Fin (m + 1) → ℝ) k} := by ext y; simp
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ ?_
  induction k using Fin.lastCases with
  | last => simp [Fin.snoc_last]
  | cast r =>
    simp only [Fin.snoc_castSucc]
    exact (isClosed_le continuous_const (continuous_apply r)).measurableSet

/-- For any `m` i.i.d. `uniformMeasure 0 1` variables `U`, the order-statistic dominance
probability in `biasedCVaR_chance_bound` equals the canonical `uniformOrderStatMeasure m`
probability appearing in `cvarCalibrationSet` and `distortionChanceSet`. -/
theorem uniformOrderStat_cvarWeights_prob_eq {m : ℕ} {ΩU : Type*} [MeasurableSpace ΩU]
    {PU : Measure ΩU} {U : Fin m → ΩU → ℝ} (hindepU : iIndepFun U PU)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) PU) (μ : Fin (m + 1) → ℝ) :
    PU.real {ω' | ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, μ i) ≤
        (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i (fun j ↦ U j ω')) 1 :
          Fin (m + 1) → ℝ) k} =
      (uniformOrderStatMeasure m).real {y : Fin m → ℝ | ∀ k : Fin (m + 1),
        (∑ i ∈ Finset.Iic k, μ i) ≤ (Fin.snoc y 1 : Fin (m + 1) → ℝ) k} := by
  let os : (Fin m → ℝ) → (Fin m → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  let Uvec : ΩU → Fin m → ℝ := fun ω' j ↦ U j ω'
  have hU_aem : AEMeasurable Uvec PU := AEMeasurable.of_eval fun j ↦ (hlawU j).aemeasurable
  have hos_meas : Measurable os :=
    Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  have hmap : PU.map (os ∘ Uvec) = uniformOrderStatMeasure m := by
    rw [← AEMeasurable.map_map_of_aemeasurable hos_meas.aemeasurable hU_aem,
      (hindepU.hasLaw_pi hlawU).map_eq, uniformOrderStatMeasure_def]
  rw [← hmap, map_measureReal_apply_of_aemeasurable (hos_meas.comp_aemeasurable hU_aem)
    (measurableSet_uniformOrderStat_event μ)]
  rfl

/-- **`γ = 1` feasibility**: for `1 ≤ m` and `0 ≤ δ`, `cvarWeights m 1 ∈ distortionChanceSet m δ`
and `1 ∈ cvarCalibrationSet m δ`. -/
theorem cvarWeights_one_mem_distortionChanceSet {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    cvarWeights m 1 ∈ distortionChanceSet m δ := by
  rw [cvarWeights_one hm]
  exact single_last_mem_distortionChanceSet m hδ

/-- **`γ = 1` feasibility in `eq:calibration-cvar`**: for `1 ≤ m` and `0 ≤ δ`, `1` belongs to
`cvarCalibrationSet m δ`. -/
theorem one_mem_cvarCalibrationSet {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 ∈ cvarCalibrationSet m δ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  refine ⟨⟨(div_le_one hm_pos).mpr (by exact_mod_cast hm), le_rfl⟩,
    (cvarWeights_one_mem_distortionChanceSet hm hδ).2⟩

/-- Monotonicity of `cvarCalibrationSet m δ` on `[1/m, 1]`. -/
theorem mem_cvarCalibrationSet_of_le {m : ℕ} (hm : 1 ≤ m) {δ γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ cvarCalibrationSet m δ) (hle : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1) :
    γ₂ ∈ cvarCalibrationSet m δ := by
  have h1 : γ₁ ∈ Set.Icc (1 / (m : ℝ)) 1 := hγ₁.1
  have h2 : γ₂ ∈ Set.Icc (1 / (m : ℝ)) 1 := ⟨h1.1.trans hle, hγ₂⟩
  refine ⟨h2, hγ₁.2.trans (measureReal_mono ?_)⟩
  intro y hy
  change ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, cvarWeights m γ₂ i) ≤
    (Fin.snoc y 1 : Fin (m + 1) → ℝ) k
  change ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, cvarWeights m γ₁ i) ≤
    (Fin.snoc y 1 : Fin (m + 1) → ℝ) k at hy
  rw [uniformOrderStat_event_eq_univ_iff hm h2]
  rw [uniformOrderStat_event_eq_univ_iff hm h1] at hy
  intro r
  exact le_trans (max_le_max (sub_le_sub_left hle _) le_rfl) (hy r)

/-- For `1 ≤ m` and `0 ≤ δ`, `cvarCalibrationInf m δ` lies in `Set.Icc (1 / (m : ℝ)) 1`. -/
theorem cvarCalibrationInf_mem_Icc {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    cvarCalibrationInf m δ ∈ Set.Icc (1 / (m : ℝ)) 1 := by
  have hne : (cvarCalibrationSet m δ).Nonempty := ⟨1, one_mem_cvarCalibrationSet hm hδ⟩
  have hbdd : BddBelow (cvarCalibrationSet m δ) := ⟨1 / (m : ℝ), fun _ hγ ↦ hγ.1.1⟩
  exact ⟨le_csInf hne fun _ hγ ↦ hγ.1.1, csInf_le hbdd (one_mem_cvarCalibrationSet hm hδ)⟩

/-- Attainment of the calibration infimum: for `1 ≤ m` and `0 ≤ δ`, `cvarCalibrationInf m δ`
belongs to `cvarCalibrationSet m δ`. -/
theorem cvarCalibrationInf_mem_cvarCalibrationSet {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    cvarCalibrationInf m δ ∈ cvarCalibrationSet m δ := by
  let γ₀ := cvarCalibrationInf m δ
  have hγ₀_Icc : γ₀ ∈ Set.Icc (1 / (m : ℝ)) 1 := cvarCalibrationInf_mem_Icc hm hδ
  rcases eq_or_lt_of_le hγ₀_Icc.2 with h1 | hlt1
  · rw [show cvarCalibrationInf m δ = 1 from h1]
    exact one_mem_cvarCalibrationSet hm hδ
  have hne : (cvarCalibrationSet m δ).Nonempty := ⟨1, one_mem_cvarCalibrationSet hm hδ⟩
  let b : ℕ → ℝ := fun k ↦ min 1 (γ₀ + 1 / ((k + 1 : ℕ) : ℝ))
  have hb_antitone : Antitone b := fun k₁ k₂ hk ↦ min_le_min le_rfl (add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) γ₀)
  have hb_mem : ∀ k : ℕ, b k ∈ cvarCalibrationSet m δ := fun k ↦ by
    have hlt : γ₀ < γ₀ + 1 / ((k + 1 : ℕ) : ℝ) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨a, ha, halt⟩ := exists_lt_of_csInf_lt hne hlt
    exact mem_cvarCalibrationSet_of_le hm ha (le_min ha.1.2 halt.le) (min_le_left _ _)
  let E : ℝ → Set (Fin m → ℝ) := fun γ ↦ {y : Fin m → ℝ | ∀ k : Fin (m + 1),
    (∑ i ∈ Finset.Iic k, cvarWeights m γ i) ≤ (Fin.snoc y 1 : Fin (m + 1) → ℝ) k}
  have hE_anti : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → E (b k₂) ⊆ E (b k₁) := fun k₁ k₂ hk y hy ↦ by
    change ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, cvarWeights m (b k₁) i) ≤
      (Fin.snoc y 1 : Fin (m + 1) → ℝ) k
    change ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, cvarWeights m (b k₂) i) ≤
      (Fin.snoc y 1 : Fin (m + 1) → ℝ) k at hy
    rw [uniformOrderStat_event_eq_univ_iff hm (hb_mem k₁).1]
    rw [uniformOrderStat_event_eq_univ_iff hm (hb_mem k₂).1] at hy
    intro r
    exact le_trans (max_le_max (sub_le_sub_left (hb_antitone hk) _) le_rfl) (hy r)
  have hb_tend : Tendsto b atTop (𝓝 γ₀) := by
    have hinv0 : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Nat.cast_add, Nat.cast_one] using ht
    have hinv : Tendsto (fun k : ℕ ↦ γ₀ + 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (γ₀ + 0)) :=
      tendsto_const_nhds.add hinv0
    simpa [b, min_eq_right hlt1.le] using (tendsto_const_nhds (x := (1 : ℝ))).min hinv
  have hE_inter : (⋂ k : ℕ, E (b k)) = E γ₀ := by
    ext y
    simp only [Set.mem_iInter, E, Set.mem_ofPred_eq]
    constructor
    · intro hy
      rw [uniformOrderStat_event_eq_univ_iff hm hγ₀_Icc]
      intro r
      have h0 : 0 ≤ y r := by
        have hkr := (uniformOrderStat_event_eq_univ_iff hm (hb_mem 0).1 y).mp (hy 0) r
        exact (le_max_right _ _).trans hkr
      have hle_b : ∀ k : ℕ, ((r.1 + 1 : ℕ) : ℝ) / (m : ℝ) - b k ≤ y r := fun k ↦
        (le_max_left _ _).trans ((uniformOrderStat_event_eq_univ_iff hm (hb_mem k).1 y).mp
          (hy k) r)
      have hlim : Tendsto (fun k : ℕ ↦ ((r.1 + 1 : ℕ) : ℝ) / (m : ℝ) - b k) atTop
          (𝓝 (((r.1 + 1 : ℕ) : ℝ) / (m : ℝ) - γ₀)) := tendsto_const_nhds.sub hb_tend
      exact max_le (le_of_tendsto hlim (Filter.Eventually.of_forall hle_b)) h0
    · intro hy k
      rw [uniformOrderStat_event_eq_univ_iff hm (hb_mem k).1]
      rw [uniformOrderStat_event_eq_univ_iff hm hγ₀_Icc] at hy
      intro r
      have hle : γ₀ ≤ b k := le_min hγ₀_Icc.2
        (by linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) from by positivity])
      exact le_trans (max_le_max (sub_le_sub_left hle _) le_rfl) (hy r)
  have hmeas_tend : Tendsto (fun k ↦ (uniformOrderStatMeasure m).real (E (b k))) atTop
      (𝓝 ((uniformOrderStatMeasure m).real (E γ₀))) := by
    have hE_tend : Tendsto (fun k ↦ uniformOrderStatMeasure m (E (b k))) atTop
        (𝓝 (uniformOrderStatMeasure m (E γ₀))) := by
      rw [← hE_inter]
      exact MeasureTheory.tendsto_measure_iInter_atTop
        (fun k ↦ (measurableSet_uniformOrderStat_event _).nullMeasurableSet)
        hE_anti ⟨0, measure_ne_top _ _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hE_tend
  refine ⟨hγ₀_Icc, ?_⟩
  exact ge_of_tendsto hmeas_tend (Filter.Eventually.of_forall fun k ↦ (hb_mem k).2)

/-- **Calibration threshold equivalence (`eq:calibration-cvar`)**: for `1 ≤ m`, `0 ≤ δ`, and
`γ ∈ Set.Icc (1 / (m : ℝ)) 1`, `γ` is calibration-feasible if and only if
`cvarCalibrationInf m δ ≤ γ`. -/
theorem mem_cvarCalibrationSet_iff_ge {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (1 / (m : ℝ)) 1) :
    γ ∈ cvarCalibrationSet m δ ↔ cvarCalibrationInf m δ ≤ γ := by
  refine ⟨fun hmem ↦ csInf_le ⟨1 / (m : ℝ), fun _ h ↦ h.1.1⟩ hmem, fun hle ↦ ?_⟩
  exact mem_cvarCalibrationSet_of_le hm (cvarCalibrationInf_mem_cvarCalibrationSet hm hδ) hle hγ.2

/-- **Calibrated $\bar{\mathrm{CVaR}}$ guarantee (`eq:calibration-cvar`)**: for `1 ≤ m`, `0 ≤ δ`,
and any `γ ∈ Set.Icc (1 / (m : ℝ)) 1` with `cvarCalibrationInf m δ ≤ γ`, `biasedCVaR m γ` upper
bounds the true mean with probability at least `1 - δ`. -/
theorem biasedCVaR_chance_bound_of_calibrated {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (1 / (m : ℝ)) 1) (hcal : cvarCalibrationInf m δ ≤ γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {law : Measure ℝ} [IsProbabilityMeasure law] (hInt : Integrable id law) {zMax : ℝ}
    (hZmax : ∀ᵐ x ∂law, x ≤ zMax) {Z : Fin m → Ω → ℝ} (hindepZ : iIndepFun Z P)
    (hlawZ : ∀ i, HasLaw (Z i) law P) :
    1 - δ ≤ P.real {ω | ∫ x, x ∂law ≤ biasedCVaR m γ (Fin.snoc (fun i ↦ Z i ω) zMax)} := by
  let PU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  have hPU_prob : IsProbabilityMeasure PU := Measure.pi.instIsProbabilityMeasure _
  have hindepU : iIndepFun (fun (i : Fin m) (ω' : Fin m → ℝ) ↦ ω' i) PU :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlawU : ∀ i : Fin m, HasLaw (fun ω' : Fin m → ℝ ↦ ω' i)
      (TauCeti.Probability.uniformMeasure 0 1) PU := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) i).map_eq⟩
  have hfeas := (mem_cvarCalibrationSet_iff_ge hm hδ hγ).mpr hcal
  have hprob := uniformOrderStat_cvarWeights_prob_eq hindepU hlawU (cvarWeights m γ)
  have hbound := biasedCVaR_chance_bound hm (by simpa [one_div] using hγ.1) hγ.2 hInt hZmax
    hindepZ hlawZ hindepU hlawU
  linarith [hfeas.2, hprob, hbound]

/-- Specialization of `biasedCVaR_chance_bound_of_calibrated` at the calibration infimum
`γ = cvarCalibrationInf m δ`. -/
theorem biasedCVaR_chance_bound_at_calibrationInf {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {law : Measure ℝ} [IsProbabilityMeasure law] (hInt : Integrable id law) {zMax : ℝ}
    (hZmax : ∀ᵐ x ∂law, x ≤ zMax) {Z : Fin m → Ω → ℝ} (hindepZ : iIndepFun Z P)
    (hlawZ : ∀ i, HasLaw (Z i) law P) :
    1 - δ ≤ P.real {ω | ∫ x, x ∂law ≤
      biasedCVaR m (cvarCalibrationInf m δ) (Fin.snoc (fun i ↦ Z i ω) zMax)} :=
  biasedCVaR_chance_bound_of_calibrated hm hδ (cvarCalibrationInf_mem_Icc hm hδ) le_rfl hInt
    hZmax hindepZ hlawZ

/-- **Unconditional non-degenerate joint-hypothesis witness** for `biasedCVaR_chance_bound`:
takes `m = 2 ≥ 2`, `γ = 3 / 4 ∈ (1 / 2, 1)`, i.i.d. unit-uniform samples `Z` with `zMax = 1`
(which admit non-constant sample realizations), proves `cvarWeights m γ ∈ simplex (m + 1) ∩
monotoneCone (m + 1)` and strictly positive dominance probability, and verifies the chance bound
inequality. -/
theorem exists_biasedCVaR_chance_bound_witness :
    ∃ (m : ℕ) (γ : ℝ) (Ω ΩU : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace ΩU)
      (P : Measure Ω) (PU : Measure ΩU) (law : Measure ℝ) (zMax : ℝ)
      (Z : Fin m → Ω → ℝ) (U : Fin m → ΩU → ℝ),
      2 ≤ m ∧ γ ∈ Set.Ioo (1 / (m : ℝ)) 1 ∧
        IsProbabilityMeasure P ∧ IsProbabilityMeasure PU ∧ IsProbabilityMeasure law ∧
        Integrable id law ∧ (∀ᵐ x ∂law, x ≤ zMax) ∧
        iIndepFun Z P ∧ (∀ i, HasLaw (Z i) law P) ∧
        iIndepFun U PU ∧ (∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) PU) ∧
        (∃ ω : Ω, ∃ i j : Fin m, Z i ω ≠ Z j ω) ∧
        cvarWeights m γ ∈ simplex (m + 1) ∩ monotoneCone (m + 1) ∧
        0 < PU.real {ω' | ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, cvarWeights m γ i) ≤
          (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i (fun j ↦ U j ω')) 1 :
            Fin (m + 1) → ℝ) k} ∧
        PU.real {ω' | ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, cvarWeights m γ i) ≤
            (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i (fun j ↦ U j ω')) 1 :
              Fin (m + 1) → ℝ) k} ≤
          P.real {ω | ∫ x, x ∂law ≤ biasedCVaR m γ (Fin.snoc (fun i ↦ Z i ω) zMax)} := by
  let U₀ : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hU₀_prob : IsProbabilityMeasure U₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ U₀
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hInt : Integrable id U₀ :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hZmax : ∀ᵐ x ∂U₀, x ≤ (1 : ℝ) :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ hx.2
  have hindep : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) U₀ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 2 ↦ U₀) i).map_eq⟩
  have hmem : cvarWeights 2 (3 / 4) ∈ simplex 3 ∩ monotoneCone 3 :=
    cvarWeights_mem_simplex_inter_monotoneCone (by omega) (by norm_num) (by norm_num)
  have hpos_prob : 0 < P.real {ω' : Fin 2 → ℝ | ∀ k : Fin 3,
      (∑ i ∈ Finset.Iic k, cvarWeights 2 (3 / 4) i) ≤
        (Fin.snoc (fun i : Fin 2 ↦ TauCeti.orderStatistic i (fun j ↦ ω' j)) 1 :
          Fin 3 → ℝ) k} := by
    let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ici (1 / 4 : ℝ)
    have hbox_sub : box ⊆ {ω' : Fin 2 → ℝ | ∀ k : Fin 3,
        (∑ i ∈ Finset.Iic k, cvarWeights 2 (3 / 4) i) ≤
          (Fin.snoc (fun i : Fin 2 ↦ TauCeti.orderStatistic i (fun j ↦ ω' j)) 1 :
            Fin 3 → ℝ) k} := by
      intro ω' hω'
      change ∀ k : Fin 3, (∑ i ∈ Finset.Iic k, cvarWeights 2 (3 / 4) i) ≤
        (Fin.snoc (fun i : Fin 2 ↦ TauCeti.orderStatistic i (fun j ↦ ω' j)) 1 :
          Fin 3 → ℝ) k
      rw [uniformOrderStat_event_eq_univ_iff (by omega) (by norm_num : (3 / 4 : ℝ) ∈ Set.Icc _ _)]
      intro r
      have hr_ge : (1 / 4 : ℝ) ≤ TauCeti.orderStatistic r ω' := by
        have h0 : (1 / 4 : ℝ) ≤ TauCeti.orderStatistic 0 ω' := by
          rw [TauCeti.orderStatistic_zero]
          exact Finset.le_inf' _ _ fun j _ ↦ hω' j (Set.mem_univ j)
        refine h0.trans ?_
        simp only [TauCeti.orderStatistic_def]
        exact Tuple.monotone_sort ω' (Fin.zero_le r)
      have hmax_le : max (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) - 3 / 4) 0 ≤ 1 / 4 := by
        fin_cases r <;> norm_num
      exact hmax_le.trans hr_ge
    have hbox_meas : P box = (ENNReal.ofReal (3 / 4 : ℝ)) ^ 2 := by
      simp only [P, box, Measure.pi_pi, Finset.prod_const, Finset.card_fin]
      rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    have hbox_real : P.real box = (3 / 4 : ℝ) ^ 2 := by
      rw [Measure.real, hbox_meas, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
    have hpos_box : 0 < P.real box := by rw [hbox_real]; norm_num
    exact hpos_box.trans_le (measureReal_mono hbox_sub)
  refine ⟨2, 3 / 4, Fin 2 → ℝ, Fin 2 → ℝ, inferInstance, inferInstance, P, P, U₀, 1,
    fun i ω ↦ ω i, fun i ω' ↦ ω' i, le_rfl, ⟨by norm_num, by norm_num⟩, hP_prob, hP_prob,
    hU₀_prob, hInt, hZmax, hindep, hlaw, hindep, hlaw,
    ⟨![0, 1], 0, 1, by norm_num⟩, hmem, hpos_prob,
    biasedCVaR_chance_bound (by omega) (by norm_num) (by norm_num) hInt hZmax hindep hlaw hindep
      hlaw⟩

/-- **Counterexample (`content/statistics.tex`, lines 311–325)**: when the omitted upper bound
`γ ≤ 1` is violated (`m = 2`, corresponding to `n = 3`, and `γ = 3 / 2 ≥ 1 / 2`),
`cvarWeights 2 (3 / 2)` does not lie in `simplex 3` (its last coordinate equals `3 / 2 > 1`). -/
theorem cvarWeights_not_mem_simplex_of_one_lt :
    (2 : ℝ)⁻¹ ≤ (3 / 2 : ℝ) ∧ cvarWeights 2 (3 / 2) ∉ simplex 3 := by
  refine ⟨by norm_num, fun hmem ↦ ?_⟩
  have hi := (mem_Icc_of_mem_simplex hmem (Fin.last 2)).2
  rw [cvarWeights, Fin.snoc_last] at hi
  norm_num at hi

end BiasedCVaR

end Papers.arxiv_2303_09196
