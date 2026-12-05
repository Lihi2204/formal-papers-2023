module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Papers.arxiv_2308_03491.AnalyticTools
public import Papers.arxiv_2308_03491.BlochSpace

import Mathlib.Analysis.MeanInequalities

/-!
# $p$-Summing Bloch Mappings, Spaces, and Inclusion Relations

Formalizes the core definitions and Section 1.1 of `arXiv:2308.03491v2`:

1. **Conjugate index $p^*$**: `conjExponent` and its Hölder conjugate properties in `ℝ≥0∞`.
2. **$p$-Summing Bloch mappings and seminorm $\pi_p^{\mathcal{B}}$**: `pSummingLHS`,
   `pSummingRHS`, `IsPSummingBlochBound`, `IsPSummingBloch`, `pSummingBlochConst`,
   infimum attainment (`isPSummingBlochBound_pSummingBlochConst`), and Bloch seminorm domination.
3. **Inclusion relations (`Proposition 1.1`)**: monotonicity
   $\Pi_p^{\mathcal{B}}(\mathbb{D}, X) \subseteq \Pi_q^{\mathcal{B}}(\mathbb{D}, X)$ with
   $\pi_q^{\mathcal{B}}(f) \le \pi_p^{\mathcal{B}}(f)$ for $1 \le p \le q \le \infty$, and
   isometric identification $\Pi_\infty^{\mathcal{B}} = \mathcal{B}$ with
   $\pi_\infty^{\mathcal{B}} = p_{\mathcal{B}}$.
4. **Vector-valued $p$-summing Bloch spaces**: the seminormed space
   `PSummingBlochSpace p X` ($\Pi_p^{\mathcal{B}}(\mathbb{D}, X)$) and the Banach space
   `NormPSummingBlochSpace p X` ($\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X)$).

## Main declarations

* `conjExponent`, `conjExponent_one`, `conjExponent_top`, `holderConjugate_conjExponent`,
  `conjExponent_conjExponent`, `toReal_conjExponent_holderConjugate`.
* `pSummingLHS`, `pSummingRHS`, `IsPSummingBlochBound`, `IsPSummingBloch`,
  `pSummingBlochConst`, `isPSummingBlochBound_pSummingBlochConst`,
  `one_sub_sq_mul_norm_deriv_le_pSummingBlochConst`.
* `isPSummingBloch_top_iff`, `pSummingBlochConst_top_eq_blochSeminorm`,
  `isPSummingBloch_of_le`, `pSummingBlochConst_le_of_le`.
* `PSummingBlochSpace`, `PSummingBlochSpace.pSummingSeminorm`, `NormPSummingBlochSpace`,
  `NormPSummingBlochSpace.instCompleteSpace`,
  `normPSummingBlochSpaceTopEquivNormBlochSpace`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Introduction
(lines 127–144) and Section 1.1 Proposition `\label{prop-1}` (lines 175–216), together with
completeness in Section 1.2 (lines 277–292).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter Metric MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

/-! ### 1. Conjugate Index $p^*$ in `ℝ≥0∞` -/

/-- The Hölder conjugate index $p^* \in [1, \infty]$ of $p \in [1, \infty]$, sending `1 ↦ ∞`,
`∞ ↦ 1`, and `p ↦ p / (p - 1)` for `1 < p < ∞`. -/
noncomputable def conjExponent (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 1 then ∞ else if p = ∞ then 1 else p / (p - 1)

/-- Definitional unfolding of `conjExponent`. -/
theorem conjExponent_def (p : ℝ≥0∞) :
    conjExponent p = if p = 1 then ∞ else if p = ∞ then 1 else p / (p - 1) := by
  dsimp [conjExponent]

@[simp, grind =] theorem conjExponent_one : conjExponent 1 = ∞ := by
  rw [conjExponent_def]; simp

@[simp, grind =] theorem conjExponent_top : conjExponent ∞ = 1 := by
  rw [conjExponent_def]; simp

/-- Formula for `conjExponent p` when `p ≠ 1` and `p ≠ ∞`. -/
theorem conjExponent_of_ne_one_ne_top {p : ℝ≥0∞} (hp1 : p ≠ 1) (hptop : p ≠ ∞) :
    conjExponent p = p / (p - 1) := by
  rw [conjExponent_def]; simp [hp1, hptop]

/-- For `1 ≤ p`, `conjExponent p` is a Hölder conjugate of `p` in `ℝ≥0∞`. -/
theorem holderConjugate_conjExponent {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    p.HolderConjugate (conjExponent p) := by
  have hp1 : 1 ≤ p := Fact.out
  by_cases h1 : p = 1
  · subst h1; rw [conjExponent_one]; exact ENNReal.HolderConjugate.one_top
  by_cases htop : p = ∞
  · subst htop; rw [conjExponent_top]; exact ENNReal.HolderConjugate.top_one
  rw [conjExponent_of_ne_one_ne_top h1 htop]
  have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm h1)
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt
  have hsub_pos : 0 < p - 1 := tsub_pos_of_lt hp_gt
  refine ENNReal.holderConjugate_iff.mpr ?_
  have hinv : (p / (p - 1))⁻¹ = (p - 1) / p :=
    ENNReal.inv_div (Or.inl (ENNReal.sub_ne_top htop)) (Or.inl hsub_pos.ne')
  rw [hinv, ← one_div, ← ENNReal.add_div, add_comm, tsub_add_cancel_of_le hp1,
    ENNReal.div_self hp_pos.ne' htop]

/-- `1 ≤ conjExponent p` whenever `1 ≤ p`. -/
instance instFactOneLeConjExponent (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (1 ≤ conjExponent p) :=
  ⟨holderConjugate_conjExponent.symm.one_le⟩

/-- Involution `(p*)* = p` for `1 ≤ p`. -/
@[simp] theorem conjExponent_conjExponent (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    conjExponent (conjExponent p) = p := by
  have h1 : p.HolderConjugate (conjExponent p) := holderConjugate_conjExponent
  have h2 : (conjExponent p).HolderConjugate (conjExponent (conjExponent p)) :=
    holderConjugate_conjExponent
  exact @ENNReal.HolderConjugate.unique (conjExponent p) (conjExponent (conjExponent p))
    h2 p h1.symm

/-- Real Hölder conjugate relation between `p.toReal` and `(conjExponent p).toReal` for
`1 < p < ∞`. -/
theorem toReal_conjExponent_holderConjugate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : p ≠ 1) (hptop : p ≠ ∞) :
    p.toReal.HolderConjugate (conjExponent p).toReal := by
  have hp_gt : 1 < p := lt_of_le_of_ne Fact.out (Ne.symm hp1)
  have hp_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp_gt
  exact holderConjugate_conjExponent.toReal hp_real

/-! ### 2. $p$-Summing Bloch Mappings and Constant $\pi_p^{\mathcal{B}}(f)$ -/

section PSummingDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma one_sub_sq_pos' {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma toReal_pos_of_fact_one_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    0 < p.toReal :=
  zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))

private lemma one_le_toReal_of_fact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)

/-- The finite-sample left-hand side `(∑ i, (‖λ i‖ * ‖deriv f (z i)‖)^p)^(1/p)` (or `sup_i` when
`p = ∞`) appearing in the definition of $p$-summing Bloch mappings. -/
noncomputable def pSummingLHS (p : ℝ≥0∞) {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (f : ℂ → X) : ℝ :=
  if p = ∞ then ⨆ i : Fin n, ‖lam i‖ * ‖deriv f (z i)‖
  else (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional unfolding of `pSummingLHS`. -/
theorem pSummingLHS_def (p : ℝ≥0∞) {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (f : ℂ → X) :
    pSummingLHS p lam z f =
      if p = ∞ then ⨆ i : Fin n, ‖lam i‖ * ‖deriv f (z i)‖
      else (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal) ^ (1 / p.toReal) := by
  dsimp [pSummingLHS]

@[simp] theorem pSummingLHS_top {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (f : ℂ → X) :
    pSummingLHS ∞ lam z f = ⨆ i : Fin n, ‖lam i‖ * ‖deriv f (z i)‖ := by
  rw [pSummingLHS_def]; simp

@[simp] theorem pSummingLHS_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ∞) {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (f : ℂ → X) :
    pSummingLHS p lam z f =
      (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [pSummingLHS_def]; simp [hp]

/-- Nonnegativity of `pSummingLHS p lam z f` for `1 ≤ p`. -/
theorem pSummingLHS_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (f : ℂ → X) :
    0 ≤ pSummingLHS p lam z f := by
  by_cases hp : p = ∞
  · subst hp; rw [pSummingLHS_top]
    cases isEmpty_or_nonempty (Fin n)
    · simp
    · exact le_ciSup_of_le (Set.toFinite _).bddAbove (Classical.arbitrary _) (by positivity)
  · rw [pSummingLHS_of_ne_top hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) _

@[simp] theorem pSummingLHS_zero_map (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) :
    pSummingLHS p lam z (0 : ℂ → X) = 0 := by
  by_cases hp : p = ∞
  · subst hp; rw [pSummingLHS_top]; simp
  · rw [pSummingLHS_of_ne_top hp]
    have hr := toReal_pos_of_fact_one_le hp
    simp [Real.zero_rpow hr.ne', Real.zero_rpow (inv_ne_zero hr.ne')]

private lemma bddAbove_pSummingLHS_unitBall (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) :
    BddAbove (Set.range fun g : closedBall (0 : NormBlochSpace ℂ) 1 ↦
      pSummingLHS p lam z g.1) := by
  let M : ℝ := ∑ i : Fin n, ‖lam i‖ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹
  have hpt (g : closedBall (0 : NormBlochSpace ℂ) 1) (i : Fin n) :
      ‖lam i‖ * ‖deriv g.1 (z i)‖ ≤ ‖lam i‖ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ := by
    have hpos := one_sub_sq_pos' (z i).2
    have hbd : ‖deriv g.1 (z i)‖ ≤ (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀' hpos]
      simpa using (g.1.one_sub_sq_mul_norm_deriv_le_norm (z i).2).trans
        (mem_closedBall_zero_iff.mp g.2)
    exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
  by_cases hp : p = ∞
  · subst hp
    refine ⟨M, ?_⟩
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [pSummingLHS_top]
    cases isEmpty_or_nonempty (Fin n)
    · simp [M]
    · refine ciSup_le fun i ↦ (hpt g i).trans ?_
      exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖lam j‖ * (1 - ‖(z j : ℂ)‖ ^ 2)⁻¹)
        (fun j _ ↦ mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (one_sub_sq_pos' (z j).2).le))
        (Finset.mem_univ i)
  · have hr := toReal_pos_of_fact_one_le hp
    refine ⟨(∑ i : Fin n, (‖lam i‖ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹) ^ p.toReal) ^ (1 / p.toReal), ?_⟩
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [pSummingLHS_of_ne_top hp]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (by positivity) (hpt g i) hr.le)
      (div_nonneg zero_le_one hr.le)

/-- The unit-ball supremum `sup_{g ∈ B_{widehat{ℬ}(𝔻)}} pSummingLHS p lam z g` on the right-hand
side of the $p$-summing Bloch inequality. -/
noncomputable def pSummingRHS (p : ℝ≥0∞) {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) : ℝ :=
  ⨆ g : closedBall (0 : NormBlochSpace ℂ) 1, pSummingLHS p lam z g.1

/-- Definitional unfolding of `pSummingRHS`. -/
theorem pSummingRHS_def (p : ℝ≥0∞) {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) :
    pSummingRHS p lam z =
      ⨆ g : closedBall (0 : NormBlochSpace ℂ) 1, pSummingLHS p lam z g.1 := by
  dsimp [pSummingRHS]

/-- Nonnegativity of `pSummingRHS p lam z` for `1 ≤ p`. -/
theorem pSummingRHS_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) :
    0 ≤ pSummingRHS p lam z := by
  let g₀ : closedBall (0 : NormBlochSpace ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  exact (pSummingLHS_nonneg p lam z g₀.1).trans
    (le_ciSup (bddAbove_pSummingLHS_unitBall p lam z) g₀)

/-- Upper bound `pSummingLHS p lam z g ≤ pSummingRHS p lam z` for any `g` in the closed unit ball
of `NormBlochSpace ℂ`. -/
theorem pSummingLHS_le_pSummingRHS (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) {g : NormBlochSpace ℂ} (hg : ‖g‖ ≤ 1) :
    pSummingLHS p lam z g ≤ pSummingRHS p lam z :=
  le_ciSup (bddAbove_pSummingLHS_unitBall p lam z) ⟨g, mem_closedBall_zero_iff.mpr hg⟩

/-- `c ≥ 0` is a valid $p$-summing Bloch domination constant for `f : ℂ → X`. -/
def IsPSummingBlochBound (p : ℝ≥0∞) (f : ℂ → X) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1),
    pSummingLHS p lam z f ≤ c * pSummingRHS p lam z

@[simp, grind =] theorem isPSummingBlochBound_iff {p : ℝ≥0∞} {f : ℂ → X} {c : ℝ} :
    IsPSummingBlochBound p f c ↔
      0 ≤ c ∧ ∀ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1),
        pSummingLHS p lam z f ≤ c * pSummingRHS p lam z := by
  dsimp [IsPSummingBlochBound]; exact Iff.rfl

/-- `f : ℂ → X` is a *$p$-summing Bloch mapping* if it is holomorphic on `Metric.ball (0 : ℂ) 1`
and admits a finite constant `c ≥ 0` satisfying `IsPSummingBlochBound p f c`. -/
def IsPSummingBloch (p : ℝ≥0∞) (f : ℂ → X) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∃ c : ℝ, IsPSummingBlochBound p f c

@[simp, grind =] theorem isPSummingBloch_iff {p : ℝ≥0∞} {f : ℂ → X} :
    IsPSummingBloch p f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∃ c : ℝ, IsPSummingBlochBound p f c := by
  dsimp [IsPSummingBloch]; exact Iff.rfl

/-- The $p$-summing Bloch seminorm $\pi_p^{\mathcal{B}}(f) = \inf \{c \ge 0 :
\mathrm{IsPSummingBlochBound}\ p\ f\ c\}$. -/
noncomputable def pSummingBlochConst (p : ℝ≥0∞) (f : ℂ → X) : ℝ :=
  sInf {c : ℝ | IsPSummingBlochBound p f c}

/-- Definitional unfolding of `pSummingBlochConst`. -/
theorem pSummingBlochConst_def (p : ℝ≥0∞) (f : ℂ → X) :
    pSummingBlochConst p f = sInf {c : ℝ | IsPSummingBlochBound p f c} := by
  dsimp [pSummingBlochConst]

/-- Nonnegativity of `pSummingBlochConst p f`. -/
theorem pSummingBlochConst_nonneg (p : ℝ≥0∞) (f : ℂ → X) :
    0 ≤ pSummingBlochConst p f :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

/-- Upper bound `pSummingBlochConst p f ≤ c` from any witness `IsPSummingBlochBound p f c`. -/
theorem pSummingBlochConst_le_of_bound {p : ℝ≥0∞} {f : ℂ → X} {c : ℝ}
    (hc : IsPSummingBlochBound p f c) :
    pSummingBlochConst p f ≤ c :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hc

/-- Attainment of the infimum `pSummingBlochConst p f`: whenever `IsPSummingBloch p f`,
`pSummingBlochConst p f` itself is a valid domination constant. -/
theorem isPSummingBlochBound_pSummingBlochConst {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℂ → X}
    (hf : IsPSummingBloch p f) :
    IsPSummingBlochBound p f (pSummingBlochConst p f) := by
  refine ⟨pSummingBlochConst_nonneg p f, fun n lam z ↦ ?_⟩
  have hne : {c : ℝ | IsPSummingBlochBound p f c}.Nonempty := hf.2
  have hrhs := pSummingRHS_nonneg p lam z
  rcases hrhs.eq_or_lt with h0 | hpos
  · obtain ⟨c₀, hc₀⟩ := hne
    have hle0 := hc₀.2 n lam z
    rw [← h0, mul_zero] at hle0 ⊢
    exact hle0
  · rw [← div_le_iff₀ hpos]
    refine le_csInf hne fun c hc ↦ ?_
    rw [div_le_iff₀ hpos]
    exact hc.2 n lam z

/-- For a single point `z ∈ ball (0 : ℂ) 1` and weight `1`, `pSummingRHS p (fun _ ↦ 1) (fun _ ↦ z)`
equals `(1 - ‖z‖ ^ 2)⁻¹`. -/
theorem pSummingRHS_single_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    pSummingRHS p (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ ⟨z, hz⟩) =
      (1 - ‖z‖ ^ 2)⁻¹ := by
  rw [pSummingRHS_def]
  have hfun : (fun g : closedBall (0 : NormBlochSpace ℂ) 1 ↦
      pSummingLHS p (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ ⟨z, hz⟩) g.1) =
      fun g : closedBall (0 : NormBlochSpace ℂ) 1 ↦ ‖deriv g.1 z‖ := by
    ext g
    by_cases hp : p = ∞
    · subst hp; rw [pSummingLHS_top]; simp
    · rw [pSummingLHS_of_ne_top hp]
      have hr := toReal_pos_of_fact_one_le hp
      simp [Real.rpow_rpow_inv (norm_nonneg _) hr.ne']
  rw [hfun]
  exact sSup_norm_deriv_unitBall_eq hz

/-- Every `p`-summing Bloch mapping satisfies `(1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ pSummingBlochConst p f`
on `Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_sq_mul_norm_deriv_le_pSummingBlochConst {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℂ → X}
    (hf : IsPSummingBloch p f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ pSummingBlochConst p f := by
  have hb := (isPSummingBlochBound_pSummingBlochConst hf).2 1
    (fun _ ↦ (1 : ℂ)) (fun _ ↦ ⟨z, hz⟩)
  rw [pSummingRHS_single_one p hz] at hb
  have hlhs : pSummingLHS p (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ ⟨z, hz⟩) f =
      ‖deriv f z‖ := by
    by_cases hp : p = ∞
    · subst hp; rw [pSummingLHS_top]; simp
    · rw [pSummingLHS_of_ne_top hp]
      have hr := toReal_pos_of_fact_one_le hp
      simp [Real.rpow_rpow_inv (norm_nonneg _) hr.ne']
  rw [hlhs, ← one_div, mul_one_div, le_div_iff₀' (one_sub_sq_pos' hz)] at hb
  exact hb

/-- Every `p`-summing Bloch mapping satisfies `SatisfiesVectorBlochBound`. -/
theorem IsPSummingBloch.satisfiesVectorBlochBound {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℂ → X}
    (hf : IsPSummingBloch p f) : SatisfiesVectorBlochBound f :=
  ⟨pSummingBlochConst p f, fun _ hz ↦ one_sub_sq_mul_norm_deriv_le_pSummingBlochConst hf hz⟩

/-- Congruence of `IsPSummingBlochBound` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem IsPSummingBlochBound.congr {p : ℝ≥0∞} {f g : ℂ → X} {c : ℝ}
    (hc : IsPSummingBlochBound p f c) (heq : EqOn f g (ball (0 : ℂ) 1)) :
    IsPSummingBlochBound p g c := by
  refine ⟨hc.1, fun n lam z ↦ ?_⟩
  have hderiv (i : Fin n) : deriv g (z i) = deriv f (z i) :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (z i).2, fun _ hw ↦ (heq hw).symm⟩)
  have hlhs : pSummingLHS p lam z g = pSummingLHS p lam z f := by
    by_cases hp : p = ∞
    · subst hp; simp [pSummingLHS_top, hderiv]
    · simp [pSummingLHS_of_ne_top hp, hderiv]
  rw [hlhs]; exact hc.2 n lam z

/-- Congruence of `IsPSummingBloch` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem IsPSummingBloch.congr {p : ℝ≥0∞} {f g : ℂ → X} (hf : IsPSummingBloch p f)
    (heq : EqOn f g (ball (0 : ℂ) 1)) : IsPSummingBloch p g :=
  ⟨hf.1.congr fun _ hz ↦ (heq hz).symm,
    let ⟨c, hc⟩ := hf.2; ⟨c, hc.congr heq⟩⟩

/-- Congruence of `pSummingBlochConst` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem pSummingBlochConst_congr {p : ℝ≥0∞} {f g : ℂ → X}
    (heq : EqOn f g (ball (0 : ℂ) 1)) :
    pSummingBlochConst p f = pSummingBlochConst p g := by
  have hset : {c : ℝ | IsPSummingBlochBound p f c} = {c : ℝ | IsPSummingBlochBound p g c} := by
    ext c; exact ⟨fun hc ↦ hc.congr heq, fun hc ↦ hc.congr heq.symm⟩
  simp only [pSummingBlochConst_def, hset]

end PSummingDefs

/-! ### 3. Inclusions (`Proposition 1.1`) -/

section Inclusions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_mul_one_sub_sq_inv_le_pSummingRHS_top {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (i : Fin n) :
    ‖lam i‖ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ ≤ pSummingRHS ∞ lam z := by
  have hpos := one_sub_sq_pos' (z i).2
  have htest := pSummingLHS_le_pSummingRHS ∞ lam z (g := blochTestFun (z i).2)
    (norm_blochTestFun (z i).2).le
  rw [pSummingLHS_top] at htest
  have hle_i : ‖lam i‖ * ‖deriv (blochTestFun (z i).2) (z i)‖ ≤
      ⨆ j : Fin n, ‖lam j‖ * ‖deriv (blochTestFun (z i).2) (z j)‖ :=
    le_ciSup (f := fun j : Fin n ↦ ‖lam j‖ * ‖deriv (blochTestFun (z i).2) (z j)‖)
      (Set.toFinite _).bddAbove i
  rw [deriv_blochTestFun_self (z i).2, norm_inv, Complex.norm_of_nonneg hpos.le] at hle_i
  exact hle_i.trans htest

/-- **Proposition 1.1 (`\label{prop-1}`, top case)**: For `p = ∞`, `IsPSummingBloch ∞ f` is
equivalent to `f` being holomorphic on `ball (0 : ℂ) 1` with `SatisfiesVectorBlochBound f`. -/
theorem isPSummingBloch_top_iff {f : ℂ → X} :
    IsPSummingBloch ∞ f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ SatisfiesVectorBlochBound f := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.satisfiesVectorBlochBound⟩, fun ⟨hdiff, c, hc⟩ ↦ ?_⟩
  let c₀ : ℝ := max c 0
  refine ⟨hdiff, c₀, le_max_right c 0, fun n lam z ↦ ?_⟩
  rw [pSummingLHS_top]
  rcases isEmpty_or_nonempty (Fin n) with h_empty | h_nonempty
  · simp only [iSup, Set.range_eq_empty_iff.mpr h_empty, Real.sSup_empty]
    exact mul_nonneg (le_max_right c 0) (pSummingRHS_nonneg ∞ lam z)
  · refine ciSup_le fun i ↦ ?_
    have hpos := one_sub_sq_pos' (z i).2
    have hfi : ‖deriv f (z i)‖ ≤ c₀ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ := by
      rw [← one_div, mul_one_div, le_div_iff₀' hpos]
      exact (hc (z i).1 (z i).2).trans (le_max_left c 0)
    calc
      ‖lam i‖ * ‖deriv f (z i)‖ ≤ ‖lam i‖ * (c₀ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hfi (norm_nonneg _)
      _ = c₀ * (‖lam i‖ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹) := by ring
      _ ≤ c₀ * pSummingRHS ∞ lam z :=
        mul_le_mul_of_nonneg_left (norm_mul_one_sub_sq_inv_le_pSummingRHS_top lam z i)
          (le_max_right c 0)

/-- **Proposition 1.1 (`\label{prop-1}`, top norm)**: On `VectorBlochSpace X`,
`pSummingBlochConst ∞ f = f.blochSeminorm`. -/
theorem pSummingBlochConst_top_eq_blochSeminorm (f : VectorBlochSpace X) :
    pSummingBlochConst ∞ f = f.blochSeminorm := by
  have hf : IsPSummingBloch ∞ f :=
    isPSummingBloch_top_iff.mpr ⟨f.differentiableOn, f.satisfiesVectorBlochBound⟩
  refine le_antisymm (pSummingBlochConst_le_of_bound ⟨f.blochSeminorm_nonneg, fun n lam z ↦ ?_⟩)
    ((f.blochSeminorm_le_iff).mpr fun w hw ↦
      one_sub_sq_mul_norm_deriv_le_pSummingBlochConst hf hw)
  rw [pSummingLHS_top]
  rcases isEmpty_or_nonempty (Fin n) with h_empty | h_nonempty
  · simp only [iSup, Set.range_eq_empty_iff.mpr h_empty, Real.sSup_empty]
    exact mul_nonneg f.blochSeminorm_nonneg (pSummingRHS_nonneg ∞ lam z)
  · refine ciSup_le fun i ↦ ?_
    have hpos := one_sub_sq_pos' (z i).2
    have hfi : ‖deriv f (z i)‖ ≤ f.blochSeminorm * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ := by
      rw [← one_div, mul_one_div, le_div_iff₀' hpos]
      exact f.one_sub_sq_mul_norm_deriv_le (z i).2
    calc
      ‖lam i‖ * ‖deriv f (z i)‖ ≤ ‖lam i‖ * (f.blochSeminorm * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hfi (norm_nonneg _)
      _ = f.blochSeminorm * (‖lam i‖ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹) := by ring
      _ ≤ f.blochSeminorm * pSummingRHS ∞ lam z :=
        mul_le_mul_of_nonneg_left (norm_mul_one_sub_sq_inv_le_pSummingRHS_top lam z i)
          f.blochSeminorm_nonneg

private lemma holder_finite_single {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) {n : ℕ}
    (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i : Fin n, (a i ^ (q / p - 1) * b i) ^ p) ^ (1 / p) ≤
      (∑ i : Fin n, a i ^ q) ^ (1 / p - 1 / q) * (∑ i : Fin n, b i ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  set r : ℝ := q / p
  have hr1 : 1 < r := (one_lt_div hp0).mpr hpq
  set r' : ℝ := r / (r - 1)
  have hconj : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr1
  have hterm_eq (i : Fin n) : (a i ^ (q / p - 1) * b i) ^ p = a i ^ (q - p) * b i ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg (ha i) _) (hb i), ← Real.rpow_mul (ha i)]
    have hexp : (q / p - 1) * p = q - p := by field_simp [hp0.ne']
    rw [hexp]
  have hsum_eq : (∑ i : Fin n, (a i ^ (q / p - 1) * b i) ^ p) =
      ∑ i : Fin n, a i ^ (q - p) * b i ^ p := Finset.sum_congr rfl fun i _ ↦ hterm_eq i
  rw [hsum_eq]
  have hhold := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin n))
    (fun i ↦ a i ^ (q - p)) (fun i ↦ b i ^ p) hconj.symm
  have ha_norm : (∑ i : Fin n, |a i ^ (q - p)| ^ r') ^ (1 / r') =
      (∑ i : Fin n, a i ^ q) ^ ((q - p) / q) := by
    have ht (i : Fin n) : |a i ^ (q - p)| ^ r' = a i ^ q := by
      rw [abs_of_nonneg (Real.rpow_nonneg (ha i) _), ← Real.rpow_mul (ha i)]
      have hexp : (q - p) * r' = q := by
        dsimp [r', r]; field_simp [hp0.ne', (sub_pos.mpr hpq).ne']
      rw [hexp]
    have hsum_a : (∑ i : Fin n, |a i ^ (q - p)| ^ r') = ∑ i : Fin n, a i ^ q :=
      Finset.sum_congr rfl fun i _ ↦ ht i
    have hexp' : 1 / r' = (q - p) / q := by
      dsimp [r', r]; field_simp [hp0.ne', hq0.ne', (sub_pos.mpr hpq).ne']
    rw [hsum_a, hexp']
  have hb_norm : (∑ i : Fin n, |b i ^ p| ^ r) ^ (1 / r) =
      (∑ i : Fin n, b i ^ q) ^ (p / q) := by
    have ht (i : Fin n) : |b i ^ p| ^ r = b i ^ q := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hb i) _), ← Real.rpow_mul (hb i)]
      dsimp [r]; rw [mul_div_cancel₀ _ hp0.ne']
    have hsum_b : (∑ i : Fin n, |b i ^ p| ^ r) = ∑ i : Fin n, b i ^ q :=
      Finset.sum_congr rfl fun i _ ↦ ht i
    have hexp' : 1 / r = p / q := by dsimp [r]; field_simp [hp0.ne', hq0.ne']
    rw [hsum_b, hexp']
  rw [ha_norm, hb_norm] at hhold
  have hnn_sum : 0 ≤ ∑ i : Fin n, a i ^ (q - p) * b i ^ p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _)
  have hSa : 0 ≤ ∑ i : Fin n, a i ^ q := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) q
  have hSb : 0 ≤ ∑ i : Fin n, b i ^ q := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hb i) q
  calc
    (∑ i : Fin n, a i ^ (q - p) * b i ^ p) ^ (1 / p)
        ≤ ((∑ i : Fin n, a i ^ q) ^ ((q - p) / q) * (∑ i : Fin n, b i ^ q) ^ (p / q)) ^ (1 / p) :=
          Real.rpow_le_rpow hnn_sum hhold (by positivity)
    _ = ((∑ i : Fin n, a i ^ q) ^ ((q - p) / q)) ^ (1 / p) *
          ((∑ i : Fin n, b i ^ q) ^ (p / q)) ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg hSa _) (Real.rpow_nonneg hSb _)
    _ = (∑ i : Fin n, a i ^ q) ^ (1 / p - 1 / q) * (∑ i : Fin n, b i ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hSa, ← Real.rpow_mul hSb]
          have h1 : ((q - p) / q) * (1 / p) = 1 / p - 1 / q := by
            field_simp [hp0.ne', hq0.ne']
          have h2 : (p / q) * (1 / p) = 1 / q := by field_simp [hp0.ne', hq0.ne']
          rw [h1, h2]

/-- **Proposition 1.1 (`\label{prop-1}`, monotonicity)**: If `1 ≤ p ≤ q ≤ ∞`, then every
`p`-summing Bloch mapping is `q`-summing Bloch with
`pSummingBlochConst q f ≤ pSummingBlochConst p f`. -/
theorem isPSummingBloch_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {f : ℂ → X} (hf : IsPSummingBloch p f) :
    IsPSummingBloch q f ∧ pSummingBlochConst q f ≤ pSummingBlochConst p f := by
  rcases hpq.eq_or_lt with rfl | hlt
  · exact ⟨hf, le_rfl⟩
  by_cases hqtop : q = ∞
  · subst hqtop
    have hf_top : IsPSummingBloch ∞ f :=
      isPSummingBloch_top_iff.mpr ⟨hf.1, hf.satisfiesVectorBlochBound⟩
    refine ⟨hf_top,
      pSummingBlochConst_le_of_bound ⟨pSummingBlochConst_nonneg p f, fun n lam z ↦ ?_⟩⟩
    rw [pSummingLHS_top]
    rcases isEmpty_or_nonempty (Fin n) with h_empty | h_nonempty
    · simp only [iSup, Set.range_eq_empty_iff.mpr h_empty, Real.sSup_empty]
      exact mul_nonneg (pSummingBlochConst_nonneg p f) (pSummingRHS_nonneg ∞ lam z)
    · refine ciSup_le fun i ↦ ?_
      have hpos := one_sub_sq_pos' (z i).2
      have hfi : ‖deriv f (z i)‖ ≤ pSummingBlochConst p f * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ := by
        rw [← one_div, mul_one_div, le_div_iff₀' hpos]
        exact one_sub_sq_mul_norm_deriv_le_pSummingBlochConst hf (z i).2
      calc
        ‖lam i‖ * ‖deriv f (z i)‖
            ≤ ‖lam i‖ * (pSummingBlochConst p f * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hfi (norm_nonneg _)
        _ = pSummingBlochConst p f * (‖lam i‖ * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹) := by ring
        _ ≤ pSummingBlochConst p f * pSummingRHS ∞ lam z :=
              mul_le_mul_of_nonneg_left (norm_mul_one_sub_sq_inv_le_pSummingRHS_top lam z i)
                (pSummingBlochConst_nonneg p f)
  · have hptop : p ≠ ∞ := ne_top_of_lt hlt
    have hp1 : 1 ≤ p.toReal := one_le_toReal_of_fact hptop
    have hp0 : 0 < p.toReal := toReal_pos_of_fact_one_le hptop
    have hq0 : 0 < q.toReal := toReal_pos_of_fact_one_le hqtop
    have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hptop hqtop).mpr hlt
    have hb : IsPSummingBlochBound q f (pSummingBlochConst p f) := by
      refine ⟨pSummingBlochConst_nonneg p f, fun n lam z ↦ ?_⟩
      rw [pSummingLHS_of_ne_top hqtop]
      let a (i : Fin n) : ℝ := ‖lam i‖ * ‖deriv f (z i)‖
      set S : ℝ := ∑ i : Fin n, a i ^ q.toReal
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _
      rcases hS_nn.eq_or_lt with hS0 | hSpos
      · rw [← hS0, Real.zero_rpow (one_div_ne_zero hq0.ne')]
        exact mul_nonneg (pSummingBlochConst_nonneg p f) (pSummingRHS_nonneg q lam z)
      · let mu (i : Fin n) : ℂ :=
          ((‖lam i‖ ^ (q.toReal / p.toReal) * ‖deriv f (z i)‖ ^ (q.toReal / p.toReal - 1) : ℝ) : ℂ)
        have hmu_norm (i : Fin n) : ‖mu i‖ = a i ^ (q.toReal / p.toReal - 1) * ‖lam i‖ := by
          dsimp [mu, a]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          rcases (norm_nonneg (lam i)).eq_or_lt with hli0 | hlipos
          · rw [← hli0, Real.zero_rpow (div_ne_zero hq0.ne' hp0.ne'),
              Real.zero_rpow (sub_ne_zero.mpr ((one_lt_div hp0).mpr hpq_real).ne'),
              zero_mul, mul_zero]
          · have h1 : ‖lam i‖ ^ (q.toReal / p.toReal) =
                ‖lam i‖ ^ (q.toReal / p.toReal - 1) * ‖lam i‖ := by
              calc
                ‖lam i‖ ^ (q.toReal / p.toReal)
                    = ‖lam i‖ ^ ((q.toReal / p.toReal - 1) + 1) := by ring_nf
                _ = ‖lam i‖ ^ (q.toReal / p.toReal - 1) * ‖lam i‖ ^ (1 : ℝ) :=
                    Real.rpow_add hlipos _ _
                _ = ‖lam i‖ ^ (q.toReal / p.toReal - 1) * ‖lam i‖ := by rw [Real.rpow_one]
            rw [h1]
            ring
        have hmu_f (i : Fin n) : (‖mu i‖ * ‖deriv f (z i)‖) ^ p.toReal = a i ^ q.toReal := by
          rw [hmu_norm, mul_assoc, ← show a i = ‖lam i‖ * ‖deriv f (z i)‖ from rfl]
          rcases (show 0 ≤ a i by positivity).eq_or_lt with hai0 | haipos
          · rw [← hai0, Real.zero_rpow (sub_ne_zero.mpr ((one_lt_div hp0).mpr hpq_real).ne'),
              zero_mul, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
          · have h1 : a i ^ (q.toReal / p.toReal - 1) * a i = a i ^ (q.toReal / p.toReal) := by
              calc
                a i ^ (q.toReal / p.toReal - 1) * a i
                    = a i ^ (q.toReal / p.toReal - 1) * a i ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = a i ^ ((q.toReal / p.toReal - 1) + 1) := (Real.rpow_add haipos _ _).symm
                _ = a i ^ (q.toReal / p.toReal) := by ring_nf
            rw [h1, ← Real.rpow_mul haipos.le, div_mul_cancel₀ _ hp0.ne']
        have hdom := (isPSummingBlochBound_pSummingBlochConst hf).2 n mu z
        rw [pSummingLHS_of_ne_top hptop] at hdom
        simp_rw [hmu_f] at hdom
        have hrhs_bound : pSummingRHS p mu z ≤ S ^ (1 / p.toReal - 1 / q.toReal) *
            pSummingRHS q lam z := by
          rw [pSummingRHS_def]
          refine ciSup_le fun g ↦ ?_
          rw [pSummingLHS_of_ne_top hptop]
          have hrewrite : (∑ i : Fin n, (‖mu i‖ * ‖deriv g.1 (z i)‖) ^ p.toReal) ^ (1 / p.toReal) =
              (∑ i : Fin n, (a i ^ (q.toReal / p.toReal - 1) *
                (‖lam i‖ * ‖deriv g.1 (z i)‖)) ^ p.toReal) ^ (1 / p.toReal) := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hmu_norm, mul_assoc]
          rw [hrewrite]
          refine (holder_finite_single hp1 hpq_real a
            (fun i ↦ ‖lam i‖ * ‖deriv g.1 (z i)‖) (fun _ ↦ by positivity)
            (fun _ ↦ by positivity)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hS_nn _)
          have hg_le := pSummingLHS_le_pSummingRHS q lam z (mem_closedBall_zero_iff.mp g.2)
          rwa [pSummingLHS_of_ne_top hqtop] at hg_le
        have hcomb : S ^ (1 / p.toReal) ≤ pSummingBlochConst p f *
            (S ^ (1 / p.toReal - 1 / q.toReal) * pSummingRHS q lam z) :=
          hdom.trans (mul_le_mul_of_nonneg_left hrhs_bound (pSummingBlochConst_nonneg p f))
        have hS_split : S ^ (1 / p.toReal) =
            S ^ (1 / p.toReal - 1 / q.toReal) * S ^ (1 / q.toReal) := by
          rw [← Real.rpow_add hSpos]; congr 1; ring
        have hfac_pos : 0 < S ^ (1 / p.toReal - 1 / q.toReal) := Real.rpow_pos_of_pos hSpos _
        rw [hS_split, mul_left_comm] at hcomb
        exact le_of_mul_le_mul_left hcomb hfac_pos
    exact ⟨⟨hf.1, pSummingBlochConst p f, hb⟩, pSummingBlochConst_le_of_bound hb⟩

/-- Monotonicity of `pSummingBlochConst` alone: if `1 ≤ p ≤ q ≤ ∞` and `IsPSummingBloch p f`,
then `pSummingBlochConst q f ≤ pSummingBlochConst p f`. -/
theorem pSummingBlochConst_le_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {f : ℂ → X} (hf : IsPSummingBloch p f) :
    pSummingBlochConst q f ≤ pSummingBlochConst p f :=
  (isPSummingBloch_of_le hpq hf).2

end Inclusions

/-! ### 4. Spaces $\Pi_p^{\mathcal{B}}(\mathbb{D}, X)$ and
$\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X)$ -/

/-- The linear space $\Pi_p^{\mathcal{B}}(\mathbb{D}, X)$ of $p$-summing Bloch mappings from
`Metric.ball (0 : ℂ) 1` into `X`, normalized to `0` outside the disc. -/
structure PSummingBlochSpace (p : ℝ≥0∞) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] extends VectorBlochSpace X where
  /-- The $p$-summing Bloch property on `Metric.ball (0 : ℂ) 1`. -/
  isPSummingBloch' : IsPSummingBloch p toFun

/-- The Banach space $\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X)$ of normalized $p$-summing
Bloch mappings (`f 0 = 0`), equipped with the norm $\pi_p^{\mathcal{B}}(f)$. -/
structure NormPSummingBlochSpace (p : ℝ≥0∞) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] extends NormBlochSpace X where
  /-- The $p$-summing Bloch property on `Metric.ball (0 : ℂ) 1`. -/
  isPSummingBloch' : IsPSummingBloch p toFun

section PSummingBasic

variable {p : ℝ≥0∞} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace PSummingBlochSpace

instance instFunLike : FunLike (PSummingBlochSpace p X) ℂ X where
  coe f := f.toVectorBlochSpace
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp, grind =] lemma coe_toVectorBlochSpace (f : PSummingBlochSpace p X) :
    (f.toVectorBlochSpace : ℂ → X) = f := rfl
@[ext] theorem ext {f g : PSummingBlochSpace p X} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] lemma apply_eq_zero_of_notMem (f : PSummingBlochSpace p X) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.toVectorBlochSpace.apply_eq_zero_of_notMem hz
lemma differentiableOn (f : PSummingBlochSpace p X) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.toVectorBlochSpace.differentiableOn
lemma isPSummingBloch (f : PSummingBlochSpace p X) : IsPSummingBloch p f := f.isPSummingBloch'

/-- The $p$-summing Bloch seminorm $\pi_p^{\mathcal{B}}(f)$ on `PSummingBlochSpace p X`. -/
noncomputable def pSummingSeminorm (f : PSummingBlochSpace p X) : ℝ :=
  pSummingBlochConst p f

lemma pSummingSeminorm_def (f : PSummingBlochSpace p X) :
    f.pSummingSeminorm = pSummingBlochConst p f := by
  dsimp [pSummingSeminorm]
lemma pSummingSeminorm_nonneg (f : PSummingBlochSpace p X) : 0 ≤ f.pSummingSeminorm :=
  pSummingBlochConst_nonneg p f

end PSummingBlochSpace

namespace NormPSummingBlochSpace

instance instFunLike : FunLike (NormPSummingBlochSpace p X) ℂ X where
  coe f := f.toNormBlochSpace
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp, grind =] lemma coe_toNormBlochSpace (f : NormPSummingBlochSpace p X) :
    (f.toNormBlochSpace : ℂ → X) = f := rfl
@[ext] theorem ext {f g : NormPSummingBlochSpace p X} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] lemma apply_zero (f : NormPSummingBlochSpace p X) : f 0 = 0 :=
  f.toNormBlochSpace.apply_zero
@[simp, grind =] lemma apply_eq_zero_of_notMem (f : NormPSummingBlochSpace p X) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.toNormBlochSpace.apply_eq_zero_of_notMem hz
lemma differentiableOn (f : NormPSummingBlochSpace p X) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.toNormBlochSpace.differentiableOn
lemma isPSummingBloch (f : NormPSummingBlochSpace p X) : IsPSummingBloch p f := f.isPSummingBloch'

/-- Convert `f : NormPSummingBlochSpace p X` into `PSummingBlochSpace p X`. -/
def toPSummingBlochSpace (f : NormPSummingBlochSpace p X) : PSummingBlochSpace p X where
  toVectorBlochSpace := f.toVectorBlochSpace
  isPSummingBloch' := f.isPSummingBloch'

@[simp, grind =] lemma toPSummingBlochSpace_apply (f : NormPSummingBlochSpace p X) (z : ℂ) :
    f.toPSummingBlochSpace z = f z := by
  dsimp [toPSummingBlochSpace]; rfl

end NormPSummingBlochSpace

end PSummingBasic

section PSummingSpaces

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Subadditivity of `pSummingLHS p lam z` on `VectorBlochSpace X`. -/
lemma pSummingLHS_add_le {n : ℕ} (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1)
    (f g : VectorBlochSpace X) :
    pSummingLHS p lam z (f + g : ℂ → X) ≤
      pSummingLHS p lam z f + pSummingLHS p lam z g := by
  have hderiv (i : Fin n) :
      ‖deriv (f + g : ℂ → X) (z i)‖ ≤ ‖deriv f (z i)‖ + ‖deriv g (z i)‖ := by
    rw [show (f + g : ℂ → X) = (f + g : VectorBlochSpace X) from rfl,
      f.deriv_add_of_mem g (z i).2]
    exact norm_add_le _ _
  by_cases hp : p = ∞
  · subst hp; rw [pSummingLHS_top, pSummingLHS_top, pSummingLHS_top]
    cases isEmpty_or_nonempty (Fin n)
    · simp
    · refine ciSup_le fun i ↦ ?_
      have h1 : ‖lam i‖ * ‖deriv (f + g : ℂ → X) (z i)‖ ≤
          ‖lam i‖ * ‖deriv f (z i)‖ + ‖lam i‖ * ‖deriv g (z i)‖ := by
        nlinarith [hderiv i, norm_nonneg (lam i)]
      exact h1.trans (add_le_add
        (le_ciSup (f := fun j : Fin n ↦ ‖lam j‖ * ‖deriv f (z j)‖) (Set.toFinite _).bddAbove i)
        (le_ciSup (f := fun j : Fin n ↦ ‖lam j‖ * ‖deriv g (z j)‖) (Set.toFinite _).bddAbove i))
  · rw [pSummingLHS_of_ne_top hp, pSummingLHS_of_ne_top hp, pSummingLHS_of_ne_top hp]
    have hr1 : 1 ≤ p.toReal := one_le_toReal_of_fact hp
    have hr0 : 0 < p.toReal := toReal_pos_of_fact_one_le hp
    have hpt (i : Fin n) :
        (‖lam i‖ * ‖deriv (f + g : ℂ → X) (z i)‖) ^ p.toReal ≤
          (‖lam i‖ * ‖deriv f (z i)‖ + ‖lam i‖ * ‖deriv g (z i)‖) ^ p.toReal :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [hderiv i, norm_nonneg (lam i)]) hr0.le
    have hmink :
        (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖ +
            ‖lam i‖ * ‖deriv g (z i)‖) ^ p.toReal) ^ (1 / p.toReal) ≤
          (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal) ^ (1 / p.toReal) +
            (∑ i : Fin n, (‖lam i‖ * ‖deriv g (z i)‖) ^ p.toReal) ^ (1 / p.toReal) := by
      have h1 : ∀ i : Fin n, |‖lam i‖ * ‖deriv f (z i)‖ + ‖lam i‖ * ‖deriv g (z i)‖| =
          ‖lam i‖ * ‖deriv f (z i)‖ + ‖lam i‖ * ‖deriv g (z i)‖ :=
        fun _ ↦ abs_of_nonneg (by positivity)
      have h2 : ∀ i : Fin n, |‖lam i‖ * ‖deriv f (z i)‖| =
          ‖lam i‖ * ‖deriv f (z i)‖ := fun _ ↦ abs_of_nonneg (by positivity)
      have h3 : ∀ i : Fin n, |‖lam i‖ * ‖deriv g (z i)‖| =
          ‖lam i‖ * ‖deriv g (z i)‖ := fun _ ↦ abs_of_nonneg (by positivity)
      simpa only [h1, h2, h3] using Real.Lp_add_le (Finset.univ : Finset (Fin n))
        (fun i ↦ ‖lam i‖ * ‖deriv f (z i)‖) (fun i ↦ ‖lam i‖ * ‖deriv g (z i)‖) hr1
    calc
      (∑ i : Fin n, (‖lam i‖ * ‖deriv (f + g : ℂ → X) (z i)‖) ^ p.toReal) ^ (1 / p.toReal)
          ≤ (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖ +
              ‖lam i‖ * ‖deriv g (z i)‖) ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
      _ ≤ (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal) ^ (1 / p.toReal) +
            (∑ i : Fin n, (‖lam i‖ * ‖deriv g (z i)‖) ^ p.toReal) ^ (1 / p.toReal) := hmink

/-- Homogeneity of `pSummingLHS p lam z` under scalar multiplication on `VectorBlochSpace X`. -/
lemma pSummingLHS_smul_eq (c : ℂ) {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (f : VectorBlochSpace X) :
    pSummingLHS p lam z (fun w ↦ c • f w) = ‖c‖ * pSummingLHS p lam z f := by
  have hderiv (i : Fin n) : ‖deriv (fun w ↦ c • f w) (z i)‖ = ‖c‖ * ‖deriv f (z i)‖ := by
    rw [show (fun w ↦ c • f w) = (c • f : VectorBlochSpace X) from rfl,
      f.deriv_smul_of_mem c (z i).2, norm_smul]
  by_cases hp : p = ∞
  · subst hp; rw [pSummingLHS_top, pSummingLHS_top]
    cases isEmpty_or_nonempty (Fin n)
    · simp
    · simp_rw [hderiv, ← mul_assoc, mul_comm _ ‖c‖, mul_assoc]
      exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
  · rw [pSummingLHS_of_ne_top hp, pSummingLHS_of_ne_top hp]
    have hr0 : 0 < p.toReal := toReal_pos_of_fact_one_le hp
    have hterm (i : Fin n) :
        (‖lam i‖ * ‖deriv (fun w ↦ c • f w) (z i)‖) ^ p.toReal =
          ‖c‖ ^ p.toReal * (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal := by
      rw [hderiv, show ‖lam i‖ * (‖c‖ * ‖deriv f (z i)‖) =
        ‖c‖ * (‖lam i‖ * ‖deriv f (z i)‖) by ring,
        Real.mul_rpow (norm_nonneg c) (by positivity)]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity),
      ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hr0.ne', Real.rpow_one]

namespace PSummingBlochSpace

noncomputable instance instZero : Zero (PSummingBlochSpace p X) where
  zero := ⟨0, isPSummingBloch_iff.mpr ⟨differentiableOn_const 0, 0,
    isPSummingBlochBound_iff.mpr ⟨le_rfl, fun _ lam z ↦ by
      have h0 : (0 : VectorBlochSpace X).toFun = 0 := funext fun w ↦ VectorBlochSpace.zero_apply w
      rw [h0, pSummingLHS_zero_map]; simp⟩⟩⟩

noncomputable instance instAdd : Add (PSummingBlochSpace p X) where
  add f g := ⟨f.toVectorBlochSpace + g.toVectorBlochSpace,
    isPSummingBloch_iff.mpr ⟨(f.toVectorBlochSpace + g.toVectorBlochSpace).differentiableOn,
      f.pSummingSeminorm + g.pSummingSeminorm,
      isPSummingBlochBound_iff.mpr
        ⟨add_nonneg f.pSummingSeminorm_nonneg g.pSummingSeminorm_nonneg,
          fun n lam z ↦ by
            have hsum : (f.toVectorBlochSpace + g.toVectorBlochSpace).toFun =
                (f.toVectorBlochSpace + g.toVectorBlochSpace : ℂ → X) := rfl
            rw [hsum]
            refine (pSummingLHS_add_le lam z f.toVectorBlochSpace g.toVectorBlochSpace).trans ?_
            rw [add_mul]
            exact add_le_add ((isPSummingBlochBound_pSummingBlochConst f.isPSummingBloch).2 n lam z)
              ((isPSummingBlochBound_pSummingBlochConst g.isPSummingBloch).2 n lam z)⟩⟩⟩

noncomputable instance instNeg : Neg (PSummingBlochSpace p X) where
  neg f := ⟨-f.toVectorBlochSpace,
    isPSummingBloch_iff.mpr ⟨(-f.toVectorBlochSpace).differentiableOn,
      f.pSummingSeminorm, isPSummingBlochBound_iff.mpr ⟨f.pSummingSeminorm_nonneg, fun n lam z ↦ by
        have h1 := pSummingLHS_smul_eq (p := p) (-1 : ℂ) lam z f.toVectorBlochSpace
        rw [norm_neg, norm_one, one_mul] at h1
        have heq : (fun w ↦ (-1 : ℂ) • f.toVectorBlochSpace w) =
            (-f.toVectorBlochSpace).toFun := funext fun w ↦ by
          change (-1 : ℂ) • f.toVectorBlochSpace w = (-f.toVectorBlochSpace) w
          rw [VectorBlochSpace.neg_apply, neg_one_smul]
        rw [← heq, h1]
        exact (isPSummingBlochBound_pSummingBlochConst f.isPSummingBloch).2 n lam z⟩⟩⟩

noncomputable instance instSub : Sub (PSummingBlochSpace p X) where
  sub f g := ⟨f.toVectorBlochSpace - g.toVectorBlochSpace,
    isPSummingBloch_iff.mpr ⟨(f.toVectorBlochSpace - g.toVectorBlochSpace).differentiableOn,
      f.pSummingSeminorm + g.pSummingSeminorm,
      isPSummingBlochBound_iff.mpr
        ⟨add_nonneg f.pSummingSeminorm_nonneg g.pSummingSeminorm_nonneg,
          fun n lam z ↦ by
            have hsub : (f.toVectorBlochSpace - g.toVectorBlochSpace).toFun =
                (f.toVectorBlochSpace + (-g.toVectorBlochSpace) : ℂ → X) := funext fun w ↦ by
              change (f.toVectorBlochSpace - g.toVectorBlochSpace) w =
                f.toVectorBlochSpace w + (-g.toVectorBlochSpace) w
              rw [VectorBlochSpace.sub_apply, VectorBlochSpace.neg_apply, sub_eq_add_neg]
            rw [hsub]
            refine (pSummingLHS_add_le lam z f.toVectorBlochSpace (-g.toVectorBlochSpace)).trans ?_
            rw [add_mul]
            refine add_le_add
              ((isPSummingBlochBound_pSummingBlochConst f.isPSummingBloch).2 n lam z) ?_
            have heq : ((-g.toVectorBlochSpace : VectorBlochSpace X) : ℂ → X) =
                fun w ↦ (-1 : ℂ) • g.toVectorBlochSpace w := funext fun w ↦ by
              rw [VectorBlochSpace.neg_apply, neg_one_smul]
            rw [heq, pSummingLHS_smul_eq (-1 : ℂ) lam z g.toVectorBlochSpace,
              norm_neg, norm_one, one_mul]
            exact (isPSummingBlochBound_pSummingBlochConst g.isPSummingBloch).2 n lam z⟩⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (PSummingBlochSpace p X) where
  smul c f := ⟨c • f.toVectorBlochSpace,
    isPSummingBloch_iff.mpr ⟨(c • f.toVectorBlochSpace).differentiableOn,
      ‖c‖ * f.pSummingSeminorm,
      isPSummingBlochBound_iff.mpr
        ⟨mul_nonneg (norm_nonneg c) f.pSummingSeminorm_nonneg,
          fun n lam z ↦ by
            have hsm : (c • f.toVectorBlochSpace).toFun = fun w ↦ c • f.toVectorBlochSpace w :=
              funext fun w ↦ VectorBlochSpace.smul_apply c f.toVectorBlochSpace w
            rw [hsm, pSummingLHS_smul_eq c lam z f.toVectorBlochSpace, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((isPSummingBlochBound_pSummingBlochConst f.isPSummingBloch).2 n lam z)
              (norm_nonneg c)⟩⟩⟩

noncomputable instance instSMulReal : SMul ℝ (PSummingBlochSpace p X) where
  smul r f := (r : ℂ) • f

@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : PSummingBlochSpace p X) z = 0 := rfl
@[simp, grind =] lemma add_apply (f g : PSummingBlochSpace p X) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] lemma neg_apply (f : PSummingBlochSpace p X) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] lemma sub_apply (f g : PSummingBlochSpace p X) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (f : PSummingBlochSpace p X) (z : ℂ) :
    (c • f) z = c • f z := rfl
@[simp, grind =] lemma real_smul_apply (r : ℝ) (f : PSummingBlochSpace p X) (z : ℂ) :
    (r • f) z = (r : ℂ) • f z := rfl

noncomputable instance instAddCommGroup : AddCommGroup (PSummingBlochSpace p X) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

noncomputable instance instModuleComplex : Module ℂ (PSummingBlochSpace p X) where
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℂ _

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (PSummingBlochSpace p X) where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_smul]

noncomputable instance instModuleReal : Module ℝ (PSummingBlochSpace p X) :=
  Module.compHom (PSummingBlochSpace p X) (algebraMap ℝ ℂ)

@[simp] lemma pSummingSeminorm_zero : (0 : PSummingBlochSpace p X).pSummingSeminorm = 0 :=
  le_antisymm (pSummingBlochConst_le_of_bound
    (isPSummingBlochBound_iff.mpr ⟨le_rfl, fun _ lam z ↦ by
      have h0 : ((0 : PSummingBlochSpace p X) : ℂ → X) = 0 := funext fun w ↦ zero_apply w
      rw [h0, pSummingLHS_zero_map]; simp⟩)) (pSummingSeminorm_nonneg _)

lemma pSummingSeminorm_add_le (f g : PSummingBlochSpace p X) :
    (f + g).pSummingSeminorm ≤ f.pSummingSeminorm + g.pSummingSeminorm :=
  pSummingBlochConst_le_of_bound
    (isPSummingBlochBound_iff.mpr
      ⟨add_nonneg f.pSummingSeminorm_nonneg g.pSummingSeminorm_nonneg,
        fun n lam z ↦ by
          have hadd : ((f + g : PSummingBlochSpace p X) : ℂ → X) =
              (f.toVectorBlochSpace + g.toVectorBlochSpace : ℂ → X) := rfl
          rw [hadd]
          refine (pSummingLHS_add_le lam z f.toVectorBlochSpace g.toVectorBlochSpace).trans ?_
          rw [add_mul]
          exact add_le_add ((isPSummingBlochBound_pSummingBlochConst f.isPSummingBloch).2 n lam z)
            ((isPSummingBlochBound_pSummingBlochConst g.isPSummingBloch).2 n lam z)⟩)

lemma pSummingSeminorm_smul (c : ℂ) (f : PSummingBlochSpace p X) :
    (c • f).pSummingSeminorm = ‖c‖ * f.pSummingSeminorm := by
  refine le_antisymm (pSummingBlochConst_le_of_bound
    (isPSummingBlochBound_iff.mpr
      ⟨mul_nonneg (norm_nonneg c) f.pSummingSeminorm_nonneg, fun n lam z ↦ by
        have hsm : ((c • f : PSummingBlochSpace p X) : ℂ → X) =
            fun w ↦ c • f.toVectorBlochSpace w := funext fun w ↦ smul_apply c f w
        rw [hsm, pSummingLHS_smul_eq c lam z f.toVectorBlochSpace, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((isPSummingBlochBound_pSummingBlochConst f.isPSummingBloch).2 n lam z)
          (norm_nonneg c)⟩)) ?_
  by_cases hc : c = 0; · simp [hc]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← le_div_iff₀' hcpos]
  refine pSummingBlochConst_le_of_bound
    (isPSummingBlochBound_iff.mpr ⟨div_nonneg (c • f).pSummingSeminorm_nonneg hcpos.le,
      fun n lam z ↦ ?_⟩)
  have hinv : (f : ℂ → X) = fun w ↦ c⁻¹ • (c • f).toVectorBlochSpace w := by
    ext w
    have h1 : (c • f).toVectorBlochSpace w = c • f w := smul_apply c f w
    rw [h1, inv_smul_smul₀ hc]
  rw [hinv, pSummingLHS_smul_eq c⁻¹ lam z (c • f).toVectorBlochSpace, norm_inv, inv_mul_eq_div,
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right hcpos]
  exact (isPSummingBlochBound_pSummingBlochConst (c • f).isPSummingBloch).2 n lam z

@[simp] lemma pSummingSeminorm_neg (f : PSummingBlochSpace p X) :
    (-f).pSummingSeminorm = f.pSummingSeminorm := by
  have h1 : (-f) = (-1 : ℂ) • f := by ext w; simp
  rw [h1, pSummingSeminorm_smul, norm_neg, norm_one, one_mul]

/-- The $p$-summing Bloch seminorm bundled as `Seminorm ℂ (PSummingBlochSpace p X)`. -/
noncomputable def seminorm : Seminorm ℂ (PSummingBlochSpace p X) :=
  Seminorm.of pSummingSeminorm pSummingSeminorm_add_le pSummingSeminorm_smul

/-- Domination of the Bloch seminorm: `f.toVectorBlochSpace.blochSeminorm ≤ f.pSummingSeminorm`. -/
theorem blochSeminorm_le_pSummingSeminorm (f : PSummingBlochSpace p X) :
    f.toVectorBlochSpace.blochSeminorm ≤ f.pSummingSeminorm :=
  (f.toVectorBlochSpace.blochSeminorm_le_iff).mpr fun _ hz ↦
    one_sub_sq_mul_norm_deriv_le_pSummingBlochConst f.isPSummingBloch hz

end PSummingBlochSpace

namespace NormPSummingBlochSpace

noncomputable instance instZero : Zero (NormPSummingBlochSpace p X) where
  zero := ⟨0, (0 : PSummingBlochSpace p X).isPSummingBloch.congr fun w _ ↦ by
    simp [PSummingBlochSpace.zero_apply]⟩
noncomputable instance instAdd : Add (NormPSummingBlochSpace p X) where
  add f g := ⟨f.toNormBlochSpace + g.toNormBlochSpace,
    (f.toPSummingBlochSpace + g.toPSummingBlochSpace).isPSummingBloch.congr fun w _ ↦ by
      simp [PSummingBlochSpace.add_apply, toPSummingBlochSpace_apply]⟩
noncomputable instance instNeg : Neg (NormPSummingBlochSpace p X) where
  neg f := ⟨-f.toNormBlochSpace,
    (-f.toPSummingBlochSpace).isPSummingBloch.congr fun w _ ↦ by
      simp [PSummingBlochSpace.neg_apply, toPSummingBlochSpace_apply]⟩
noncomputable instance instSub : Sub (NormPSummingBlochSpace p X) where
  sub f g := ⟨f.toNormBlochSpace - g.toNormBlochSpace,
    (f.toPSummingBlochSpace - g.toPSummingBlochSpace).isPSummingBloch.congr fun w _ ↦ by
      rw [PSummingBlochSpace.sub_apply, toPSummingBlochSpace_apply,
        toPSummingBlochSpace_apply]; rfl⟩
noncomputable instance instSMulComplex : SMul ℂ (NormPSummingBlochSpace p X) where
  smul c f := ⟨c • f.toNormBlochSpace,
    (c • f.toPSummingBlochSpace).isPSummingBloch.congr fun w _ ↦ by
      simp [PSummingBlochSpace.smul_apply, toPSummingBlochSpace_apply]⟩
noncomputable instance instSMulReal : SMul ℝ (NormPSummingBlochSpace p X) where
  smul r f := (r : ℂ) • f

@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : NormPSummingBlochSpace p X) z = 0 := rfl
@[simp, grind =] lemma add_apply (f g : NormPSummingBlochSpace p X) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] lemma neg_apply (f : NormPSummingBlochSpace p X) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] lemma sub_apply (f g : NormPSummingBlochSpace p X) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (f : NormPSummingBlochSpace p X) (z : ℂ) :
    (c • f) z = c • f z := rfl
@[simp, grind =] lemma real_smul_apply (r : ℝ) (f : NormPSummingBlochSpace p X) (z : ℂ) :
    (r • f) z = (r : ℂ) • f z := rfl

noncomputable instance instAddCommGroup : AddCommGroup (NormPSummingBlochSpace p X) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (NormPSummingBlochSpace p X) where
  toAddCommGroup := instAddCommGroup
  norm f := pSummingBlochConst p f
  dist f g := pSummingBlochConst p (-f + g)
  dist_self f := by
    have heq : EqOn ((-f + f : NormPSummingBlochSpace p X) : ℂ → X)
        ((0 : PSummingBlochSpace p X) : ℂ → X) (ball (0 : ℂ) 1) := fun w _ ↦ by
      rw [add_apply, neg_apply, PSummingBlochSpace.zero_apply, neg_add_cancel]
    rw [pSummingBlochConst_congr heq]
    exact PSummingBlochSpace.pSummingSeminorm_zero
  dist_comm f g := by
    have heq : EqOn ((-f + g : NormPSummingBlochSpace p X) : ℂ → X)
        ((-(-g + f).toPSummingBlochSpace : PSummingBlochSpace p X) : ℂ → X) (ball (0 : ℂ) 1) :=
      fun w _ ↦ by
        simp only [add_apply, neg_apply, PSummingBlochSpace.neg_apply, toPSummingBlochSpace_apply]
        abel
    rw [pSummingBlochConst_congr heq]
    exact (-g + f).toPSummingBlochSpace.pSummingSeminorm_neg
  dist_triangle f g h := by
    have heq : EqOn ((-f + h : NormPSummingBlochSpace p X) : ℂ → X)
        (((-f + g).toPSummingBlochSpace + (-g + h).toPSummingBlochSpace :
          PSummingBlochSpace p X) : ℂ → X) (ball (0 : ℂ) 1) := fun w _ ↦ by
      simp only [add_apply, neg_apply, PSummingBlochSpace.add_apply, toPSummingBlochSpace_apply]
      abel
    rw [pSummingBlochConst_congr heq]
    exact (-f + g).toPSummingBlochSpace.pSummingSeminorm_add_le
      (-g + h).toPSummingBlochSpace
  eq_of_dist_eq_zero {f g} h := by
    have hbloch : ‖-f.toNormBlochSpace + g.toNormBlochSpace‖ = 0 := by
      have hdom := (-f + g).toPSummingBlochSpace.blochSeminorm_le_pSummingSeminorm
      have heq : (-f + g).toPSummingBlochSpace.toVectorBlochSpace =
          (-f.toNormBlochSpace + g.toNormBlochSpace).toVectorBlochSpace := by
        ext w; simp [add_apply, neg_apply, toPSummingBlochSpace_apply]
      rw [heq] at hdom
      exact le_antisymm (h ▸ hdom) (norm_nonneg _)
    have h0 : -f.toNormBlochSpace + g.toNormBlochSpace = 0 := norm_eq_zero.mp hbloch
    ext w; exact neg_add_eq_zero.mp (DFunLike.congr_fun h0 w)
  dist_eq _ _ := rfl

noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (NormPSummingBlochSpace p X) where
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℂ _
  norm_smul_le c f := by
    change (c • f.toPSummingBlochSpace).pSummingSeminorm ≤
      ‖c‖ * f.toPSummingBlochSpace.pSummingSeminorm
    exact (f.toPSummingBlochSpace.pSummingSeminorm_smul c).le

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (NormPSummingBlochSpace p X) where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_smul]

noncomputable instance instNormedSpaceReal : NormedSpace ℝ (NormPSummingBlochSpace p X) :=
  NormedSpace.restrictScalars ℝ ℂ (NormPSummingBlochSpace p X)

/-- Definitional equality `‖f‖ = pSummingBlochConst p f`. -/
lemma norm_def (f : NormPSummingBlochSpace p X) : ‖f‖ = pSummingBlochConst p f := by
  change pSummingBlochConst p f = pSummingBlochConst p f; rfl

/-- Bloch norm domination `‖f.toNormBlochSpace‖ ≤ ‖f‖`. -/
theorem norm_toNormBlochSpace_le (f : NormPSummingBlochSpace p X) :
    ‖f.toNormBlochSpace‖ ≤ ‖f‖ := by
  change f.toPSummingBlochSpace.toVectorBlochSpace.blochSeminorm ≤
    f.toPSummingBlochSpace.pSummingSeminorm
  exact f.toPSummingBlochSpace.blochSeminorm_le_pSummingSeminorm

private lemma tendsto_fin_sum {n : ℕ} {u : ℕ → Fin n → ℝ} {L : Fin n → ℝ}
    (hu : ∀ i : Fin n, Tendsto (fun K ↦ u K i) atTop (𝓝 (L i))) :
    Tendsto (fun K ↦ ∑ i : Fin n, u K i) atTop (𝓝 (∑ i : Fin n, L i)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hu i.castSucc).add (hu (Fin.last m))

private lemma tendsto_fin_ciSup {n : ℕ} [Nonempty (Fin n)] {u : ℕ → Fin n → ℝ} {L : Fin n → ℝ}
    (hu : ∀ i : Fin n, Tendsto (fun K ↦ u K i) atTop (𝓝 (L i))) :
    Tendsto (fun K ↦ ⨆ i : Fin n, u K i) atTop (𝓝 (⨆ i : Fin n, L i)) := by
  cases n with
  | zero => exact absurd ‹Nonempty (Fin 0)› (not_nonempty_iff.mpr inferInstance)
  | succ m =>
    induction m with
    | zero =>
      have h1 : ∀ f : Fin 1 → ℝ, (⨆ i : Fin 1, f i) = f 0 := fun f ↦ ciSup_unique
      simp_rw [h1]; exact hu 0
    | succ k ih =>
      have hsplit : ∀ f : Fin (k + 2) → ℝ,
          (⨆ i : Fin (k + 2), f i) =
            (⨆ i : Fin (k + 1), f i.castSucc) ⊔ f (Fin.last (k + 1)) := by
        intro f
        refine le_antisymm (ciSup_le fun i ↦ Fin.lastCases le_sup_right (fun j ↦ ?_) i)
          (sup_le (ciSup_le fun j ↦ le_ciSup_of_le (Set.toFinite _).bddAbove j.castSucc le_rfl)
            (le_ciSup (Set.toFinite _).bddAbove (Fin.last (k + 1))))
        exact le_sup_of_le_left
          (le_ciSup (f := fun j : Fin (k + 1) ↦ f j.castSucc) (Set.toFinite _).bddAbove j)
      simp_rw [hsplit]
      exact (ih fun i ↦ hu i.castSucc).max (hu (Fin.last (k + 1)))

private lemma tendsto_of_summable_dist_seq [CompleteSpace X]
    (u : ℕ → NormPSummingBlochSpace p X)
    (hsum : Summable (fun n : ℕ ↦ dist (u n) (u (n + 1)))) :
    ∃ f : NormPSummingBlochSpace p X, Tendsto u atTop (𝓝 f) := by
  let d (n : ℕ) : NormPSummingBlochSpace p X := u (n + 1) - u n
  have hd_norm (n : ℕ) : ‖d n‖ = dist (u n) (u (n + 1)) := by
    rw [dist_eq_norm, ← norm_neg, neg_sub]
  have hsum_d : Summable (fun n ↦ ‖d n‖) := by simpa [hd_norm] using hsum
  have hsum_bloch : Summable (fun n ↦ ‖(d n).toNormBlochSpace‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (d n).norm_toNormBlochSpace_le) hsum_d
  have hsummable_bloch : Summable (fun n ↦ (d n).toNormBlochSpace) := hsum_bloch.of_norm
  let g₀ : NormBlochSpace X := (u 0).toNormBlochSpace
  let f₀ : NormBlochSpace X := g₀ + ∑' n : ℕ, (d n).toNormBlochSpace
  have htend_bloch : Tendsto (fun N ↦ (u N).toNormBlochSpace) atTop (𝓝 f₀) := by
    have hpart : ∀ N : ℕ, (u N).toNormBlochSpace =
        g₀ + ∑ n ∈ Finset.range N, (d n).toNormBlochSpace := fun N ↦ by
      induction N with
      | zero => simp [g₀]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ext w; simp [d]
    simp_rw [hpart]
    exact tendsto_const_nhds.add hsummable_bloch.hasSum.tendsto_sum_nat
  have hderiv_tend (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      Tendsto (fun N ↦ deriv (u N) z) atTop (𝓝 (deriv f₀ z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N ↦ (1 - ‖z‖ ^ 2)⁻¹ * ‖(u N).toNormBlochSpace - f₀‖)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · have hpos := one_sub_sq_pos' hz
      have hsub : deriv (u N) z - deriv f₀ z =
          deriv ((u N).toNormBlochSpace - f₀ : NormBlochSpace X) z :=
        ((u N).toNormBlochSpace.deriv_sub_of_mem f₀ hz).symm
      rw [hsub, ← one_div, one_div_mul_eq_div, le_div_iff₀' hpos]
      simpa [mul_comm] using ((u N).toNormBlochSpace - f₀).one_sub_sq_mul_norm_deriv_le_norm hz
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp htend_bloch).const_mul (1 - ‖z‖ ^ 2)⁻¹
  have htail_bound (m : ℕ) : IsPSummingBlochBound p (f₀ - (u m).toNormBlochSpace : ℂ → X)
      (∑' k : ℕ, ‖d (m + k)‖) := by
    have hsum_tail : Summable (fun k ↦ ‖d (m + k)‖) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff m).mpr hsum_d
    refine ⟨tsum_nonneg fun _ ↦ norm_nonneg _, fun n lam z ↦ ?_⟩
    have hlim_lhs : Tendsto (fun K ↦ pSummingLHS p lam z
        ((u (m + K)).toNormBlochSpace - (u m).toNormBlochSpace : ℂ → X)) atTop
        (𝓝 (pSummingLHS p lam z (f₀ - (u m).toNormBlochSpace : ℂ → X))) := by
      have hpt_deriv (i : Fin n) :
          Tendsto (fun K ↦ ‖lam i‖ *
            ‖deriv ((u (m + K)).toNormBlochSpace - (u m).toNormBlochSpace : ℂ → X) (z i)‖)
            atTop (𝓝 (‖lam i‖ * ‖deriv (f₀ - (u m).toNormBlochSpace : ℂ → X) (z i)‖)) := by
        have hdK (K : ℕ) :
            deriv ((u (m + K)).toNormBlochSpace - (u m).toNormBlochSpace : ℂ → X) (z i) =
              deriv (u (m + K)) (z i) - deriv (u m) (z i) :=
          (u (m + K)).toNormBlochSpace.deriv_sub_of_mem (u m).toNormBlochSpace (z i).2
        have hd0 : deriv (f₀ - (u m).toNormBlochSpace : ℂ → X) (z i) =
            deriv f₀ (z i) - deriv (u m) (z i) :=
          f₀.deriv_sub_of_mem (u m).toNormBlochSpace (z i).2
        simp_rw [hdK, hd0]
        have hcomp : Tendsto (fun K ↦ deriv (u (m + K)) (z i)) atTop (𝓝 (deriv f₀ (z i))) := by
          exact ((hderiv_tend (z i) (z i).2).comp (tendsto_add_atTop_nat m)).congr
            fun K ↦ by dsimp; rw [Nat.add_comm]
        exact tendsto_const_nhds.mul (hcomp.sub tendsto_const_nhds).norm
      by_cases hp : p = ∞
      · subst hp; simp_rw [pSummingLHS_top]
        cases isEmpty_or_nonempty (Fin n)
        · simp
        · exact tendsto_fin_ciSup hpt_deriv
      · simp_rw [pSummingLHS_of_ne_top hp]
        have hr0 : 0 < p.toReal := toReal_pos_of_fact_one_le hp
        exact (tendsto_fin_sum fun i ↦
          (hpt_deriv i).rpow_const (Or.inr hr0.le)).rpow_const (Or.inr (by positivity))
    have hK_bound (K : ℕ) :
        pSummingLHS p lam z ((u (m + K)).toNormBlochSpace - (u m).toNormBlochSpace : ℂ → X) ≤
          (∑' k : ℕ, ‖d (m + k)‖) * pSummingRHS p lam z := by
      have htele : u (m + K) - u m = ∑ k ∈ Finset.range K, d (m + k) := by
        induction K with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc]; ext w; simp [d, sub_eq_add_neg]; abel
      have hdiff_eq : ((u (m + K) - u m : NormPSummingBlochSpace p X) : ℂ → X) =
          ((u (m + K)).toNormBlochSpace - (u m).toNormBlochSpace : ℂ → X) := rfl
      rw [← hdiff_eq]
      refine ((isPSummingBlochBound_pSummingBlochConst (u (m + K) - u m).isPSummingBloch).2
        n lam z).trans (mul_le_mul_of_nonneg_right ?_ (pSummingRHS_nonneg p lam z))
      calc
        pSummingBlochConst p (u (m + K) - u m) = ‖u (m + K) - u m‖ := (norm_def _).symm
        _ = ‖∑ k ∈ Finset.range K, d (m + k)‖ := by rw [htele]
        _ ≤ ∑ k ∈ Finset.range K, ‖d (m + k)‖ := norm_sum_le _ _
        _ ≤ ∑' k : ℕ, ‖d (m + k)‖ := hsum_tail.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
    exact le_of_tendsto hlim_lhs (Filter.Eventually.of_forall hK_bound)
  have hf₀_ps : IsPSummingBloch p f₀ := by
    let tail0 : PSummingBlochSpace p X :=
      ⟨(f₀ - (u 0).toNormBlochSpace).toVectorBlochSpace,
        isPSummingBloch_iff.mpr ⟨(f₀ - (u 0).toNormBlochSpace).differentiableOn,
          _, htail_bound 0⟩⟩
    have heq : EqOn (((u 0).toPSummingBlochSpace + tail0 : PSummingBlochSpace p X) : ℂ → X)
        (f₀ : ℂ → X) (ball (0 : ℂ) 1) := fun w _ ↦ by
      change u 0 w + (f₀ w - u 0 w) = f₀ w; abel
    exact ((u 0).toPSummingBlochSpace + tail0).isPSummingBloch.congr heq
  let f : NormPSummingBlochSpace p X := ⟨f₀, hf₀_ps⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have htail_eq : (fun m : ℕ ↦ ∑' k : ℕ, ‖d (m + k)‖) =
      fun m : ℕ ↦ (∑' k : ℕ, ‖d k‖) - ∑ k ∈ Finset.range m, ‖d k‖ := by
    ext m
    have h1 := hsum_d.sum_add_tsum_nat_add m
    simp only [Nat.add_comm] at h1
    exact eq_sub_of_add_eq' h1
  have htail_tend : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, ‖d (m + k)‖) atTop (𝓝 0) := by
    rw [htail_eq, ← sub_self (∑' k : ℕ, ‖d k‖)]
    exact tendsto_const_nhds.sub hsum_d.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tend) ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  let tail_m : PSummingBlochSpace p X :=
    ⟨(f₀ - (u m).toNormBlochSpace).toVectorBlochSpace,
      isPSummingBloch_iff.mpr ⟨(f₀ - (u m).toNormBlochSpace).differentiableOn,
        _, htail_bound m⟩⟩
  have hdist_eq : dist (u m) f = tail_m.pSummingSeminorm := by
    rw [dist_eq_norm, norm_def, ← tail_m.pSummingSeminorm_neg]
    refine pSummingBlochConst_congr fun w _ ↦ ?_
    change (u m - f) w = (-tail_m) w
    rw [sub_apply, PSummingBlochSpace.neg_apply]
    change u m w - f₀ w = -(f₀ w - u m w)
    abel
  have hlt_eps : ∑' k : ℕ, ‖d (m + k)‖ < ε := by
    have h0 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h0
    exact h0
  rw [hdist_eq]
  exact (pSummingBlochConst_le_of_bound (htail_bound m)).trans_lt hlt_eps

/-- Completeness of `NormPSummingBlochSpace p X` whenever `X` is a Banach space
(`[CompleteSpace X]`), proved via convergence of absolutely summable series (`main.tex`
lines 277–292). -/
instance instCompleteSpace [CompleteSpace X] :
    CompleteSpace (NormPSummingBlochSpace p X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hstep : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, dist (u m) (u k) < (1 / 2 : ℝ) ^ n :=
    fun n ↦ Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ n) (by positivity)
  choose N hN using hstep
  let φ : ℕ → ℕ := Nat.rec (N 0) fun n prev ↦ max (prev + 1) (N (n + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ n : ℕ, N n ≤ φ n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hsum : Summable (fun n : ℕ ↦ dist (u (φ n)) (u (φ (n + 1)))) :=
    .of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun n ↦ (hN n (φ n) (hφ_ge n) (φ (n + 1))
        ((hφ_ge n).trans (hφ_mono (Nat.lt_succ_self n)).le)).le)
      (summable_geometric_two)
  obtain ⟨f, hf⟩ := tendsto_of_summable_dist_seq (u ∘ φ) hsum
  exact ⟨f, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hf⟩

end NormPSummingBlochSpace

/-- Isometric linear equivalence `NormPSummingBlochSpace ∞ X ≃ₗᵢ[ℂ] NormBlochSpace X`
(`Proposition 1.1`, top case). -/
noncomputable def normPSummingBlochSpaceTopEquivNormBlochSpace :
    NormPSummingBlochSpace ∞ X ≃ₗᵢ[ℂ] NormBlochSpace X where
  toFun f := f.toNormBlochSpace
  invFun f := ⟨f, isPSummingBloch_top_iff.mpr ⟨f.differentiableOn, f.satisfiesVectorBlochBound⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' f := by
    change f.toNormBlochSpace.blochSeminorm = pSummingBlochConst ∞ f
    exact (pSummingBlochConst_top_eq_blochSeminorm f.toVectorBlochSpace).symm

/-- Linear equivalence `PSummingBlochSpace ∞ X ≃ₗ[ℂ] VectorBlochSpace X`
(`Proposition 1.1`, top case). -/
@[expose] noncomputable def pSummingBlochSpaceTopEquivVectorBlochSpace :
    PSummingBlochSpace ∞ X ≃ₗ[ℂ] VectorBlochSpace X where
  toFun f := f.toVectorBlochSpace
  invFun f := ⟨f, isPSummingBloch_top_iff.mpr ⟨f.differentiableOn, f.satisfiesVectorBlochBound⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma pSummingBlochSpaceTopEquivVectorBlochSpace_apply
    (f : PSummingBlochSpace ∞ X) (z : ℂ) :
    pSummingBlochSpaceTopEquivVectorBlochSpace f z = f z := rfl

@[simp, grind =] lemma pSummingBlochSpaceTopEquivVectorBlochSpace_symm_apply
    (f : VectorBlochSpace X) (z : ℂ) :
    pSummingBlochSpaceTopEquivVectorBlochSpace.symm f z = f z := rfl

/-- Seminorm preservation for `pSummingBlochSpaceTopEquivVectorBlochSpace`
(`Proposition 1.1`, $\pi_\infty^{\mathcal{B}}(f) = p_{\mathcal{B}}(f)$). -/
theorem pSummingBlochSpaceTopEquivVectorBlochSpace_seminorm (f : PSummingBlochSpace ∞ X) :
    (pSummingBlochSpaceTopEquivVectorBlochSpace f).blochSeminorm = f.pSummingSeminorm :=
  (pSummingBlochConst_top_eq_blochSeminorm f.toVectorBlochSpace).symm

end PSummingSpaces

end Papers.arxiv_2308_03491
