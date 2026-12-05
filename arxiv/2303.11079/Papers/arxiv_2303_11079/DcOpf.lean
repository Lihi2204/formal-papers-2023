module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Audun Botterud,
"Differentially Private Algorithms for Synthetic Power System Datasets",
arXiv:2303.11079 (v1), https://arxiv.org/abs/2303.11079.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_11079.Preliminaries

/-!
# Parameterized and Slack-Relaxed DC-OPF Foundation

This module formalizes the direct-current optimal power flow (DC-OPF) optimization foundation of
Section IV of Dvorkin and Botterud (`arXiv:2303.11079v1`) over standard Lean
axioms:

1. **Network models and maximum cost coefficients**: `DcOpfModel n e` with nonnegative linear
   costs $c \ge 0$, nodal demands $d$, generation bounds $\underline{p} \le \overline{p}$, and
   PTDF matrix $F \in \mathbb{R}^{e \times n}$, plus `DcOpfModel.maxCostCoeff` and
   `maxPopulationCostCoeff` ($\overline{c} = \max_{i,j} c_{i,j}$).
2. **Base parameterized DC-OPF problem**: `nonnegLineLimits`, `DcOpfModel.genSet`,
   `DcOpfModel.genBalanceSet`, `dcOpfFeasibleSet`, `dcOpfGenCost`, and `dcOpfCost`, with
   compactness, minimum attainment (`exists_isMinOn_dcOpfFeasibleSet`), and capacity antitonicity
   (`dcOpfCost_anti`).
3. **Population feasibility and sensitivity**: `IsOpfPopulationFeasible`,
   `HasOpfPopulationSensitivityOn`, `HasOpfPopulationSensitivity`, and bridges to the canonical
   population maximum cost coefficient $\overline{c} = \max_{i,j} c_{i,j}$.
4. **Slack-relaxed DC-OPF problem**: `relaxedDcOpfFeasibleSet`, `relaxedDcOpfMinSlack`,
   `relaxedDcOpfGenCost`, and `relaxedDcOpfCost`, with universal feasibility transfer
   (`relaxedDcOpfFeasibleSet_nonempty`), minimum attainment
   (`exists_isMinOn_relaxedDcOpfFeasibleSet`), base-cost domination
   (`relaxedDcOpfCost_le_dcOpfCost`), antitonicity (`relaxedDcOpfCost_anti`), global
   $\ell_1$-Lipschitz continuity (`abs_relaxedDcOpfCost_sub_le`), continuity, and measurability.

## Source correspondence

From `main.tex`, Section IV (`\label{sec:TCO}`, lines 322--363):

- Network model and maximum cost coefficient $\overline{c}$ (lines 328--330, 346--349):
  `DcOpfModel`, `DcOpfModel.maxCostCoeff`, `maxPopulationCostCoeff`, `nonnegLineLimits`,
  `DcOpfModel.genSet`, `DcOpfModel.genBalanceSet`.
- Parameterized DC-OPF (`\label{OPF_base}`, Eqs. (5a)--(5c), lines 333--342): `dcOpfFeasibleSet`,
  `dcOpfGenCost`, `dcOpfCost`, `isCompact_dcOpfFeasibleSet`, `exists_isMinOn_dcOpfFeasibleSet`,
  `dcOpfCost_le_of_mem`, `dcOpfCost_anti`.
- Assumption 1 (`\label{ass:feasibility}`, lines 343--345): `IsOpfPopulationFeasible`.
- Assumption 2 (`\label{ass:sensitivity}`, lines 346--349): `HasOpfPopulationSensitivityOn`,
  `HasOpfPopulationSensitivity`, `HasOpfPopulationSensitivityOn.of_maxPopulationCostCoeff`.
- Relaxed DC-OPF (`\label{OPF_rlxd:obj}`--`\label{OPF_rlxd:flo}`, Eqs. (6a)--(6c), lines
  353--362): `relaxedDcOpfFeasibleSet`, `relaxedDcOpfMinSlack`, `relaxedDcOpfGenCost`,
  `relaxedDcOpfCost`, `relaxedDcOpfFeasibleSet_nonempty`, `exists_isMinOn_relaxedDcOpfFeasibleSet`,
  `relaxedDcOpfCost_le_dcOpfCost`, `relaxedDcOpfCost_anti`, `abs_relaxedDcOpfCost_sub_le`,
  `continuous_relaxedDcOpfCost`, `measurable_relaxedDcOpfCost`.
-/

public section

namespace Papers.arxiv_2303_11079

open InformationTheory MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

/-! ### DC-OPF network model and maximum cost coefficients -/

section DcOpfModelDefs

variable {m n e : ℕ}

/-- A DC-OPF network model on $n$ buses and $e$ transmission lines, with nonnegative linear
generation costs $c$, nodal demands $d$, generation bounds $\underline{p} \le \overline{p}$, and
PTDF matrix $F \in \mathbb{R}^{e \times n}$. -/
@[ext]
structure DcOpfModel (n e : ℕ) where
  /-- Linear generation cost coefficient vector $c \in \mathbb{R}_+^n$. -/
  c : Fin n → ℝ
  /-- Nodal electric demand vector $d \in \mathbb{R}^n$. -/
  d : Fin n → ℝ
  /-- Minimum generation limit vector $\underline{p} \in \mathbb{R}^n$. -/
  pMin : Fin n → ℝ
  /-- Maximum generation limit vector $\overline{p} \in \mathbb{R}^n$. -/
  pMax : Fin n → ℝ
  /-- Power transfer distribution factor (PTDF) matrix $F \in \mathbb{R}^{e \times n}$. -/
  ptdf : Matrix (Fin e) (Fin n) ℝ
  /-- Nonnegativity of linear generation cost coefficients. -/
  cost_nonneg : ∀ i : Fin n, 0 ≤ c i
  /-- Consistency of lower and upper technical generation limits. -/
  bounds_le : ∀ i : Fin n, pMin i ≤ pMax i

/-- Nonnegative transmission line capacity domain $\mathbb{R}_+^e$. -/
def nonnegLineLimits (e : ℕ) : Set (Fin e → ℝ) := {f | ∀ l : Fin e, 0 ≤ f l}

/-- Membership characterization for `nonnegLineLimits`. -/
@[simp, grind =]
lemma mem_nonnegLineLimits_iff {f : Fin e → ℝ} :
    f ∈ nonnegLineLimits e ↔ ∀ l : Fin e, 0 ≤ f l := Iff.rfl

/-- Maximum generation cost coefficient $\max_i c_i$ of a DC-OPF model ($0$ if $n = 0$). -/
def DcOpfModel.maxCostCoeff (M : DcOpfModel n e) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h M.c else 0

/-- Unfolding formula for `DcOpfModel.maxCostCoeff`. -/
lemma maxCostCoeff_def (M : DcOpfModel n e) :
    M.maxCostCoeff =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h M.c else 0 := by rfl

/-- Every generator cost coefficient of `M` is bounded above by `M.maxCostCoeff`. -/
theorem c_le_maxCostCoeff (M : DcOpfModel n e) (i : Fin n) : M.c i ≤ M.maxCostCoeff := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [maxCostCoeff_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' M.c (Finset.mem_univ i)

/-- The maximum cost coefficient `M.maxCostCoeff` is nonnegative. -/
theorem maxCostCoeff_nonneg (M : DcOpfModel n e) : 0 ≤ M.maxCostCoeff := by
  rw [maxCostCoeff_def]
  split_ifs with hne
  · rcases hne with ⟨i, hi⟩
    exact (M.cost_nonneg i).trans (Finset.le_sup' M.c hi)
  · exact le_rfl

/-- Characterization of upper bounds on `M.maxCostCoeff` for nonnegative $b$. -/
theorem maxCostCoeff_le_iff {M : DcOpfModel n e} {b : ℝ} (hb : 0 ≤ b) :
    M.maxCostCoeff ≤ b ↔ ∀ i : Fin n, M.c i ≤ b := by
  refine ⟨fun h i ↦ (c_le_maxCostCoeff M i).trans h, fun h ↦ ?_⟩
  rw [maxCostCoeff_def]
  split_ifs with hne
  · exact Finset.sup'_le hne M.c fun i _ ↦ h i
  · exact hb

/-- When $n > 0$, `M.maxCostCoeff` is attained by some generator cost coefficient `M.c i`. -/
theorem exists_c_eq_maxCostCoeff [NeZero n] (M : DcOpfModel n e) :
    ∃ i : Fin n, M.c i = M.maxCostCoeff := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne M.c
  exact ⟨i, by rw [maxCostCoeff_def, dite_eq_left_of_eq_true (eq_true hne), hi]⟩

/-- Maximum generation cost coefficient $\overline{c} = \max_{i,j} c_{i,j}$ across an $m$-model
DC-OPF population ($0$ if $m = 0$ or $n = 0$). -/
def maxPopulationCostCoeff (pop : Fin m → DcOpfModel n e) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h fun i ↦ (pop i).maxCostCoeff
  else 0

/-- Unfolding formula for `maxPopulationCostCoeff`. -/
lemma maxPopulationCostCoeff_def (pop : Fin m → DcOpfModel n e) :
    maxPopulationCostCoeff pop =
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.sup' h fun i ↦ (pop i).maxCostCoeff
      else 0 := by rfl

/-- The population maximum cost coefficient `maxPopulationCostCoeff pop` is nonnegative. -/
theorem maxPopulationCostCoeff_nonneg (pop : Fin m → DcOpfModel n e) :
    0 ≤ maxPopulationCostCoeff pop := by
  rw [maxPopulationCostCoeff_def]
  split_ifs with hne
  · rcases hne with ⟨i, hi⟩
    exact (maxCostCoeff_nonneg (pop i)).trans
      (Finset.le_sup' (fun k ↦ (pop k).maxCostCoeff) hi)
  · exact le_rfl

/-- Each individual model's maximum cost coefficient is bounded by `maxPopulationCostCoeff pop`. -/
theorem maxCostCoeff_le_maxPopulationCostCoeff (pop : Fin m → DcOpfModel n e) (i : Fin m) :
    (pop i).maxCostCoeff ≤ maxPopulationCostCoeff pop := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [maxPopulationCostCoeff_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun k ↦ (pop k).maxCostCoeff) (Finset.mem_univ i)

/-- Every generator cost coefficient `(pop i).c j` is bounded by `maxPopulationCostCoeff pop`. -/
theorem c_le_maxPopulationCostCoeff (pop : Fin m → DcOpfModel n e) (i : Fin m) (j : Fin n) :
    (pop i).c j ≤ maxPopulationCostCoeff pop :=
  (c_le_maxCostCoeff (pop i) j).trans (maxCostCoeff_le_maxPopulationCostCoeff pop i)

/-- Characterization of upper bounds on `maxPopulationCostCoeff pop` for nonnegative $b$. -/
theorem maxPopulationCostCoeff_le_iff {pop : Fin m → DcOpfModel n e} {b : ℝ} (hb : 0 ≤ b) :
    maxPopulationCostCoeff pop ≤ b ↔ ∀ i : Fin m, ∀ j : Fin n, (pop i).c j ≤ b := by
  refine ⟨fun h i j ↦ (c_le_maxPopulationCostCoeff pop i j).trans h, fun h ↦ ?_⟩
  rw [maxPopulationCostCoeff_def]
  split_ifs with hne
  · exact Finset.sup'_le hne (fun k ↦ (pop k).maxCostCoeff) fun i _ ↦
      (maxCostCoeff_le_iff hb).mpr (h i)
  · exact hb

/-- When $m > 0$ and $n > 0$, `maxPopulationCostCoeff pop` is attained by some `(pop i).c j`. -/
theorem exists_c_eq_maxPopulationCostCoeff [NeZero m] [NeZero n]
    (pop : Fin m → DcOpfModel n e) :
    ∃ i : Fin m, ∃ j : Fin n, (pop i).c j = maxPopulationCostCoeff pop := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ (pop k).maxCostCoeff)
  obtain ⟨j, hj⟩ := exists_c_eq_maxCostCoeff (pop i)
  refine ⟨i, j, ?_⟩
  rw [maxPopulationCostCoeff_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact hj.trans hi.symm

/-- Strictly positive cost on any generator implies `0 < maxPopulationCostCoeff pop`. -/
theorem maxPopulationCostCoeff_pos_of_pos {pop : Fin m → DcOpfModel n e} {i : Fin m} {j : Fin n}
    (hpos : 0 < (pop i).c j) : 0 < maxPopulationCostCoeff pop :=
  hpos.trans_le (c_le_maxPopulationCostCoeff pop i j)

end DcOpfModelDefs

/-! ### Base parameterized DC-OPF problem -/

section BaseDcOpf

variable {n e : ℕ}

/-- Box of technical generation limits $\{p \mid \underline{p} \le p \le \overline{p}\}$. -/
def DcOpfModel.genSet (M : DcOpfModel n e) : Set (Fin n → ℝ) :=
  {p | ∀ i : Fin n, M.pMin i ≤ p i ∧ p i ≤ M.pMax i}

/-- Membership characterization for `DcOpfModel.genSet`. -/
@[simp, grind =]
lemma mem_genSet_iff {M : DcOpfModel n e} {p : Fin n → ℝ} :
    p ∈ M.genSet ↔ ∀ i : Fin n, M.pMin i ≤ p i ∧ p i ≤ M.pMax i := Iff.rfl

/-- The generator limit box `M.genSet` is nonempty (witnessed by `M.pMin`). -/
theorem genSet_nonempty (M : DcOpfModel n e) : M.genSet.Nonempty :=
  ⟨M.pMin, fun i ↦ ⟨le_rfl, M.bounds_le i⟩⟩

/-- The generator limit box `M.genSet` is compact. -/
theorem isCompact_genSet (M : DcOpfModel n e) : IsCompact M.genSet := by
  have hEq : M.genSet = Set.univ.pi (fun i : Fin n ↦ Set.Icc (M.pMin i) (M.pMax i)) := by
    ext p; simp only [mem_genSet_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Set of dispatches in `M.genSet` satisfying total power balance $\sum_i p_i = \sum_i d_i$. -/
def DcOpfModel.genBalanceSet (M : DcOpfModel n e) : Set (Fin n → ℝ) :=
  {p | p ∈ M.genSet ∧ ∑ i : Fin n, p i = ∑ i : Fin n, M.d i}

/-- Membership characterization for `DcOpfModel.genBalanceSet`. -/
@[simp, grind =]
lemma mem_genBalanceSet_iff {M : DcOpfModel n e} {p : Fin n → ℝ} :
    p ∈ M.genBalanceSet ↔ p ∈ M.genSet ∧ ∑ i : Fin n, p i = ∑ i : Fin n, M.d i := Iff.rfl

/-- The power-balanced generation set `M.genBalanceSet` is closed. -/
theorem isClosed_genBalanceSet (M : DcOpfModel n e) : IsClosed M.genBalanceSet :=
  (isCompact_genSet M).isClosed.inter (isClosed_eq (by fun_prop) continuous_const)

/-- The power-balanced generation set `M.genBalanceSet` is compact. -/
theorem isCompact_genBalanceSet (M : DcOpfModel n e) : IsCompact M.genBalanceSet :=
  (isCompact_genSet M).of_isClosed_subset (isClosed_genBalanceSet M) fun _ h ↦ h.1

/-- Feasible dispatch region of the parameterized DC-OPF problem for model $M$ and line limits
$f : \mathrm{Fin}\,e \to \mathbb{R}$. -/
def dcOpfFeasibleSet (M : DcOpfModel n e) (f : Fin e → ℝ) : Set (Fin n → ℝ) :=
  {p | p ∈ M.genSet ∧ (∑ i : Fin n, p i = ∑ i : Fin n, M.d i) ∧
    ∀ l : Fin e, |(M.ptdf *ᵥ (p - M.d)) l| ≤ f l}

/-- Membership characterization for `dcOpfFeasibleSet`. -/
@[simp, grind =]
lemma mem_dcOpfFeasibleSet_iff {M : DcOpfModel n e} {f : Fin e → ℝ} {p : Fin n → ℝ} :
    p ∈ dcOpfFeasibleSet M f ↔
      p ∈ M.genSet ∧ (∑ i : Fin n, p i = ∑ i : Fin n, M.d i) ∧
        ∀ l : Fin e, |(M.ptdf *ᵥ (p - M.d)) l| ≤ f l := Iff.rfl

/-- Nonemptiness of `dcOpfFeasibleSet M f` implies `f ∈ nonnegLineLimits e`. -/
theorem mem_nonnegLineLimits_of_dcOpfFeasibleSet_nonempty {M : DcOpfModel n e} {f : Fin e → ℝ}
    (hfeas : (dcOpfFeasibleSet M f).Nonempty) : f ∈ nonnegLineLimits e := by
  rcases hfeas with ⟨p, _, _, hflo⟩
  exact fun l ↦ (abs_nonneg _).trans (hflo l)

private lemma continuous_ptdfFlowAbs (M : DcOpfModel n e) (l : Fin e) :
    Continuous (fun p : Fin n → ℝ ↦ |(M.ptdf *ᵥ (p - M.d)) l|) := by
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]; fun_prop

/-- The DC-OPF feasible region `dcOpfFeasibleSet M f` is closed. -/
theorem isClosed_dcOpfFeasibleSet (M : DcOpfModel n e) (f : Fin e → ℝ) :
    IsClosed (dcOpfFeasibleSet M f) := by
  have h3 : IsClosed {p : Fin n → ℝ | ∀ l : Fin e, |(M.ptdf *ᵥ (p - M.d)) l| ≤ f l} := by
    have hEq : {p : Fin n → ℝ | ∀ l : Fin e, |(M.ptdf *ᵥ (p - M.d)) l| ≤ f l} =
        ⋂ l : Fin e, {p : Fin n → ℝ | |(M.ptdf *ᵥ (p - M.d)) l| ≤ f l} := by ext p; simp
    rw [hEq]
    exact isClosed_iInter fun l ↦ isClosed_le (continuous_ptdfFlowAbs M l) continuous_const
  exact (isCompact_genSet M).isClosed.inter
    ((isClosed_eq (by fun_prop) continuous_const).inter h3)

/-- The DC-OPF feasible region `dcOpfFeasibleSet M f` is compact. -/
theorem isCompact_dcOpfFeasibleSet (M : DcOpfModel n e) (f : Fin e → ℝ) :
    IsCompact (dcOpfFeasibleSet M f) :=
  (isCompact_genSet M).of_isClosed_subset (isClosed_dcOpfFeasibleSet M f) fun _ h ↦ h.1

/-- Linear generation dispatch cost $c^\top p = \sum_i c_i p_i$ of model $M$. -/
def dcOpfGenCost (M : DcOpfModel n e) (p : Fin n → ℝ) : ℝ := ∑ i : Fin n, M.c i * p i

/-- Unfolding formula for `dcOpfGenCost`. -/
lemma dcOpfGenCost_def (M : DcOpfModel n e) :
    dcOpfGenCost M = fun p ↦ ∑ i : Fin n, M.c i * p i := by rfl

/-- Evaluation formula for `dcOpfGenCost`. -/
@[simp, grind =]
lemma dcOpfGenCost_apply (M : DcOpfModel n e) (p : Fin n → ℝ) :
    dcOpfGenCost M p = ∑ i : Fin n, M.c i * p i := by rfl

/-- The linear DC-OPF generation cost `dcOpfGenCost M` is continuous. -/
lemma continuous_dcOpfGenCost (M : DcOpfModel n e) : Continuous (dcOpfGenCost M) := by
  rw [dcOpfGenCost_def]; fun_prop

/-- Optimal DC-OPF generation cost $\mathcal{C}_M(f)$. -/
noncomputable def dcOpfCost (M : DcOpfModel n e) (f : Fin e → ℝ) : ℝ :=
  sInf (dcOpfGenCost M '' dcOpfFeasibleSet M f)

/-- Unfolding formula for `dcOpfCost`. -/
@[grind =]
lemma dcOpfCost_def (M : DcOpfModel n e) (f : Fin e → ℝ) :
    dcOpfCost M f = sInf (dcOpfGenCost M '' dcOpfFeasibleSet M f) := by rfl

/-- The image of `dcOpfFeasibleSet M f` under `dcOpfGenCost M` is bounded below. -/
theorem bddBelow_dcOpfGenCost_image (M : DcOpfModel n e) (f : Fin e → ℝ) :
    BddBelow (dcOpfGenCost M '' dcOpfFeasibleSet M f) :=
  ((isCompact_dcOpfFeasibleSet M f).image (continuous_dcOpfGenCost M)).bddBelow

/-- For every feasible dispatch $p \in \mathrm{dcOpfFeasibleSet}\,M\,f$,
$\mathcal{C}_M(f) \le c^\top p$. -/
theorem dcOpfCost_le_of_mem {M : DcOpfModel n e} {f : Fin e → ℝ} {p : Fin n → ℝ}
    (hp : p ∈ dcOpfFeasibleSet M f) : dcOpfCost M f ≤ dcOpfGenCost M p :=
  csInf_le (bddBelow_dcOpfGenCost_image M f) ⟨p, hp, rfl⟩

/-- Lower bound on `dcOpfCost M f` from a uniform lower bound over `dcOpfFeasibleSet M f`. -/
theorem le_dcOpfCost_of_forall_le {M : DcOpfModel n e} {f : Fin e → ℝ} {b : ℝ}
    (hfeas : (dcOpfFeasibleSet M f).Nonempty)
    (hb : ∀ p ∈ dcOpfFeasibleSet M f, b ≤ dcOpfGenCost M p) :
    b ≤ dcOpfCost M f :=
  le_csInf (hfeas.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hb p hp)

/-- Minimum attainment: when `dcOpfFeasibleSet M f` is nonempty, `dcOpfCost M f` is attained at
some feasible dispatch $p^*$. -/
theorem exists_isMinOn_dcOpfFeasibleSet {M : DcOpfModel n e} {f : Fin e → ℝ}
    (hfeas : (dcOpfFeasibleSet M f).Nonempty) :
    ∃ p ∈ dcOpfFeasibleSet M f,
      dcOpfGenCost M p = dcOpfCost M f ∧
      IsMinOn (dcOpfGenCost M) (dcOpfFeasibleSet M f) p := by
  obtain ⟨p, hp, hmin⟩ :=
    (isCompact_dcOpfFeasibleSet M f).exists_isMinOn hfeas
      (continuous_dcOpfGenCost M).continuousOn
  refine ⟨p, hp, le_antisymm ?_ (dcOpfCost_le_of_mem hp), hmin⟩
  exact le_dcOpfCost_of_forall_le hfeas fun q hq ↦ hmin hq

/-- Monotonicity of `dcOpfFeasibleSet` in the line capacity vector. -/
lemma dcOpfFeasibleSet_mono {M : DcOpfModel n e} {f₁ f₂ : Fin e → ℝ}
    (hf : ∀ l : Fin e, f₁ l ≤ f₂ l) :
    dcOpfFeasibleSet M f₁ ⊆ dcOpfFeasibleSet M f₂ :=
  fun _ ⟨hgen, hbal, hflo⟩ ↦ ⟨hgen, hbal, fun l ↦ (hflo l).trans (hf l)⟩

/-- Antitonicity of the optimal DC-OPF cost in the line capacity vector. -/
theorem dcOpfCost_anti {M : DcOpfModel n e} {f₁ f₂ : Fin e → ℝ}
    (hf : ∀ l : Fin e, f₁ l ≤ f₂ l) (hfeas : (dcOpfFeasibleSet M f₁).Nonempty) :
    dcOpfCost M f₂ ≤ dcOpfCost M f₁ :=
  csInf_le_csInf (bddBelow_dcOpfGenCost_image M f₂) (hfeas.image _)
    (Set.image_mono (dcOpfFeasibleSet_mono hf))

end BaseDcOpf

/-! ### Population feasibility and sensitivity assumptions -/

section PopulationAssumptions

variable {m n e : ℕ}

/-- Population feasibility on $D$: every $f \in D$ is DC-OPF feasible for every model in `pop`. -/
def IsOpfPopulationFeasible (D : Set (Fin e → ℝ)) (pop : Fin m → DcOpfModel n e) : Prop :=
  ∀ f ∈ D, ∀ i : Fin m, (dcOpfFeasibleSet (pop i) f).Nonempty

/-- Characterization of `IsOpfPopulationFeasible`. -/
@[simp, grind =]
lemma isOpfPopulationFeasible_iff {D : Set (Fin e → ℝ)} {pop : Fin m → DcOpfModel n e} :
    IsOpfPopulationFeasible D pop ↔
      ∀ f ∈ D, ∀ i : Fin m, (dcOpfFeasibleSet (pop i) f).Nonempty := Iff.rfl

/-- Domain restriction of `IsOpfPopulationFeasible`. -/
lemma IsOpfPopulationFeasible.mono {D₁ D₂ : Set (Fin e → ℝ)} {pop : Fin m → DcOpfModel n e}
    (hsub : D₁ ⊆ D₂) (hfeas : IsOpfPopulationFeasible D₂ pop) :
    IsOpfPopulationFeasible D₁ pop :=
  fun f hf i ↦ hfeas f (hsub hf) i

/-- Generation-balance feasibility for each model from `IsOpfPopulationFeasible` on nonempty $D$. -/
lemma IsOpfPopulationFeasible.genBalanceSet_nonempty {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} (hfeas : IsOpfPopulationFeasible D pop)
    (hD : D.Nonempty) (i : Fin m) : (pop i).genBalanceSet.Nonempty := by
  rcases hD with ⟨f, hf⟩
  rcases hfeas f hf i with ⟨p, hp⟩
  exact ⟨p, hp.1, hp.2.1⟩

/-- Population cost-sensitivity on $D$: for all $\alpha$-adjacent $f, f' \in D$ and every model
$i$, $|\mathcal{C}_i(f) - \mathcal{C}_i(f')| \le \overline{c}\,\alpha$. -/
def HasOpfPopulationSensitivityOn (D : Set (Fin e → ℝ)) (pop : Fin m → DcOpfModel n e)
    (α cBar : ℝ) : Prop :=
  ∀ ⦃f f' : Fin e → ℝ⦄, f ∈ D → f' ∈ D → AlphaAdjacent α f f' →
    ∀ i : Fin m, |dcOpfCost (pop i) f - dcOpfCost (pop i) f'| ≤ cBar * α

/-- Characterization of `HasOpfPopulationSensitivityOn`. -/
@[simp, grind =]
lemma hasOpfPopulationSensitivityOn_iff {D : Set (Fin e → ℝ)} {pop : Fin m → DcOpfModel n e}
    {α cBar : ℝ} :
    HasOpfPopulationSensitivityOn D pop α cBar ↔
      ∀ ⦃f f' : Fin e → ℝ⦄, f ∈ D → f' ∈ D → AlphaAdjacent α f f' →
        ∀ i : Fin m, |dcOpfCost (pop i) f - dcOpfCost (pop i) f'| ≤ cBar * α := Iff.rfl

/-- Domain restriction of `HasOpfPopulationSensitivityOn`. -/
lemma HasOpfPopulationSensitivityOn.mono_domain {D₁ D₂ : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {α cBar : ℝ} (hsub : D₁ ⊆ D₂)
    (hsens : HasOpfPopulationSensitivityOn D₂ pop α cBar) :
    HasOpfPopulationSensitivityOn D₁ pop α cBar :=
  fun _ _ hf hf' hAdj i ↦ hsens (hsub hf) (hsub hf') hAdj i

/-- Monotonicity of `HasOpfPopulationSensitivityOn` in the sensitivity constant `cBar`. -/
lemma HasOpfPopulationSensitivityOn.mono_cBar {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {α cBar₁ cBar₂ : ℝ} (hc : cBar₁ ≤ cBar₂)
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar₁) :
    HasOpfPopulationSensitivityOn D pop α cBar₂ :=
  fun _ _ hf hf' hAdj i ↦
    (hsens hf hf' hAdj i).trans (mul_le_mul_of_nonneg_right hc hAdj.alpha_pos.le)

/-- Bridge specializing `HasOpfPopulationSensitivityOn` from $\overline{c} = \max_{i,j} c_{i,j}$
to any upper bound `cBar` with `maxPopulationCostCoeff pop ≤ cBar`. -/
lemma HasOpfPopulationSensitivityOn.of_maxPopulationCostCoeff {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {α cBar : ℝ}
    (hsens : HasOpfPopulationSensitivityOn D pop α (maxPopulationCostCoeff pop))
    (hc : maxPopulationCostCoeff pop ≤ cBar) :
    HasOpfPopulationSensitivityOn D pop α cBar :=
  hsens.mono_cBar hc

/-- Global population cost-sensitivity on all of $\mathrm{Fin}\,e \to \mathbb{R}$. -/
def HasOpfPopulationSensitivity (pop : Fin m → DcOpfModel n e) (α cBar : ℝ) : Prop :=
  HasOpfPopulationSensitivityOn Set.univ pop α cBar

/-- Characterization of `HasOpfPopulationSensitivity`. -/
@[simp, grind =]
lemma hasOpfPopulationSensitivity_iff {pop : Fin m → DcOpfModel n e} {α cBar : ℝ} :
    HasOpfPopulationSensitivity pop α cBar ↔
      ∀ ⦃f f' : Fin e → ℝ⦄, AlphaAdjacent α f f' →
        ∀ i : Fin m, |dcOpfCost (pop i) f - dcOpfCost (pop i) f'| ≤ cBar * α :=
  ⟨fun h _ _ hAdj i ↦ h trivial trivial hAdj i, fun h _ _ _ _ hAdj i ↦ h hAdj i⟩

/-- Global `HasOpfPopulationSensitivity` implies `HasOpfPopulationSensitivityOn D`. -/
lemma HasOpfPopulationSensitivity.hasOpfPopulationSensitivityOn
    {pop : Fin m → DcOpfModel n e} {α cBar : ℝ}
    (hsens : HasOpfPopulationSensitivity pop α cBar) (D : Set (Fin e → ℝ)) :
    HasOpfPopulationSensitivityOn D pop α cBar :=
  hsens.mono_domain (Set.subset_univ D)

end PopulationAssumptions

/-! ### Slack-relaxed DC-OPF problem -/

section RelaxedDcOpf

variable {m n e : ℕ}

/-- Feasible set of the slack-relaxed DC-OPF problem: pairs $(p, s)$ with $p \in \mathcal{P}$,
$\sum_i p_i = \sum_i d_i$, $s \ge 0$, and $|(F(p - d))_l| \le f_l + s_l$. -/
def relaxedDcOpfFeasibleSet (M : DcOpfModel n e) (f : Fin e → ℝ) :
    Set ((Fin n → ℝ) × (Fin e → ℝ)) :=
  {ps | ps.1 ∈ M.genSet ∧ (∑ i : Fin n, ps.1 i = ∑ i : Fin n, M.d i) ∧
    (∀ l : Fin e, 0 ≤ ps.2 l) ∧
    ∀ l : Fin e, |(M.ptdf *ᵥ (ps.1 - M.d)) l| ≤ f l + ps.2 l}

/-- Membership characterization for `relaxedDcOpfFeasibleSet`. -/
@[simp, grind =]
lemma mem_relaxedDcOpfFeasibleSet_iff {M : DcOpfModel n e} {f : Fin e → ℝ}
    {ps : (Fin n → ℝ) × (Fin e → ℝ)} :
    ps ∈ relaxedDcOpfFeasibleSet M f ↔
      ps.1 ∈ M.genSet ∧ (∑ i : Fin n, ps.1 i = ∑ i : Fin n, M.d i) ∧
        (∀ l : Fin e, 0 ≤ ps.2 l) ∧
        ∀ l : Fin e, |(M.ptdf *ᵥ (ps.1 - M.d)) l| ≤ f l + ps.2 l := Iff.rfl

/-- Minimal nonnegative slack vector required for dispatch $p$ under line capacities $f$. -/
def relaxedDcOpfMinSlack (M : DcOpfModel n e) (f : Fin e → ℝ) (p : Fin n → ℝ) (l : Fin e) : ℝ :=
  max 0 (|(M.ptdf *ᵥ (p - M.d)) l| - f l)

/-- Evaluation formula for `relaxedDcOpfMinSlack`. -/
@[simp, grind =]
lemma relaxedDcOpfMinSlack_apply (M : DcOpfModel n e) (f : Fin e → ℝ) (p : Fin n → ℝ)
    (l : Fin e) :
    relaxedDcOpfMinSlack M f p l = max 0 (|(M.ptdf *ᵥ (p - M.d)) l| - f l) := by rfl

/-- Any feasible slack vector $s$ for $(p, s)$ dominates `relaxedDcOpfMinSlack M f p`. -/
lemma relaxedDcOpfMinSlack_le_of_mem {M : DcOpfModel n e} {f : Fin e → ℝ}
    {p : Fin n → ℝ} {s : Fin e → ℝ} (hps : (p, s) ∈ relaxedDcOpfFeasibleSet M f) (l : Fin e) :
    relaxedDcOpfMinSlack M f p l ≤ s l := by
  rw [relaxedDcOpfMinSlack_apply]
  exact max_le (hps.2.2.1 l) (by linarith [hps.2.2.2 l])

/-- Pairing any $p \in M.\mathrm{genBalanceSet}$ with `relaxedDcOpfMinSlack M f p` is feasible. -/
lemma mem_relaxedDcOpfFeasibleSet_minSlack {M : DcOpfModel n e} {f : Fin e → ℝ} {p : Fin n → ℝ}
    (hp : p ∈ M.genBalanceSet) :
    (p, relaxedDcOpfMinSlack M f p) ∈ relaxedDcOpfFeasibleSet M f := by
  refine ⟨hp.1, hp.2, fun l ↦ le_max_left _ _, fun l ↦ ?_⟩
  dsimp only; rw [relaxedDcOpfMinSlack_apply]
  linarith [le_max_right 0 (|(M.ptdf *ᵥ (p - M.d)) l| - f l)]

/-- Every base DC-OPF feasible dispatch $p$ embeds into `relaxedDcOpfFeasibleSet M f` with
$s = 0$. -/
lemma mem_relaxedDcOpfFeasibleSet_zero_right {M : DcOpfModel n e} {f : Fin e → ℝ}
    {p : Fin n → ℝ} (hp : p ∈ dcOpfFeasibleSet M f) :
    (p, (0 : Fin e → ℝ)) ∈ relaxedDcOpfFeasibleSet M f :=
  ⟨hp.1, hp.2.1, fun _ ↦ le_rfl, fun l ↦ by simpa using hp.2.2 l⟩

/-- Monotonicity of `relaxedDcOpfFeasibleSet` in the line capacity vector. -/
lemma relaxedDcOpfFeasibleSet_mono {M : DcOpfModel n e} {f₁ f₂ : Fin e → ℝ}
    (hf : ∀ l : Fin e, f₁ l ≤ f₂ l) :
    relaxedDcOpfFeasibleSet M f₁ ⊆ relaxedDcOpfFeasibleSet M f₂ :=
  fun _ ⟨hgen, hbal, hs, hflo⟩ ↦ ⟨hgen, hbal, hs, fun l ↦ (hflo l).trans (by linarith [hf l])⟩

/-- Universal slack feasibility: if `M.genBalanceSet` is nonempty, then
`relaxedDcOpfFeasibleSet M f` is nonempty for every $f : \mathrm{Fin}\,e \to \mathbb{R}$. -/
theorem relaxedDcOpfFeasibleSet_nonempty {M : DcOpfModel n e}
    (hbal : M.genBalanceSet.Nonempty) (f : Fin e → ℝ) :
    (relaxedDcOpfFeasibleSet M f).Nonempty := by
  rcases hbal with ⟨p, hp⟩
  exact ⟨(p, relaxedDcOpfMinSlack M f p), mem_relaxedDcOpfFeasibleSet_minSlack hp⟩

/-- `relaxedDcOpfFeasibleSet M f` is nonempty if and only if `M.genBalanceSet` is nonempty. -/
theorem relaxedDcOpfFeasibleSet_nonempty_iff (M : DcOpfModel n e) (f : Fin e → ℝ) :
    (relaxedDcOpfFeasibleSet M f).Nonempty ↔ M.genBalanceSet.Nonempty :=
  ⟨fun ⟨⟨p, _⟩, hgen, hbal, _, _⟩ ↦ ⟨p, hgen, hbal⟩,
    fun hbal ↦ relaxedDcOpfFeasibleSet_nonempty hbal f⟩

/-- Base DC-OPF feasibility at some $f_0$ implies relaxed feasibility for every $f$. -/
theorem relaxedDcOpfFeasibleSet_nonempty_of_dcOpfFeasibleSet_nonempty {M : DcOpfModel n e}
    {f₀ : Fin e → ℝ} (hfeas : (dcOpfFeasibleSet M f₀).Nonempty) (f : Fin e → ℝ) :
    (relaxedDcOpfFeasibleSet M f).Nonempty := by
  rcases hfeas with ⟨p, hp⟩
  exact relaxedDcOpfFeasibleSet_nonempty ⟨p, hp.1, hp.2.1⟩ f

/-- Population feasibility on a nonempty domain $D$ implies relaxed feasibility for every model
and every line capacity vector $f$. -/
theorem relaxedDcOpfFeasibleSet_nonempty_of_isOpfPopulationFeasible
    {D : Set (Fin e → ℝ)} {pop : Fin m → DcOpfModel n e}
    (hfeas : IsOpfPopulationFeasible D pop) (hD : D.Nonempty) (i : Fin m) (f : Fin e → ℝ) :
    (relaxedDcOpfFeasibleSet (pop i) f).Nonempty :=
  relaxedDcOpfFeasibleSet_nonempty (hfeas.genBalanceSet_nonempty hD i) f

/-- Objective $c^\top p + \psi \mathbb{1}^\top s$ of the slack-relaxed DC-OPF problem. -/
def relaxedDcOpfGenCost (M : DcOpfModel n e) (ψ : ℝ) (p : Fin n → ℝ) (s : Fin e → ℝ) : ℝ :=
  ∑ i : Fin n, M.c i * p i + ψ * ∑ l : Fin e, s l

/-- Evaluation formula for `relaxedDcOpfGenCost`. -/
@[simp, grind =]
lemma relaxedDcOpfGenCost_apply (M : DcOpfModel n e) (ψ : ℝ) (p : Fin n → ℝ) (s : Fin e → ℝ) :
    relaxedDcOpfGenCost M ψ p s = ∑ i : Fin n, M.c i * p i + ψ * ∑ l : Fin e, s l := by rfl

/-- Optimal cost $\mathcal{C}_M^R(f)$ of the slack-relaxed DC-OPF problem. -/
noncomputable def relaxedDcOpfCost (M : DcOpfModel n e) (ψ : ℝ) (f : Fin e → ℝ) : ℝ :=
  sInf ((fun ps : (Fin n → ℝ) × (Fin e → ℝ) ↦ relaxedDcOpfGenCost M ψ ps.1 ps.2) ''
    relaxedDcOpfFeasibleSet M f)

/-- Unfolding formula for `relaxedDcOpfCost`. -/
@[grind =]
lemma relaxedDcOpfCost_def (M : DcOpfModel n e) (ψ : ℝ) (f : Fin e → ℝ) :
    relaxedDcOpfCost M ψ f =
      sInf ((fun ps : (Fin n → ℝ) × (Fin e → ℝ) ↦ relaxedDcOpfGenCost M ψ ps.1 ps.2) ''
        relaxedDcOpfFeasibleSet M f) := by rfl

/-- For $\psi \ge 0$, the relaxed objective image is bounded below. -/
theorem bddBelow_relaxedDcOpfGenCost_image (M : DcOpfModel n e) {ψ : ℝ} (hψ : 0 ≤ ψ)
    (f : Fin e → ℝ) :
    BddBelow ((fun ps : (Fin n → ℝ) × (Fin e → ℝ) ↦ relaxedDcOpfGenCost M ψ ps.1 ps.2) ''
      relaxedDcOpfFeasibleSet M f) := by
  refine ⟨∑ i : Fin n, M.c i * M.pMin i, ?_⟩
  rintro _ ⟨⟨p, s⟩, ⟨hgen, _, hs, _⟩, rfl⟩
  dsimp only; rw [relaxedDcOpfGenCost_apply]
  have h1 : ∑ i : Fin n, M.c i * M.pMin i ≤ ∑ i : Fin n, M.c i * p i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hgen i).1 (M.cost_nonneg i)
  have h2 : 0 ≤ ψ * ∑ l : Fin e, s l := mul_nonneg hψ (Finset.sum_nonneg fun l _ ↦ hs l)
  linarith

/-- For $\psi \ge 0$ and any relaxed-feasible pair $(p, s)$,
$\mathcal{C}_M^R(f) \le c^\top p + \psi \mathbb{1}^\top s$. -/
theorem relaxedDcOpfCost_le_of_mem {M : DcOpfModel n e} {ψ : ℝ} (hψ : 0 ≤ ψ) {f : Fin e → ℝ}
    {p : Fin n → ℝ} {s : Fin e → ℝ} (hps : (p, s) ∈ relaxedDcOpfFeasibleSet M f) :
    relaxedDcOpfCost M ψ f ≤ relaxedDcOpfGenCost M ψ p s :=
  csInf_le (bddBelow_relaxedDcOpfGenCost_image M hψ f) ⟨(p, s), hps, rfl⟩

/-- Lower bound on `relaxedDcOpfCost M ψ f` from a uniform lower bound over feasible pairs. -/
theorem le_relaxedDcOpfCost_of_forall_le {M : DcOpfModel n e} {ψ : ℝ} {f : Fin e → ℝ} {b : ℝ}
    (hfeas : (relaxedDcOpfFeasibleSet M f).Nonempty)
    (hb : ∀ p s, (p, s) ∈ relaxedDcOpfFeasibleSet M f → b ≤ relaxedDcOpfGenCost M ψ p s) :
    b ≤ relaxedDcOpfCost M ψ f :=
  le_csInf (hfeas.image _) (by rintro _ ⟨⟨p, s⟩, hps, rfl⟩; exact hb p s hps)

private lemma continuous_reducedRelaxedCost (M : DcOpfModel n e) (ψ : ℝ) (f : Fin e → ℝ) :
    Continuous (fun p : Fin n → ℝ ↦ relaxedDcOpfGenCost M ψ p (relaxedDcOpfMinSlack M f p)) := by
  have hmin : ∀ l : Fin e, Continuous (fun p : Fin n → ℝ ↦ relaxedDcOpfMinSlack M f p l) := by
    intro l
    simp only [relaxedDcOpfMinSlack_apply]
    exact continuous_const.max ((continuous_ptdfFlowAbs M l).sub continuous_const)
  simp only [relaxedDcOpfGenCost_apply]
  exact (continuous_dcOpfGenCost M).add (continuous_const.mul (by fun_prop))

/-- Minimum attainment for the slack-relaxed DC-OPF problem when $\psi \ge 0$ and
`M.genBalanceSet` is nonempty. -/
theorem exists_isMinOn_relaxedDcOpfFeasibleSet {M : DcOpfModel n e} {ψ : ℝ} (hψ : 0 ≤ ψ)
    (hbal : M.genBalanceSet.Nonempty) (f : Fin e → ℝ) :
    ∃ ps ∈ relaxedDcOpfFeasibleSet M f,
      relaxedDcOpfGenCost M ψ ps.1 ps.2 = relaxedDcOpfCost M ψ f ∧
      IsMinOn (fun qs : (Fin n → ℝ) × (Fin e → ℝ) ↦ relaxedDcOpfGenCost M ψ qs.1 qs.2)
        (relaxedDcOpfFeasibleSet M f) ps := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    (isCompact_genBalanceSet M).exists_isMinOn hbal
      (continuous_reducedRelaxedCost M ψ f).continuousOn
  let psStar : (Fin n → ℝ) × (Fin e → ℝ) := (pStar, relaxedDcOpfMinSlack M f pStar)
  have hmemStar : psStar ∈ relaxedDcOpfFeasibleSet M f :=
    mem_relaxedDcOpfFeasibleSet_minSlack hpStar
  have hisMin : IsMinOn (fun qs : (Fin n → ℝ) × (Fin e → ℝ) ↦ relaxedDcOpfGenCost M ψ qs.1 qs.2)
      (relaxedDcOpfFeasibleSet M f) psStar := by
    rintro ⟨p, s⟩ hps
    have h1 : relaxedDcOpfGenCost M ψ pStar (relaxedDcOpfMinSlack M f pStar) ≤
        relaxedDcOpfGenCost M ψ p (relaxedDcOpfMinSlack M f p) := hmin ⟨hps.1, hps.2.1⟩
    have h2 : relaxedDcOpfGenCost M ψ p (relaxedDcOpfMinSlack M f p) ≤
        relaxedDcOpfGenCost M ψ p s := by
      simp only [relaxedDcOpfGenCost_apply]
      have hsum : ∑ l : Fin e, relaxedDcOpfMinSlack M f p l ≤ ∑ l : Fin e, s l :=
        Finset.sum_le_sum fun l _ ↦ relaxedDcOpfMinSlack_le_of_mem hps l
      linarith [mul_le_mul_of_nonneg_left hsum hψ]
    exact h1.trans h2
  refine ⟨psStar, hmemStar, le_antisymm ?_ (relaxedDcOpfCost_le_of_mem hψ hmemStar), hisMin⟩
  exact le_relaxedDcOpfCost_of_forall_le ⟨psStar, hmemStar⟩ fun p s hps ↦ hisMin hps

/-- For $\psi \ge 0$ and any base-feasible capacity vector $f$,
$\mathcal{C}_M^R(f) \le \mathcal{C}_M(f)$. -/
theorem relaxedDcOpfCost_le_dcOpfCost {M : DcOpfModel n e} {ψ : ℝ} (hψ : 0 ≤ ψ)
    {f : Fin e → ℝ} (hfeas : (dcOpfFeasibleSet M f).Nonempty) :
    relaxedDcOpfCost M ψ f ≤ dcOpfCost M f := by
  refine le_dcOpfCost_of_forall_le hfeas fun p hp ↦ ?_
  have hle := relaxedDcOpfCost_le_of_mem hψ (mem_relaxedDcOpfFeasibleSet_zero_right hp)
  simpa [relaxedDcOpfGenCost_apply, dcOpfGenCost_apply] using hle

private lemma relaxedDcOpfFeasibleSet_eq_empty_of_not_nonempty {M : DcOpfModel n e}
    (hbal : ¬ M.genBalanceSet.Nonempty) (f : Fin e → ℝ) :
    relaxedDcOpfFeasibleSet M f = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun hne ↦
    hbal ((relaxedDcOpfFeasibleSet_nonempty_iff M f).mp hne)

/-- Antitonicity of the relaxed DC-OPF optimal cost in the line capacity vector for $\psi \ge 0$. -/
theorem relaxedDcOpfCost_anti {M : DcOpfModel n e} {ψ : ℝ} (hψ : 0 ≤ ψ) {f₁ f₂ : Fin e → ℝ}
    (hf : ∀ l : Fin e, f₁ l ≤ f₂ l) :
    relaxedDcOpfCost M ψ f₂ ≤ relaxedDcOpfCost M ψ f₁ := by
  by_cases hbal : M.genBalanceSet.Nonempty
  · exact csInf_le_csInf (bddBelow_relaxedDcOpfGenCost_image M hψ f₂)
      ((relaxedDcOpfFeasibleSet_nonempty hbal f₁).image _)
      (Set.image_mono (relaxedDcOpfFeasibleSet_mono hf))
  · simp [relaxedDcOpfCost_def, relaxedDcOpfFeasibleSet_eq_empty_of_not_nonempty hbal]

private lemma relaxedDcOpfCost_sub_le (M : DcOpfModel n e) {ψ : ℝ} (hψ : 0 ≤ ψ)
    (hbal : M.genBalanceSet.Nonempty) (f₁ f₂ : Fin e → ℝ) :
    relaxedDcOpfCost M ψ f₂ - relaxedDcOpfCost M ψ f₁ ≤ ψ * ∑ l : Fin e, |f₁ l - f₂ l| := by
  have hle : relaxedDcOpfCost M ψ f₂ - ψ * ∑ l : Fin e, |f₁ l - f₂ l| ≤
      relaxedDcOpfCost M ψ f₁ := by
    refine le_relaxedDcOpfCost_of_forall_le (relaxedDcOpfFeasibleSet_nonempty hbal f₁)
      fun p s ⟨hgen, hbalp, hs, hflo⟩ ↦ ?_
    let s' : Fin e → ℝ := fun l ↦ s l + |f₁ l - f₂ l|
    have hmem₂ : (p, s') ∈ relaxedDcOpfFeasibleSet M f₂ :=
      ⟨hgen, hbalp, fun l ↦ add_nonneg (hs l) (abs_nonneg _), fun l ↦ by
        dsimp [s']; linarith [hflo l, le_abs_self (f₁ l - f₂ l)]⟩
    have hcs := relaxedDcOpfCost_le_of_mem hψ hmem₂
    have hobj : relaxedDcOpfGenCost M ψ p s' =
        relaxedDcOpfGenCost M ψ p s + ψ * ∑ l : Fin e, |f₁ l - f₂ l| := by
      simp only [relaxedDcOpfGenCost_apply, s', Finset.sum_add_distrib]; ring
    linarith
  linarith

/-- Global $\ell_1$-Lipschitz bound for the relaxed DC-OPF cost when $\psi \ge 0$:
$|\mathcal{C}_M^R(f_1) - \mathcal{C}_M^R(f_2)| \le \psi \sum_{l=1}^e |f_{1,l} - f_{2,l}|$. -/
theorem abs_relaxedDcOpfCost_sub_le (M : DcOpfModel n e) {ψ : ℝ} (hψ : 0 ≤ ψ)
    (f₁ f₂ : Fin e → ℝ) :
    |relaxedDcOpfCost M ψ f₁ - relaxedDcOpfCost M ψ f₂| ≤
      ψ * ∑ l : Fin e, |f₁ l - f₂ l| := by
  by_cases hbal : M.genBalanceSet.Nonempty
  · rw [abs_le]
    have h12 := relaxedDcOpfCost_sub_le M hψ hbal f₁ f₂
    have h21 := relaxedDcOpfCost_sub_le M hψ hbal f₂ f₁
    have hsymm : (∑ l : Fin e, |f₂ l - f₁ l|) = ∑ l : Fin e, |f₁ l - f₂ l| :=
      Finset.sum_congr rfl fun l _ ↦ abs_sub_comm (f₂ l) (f₁ l)
    rw [hsymm] at h21
    exact ⟨by linarith, by linarith⟩
  · simp only [relaxedDcOpfCost_def, relaxedDcOpfFeasibleSet_eq_empty_of_not_nonempty hbal,
      Set.image_empty, Real.sInf_empty, sub_self, abs_zero]
    exact mul_nonneg hψ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Continuity of $f \mapsto \mathcal{C}_M^R(f)$ for $\psi \ge 0$. -/
theorem continuous_relaxedDcOpfCost (M : DcOpfModel n e) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    Continuous (relaxedDcOpfCost M ψ) := by
  rw [Metric.continuous_iff]
  intro f₁ ε hε
  have hden : 0 < ψ * (e : ℝ) + 1 := by positivity
  refine ⟨ε / (ψ * (e : ℝ) + 1), div_pos hε hden, fun f₂ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hsum : ∑ l : Fin e, |f₂ l - f₁ l| ≤ (e : ℝ) * dist f₂ f₁ := by
    calc ∑ l : Fin e, |f₂ l - f₁ l|
        ≤ ∑ _l : Fin e, dist f₂ f₁ := Finset.sum_le_sum fun l _ ↦ dist_le_pi_dist f₂ f₁ l
      _ = (e : ℝ) * dist f₂ f₁ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc |relaxedDcOpfCost M ψ f₂ - relaxedDcOpfCost M ψ f₁|
      ≤ ψ * ∑ l : Fin e, |f₂ l - f₁ l| := abs_relaxedDcOpfCost_sub_le M hψ f₂ f₁
    _ ≤ ψ * ((e : ℝ) * dist f₂ f₁) := mul_le_mul_of_nonneg_left hsum hψ
    _ = (ψ * (e : ℝ)) * dist f₂ f₁ := by ring
    _ ≤ (ψ * (e : ℝ)) * (ε / (ψ * (e : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le (by positivity)
    _ < (ψ * (e : ℝ) + 1) * (ε / (ψ * (e : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden)
    _ = ε := mul_div_cancel₀ ε hden.ne'

/-- Measurability of $f \mapsto \mathcal{C}_M^R(f)$ for $\psi \ge 0$. -/
theorem measurable_relaxedDcOpfCost (M : DcOpfModel n e) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    Measurable (relaxedDcOpfCost M ψ) :=
  (continuous_relaxedDcOpfCost M hψ).measurable

end RelaxedDcOpf

end Papers.arxiv_2303_11079
