module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00281.Model
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Steady-State Linear Program & Truncated LP Duality (Lemma 3.2)

Formalizes the steady-state linear program `(LP-SS)`, the capacity-to-reward scale parameter
`\gamma`, the usage duration tail condition (Assumption 1), the truncated linear programs `(LP-TE)`
and `(LP-TSS)`, and Lemma 3.2 of Zhang and Cheung (`arXiv:2308.00281`).

## Main declarations

- `IsLPSSFeasible`, `lpssOptVal`, `exists_lpssOptimal`: steady-state LP `(LP-SS)` and attainment
  of `\tilde{\lambda}^*`.
- `gammaParam`: scale ratio `\gamma = \min\{\min_{i \in \mathcal{I}_c} c_i / a_{\max},
  T \tilde{\lambda}^* / w_{\max}\}`.
- `HasTailBound`: Assumption 1.
- `IsLPTEFeasible`, `lpteOptVal`, `IsLPTSSFeasible`, `lptssOptVal`, `exists_lptssOptimal`:
  truncated benchmark LPs `(LP-TE)` and `(LP-TSS)`.
- `lpssOptVal_bounds`: Lemma 3.2.

## Source correspondence

- `ieee_revision.tex`:
  - `\label{sec:model}` (`(LP-SS)`, `\gamma`): `IsLPSSFeasible`, `lpssOptVal`, `gammaParam`.
  - `\label{asp:dur}`: `HasTailBound`.
  - `\label{olem:3.2}`: `lpssOptVal_bounds`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2308_00281

open LinearProgramming

section SteadyStateDefs

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-- Feasibility of `(x, lam)` for the steady-state LP `(LP-SS)`. -/
def IsLPSSFeasible (M : ReusableResourceModel Ir Ic J K)
    (x : J → K → ℝ) (lam : ℝ) : Prop :=
  (∀ i : Ir, lam ≤ ∑ j : J, ∑ k : K, M.p j * M.w i j k * x j k) ∧
  (∀ i : Ic, ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * x j k ≤ M.c i) ∧
  (∀ j : J, ∑ k : K, x j k ≤ 1) ∧
  (∀ j k, 0 ≤ x j k)

theorem isLPSSFeasible_def (M : ReusableResourceModel Ir Ic J K)
    (x : J → K → ℝ) (lam : ℝ) :
    IsLPSSFeasible M x lam =
      ((∀ i : Ir, lam ≤ ∑ j : J, ∑ k : K, M.p j * M.w i j k * x j k) ∧
      (∀ i : Ic, ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * x j k ≤ M.c i) ∧
      (∀ j : J, ∑ k : K, x j k ≤ 1) ∧
      (∀ j k, 0 ≤ x j k)) := by rfl

theorem isLPSSFeasible_iff {M : ReusableResourceModel Ir Ic J K}
    {x : J → K → ℝ} {lam : ℝ} :
    IsLPSSFeasible M x lam ↔
      (∀ i : Ir, lam ≤ ∑ j : J, ∑ k : K, M.p j * M.w i j k * x j k) ∧
      (∀ i : Ic, ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * x j k ≤ M.c i) ∧
      (∀ j : J, ∑ k : K, x j k ≤ 1) ∧
      (∀ j k, 0 ≤ x j k) := by exact Iff.rfl

theorem IsLPSSFeasible.reward_le {M : ReusableResourceModel Ir Ic J K}
    {x : J → K → ℝ} {lam : ℝ} (h : IsLPSSFeasible M x lam) (i : Ir) :
    lam ≤ ∑ j : J, ∑ k : K, M.p j * M.w i j k * x j k :=
  h.1 i

theorem IsLPSSFeasible.usage_le {M : ReusableResourceModel Ir Ic J K}
    {x : J → K → ℝ} {lam : ℝ} (h : IsLPSSFeasible M x lam) (i : Ic) :
    ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * x j k ≤ M.c i :=
  h.2.1 i

theorem IsLPSSFeasible.sum_le_one {M : ReusableResourceModel Ir Ic J K}
    {x : J → K → ℝ} {lam : ℝ} (h : IsLPSSFeasible M x lam) (j : J) :
    ∑ k : K, x j k ≤ 1 :=
  h.2.2.1 j

theorem IsLPSSFeasible.nonneg {M : ReusableResourceModel Ir Ic J K}
    {x : J → K → ℝ} {lam : ℝ} (h : IsLPSSFeasible M x lam) (j : J) (k : K) :
    0 ≤ x j k :=
  h.2.2.2 j k

/-- Optimal objective value `\tilde{\lambda}^*` of `(LP-SS)`. -/
noncomputable def lpssOptVal (M : ReusableResourceModel Ir Ic J K) : ℝ :=
  sSup {lam : ℝ | ∃ x, IsLPSSFeasible M x lam}

theorem lpssOptVal_def (M : ReusableResourceModel Ir Ic J K) :
    lpssOptVal M = sSup {lam : ℝ | ∃ x, IsLPSSFeasible M x lam} := by rfl

/-- Scale parameter `\gamma = \min\{\min_{i \in \mathcal{I}_c} c_i / a_{\max},
T \tilde{\lambda}^* / w_{\max}\}`. -/
noncomputable def gammaParam [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K) : ℝ :=
  min (Finset.univ.inf' Finset.univ_nonempty fun i : Ic ↦ M.c i / M.aMax)
    ((M.T : ℝ) * lpssOptVal M / M.wMax)

theorem gammaParam_def [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K) :
    gammaParam M =
      min (Finset.univ.inf' Finset.univ_nonempty fun i : Ic ↦ M.c i / M.aMax)
        ((M.T : ℝ) * lpssOptVal M / M.wMax) := by rfl

/-- Assumption 1: there exist `\delta \in [0, 1)` and `\bar{d}(\delta) \le T`
such that `\sum_{s = \bar{d}(\delta) + 1}^{d_{\max}} \Pr(D_i \ge s) \le \delta` for all `i`. -/
def HasTailBound (M : ReusableResourceModel Ir Ic J K) (δ : ℝ) (dBar : ℕ) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧ dBar ≤ M.T ∧
  ∀ i : Ic, ∑ s ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i s ≤ δ

theorem hasTailBound_def (M : ReusableResourceModel Ir Ic J K) (δ : ℝ) (dBar : ℕ) :
    HasTailBound M δ dBar =
      (0 ≤ δ ∧ δ < 1 ∧ dBar ≤ M.T ∧
      ∀ i : Ic, ∑ s ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i s ≤ δ) := by rfl

theorem hasTailBound_iff {M : ReusableResourceModel Ir Ic J K} {δ : ℝ} {dBar : ℕ} :
    HasTailBound M δ dBar ↔
      0 ≤ δ ∧ δ < 1 ∧ dBar ≤ M.T ∧
      ∀ i : Ic, ∑ s ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i s ≤ δ := by exact Iff.rfl

/-- Truncated expected linear program `(LP-TE)` with horizon window `\bar{d}`. -/
def IsLPTEFeasible (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ)
    (y : J → K → Fin M.T → ℝ) (lam : ℝ) : Prop :=
  (∀ i : Ir, (M.T : ℝ) * lam ≤
      ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i j k * y j k t) ∧
  (∀ (i : Ic) (t : Fin M.T),
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
        ∑ j : J, ∑ k : K,
          M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ ≤ M.c i) ∧
  (∀ (j : J) (t : Fin M.T), ∑ k : K, y j k t ≤ 1) ∧
  (∀ j k t, 0 ≤ y j k t)

theorem isLPTEFeasible_iff {M : ReusableResourceModel Ir Ic J K} {dBar : ℕ}
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} :
    IsLPTEFeasible M dBar y lam ↔
      (∀ i : Ir, (M.T : ℝ) * lam ≤
          ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i j k * y j k t) ∧
      (∀ (i : Ic) (t : Fin M.T),
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
            ∑ j : J, ∑ k : K,
              M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ ≤ M.c i) ∧
      (∀ (j : J) (t : Fin M.T), ∑ k : K, y j k t ≤ 1) ∧
      (∀ j k t, 0 ≤ y j k t) := by exact Iff.rfl

/-- Optimal value `\lambda'` of the truncated expected LP `(LP-TE)`. -/
noncomputable def lpteOptVal (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) : ℝ :=
  sSup {lam : ℝ | ∃ y, IsLPTEFeasible M dBar y lam}

theorem lpteOptVal_def (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    lpteOptVal M dBar = sSup {lam : ℝ | ∃ y, IsLPTEFeasible M dBar y lam} := by rfl

/-- Truncated steady-state linear program `(LP-TSS)` with duration window `\bar{d}`. -/
def IsLPTSSFeasible (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ)
    (x : J → K → ℝ) (lam : ℝ) : Prop :=
  (∀ i : Ir, lam ≤ ∑ j : J, ∑ k : K, M.p j * M.w i j k * x j k) ∧
  (∀ i : Ic,
      ∑ j : J, ∑ k : K,
        M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * x j k ≤ M.c i) ∧
  (∀ j : J, ∑ k : K, x j k ≤ 1) ∧
  (∀ j k, 0 ≤ x j k)

theorem isLPTSSFeasible_iff {M : ReusableResourceModel Ir Ic J K} {dBar : ℕ}
    {x : J → K → ℝ} {lam : ℝ} :
    IsLPTSSFeasible M dBar x lam ↔
      (∀ i : Ir, lam ≤ ∑ j : J, ∑ k : K, M.p j * M.w i j k * x j k) ∧
      (∀ i : Ic,
          ∑ j : J, ∑ k : K,
            M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * x j k ≤ M.c i) ∧
      (∀ j : J, ∑ k : K, x j k ≤ 1) ∧
      (∀ j k, 0 ≤ x j k) := by exact Iff.rfl

/-- Optimal value `\tilde{\lambda}'` of the truncated steady-state LP `(LP-TSS)`. -/
noncomputable def lptssOptVal (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) : ℝ :=
  sSup {lam : ℝ | ∃ x, IsLPTSSFeasible M dBar x lam}

theorem lptssOptVal_def (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    lptssOptVal M dBar = sSup {lam : ℝ | ∃ x, IsLPTSSFeasible M dBar x lam} := by rfl

end SteadyStateDefs

section SteadyStateBasic

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

lemma zero_isLPTEFeasible (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    IsLPTEFeasible M dBar (fun _ _ _ ↦ 0) 0 := by
  refine ⟨fun _ ↦ by simp, fun i _ ↦ ?_, fun _ _ ↦ by simp, fun _ _ _ ↦ le_rfl⟩
  simp only [mul_zero, Finset.sum_const_zero]
  exact (M.hc_pos i).le

lemma zero_isLPTSSFeasible (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    IsLPTSSFeasible M dBar (fun _ _ ↦ 0) 0 := by
  refine ⟨fun _ ↦ by simp, fun i ↦ ?_, fun _ ↦ by simp, fun _ _ ↦ le_rfl⟩
  simp only [mul_zero, Finset.sum_const_zero]
  exact (M.hc_pos i).le

lemma isLPSSFeasible_iff_isLPTSSFeasible_dMax (M : ReusableResourceModel Ir Ic J K)
    (x : J → K → ℝ) (lam : ℝ) :
    IsLPSSFeasible M x lam ↔ IsLPTSSFeasible M M.dMax x lam := by
  simp only [IsLPSSFeasible, IsLPTSSFeasible, M.hd_eq]

lemma lpssOptVal_eq_lptssOptVal_dMax (M : ReusableResourceModel Ir Ic J K) :
    lpssOptVal M = lptssOptVal M M.dMax := by
  simp only [lpssOptVal, lptssOptVal, isLPSSFeasible_iff_isLPTSSFeasible_dMax]

lemma isLPTEFeasible_le_wMax [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ)
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} (h : IsLPTEFeasible M dBar y lam) :
    lam ≤ M.wMax := by
  obtain ⟨i₀⟩ := ‹Nonempty Ir›
  have h1 := h.1 i₀
  have hT_pos : (0 : ℝ) < M.T := Nat.cast_pos.mpr M.hT
  have hbound : ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i₀ j k * y j k t ≤
      (M.T : ℝ) * M.wMax := by
    calc ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i₀ j k * y j k t
        ≤ ∑ _t : Fin M.T, ∑ j : J, M.p j * M.wMax := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          calc ∑ k : K, M.p j * M.w i₀ j k * y j k t
              ≤ ∑ k : K, (M.p j * M.wMax) * y j k t := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (M.hw_le i₀ j k) (M.hp.nonneg j)) (h.2.2.2 j k t)
            _ = (M.p j * M.wMax) * ∑ k : K, y j k t := by rw [← Finset.mul_sum]
            _ ≤ (M.p j * M.wMax) * 1 := by
                gcongr
                · exact mul_nonneg (M.hp.nonneg j) M.hwMax.le
                · exact h.2.2.1 j t
            _ = M.p j * M.wMax := mul_one _
      _ = (M.T : ℝ) * M.wMax := by
          simp [← Finset.sum_mul, M.hp.sum_eq_one]
  nlinarith

lemma isLPTSSFeasible_le_wMax [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ)
    {x : J → K → ℝ} {lam : ℝ} (h : IsLPTSSFeasible M dBar x lam) :
    lam ≤ M.wMax := by
  obtain ⟨i₀⟩ := ‹Nonempty Ir›
  calc lam ≤ ∑ j : J, ∑ k : K, M.p j * M.w i₀ j k * x j k := h.1 i₀
    _ ≤ ∑ j : J, M.p j * M.wMax := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc ∑ k : K, M.p j * M.w i₀ j k * x j k
            ≤ ∑ k : K, (M.p j * M.wMax) * x j k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (M.hw_le i₀ j k) (M.hp.nonneg j)) (h.2.2.2 j k)
          _ = (M.p j * M.wMax) * ∑ k : K, x j k := by rw [← Finset.mul_sum]
          _ ≤ (M.p j * M.wMax) * 1 := by
              gcongr
              · exact mul_nonneg (M.hp.nonneg j) M.hwMax.le
              · exact h.2.2.1 j
          _ = M.p j * M.wMax := mul_one _
    _ = M.wMax := by simp [← Finset.sum_mul, M.hp.sum_eq_one]

lemma lpteOptVal_bddAbove [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    BddAbove {lam : ℝ | ∃ y, IsLPTEFeasible M dBar y lam} :=
  ⟨M.wMax, fun _ ⟨_, hy⟩ ↦ isLPTEFeasible_le_wMax M dBar hy⟩

lemma lpteOptVal_nonneg [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    0 ≤ lpteOptVal M dBar :=
  le_csSup (lpteOptVal_bddAbove M dBar) ⟨_, zero_isLPTEFeasible M dBar⟩

lemma lptssOptVal_bddAbove [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    BddAbove {lam : ℝ | ∃ x, IsLPTSSFeasible M dBar x lam} :=
  ⟨M.wMax, fun _ ⟨_, hx⟩ ↦ isLPTSSFeasible_le_wMax M dBar hx⟩

lemma lptssOptVal_nonneg [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    0 ≤ lptssOptVal M dBar :=
  le_csSup (lptssOptVal_bddAbove M dBar) ⟨_, zero_isLPTSSFeasible M dBar⟩

lemma lpssOptVal_nonneg [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) :
    0 ≤ lpssOptVal M := by
  rw [lpssOptVal_eq_lptssOptVal_dMax]
  exact lptssOptVal_nonneg M M.dMax

lemma lpssOptVal_le_wMax [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) :
    lpssOptVal M ≤ M.wMax := by
  rw [lpssOptVal_eq_lptssOptVal_dMax]
  exact csSup_le ⟨0, _, zero_isLPTSSFeasible M M.dMax⟩
    fun _ ⟨_, hx⟩ ↦ isLPTSSFeasible_le_wMax M M.dMax hx

lemma le_lpssOptVal_of_isLPSSFeasible [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K)
    {x : J → K → ℝ} {lam : ℝ} (h : IsLPSSFeasible M x lam) :
    lam ≤ lpssOptVal M := by
  rw [lpssOptVal_eq_lptssOptVal_dMax]
  exact le_csSup (lptssOptVal_bddAbove M M.dMax)
    ⟨x, (isLPSSFeasible_iff_isLPTSSFeasible_dMax M x lam).mp h⟩

lemma gammaParam_nonneg [Nonempty Ir] [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K) :
    0 ≤ gammaParam M := by
  refine le_min ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro i _
    exact div_nonneg (M.hc_pos i).le M.haMax.le
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg M.T) (lpssOptVal_nonneg M)) M.hwMax.le

lemma gammaParam_le_div_aMax [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K) (i : Ic) :
    gammaParam M ≤ M.c i / M.aMax :=
  (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

lemma gammaParam_le_mul_lpssOptVal [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K) :
    gammaParam M ≤ (M.T : ℝ) * lpssOptVal M / M.wMax :=
  min_le_right _ _

end SteadyStateBasic

section TruncatedDuality

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

private noncomputable def tssMatrix [DecidableEq J]
    (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    Matrix ((Ir ⊕ Ic) ⊕ J) ((J × K) ⊕ Unit) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl (Sum.inl i), Sum.inl (j, k) => M.p j * M.w i j k
    | Sum.inl (Sum.inl _), Sum.inr () => -1
    | Sum.inl (Sum.inr i), Sum.inl (j, k) =>
        -(M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s))
    | Sum.inl (Sum.inr _), Sum.inr () => 0
    | Sum.inr j, Sum.inl (j', _) => if j = j' then -1 else 0
    | Sum.inr _, Sum.inr () => 0

private def tssRhs (M : ReusableResourceModel Ir Ic J K) : (Ir ⊕ Ic) ⊕ J → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr i) => -M.c i
  | Sum.inr _ => -1

private def tssCost : (J × K) ⊕ Unit → ℝ
  | Sum.inl _ => 0
  | Sum.inr () => -1

private noncomputable def teMatrix [DecidableEq J]
    (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    Matrix ((Ir ⊕ (Ic × Fin M.T)) ⊕ (J × Fin M.T)) ((J × K × Fin M.T) ⊕ Unit) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl (Sum.inl i), Sum.inl (j, k, _) => M.p j * M.w i j k
    | Sum.inl (Sum.inl _), Sum.inr () => -(M.T : ℝ)
    | Sum.inl (Sum.inr (i, t)), Sum.inl (j, k, τ) =>
        if τ ≤ t ∧ t.val - τ.val ≤ dBar then
          -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k)
        else 0
    | Sum.inl (Sum.inr _), Sum.inr () => 0
    | Sum.inr (j, t), Sum.inl (j', _, τ) => if j = j' ∧ t = τ then -1 else 0
    | Sum.inr _, Sum.inr () => 0

private def teRhs (M : ReusableResourceModel Ir Ic J K) :
    (Ir ⊕ (Ic × Fin M.T)) ⊕ (J × Fin M.T) → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr (i, _)) => -M.c i
  | Sum.inr _ => -1

private def teCost (T : ℕ) : (J × K × Fin T) ⊕ Unit → ℝ
  | Sum.inl _ => 0
  | Sum.inr () => -(T : ℝ)

private lemma isIneqPrimalFeasible_tss_iff [DecidableEq J]
    (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ)
    (z : (J × K) ⊕ Unit → ℝ) :
    IsIneqPrimalFeasible (tssMatrix M dBar) (tssRhs M) z ↔
      IsLPTSSFeasible M dBar (fun j k ↦ z (Sum.inl (j, k))) (z (Sum.inr ())) ∧
        0 ≤ z (Sum.inr ()) := by
  classical
  rw [isIneqPrimalFeasible_iff]
  constructor
  · rintro ⟨hrow, hnonneg⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j k ↦ hnonneg (Sum.inl (j, k))⟩,
      hnonneg (Sum.inr ())⟩
    · have h := hrow (Sum.inl (Sum.inl i))
      simp only [tssRhs, Matrix.mulVec, dotProduct, tssMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton] at h
      linarith
    · have h := hrow (Sum.inl (Sum.inr i))
      simp only [tssRhs, Matrix.mulVec, dotProduct, tssMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
        zero_mul, add_zero] at h
      have hsum : ∑ x : J, ∑ y : K,
          -(M.p x * M.a i x y * ∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) *
            z (Sum.inl (x, y)) =
          -(∑ x : J, ∑ y : K,
            M.p x * M.a i x y * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) *
              z (Sum.inl (x, y))) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    · have h := hrow (Sum.inr j)
      simp only [tssRhs, Matrix.mulVec, dotProduct, tssMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
        zero_mul, add_zero] at h
      have hsum : ∑ x : J, ∑ y : K, (if j = x then (-1 : ℝ) else 0) * z (Sum.inl (x, y)) =
          -(∑ y : K, z (Sum.inl (j, y))) := by
        rw [Finset.sum_eq_single j]
        · simp [Finset.sum_neg_distrib]
        · intro x _ hxj; simp [Ne.symm hxj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      linarith
  · rintro ⟨hfeas, hlam0⟩
    refine ⟨?_, ?_⟩
    · rintro ((i | i) | j)
      · simp only [tssRhs, Matrix.mulVec, dotProduct, tssMatrix, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
        linarith [hfeas.1 i]
      · simp only [tssRhs, Matrix.mulVec, dotProduct, tssMatrix, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
          zero_mul, add_zero]
        have h := hfeas.2.1 i
        have hsum : ∑ x : J, ∑ y : K,
            -(M.p x * M.a i x y * ∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) *
              z (Sum.inl (x, y)) =
            -(∑ x : J, ∑ y : K,
              M.p x * M.a i x y * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) *
                z (Sum.inl (x, y))) := by
          simp only [neg_mul, Finset.sum_neg_distrib]
        linarith
      · simp only [tssRhs, Matrix.mulVec, dotProduct, tssMatrix, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
          zero_mul, add_zero]
        have h := hfeas.2.2.1 j
        have hsum : ∑ x : J, ∑ y : K, (if j = x then (-1 : ℝ) else 0) * z (Sum.inl (x, y)) =
            -(∑ y : K, z (Sum.inl (j, y))) := by
          rw [Finset.sum_eq_single j]
          · simp [Finset.sum_neg_distrib]
          · intro x _ hxj; simp [Ne.symm hxj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        linarith
    · rintro (⟨j, k⟩ | ⟨⟩)
      · exact hfeas.2.2.2 j k
      · exact hlam0

private lemma exists_tss_dualFeasible [Nonempty Ir] [DecidableEq J]
    (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    ∃ u, IsIneqDualFeasible (tssMatrix M dBar) tssCost u := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty Ir›
  let u₀ : (Ir ⊕ Ic) ⊕ J → ℝ := fun
    | Sum.inl (Sum.inl i) => if i = i₀ then 1 else 0
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr j => M.p j * M.wMax
  refine ⟨u₀, isIneqDualFeasible_iff.mpr ⟨?_, ?_⟩⟩
  · rintro (⟨j, k⟩ | ⟨⟩)
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tssMatrix, Matrix.of_apply,
        tssCost, u₀, Fintype.sum_sum_type]
      have h1 : ∑ i : Ir, (M.p j * M.w i j k) * (if i = i₀ then (1 : ℝ) else 0) =
          M.p j * M.w i₀ j k := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      have h2 : ∑ x : J, (if x = j then (-1 : ℝ) else 0) * (M.p x * M.wMax) =
          -(M.p j * M.wMax) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [h1, h2]
      simp only [mul_zero, Finset.sum_const_zero]
      have hle : M.p j * M.w i₀ j k ≤ M.p j * M.wMax :=
        mul_le_mul_of_nonneg_left (M.hw_le i₀ j k) (M.hp.nonneg j)
      linarith
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tssMatrix, Matrix.of_apply,
        tssCost, u₀, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : ∑ i : Ir, (-1 : ℝ) * (if i = i₀ then (1 : ℝ) else 0) = -1 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      linarith
  · rintro ((i | i) | j)
    · dsimp only [u₀]; split_ifs <;> norm_num
    · exact le_rfl
    · exact mul_nonneg (M.hp.nonneg j) M.hwMax.le

/-- Existence of an optimal primal solution `x^*` attaining `lptssOptVal M dBar`. -/
theorem exists_lptssOptimal [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    ∃ x : J → K → ℝ, IsLPTSSFeasible M dBar x (lptssOptVal M dBar) := by
  classical
  have hP : ∃ z, IsIneqPrimalFeasible (tssMatrix M dBar) (tssRhs M) z :=
    ⟨0, (isIneqPrimalFeasible_tss_iff M dBar 0).mpr ⟨zero_isLPTSSFeasible M dBar, le_rfl⟩⟩
  obtain ⟨zStar, _, hzOpt, _, _⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP (exists_tss_dualFeasible M dBar)
  obtain ⟨hzFeas, hzLam0⟩ :=
    (isIneqPrimalFeasible_tss_iff M dBar zStar).mp hzOpt.isIneqPrimalFeasible
  have hlam_eq : zStar (Sum.inr ()) = lptssOptVal M dBar := by
    refine le_antisymm (le_csSup (lptssOptVal_bddAbove M dBar) ⟨_, hzFeas⟩) ?_
    refine csSup_le ⟨0, _, zero_isLPTSSFeasible M dBar⟩ fun lam ⟨x, hx⟩ ↦ ?_
    by_cases hlam0 : lam ≤ 0
    · exact hlam0.trans hzLam0
    · push Not at hlam0
      let z' : (J × K) ⊕ Unit → ℝ := fun
        | Sum.inl (j, k) => x j k
        | Sum.inr () => lam
      have hz' : IsIneqPrimalFeasible (tssMatrix M dBar) (tssRhs M) z' :=
        (isIneqPrimalFeasible_tss_iff M dBar z').mpr ⟨hx, hlam0.le⟩
      have hcost := hzOpt.le_dotProduct hz'
      simp only [dotProduct, tssCost, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
        zero_add, Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul, z'] at hcost
      linarith
  refine ⟨fun j k ↦ zStar (Sum.inl (j, k)), ?_⟩
  rwa [← hlam_eq]

/-- Existence of an optimal solution `x^*` attaining `lpssOptVal M` for `(LP-SS)`. -/
theorem exists_lpssOptimal [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) :
    ∃ x : J → K → ℝ, IsLPSSFeasible M x (lpssOptVal M) := by
  rw [lpssOptVal_eq_lptssOptVal_dMax]
  obtain ⟨x, hx⟩ := exists_lptssOptimal M M.dMax
  exact ⟨x, (isLPSSFeasible_iff_isLPTSSFeasible_dMax M x _).mpr hx⟩

private lemma lpteOptVal_le_lptssOptVal [Nonempty Ir]
    (M : ReusableResourceModel Ir Ic J K) (dBar : ℕ) :
    (M.T : ℝ) * lpteOptVal M dBar ≤ (M.T : ℝ) * lptssOptVal M dBar + (dBar : ℝ) * M.wMax := by
  classical
  have hT_pos : (0 : ℝ) < M.T := Nat.cast_pos.mpr M.hT
  have hP : ∃ z, IsIneqPrimalFeasible (tssMatrix M dBar) (tssRhs M) z :=
    ⟨0, (isIneqPrimalFeasible_tss_iff M dBar 0).mpr ⟨zero_isLPTSSFeasible M dBar, le_rfl⟩⟩
  obtain ⟨zTss, uTss, hzTssOpt, huTssOpt, hstrong⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP (exists_tss_dualFeasible M dBar)
  let ρ2 : Ir → ℝ := fun i ↦ uTss (Sum.inl (Sum.inl i))
  let α2 : Ic → ℝ := fun i ↦ uTss (Sum.inl (Sum.inr i))
  let β2 : J → ℝ := fun j ↦ uTss (Sum.inr j)
  have huTss_feas := huTssOpt.isIneqDualFeasible
  have hρ2_nonneg : ∀ i, 0 ≤ ρ2 i := fun i ↦ huTss_feas.nonneg (Sum.inl (Sum.inl i))
  have hα2_nonneg : ∀ i, 0 ≤ α2 i := fun i ↦ huTss_feas.nonneg (Sum.inl (Sum.inr i))
  have hβ2_nonneg : ∀ j, 0 ≤ β2 j := fun j ↦ huTss_feas.nonneg (Sum.inr j)
  have hρ2_sum : 1 ≤ ∑ i : Ir, ρ2 i := by
    have h := huTss_feas.le (Sum.inr ())
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tssMatrix, Matrix.of_apply,
      tssCost, Fintype.sum_sum_type, neg_mul, one_mul, zero_mul, Finset.sum_const_zero,
      add_zero] at h
    have hneg : ∑ x : Ir, -uTss (Sum.inl (Sum.inl x)) = -(∑ i : Ir, ρ2 i) := by
      simp only [Finset.sum_neg_distrib, ρ2]
    linarith
  have hS_pos : 0 < ∑ i : Ir, ρ2 i := lt_of_lt_of_le zero_lt_one hρ2_sum
  let ρ1 : Ir → ℝ := fun i ↦ ρ2 i / ∑ r : Ir, ρ2 r
  have hρ1_sum : ∑ i : Ir, ρ1 i = 1 := by
    simp only [ρ1, ← Finset.sum_div, div_self hS_pos.ne']
  have h_dual_row : ∀ j k,
      ∑ i : Ir, M.p j * M.w i j k * ρ1 i ≤
        β2 j + ∑ i : Ic, M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * α2 i := by
    intro j k
    have h := huTss_feas.le (Sum.inl (j, k))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tssMatrix, Matrix.of_apply,
      tssCost, Fintype.sum_sum_type] at h
    have hβsum : ∑ x : J, (if x = j then (-1 : ℝ) else 0) * β2 x = -β2 j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    change ∑ i : Ir, M.p j * M.w i j k * ρ2 i +
        ∑ i : Ic, -(M.p j * M.a i j k * ∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * α2 i +
        ∑ x : J, (if x = j then (-1 : ℝ) else 0) * β2 x ≤ 0 at h
    rw [hβsum] at h
    have hle2 : ∑ i : Ir, M.p j * M.w i j k * ρ2 i ≤
        β2 j + ∑ i : Ic, M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * α2 i := by
      have hneg : ∑ i : Ic, -(M.p j * M.a i j k * ∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * α2 i =
          -(∑ i : Ic, M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * α2 i) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    calc ∑ i : Ir, M.p j * M.w i j k * ρ1 i
        = (∑ i : Ir, M.p j * M.w i j k * ρ2 i) / ∑ r : Ir, ρ2 r := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [ρ1]
          ring
      _ ≤ ∑ i : Ir, M.p j * M.w i j k * ρ2 i :=
          div_le_self (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (mul_nonneg (M.hp.nonneg j) (M.hw_nonneg i j k)) (hρ2_nonneg i)) hρ2_sum
      _ ≤ β2 j +
          ∑ i : Ic, M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * α2 i := hle2
  have hobj_eq : ∑ i : Ic, M.c i * α2 i + ∑ j : J, β2 j = lptssOptVal M dBar := by
    obtain ⟨hzTssFeas, hzTssLam0⟩ :=
      (isIneqPrimalFeasible_tss_iff M dBar zTss).mp hzTssOpt.isIneqPrimalFeasible
    have h1 : -(tssCost ⬝ᵥ zTss) = lptssOptVal M dBar := by
      simp only [dotProduct, tssCost, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
        zero_add, Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul, neg_neg]
      refine le_antisymm (le_csSup (lptssOptVal_bddAbove M dBar) ⟨_, hzTssFeas⟩) ?_
      refine csSup_le ⟨0, _, zero_isLPTSSFeasible M dBar⟩ fun lam' ⟨x', hx'⟩ ↦ ?_
      by_cases hlam0 : lam' ≤ 0
      · exact hlam0.trans hzTssLam0
      · push Not at hlam0
        let z' : (J × K) ⊕ Unit → ℝ := fun | Sum.inl (j, k) => x' j k | Sum.inr () => lam'
        have hc := hzTssOpt.le_dotProduct
          ((isIneqPrimalFeasible_tss_iff M dBar z').mpr ⟨hx', hlam0.le⟩)
        simp only [dotProduct, tssCost, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
          zero_add, Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul, z'] at hc
        linarith
    rw [← h1, hstrong]
    simp only [dotProduct, tssRhs, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
      zero_add, neg_mul, one_mul, Finset.sum_neg_distrib, α2, β2]
    ring
  let uTe : (Ir ⊕ (Ic × Fin M.T)) ⊕ (J × Fin M.T) → ℝ := fun
    | Sum.inl (Sum.inl i) => ρ1 i
    | Sum.inl (Sum.inr (i, _)) => α2 i
    | Sum.inr (j, t) => if t.val + dBar < M.T then β2 j else M.p j * M.wMax
  have huTe_feas : IsIneqDualFeasible (teMatrix M dBar) (teCost M.T) uTe := by
    refine isIneqDualFeasible_iff.mpr ⟨?_, ?_⟩
    · rintro (⟨j, k, τ⟩ | ⟨⟩)
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, teMatrix, Matrix.of_apply,
          uTe, Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hβτ : ∑ x : J, ∑ t : Fin M.T,
            (if x = j ∧ t = τ then (-1 : ℝ) else 0) *
              (if t.val + dBar < M.T then β2 x else M.p x * M.wMax) =
            -(if τ.val + dBar < M.T then β2 j else M.p j * M.wMax) := by
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single τ]
            · simp only [and_self, ↓reduceIte, neg_mul, one_mul]
            · intro b _ hb
              simp [hb]
            · intro hmem; exact absurd (Finset.mem_univ τ) hmem
          · intro x _ hxj
            rw [Finset.sum_eq_zero]
            intro t _
            simp [hxj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hβτ]
        change ∑ x : Ir, M.p j * M.w x j k * ρ1 x +
            ∑ x : Ic, ∑ t : Fin M.T,
              (if τ ≤ t ∧ t.val - τ.val ≤ dBar then
                -(M.p j * M.tailProb x (t.val - τ.val + 1) * M.a x j k) else 0) * α2 x +
            -(if τ.val + dBar < M.T then β2 j else M.p j * M.wMax) ≤
            teCost M.T (Sum.inl (j, k, τ))
        rw [show teCost M.T (Sum.inl (j, k, τ)) = 0 from rfl]
        by_cases hτ : τ.val + dBar < M.T
        · simp only [hτ, ↓reduceIte]
          have hinner : ∀ i : Ic, ∑ t : Fin M.T,
              (if τ ≤ t ∧ t.val - τ.val ≤ dBar then
                -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k) else 0) * α2 i =
              -(M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 (dBar + 1), M.tailProb i s) * α2 i) := by
            intro i
            have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                M.tailProb i (t.val - τ.val + 1) =
                ∑ s ∈ Finset.Icc 1 (dBar + 1), M.tailProb i s := by
              refine Finset.sum_bij (fun t _ ↦ t.val - τ.val + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at ht
                simp only [Finset.mem_Icc]; omega
              · intro t₁ ht₁ t₂ ht₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at ht₁ ht₂
                ext; omega
              · intro s hs
                simp only [Finset.mem_Icc] at hs
                refine ⟨⟨τ.val + s - 1, by omega⟩, ?_, by dsimp; omega⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
            calc ∑ t : Fin M.T,
                  (if τ ≤ t ∧ t.val - τ.val ≤ dBar then
                    -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k) else 0) * α2 i
                = (∑ t ∈ Finset.univ.filter (fun t : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                    -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k)) * α2 i := by
                  rw [← Finset.sum_mul, Finset.sum_filter]
              _ = -(M.p j * M.a i j k *
                    (∑ t ∈ Finset.univ.filter (fun t : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                      M.tailProb i (t.val - τ.val + 1)) * α2 i) := by
                  rw [Finset.sum_neg_distrib]
                  have hfac : ∑ t ∈ Finset.univ.filter
                        (fun t : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                      M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k =
                      M.p j * M.a i j k *
                        ∑ t ∈ Finset.univ.filter
                          (fun t : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                          M.tailProb i (t.val - τ.val + 1) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun t _ ↦ by ring
                  rw [hfac]; ring
              _ = -(M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 (dBar + 1), M.tailProb i s) *
                    α2 i) := by
                  rw [hbij]
          simp_rw [hinner]
          rw [Finset.sum_neg_distrib]
          have hsum_ge : ∑ i : Ic,
              M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * α2 i ≤
              ∑ i : Ic,
              M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 (dBar + 1), M.tailProb i s) * α2 i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hsub : ∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s ≤
                ∑ s ∈ Finset.Icc 1 (dBar + 1), M.tailProb i s :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (a := 1) (Nat.le_succ dBar))
                (fun s _ _ ↦ M.htail_nonneg i s)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsub (mul_nonneg (M.hp.nonneg j) (M.ha_nonneg i j k)))
              (hα2_nonneg i)
          linarith [h_dual_row j k]
        · simp only [hτ, ↓reduceIte]
          have hnonpos : ∑ i : Ic, ∑ t : Fin M.T,
              (if τ ≤ t ∧ t.val - τ.val ≤ dBar then
                -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k) else 0) * α2 i ≤ 0 := by
            refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun t _ ↦ ?_
            split_ifs
            · refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) (hα2_nonneg i)
              exact mul_nonneg (mul_nonneg (M.hp.nonneg j)
                (M.htail_nonneg i (t.val - τ.val + 1))) (M.ha_nonneg i j k)
            · simp
          have hw_bound : ∑ i : Ir, M.p j * M.w i j k * ρ1 i ≤ M.p j * M.wMax := by
            calc ∑ i : Ir, M.p j * M.w i j k * ρ1 i
                ≤ ∑ i : Ir, (M.p j * M.wMax) * ρ1 i := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (M.hw_le i j k) (M.hp.nonneg j))
                    (div_nonneg (hρ2_nonneg i) hS_pos.le)
              _ = (M.p j * M.wMax) * ∑ i : Ir, ρ1 i := by rw [← Finset.mul_sum]
              _ = M.p j * M.wMax := by rw [hρ1_sum, mul_one]
          linarith
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, teMatrix, Matrix.of_apply,
          uTe, Fintype.sum_sum_type, neg_mul, zero_mul, Finset.sum_const_zero, add_zero]
        change ∑ x : Ir, -(↑M.T * ρ1 x) ≤ teCost M.T (Sum.inr ())
        rw [show teCost M.T (Sum.inr ()) = -(M.T : ℝ) from rfl,
          Finset.sum_neg_distrib, ← Finset.mul_sum, hρ1_sum, mul_one]
    · rintro ((i | ⟨i, t⟩) | ⟨j, t⟩)
      · exact div_nonneg (hρ2_nonneg i) hS_pos.le
      · exact hα2_nonneg i
      · dsimp only [uTe]; split_ifs
        · exact hβ2_nonneg j
        · exact mul_nonneg (M.hp.nonneg j) M.hwMax.le
  have h_te_bound : ∀ lam ∈ {lam : ℝ | ∃ y, IsLPTEFeasible M dBar y lam},
      (M.T : ℝ) * lam ≤ (M.T : ℝ) * lptssOptVal M dBar + (dBar : ℝ) * M.wMax := by
    rintro lam ⟨y, hy⟩
    by_cases hlam0 : lam ≤ 0
    · have : (M.T : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT_pos.le hlam0
      have h0 : 0 ≤ (M.T : ℝ) * lptssOptVal M dBar + (dBar : ℝ) * M.wMax :=
        add_nonneg (mul_nonneg hT_pos.le (lptssOptVal_nonneg M dBar))
          (mul_nonneg (Nat.cast_nonneg dBar) M.hwMax.le)
      linarith
    · push Not at hlam0
      let zTe : (J × K × Fin M.T) ⊕ Unit → ℝ := fun
        | Sum.inl (j, k, t) => y j k t
        | Sum.inr () => lam
      have hzTe_feas : IsIneqPrimalFeasible (teMatrix M dBar) (teRhs M) zTe := by
        refine isIneqPrimalFeasible_iff.mpr ⟨?_, ?_⟩
        · rintro ((i | ⟨i, t⟩) | ⟨j, t⟩)
          · simp only [teRhs, Matrix.mulVec, dotProduct, teMatrix, Matrix.of_apply, zTe,
              Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
            have h := hy.1 i
            rw [Finset.sum_comm] at h
            have h2 : ∑ j : J, ∑ k : K, ∑ t : Fin M.T, M.p j * M.w i j k * y j k t =
                ∑ j : J, ∑ t : Fin M.T, ∑ k : K, M.p j * M.w i j k * y j k t :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
            linarith
          · simp only [teRhs, Matrix.mulVec, dotProduct, teMatrix, Matrix.of_apply, zTe,
              Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
              zero_mul, add_zero]
            have h := hy.2.1 i t
            have hsum : ∑ j : J, ∑ k : K, ∑ τ : Fin M.T,
                (if τ ≤ t ∧ t.val - τ.val ≤ dBar then
                  -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k) else 0) * y j k τ =
                -(∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                  ∑ j : J, ∑ k : K,
                    M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ) := by
              have hinner : ∀ j k, ∑ τ : Fin M.T,
                  (if τ ≤ t ∧ t.val - τ.val ≤ dBar then
                    -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k) else 0) * y j k τ =
                  -(∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                    M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ) := by
                intro j k
                calc ∑ τ : Fin M.T,
                      (if τ ≤ t ∧ t.val - τ.val ≤ dBar then
                        -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k) else 0) * y j k τ
                    = ∑ τ : Fin M.T,
                        (if τ ≤ t ∧ t.val - τ.val ≤ dBar then
                          -(M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ)
                        else 0) := Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> ring
                  _ = -(∑ τ ∈ Finset.univ.filter
                        (fun τ : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                        M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ) := by
                      rw [← Finset.sum_filter, Finset.sum_neg_distrib]
              simp_rw [hinner, Finset.sum_neg_distrib]
              congr 1
              have hcomm1 : ∀ j : J,
                  ∑ k : K, ∑ τ ∈ Finset.univ.filter
                      (fun τ : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                    M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ =
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ ≤ t ∧ t.val - τ.val ≤ dBar),
                    ∑ k : K, M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ :=
                fun j ↦ Finset.sum_comm
              simp_rw [hcomm1]
              exact Finset.sum_comm
            linarith
          · simp only [teRhs, Matrix.mulVec, dotProduct, teMatrix, Matrix.of_apply, zTe,
              Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
              zero_mul, add_zero]
            have h := hy.2.2.1 j t
            have hsum : ∑ j' : J, ∑ k : K, ∑ τ : Fin M.T,
                (if j = j' ∧ t = τ then (-1 : ℝ) else 0) * y j' k τ = -(∑ k : K, y j k t) := by
              rw [Finset.sum_eq_single j]
              · rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_eq_single t]
                · simp
                · intro b _ hb
                  split_ifs with hcond
                  · exact absurd hcond.2.symm hb
                  · exact zero_mul _
                · intro hmem; exact absurd (Finset.mem_univ t) hmem
              · intro j' _ hj'
                rw [Finset.sum_eq_zero]
                intro k _
                rw [Finset.sum_eq_zero]
                intro τ _
                split_ifs with hcond
                · exact absurd hcond.1.symm hj'
                · exact zero_mul _
              · intro hj; exact absurd (Finset.mem_univ j) hj
            linarith
        · rintro (⟨j, k, t⟩ | ⟨⟩)
          · exact hy.2.2.2 j k t
          · exact hlam0.le
      have hweak := ineq_weak_duality hzTe_feas huTe_feas
      simp only [dotProduct, teRhs, uTe, zTe, Fintype.sum_sum_type, Fintype.sum_prod_type,
        zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul,
        Finset.univ_unique, Finset.sum_singleton, Finset.sum_neg_distrib] at hweak
      change -∑ i : Ic, ∑ _t : Fin M.T, M.c i * α2 i +
          -∑ j : J, ∑ t : Fin M.T, (if t.val + dBar < M.T then β2 j else M.p j * M.wMax) ≤
          ∑ j : J, ∑ k : K, ∑ t : Fin M.T, teCost M.T (Sum.inl (j, k, t)) * y j k t +
            teCost M.T (Sum.inr ()) * lam at hweak
      have hcost_rhs :
          ∑ j : J, ∑ k : K, ∑ t : Fin M.T,
              (teCost M.T : (J × K × Fin M.T) ⊕ Unit → ℝ) (Sum.inl (j, k, t)) * y j k t +
            (teCost M.T : (J × K × Fin M.T) ⊕ Unit → ℝ) (Sum.inr ()) * lam =
            -((M.T : ℝ) * lam) := by
        simp [teCost]
      rw [hcost_rhs] at hweak
      have hdual_bound : ∑ j : J, ∑ t : Fin M.T,
          (if t.val + dBar < M.T then β2 j else M.p j * M.wMax) ≤
          (M.T : ℝ) * ∑ j : J, β2 j + (dBar : ℝ) * M.wMax := by
        calc ∑ j : J, ∑ t : Fin M.T, (if t.val + dBar < M.T then β2 j else M.p j * M.wMax)
            ≤ ∑ j : J, ∑ t : Fin M.T,
                (β2 j + if t.val + dBar < M.T then 0 else M.p j * M.wMax) := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
              split_ifs <;> linarith [hβ2_nonneg j]
          _ = (M.T : ℝ) * ∑ j : J, β2 j +
                (∑ t : Fin M.T, if t.val + dBar < M.T then (0 : ℝ) else 1) * M.wMax := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              split_ifs
              · simp
              · simp [← Finset.sum_mul, M.hp.sum_eq_one]
          _ ≤ (M.T : ℝ) * ∑ j : J, β2 j + (dBar : ℝ) * M.wMax := by
              have hcard :
                  (Finset.univ.filter (fun t : Fin M.T ↦ ¬ t.val + dBar < M.T)).card ≤ dBar := by
                have hsub : Finset.univ.filter (fun t : Fin M.T ↦ ¬ t.val + dBar < M.T) ⊆
                    (Finset.Ico (M.T - dBar) M.T).attach.image
                      (fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
                  intro t ht
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
                  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                  exact ⟨t.val, Finset.mem_Ico.mpr ⟨by omega, t.2⟩, by ext; rfl⟩
                calc (Finset.univ.filter (fun t : Fin M.T ↦ ¬ t.val + dBar < M.T)).card
                    ≤ ((Finset.Ico (M.T - dBar) M.T).attach.image
                        (fun x ↦ (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin M.T))).card :=
                      Finset.card_le_card hsub
                  _ ≤ (Finset.Ico (M.T - dBar) M.T).attach.card := Finset.card_image_le
                  _ = (Finset.Ico (M.T - dBar) M.T).card := Finset.card_attach
                  _ = M.T - (M.T - dBar) := Nat.card_Ico _ _
                  _ ≤ dBar := by omega
              have hsum_ite : (∑ t : Fin M.T, if t.val + dBar < M.T then (0 : ℝ) else (1 : ℝ)) ≤
                  (dBar : ℝ) := by
                have h1 : (∑ t : Fin M.T, if t.val + dBar < M.T then (0 : ℝ) else (1 : ℝ)) =
                    ((Finset.univ.filter
                      (fun t : Fin M.T ↦ ¬ t.val + dBar < M.T)).card : ℝ) := by
                  rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun t _ ↦ ?_
                  split_ifs <;> simp
                rw [h1]
                exact Nat.cast_le.mpr hcard
              have hmul_le := mul_le_mul_of_nonneg_right hsum_ite M.hwMax.le
              linarith
      have h_c_sum : ∑ i : Ic, ∑ _t : Fin M.T, M.c i * α2 i =
          (M.T : ℝ) * ∑ i : Ic, M.c i * α2 i := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      have hobj_mul : (M.T : ℝ) * ∑ i : Ic, M.c i * α2 i + (M.T : ℝ) * ∑ j : J, β2 j =
          (M.T : ℝ) * lptssOptVal M dBar := by
        rw [← mul_add, hobj_eq]
      linarith
  have hsup_le : lpteOptVal M dBar ≤
      ((M.T : ℝ) * lptssOptVal M dBar + (dBar : ℝ) * M.wMax) / (M.T : ℝ) := by
    refine csSup_le ⟨0, _, zero_isLPTEFeasible M dBar⟩ fun lam hlam ↦ ?_
    exact (le_div_iff₀' hT_pos).mpr (h_te_bound lam hlam)
  exact (le_div_iff₀' hT_pos).mp hsup_le

/-- **Lemma 3.2**: under Assumption 1 (`HasTailBound M δ dBar`) and
`\delta \le \gamma`, the steady-state LP optimal value `\tilde{\lambda}^*` approximates `\lambda^*`
via `(1 - \delta / \gamma)(T \lambda^* - \bar{d}(\delta) w_{\max}) \le T \tilde{\lambda}^* \le
T \lambda^*`. -/
theorem lpssOptVal_bounds [Nonempty Ir] [Nonempty Ic]
    (M : ReusableResourceModel Ir Ic J K) {δ : ℝ} {dBar : ℕ}
    (htail : HasTailBound M δ dBar) (hδγ : δ ≤ gammaParam M) :
    (1 - δ / gammaParam M) * ((M.T : ℝ) * lpeOptVal M - (dBar : ℝ) * M.wMax) ≤
      (M.T : ℝ) * lpssOptVal M ∧
      (M.T : ℝ) * lpssOptVal M ≤ (M.T : ℝ) * lpeOptVal M := by
  classical
  obtain ⟨hδ0, _, _, htail_sum⟩ := htail
  have hT_pos : (0 : ℝ) < M.T := Nat.cast_pos.mpr M.hT
  have hγ_nonneg : 0 ≤ gammaParam M := gammaParam_nonneg M
  obtain ⟨xStar, hxStar⟩ := exists_lpssOptimal M
  have h_upper : (M.T : ℝ) * lpssOptVal M ≤ (M.T : ℝ) * lpeOptVal M := by
    have hy_lpe : IsLPEFeasible M (fun j k _ ↦ xStar j k) (lpssOptVal M) := by
      rw [isLPEFeasible_iff]
      refine ⟨fun i ↦ ?_, fun i t ↦ ?_, fun j _ ↦ hxStar.2.2.1 j,
        fun j k _ ↦ hxStar.2.2.2 j k⟩
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hxStar.1 i) hT_pos.le
      · refine le_trans ?_ (hxStar.2.1 i)
        calc ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ j : J, ∑ k : K,
                M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * xStar j k
            = ∑ j : J, ∑ k : K, M.p j * M.a i j k *
                (∑ τ ∈ Finset.univ.filter (· ≤ t), M.tailProb i (t.val - τ.val + 1)) *
                  xStar j k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun τ _ ↦ by ring
          _ ≤ ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * xStar j k := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              have hnonneg : 0 ≤ M.p j * M.a i j k := mul_nonneg (M.hp.nonneg j) (M.ha_nonneg i j k)
              have hx := hxStar.2.2.2 j k
              suffices hsum_le :
                  ∑ τ ∈ Finset.univ.filter (· ≤ t), M.tailProb i (t.val - τ.val + 1) ≤ M.d i by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsum_le hnonneg) hx
              rw [M.hd_eq i]
              have hinj : ∀ τ ∈ Finset.univ.filter (· ≤ t),
                  t.val - τ.val + 1 ∈ Finset.Icc 1 (t.val + 1) := by
                intro τ hτ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hτ
                simp only [Finset.mem_Icc]; omega
              calc ∑ τ ∈ Finset.univ.filter (· ≤ t), M.tailProb i (t.val - τ.val + 1)
                  = ∑ s ∈ (Finset.univ.filter (· ≤ t)).image (fun τ ↦ t.val - τ.val + 1),
                      M.tailProb i s := by
                    symm
                    refine Finset.sum_image fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ ?_
                    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
                      Fin.le_def] at hτ₁ hτ₂
                    ext; omega
                _ ≤ ∑ s ∈ Finset.Icc 1 (t.val + 1), M.tailProb i s := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ M.htail_nonneg i s)
                    intro s hs
                    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hs
                    exact hinj τ hτ
                _ ≤ ∑ s ∈ Finset.Icc 1 M.dMax, M.tailProb i s := by
                    by_cases htd : t.val + 1 ≤ M.dMax
                    · exact Finset.sum_le_sum_of_subset_of_nonneg
                        (Finset.Icc_subset_Icc_right (a := 1) htd) (fun s _ _ ↦ M.htail_nonneg i s)
                    · push Not at htd
                      have heq_sum : ∑ s ∈ Finset.Icc 1 (t.val + 1), M.tailProb i s =
                          ∑ s ∈ Finset.Icc 1 M.dMax, M.tailProb i s := by
                        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (a := 1) htd.le)
                          fun s hs hnot ↦ ?_).symm
                        simp only [Finset.mem_Icc, not_and_or, not_le] at hs hnot
                        rcases hnot with hlt | hgt
                        · omega
                        · exact M.htail_zero i s hgt
                      exact heq_sum.le
    exact mul_le_mul_of_nonneg_left (le_lpeOptVal_of_isLPEFeasible M hy_lpe) hT_pos.le
  have hlpe_le_lpte : lpeOptVal M ≤ lpteOptVal M dBar := by
    rw [lpeOptVal_def]
    have hne : {lam : ℝ | ∃ y, IsLPEFeasible M y lam}.Nonempty :=
      ⟨0, fun _ _ _ ↦ 0, zero_isLPEFeasible M⟩
    refine csSup_le hne fun lam hlam ↦ ?_
    rcases hlam with ⟨y, hy⟩
    have hy' : IsLPTEFeasible M dBar y lam := by
      refine ⟨hy.reward_le, fun i t ↦ le_trans ?_ (hy.usage_le i t), hy.sum_le_one, hy.nonneg⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun τ hτ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; exact hτ.1)
        (fun τ _ _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (M.hp.nonneg j) (M.htail_nonneg i _))
            (M.ha_nonneg i j k)) (hy.nonneg j k τ))
    exact le_csSup (lpteOptVal_bddAbove M dBar) ⟨y, hy'⟩
  have hlpte_le_lptss := lpteOptVal_le_lptssOptVal M dBar
  rcases hγ_nonneg.eq_or_lt with hγ0 | hγ_pos
  · have hδ_eq0 : δ = 0 := le_antisymm (hδγ.trans hγ0.symm.le) hδ0
    simp only [hδ_eq0, zero_div, sub_zero, one_mul]
    have hlpss0 : lpssOptVal M = 0 := by
      have hmin : Finset.univ.inf' Finset.univ_nonempty (fun i : Ic ↦ M.c i / M.aMax) ≤ 0 ∨
          (M.T : ℝ) * lpssOptVal M / M.wMax ≤ 0 := min_le_iff.mp hγ0.symm.le
      rcases hmin with hc_le | hl_le
      · exfalso
        rw [Finset.inf'_le_iff] at hc_le
        obtain ⟨i, _, hi⟩ := hc_le
        have hpos : 0 < M.c i / M.aMax := div_pos (M.hc_pos i) M.haMax
        linarith
      · have hmul_nonpos : (M.T : ℝ) * lpssOptVal M ≤ 0 :=
          (div_le_iff₀ M.hwMax).mp hl_le |>.trans_eq (zero_mul _)
        have hlpss_nonpos : lpssOptVal M ≤ 0 := nonpos_of_mul_nonpos_right hmul_nonpos hT_pos
        exact le_antisymm hlpss_nonpos (lpssOptVal_nonneg M)
    have htail_zero : ∀ i : Ic, ∀ s, dBar + 1 ≤ s → M.tailProb i s = 0 := by
      intro i s hs
      by_cases hsd : s ≤ M.dMax
      · have hle := Finset.single_le_sum (fun u _ ↦ M.htail_nonneg i u)
          (Finset.mem_Icc.mpr ⟨hs, hsd⟩)
        have hnonneg := M.htail_nonneg i s
        linarith [htail_sum i]
      · push Not at hsd
        exact M.htail_zero i s hsd
    have h_tss0 : lptssOptVal M dBar = 0 := by
      refine le_antisymm ?_ (lptssOptVal_nonneg M dBar)
      refine csSup_le ⟨0, _, zero_isLPTSSFeasible M dBar⟩ fun lam' ⟨x', hx'⟩ ↦ ?_
      have hx'_lpss : IsLPSSFeasible M x' lam' := by
        refine ⟨hx'.1, fun i ↦ ?_, hx'.2.2.1, hx'.2.2.2⟩
        have hd_eq_dBar : M.d i = ∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s := by
          rw [M.hd_eq i]
          by_cases hd : dBar ≤ M.dMax
          · symm
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right hd) fun s hs hnot ↦ ?_
            simp only [Finset.mem_Icc, not_and_or, not_le] at hs hnot
            rcases hnot with hlt | hgt
            · omega
            · exact htail_zero i s (Nat.succ_le_of_lt hgt)
          · push Not at hd
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right hd.le) fun s hs hnot ↦ ?_
            simp only [Finset.mem_Icc, not_and_or, not_le] at hs hnot
            rcases hnot with hlt | hgt
            · omega
            · exact M.htail_zero i s hgt
        simpa only [hd_eq_dBar] using hx'.2.1 i
      linarith [le_lpssOptVal_of_isLPSSFeasible M hx'_lpss, hlpss0]
    refine ⟨?_, h_upper⟩
    have hlpe_mul : (M.T : ℝ) * lpeOptVal M ≤ (M.T : ℝ) * lpteOptVal M dBar :=
      mul_le_mul_of_nonneg_left hlpe_le_lpte hT_pos.le
    have hlptss_mul : (M.T : ℝ) * lptssOptVal M dBar = 0 := by rw [h_tss0, mul_zero]
    have hlpss_mul : (M.T : ℝ) * lpssOptVal M = 0 := by rw [hlpss0, mul_zero]
    have hwd : (0 : ℝ) ≤ (dBar : ℝ) * M.wMax := mul_nonneg (Nat.cast_nonneg dBar) M.hwMax.le
    linarith
  · have h1m_nonneg : 0 ≤ 1 - δ / gammaParam M :=
      sub_nonneg.mpr ((div_le_one hγ_pos).mpr hδγ)
    obtain ⟨x', hx'⟩ := exists_lptssOptimal M dBar
    let scale := 1 - δ / gammaParam M
    have hscale : 0 ≤ scale := h1m_nonneg
    have hscale_le1 : scale ≤ 1 := sub_le_self 1 (div_nonneg hδ0 hγ_pos.le)
    have hfeas_ss : IsLPSSFeasible M (fun j k ↦ scale * x' j k) (scale * lptssOptVal M dBar) := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j k ↦ mul_nonneg hscale (hx'.2.2.2 j k)⟩
      · calc scale * lptssOptVal M dBar
            ≤ scale * ∑ j : J, ∑ k : K, M.p j * M.w i j k * x' j k :=
              mul_le_mul_of_nonneg_left (hx'.1 i) hscale
          _ = ∑ j : J, ∑ k : K, M.p j * M.w i j k * (scale * x' j k) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · have hd_split : M.d i ≤ (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) + δ := by
          rw [M.hd_eq i]
          by_cases hd : dBar ≤ M.dMax
          · have hpart : ∑ s ∈ Finset.Icc 1 M.dMax, M.tailProb i s =
                ∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s +
                  ∑ s ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i s := by
              rw [← Finset.sum_union]
              · congr 1
                ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
              · rw [Finset.disjoint_left]
                intro s hs1 hs2
                simp only [Finset.mem_Icc] at hs1 hs2; omega
            linarith [htail_sum i]
          · push Not at hd
            have hsub : ∑ s ∈ Finset.Icc 1 M.dMax, M.tailProb i s ≤
                ∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hd.le)
                (fun s _ _ ↦ M.htail_nonneg i s)
            linarith
        calc ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * (scale * x' j k)
            ≤ ∑ j : J, ∑ k : K,
                M.p j * M.a i j k * ((∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) + δ) *
                  (scale * x' j k) := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              have hpa : 0 ≤ M.p j * M.a i j k := mul_nonneg (M.hp.nonneg j) (M.ha_nonneg i j k)
              have hsx : 0 ≤ scale * x' j k := mul_nonneg hscale (hx'.2.2.2 j k)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_split hpa) hsx
          _ = scale * ∑ j : J, ∑ k : K,
                M.p j * M.a i j k * (∑ s ∈ Finset.Icc 1 dBar, M.tailProb i s) * x' j k +
              δ * ∑ j : J, ∑ k : K, M.p j * M.a i j k * (scale * x' j k) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ scale * M.c i + δ * M.aMax := by
              gcongr
              · exact hx'.2.1 i
              · calc ∑ j : J, ∑ k : K, M.p j * M.a i j k * (scale * x' j k)
                    ≤ ∑ j : J, (M.p j * M.aMax) * ∑ k : K, x' j k := by
                      refine Finset.sum_le_sum fun j _ ↦ ?_
                      calc ∑ k : K, M.p j * M.a i j k * (scale * x' j k)
                          ≤ ∑ k : K, (M.p j * M.aMax) * x' j k := by
                            refine Finset.sum_le_sum fun k _ ↦ ?_
                            have hpj := M.hp.nonneg j
                            have ha := M.ha_le i j k
                            have hx := hx'.2.2.2 j k
                            have hsx : scale * x' j k ≤ x' j k :=
                              mul_le_of_le_one_left hx hscale_le1
                            exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpj) hsx
                              (mul_nonneg hscale hx) (mul_nonneg hpj M.haMax.le)
                        _ = (M.p j * M.aMax) * ∑ k : K, x' j k := by rw [← Finset.mul_sum]
                  _ ≤ ∑ j : J, (M.p j * M.aMax) * 1 := by
                      refine Finset.sum_le_sum fun j _ ↦ ?_
                      exact mul_le_mul_of_nonneg_left (hx'.2.2.1 j)
                        (mul_nonneg (M.hp.nonneg j) M.haMax.le)
                  _ = M.aMax := by simp [← Finset.sum_mul, M.hp.sum_eq_one]
          _ ≤ M.c i := by
              have hγci : gammaParam M ≤ M.c i / M.aMax := gammaParam_le_div_aMax M i
              have haγ : gammaParam M * M.aMax ≤ M.c i := (le_div_iff₀ M.haMax).mp hγci
              have hδa : δ * M.aMax ≤ (δ / gammaParam M) * M.c i := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hγ_pos]
                nlinarith
              dsimp only [scale]
              linarith
      · calc ∑ k : K, scale * x' j k = scale * ∑ k : K, x' j k := by rw [← Finset.mul_sum]
          _ ≤ 1 * 1 := mul_le_mul hscale_le1 (hx'.2.2.1 j)
              (Finset.sum_nonneg fun k _ ↦ hx'.2.2.2 j k) zero_le_one
          _ = 1 := one_mul 1
    have hlptss_to_lpss : (1 - δ / gammaParam M) * lptssOptVal M dBar ≤ lpssOptVal M :=
      le_lpssOptVal_of_isLPSSFeasible M hfeas_ss
    refine ⟨?_, h_upper⟩
    calc (1 - δ / gammaParam M) * ((M.T : ℝ) * lpeOptVal M - (dBar : ℝ) * M.wMax)
        ≤ (1 - δ / gammaParam M) * ((M.T : ℝ) * lpteOptVal M dBar - (dBar : ℝ) * M.wMax) := by
          gcongr
      _ ≤ (1 - δ / gammaParam M) * ((M.T : ℝ) * lptssOptVal M dBar) := by
          gcongr
          linarith
      _ = (M.T : ℝ) * ((1 - δ / gammaParam M) * lptssOptVal M dBar) := by ring
      _ ≤ (M.T : ℝ) * lpssOptVal M := by gcongr

end TruncatedDuality

end Papers.arxiv_2308_00281
