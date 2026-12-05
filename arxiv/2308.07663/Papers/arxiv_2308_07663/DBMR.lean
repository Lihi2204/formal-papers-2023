module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.Notation
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Likelihood-Based Estimation and Direct Bayesian Model Reduction (DBMR)

Formalizes Section 4 (4.1–4.2, Problem 2, Algorithm 2, Remark 4, Lemma 5, Remarks 6–7) of
`arXiv:2308.07663v1` (*Coherent set identification via direct low rank maximum likelihood
estimation*, Polzin, Klebanov, Nüsken, Koltai) under standard Lean axioms (`bibliography.tex`,
lines 296, 549–760).
Main decls: `fullDataLikelihood`, `dbmrOutputFinset`, `dbmrOutputAssignment`, `mulLogEReal`,
`restrictedLogLikelihoodEReal`, `logLikelihoodEReal`, `dbmrObjectiveEReal`, `dbmrLambdaStoch`,
`dbmrUpdateGamma`, `dbmrIterates`, `jointDist`, `threeColMidMatrix`,
`rankIdentification_counterexample`.
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2308_07663
open Function Matrix ProbabilityTheory InformationTheory Real BigOperators
open scoped ENNReal
variable {m n r : Type*}

/-! ### 1. Full data likelihood and output cluster sets -/

section FL
variable [Fintype m] [Fintype n]

/-- Full data likelihood $\prod_{i, j} \pi_j^{N_{ij}} \Lambda_{ij}^{N_{ij}}$. -/
noncomputable def fullDataLikelihood (N : Matrix m n ℝ) (piVec : n → ℝ) (Λ : Matrix m n ℝ) : ℝ :=
  ∏ i, ∏ j, (piVec j) ^ (N i j) * (Λ i j) ^ (N i j)
theorem fullDataLikelihood_def (N : Matrix m n ℝ) (piVec : n → ℝ) (Λ : Matrix m n ℝ) :
    fullDataLikelihood N piVec Λ = ∏ i, ∏ j, (piVec j) ^ (N i j) * (Λ i j) ^ (N i j) := by
  unfold fullDataLikelihood; rfl
theorem fullDataLikelihood_nonneg (N : Matrix m n ℝ) {piVec : n → ℝ} (hpi : ∀ j, 0 ≤ piVec j)
    {Λ : Matrix m n ℝ} (hΛ : ∀ i j, 0 ≤ Λ i j) : 0 ≤ fullDataLikelihood N piVec Λ := by
  rw [fullDataLikelihood_def]; exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (rpow_nonneg (hpi _) _) (rpow_nonneg (hΛ _ _) _)
theorem fullDataLikelihood_le_emp [Nonempty n] {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {piVec : n → ℝ} (hpi : IsProbDist piVec) {Λ : Matrix m n ℝ} (hΛ : IsLeftStochastic Λ) :
    fullDataLikelihood N piVec Λ ≤
      fullDataLikelihood N (empInputDist N) (empTransitionMatrix N) := by
  have hp := hN.isPosProbDist_empInputDist; have hP := hN.isLeftStochastic_empTransitionMatrix
  by_cases hpos : ∀ i j, N i j ≠ 0 → 0 < piVec j ∧ 0 < Λ i j
  · have hrpow : ∀ {c a b : ℝ}, 0 ≤ c → 0 < a → 0 < b → a ^ c ≤ b ^ c * exp (c * (a / b - 1)) :=
      fun _ ha hb ↦ by
        rw [rpow_def_of_pos ha, rpow_def_of_pos hb, ← exp_add, exp_le_exp]
        nlinarith [log_div ha.ne' hb.ne' ▸ log_le_sub_one_of_pos (div_pos ha hb)]
    let d : m → n → ℝ := fun i j ↦
      N i j * (piVec j / empInputDist N j - 1) + (colCount N j * Λ i j - N i j)
    have hexp : (∑ i, ∑ j, d i j) = 0 := by
      rw [Finset.sum_comm, show (∑ j, ∑ i, d i j) = ∑ j, (sampleSize N * piVec j - colCount N j)
        from Finset.sum_congr rfl fun j _ ↦ by
          have := (hN.colCount_pos j).ne'; have := hN.sampleSize_pos.ne'; dsimp [d]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← colCount_def, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hΛ.col_sum j, ← colCount_def, empInputDist_apply]; field_simp; ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hpi.sum_eq_one, mul_one,
        sum_colCount_eq_sampleSize, sub_self]
    have hnn : ∀ i j, 0 ≤ (piVec j) ^ (N i j) * (Λ i j) ^ (N i j) := fun i j ↦
      mul_nonneg (rpow_nonneg (hpi.nonneg j) _) (rpow_nonneg (hΛ.nonneg i j) _)
    have hle : ∀ i j, (piVec j) ^ (N i j) * (Λ i j) ^ (N i j) ≤
        ((empInputDist N j) ^ (N i j) * (empTransitionMatrix N i j) ^ (N i j)) * exp (d i j) :=
      fun i j ↦ by
        by_cases h0 : N i j = 0
        · simp [h0, d, Real.one_le_exp (mul_nonneg (hN.colCount_pos j).le (hΛ.nonneg i j))]
        · obtain ⟨hpi_j, hΛ_ij⟩ := hpos i j h0; have := (hN.colCount_pos j).ne'
          refine (mul_le_mul (hrpow (hN.nonneg i j) hpi_j (hp.pos j)) (hrpow (hN.nonneg i j) hΛ_ij
              (empTransitionMatrix_apply N i j ▸ div_pos ((hN.nonneg i j).lt_of_ne' h0)
              (hN.colCount_pos j))) (rpow_nonneg hΛ_ij.le _)
            (mul_nonneg (rpow_nonneg (hp.nonneg j) _) (exp_nonneg _))).trans_eq ?_
          have hP' : N i j * (Λ i j / empTransitionMatrix N i j - 1) =
              colCount N j * Λ i j - N i j := by rw [empTransitionMatrix_apply]; field_simp
          dsimp [d]; rw [← hP', exp_add]; ring
    have hprod : (∏ i, ∏ j, (piVec j) ^ (N i j) * (Λ i j) ^ (N i j)) ≤
        ∏ i, ∏ j, ((empInputDist N j) ^ (N i j) * (empTransitionMatrix N i j) ^ (N i j)) *
          exp (d i j) := Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ hnn i j)
      fun i _ ↦ Finset.prod_le_prod₀ (fun j _ ↦ hnn i j) fun j _ ↦ hle i j
    rw [fullDataLikelihood_def, fullDataLikelihood_def]
    exact hprod.trans_eq <| by
      simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, hexp, Real.exp_zero, mul_one]
  · push Not at hpos; obtain ⟨i₀, j₀, hNij, hbad⟩ := hpos
    rw [fullDataLikelihood_def, Finset.prod_eq_zero (Finset.mem_univ i₀)
      (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rcases eq_or_lt_of_le (hpi.nonneg j₀) with hp0 | hp_pos
        · simp [← hp0, Real.zero_rpow hNij]
        · simp [le_antisymm (hbad hp_pos) (hΛ.nonneg i₀ j₀), Real.zero_rpow hNij]))]
    exact fullDataLikelihood_nonneg N hp.nonneg hP.nonneg
end FL

/-- Output cluster set $F_k = \{i \in m \mid \forall k', \lambda_{ik'} \le \lambda_{ik}\}$. -/
noncomputable def dbmrOutputFinset [Fintype m] [Fintype r] (lam : Matrix m r ℝ) (k : r) :
    Finset m := by classical exact Finset.univ.filter fun i ↦ ∀ k', lam i k' ≤ lam i k
theorem dbmrOutputFinset_def [Fintype m] [Fintype r] (lam : Matrix m r ℝ) (k : r) :
    dbmrOutputFinset lam k = by
      classical exact Finset.univ.filter fun i ↦ ∀ k', lam i k' ≤ lam i k := by
  unfold dbmrOutputFinset; rfl
@[simp, grind =] theorem mem_dbmrOutputFinset_iff [Fintype m] [Fintype r] {lam : Matrix m r ℝ}
    {k : r} {i : m} : i ∈ dbmrOutputFinset lam k ↔ ∀ k', lam i k' ≤ lam i k := by
  simp [dbmrOutputFinset_def]
theorem biUnion_dbmrOutputFinset_eq_univ [Fintype m] [Fintype r] [DecidableEq m] [Nonempty r]
    (lam : Matrix m r ℝ) : Finset.univ.biUnion (dbmrOutputFinset lam) = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_dbmrOutputFinset_iff,
    iff_true]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (lam i) Finset.univ_nonempty
  exact ⟨k, fun k' ↦ hk k' (Finset.mem_univ k')⟩

/-- Tie-broken output cluster assignment $m \to r$ choosing $k$ maximizing $\lambda_{ik}$. -/
noncomputable def dbmrOutputAssignment [Fintype r] [Nonempty r] (lam : Matrix m r ℝ) : m → r :=
  fun i ↦ (Finset.exists_max_image Finset.univ (fun k' ↦ lam i k') Finset.univ_nonempty).choose
theorem dbmrOutputAssignment_def [Fintype r] [Nonempty r] (lam : Matrix m r ℝ) :
    dbmrOutputAssignment lam = fun i ↦ (Finset.exists_max_image Finset.univ (fun k' ↦ lam i k')
      Finset.univ_nonempty).choose := by unfold dbmrOutputAssignment; rfl
theorem lam_le_dbmrOutputAssignment [Fintype r] [Nonempty r] (lam : Matrix m r ℝ) (i : m)
    (k' : r) : lam i k' ≤ lam i (dbmrOutputAssignment lam i) :=
  (Finset.exists_max_image Finset.univ (fun l ↦ lam i l) Finset.univ_nonempty).choose_spec.2
    k' (Finset.mem_univ k')
theorem mem_dbmrOutputFinset_of_mem_clusterFiber [Fintype m] [Fintype r] [Nonempty r]
    [DecidableEq r] {lam : Matrix m r ℝ} {k : r} {i : m}
    (hi : i ∈ clusterFiber (dbmrOutputAssignment lam) k) : i ∈ dbmrOutputFinset lam k :=
  mem_dbmrOutputFinset_iff.mpr fun k' ↦
    (mem_clusterFiber_iff.mp hi) ▸ lam_le_dbmrOutputAssignment lam i k'

/-! ### 2. Extended-real log convention, DBMR objectives, and Jensen's inequality -/

/-- Extended-real product $c \log x \in [-\infty, +\infty]$ with $0 \log x = 0$,
$c \log x = -\infty$ for $c > 0, x \le 0$, and $c \log x = +\infty$ for $c < 0, x \le 0$. -/
noncomputable def mulLogEReal (c x : ℝ) : EReal :=
  if c = 0 then 0 else if x ≤ 0 then (if 0 < c then ⊥ else ⊤) else ((c * Real.log x : ℝ) : EReal)
theorem mulLogEReal_def (c x : ℝ) : mulLogEReal c x = if c = 0 then 0 else if x ≤ 0 then
    (if 0 < c then ⊥ else ⊤) else ((c * Real.log x : ℝ) : EReal) := by unfold mulLogEReal; rfl
@[simp, grind =] theorem mulLogEReal_zero_left (x : ℝ) : mulLogEReal 0 x = 0 := by
  simp [mulLogEReal_def]
theorem mulLogEReal_of_pos_right (c : ℝ) {x : ℝ} (hx : 0 < x) :
    mulLogEReal c x = ((c * Real.log x : ℝ) : EReal) := by
  rw [mulLogEReal_def]; have hnx : ¬x ≤ 0 := not_le.mpr hx; by_cases hc : c = 0 <;> simp [hc, hnx]
theorem mulLogEReal_of_pos_of_nonpos {c x : ℝ} (hc : 0 < c) (hx : x ≤ 0) :
    mulLogEReal c x = ⊥ := by rw [mulLogEReal_def]; split_ifs <;> first | rfl | linarith
theorem mulLogEReal_of_neg_of_nonpos {c x : ℝ} (hc : c < 0) (hx : x ≤ 0) :
    mulLogEReal c x = ⊤ := by rw [mulLogEReal_def]; split_ifs <;> first | rfl | linarith

private theorem ereal_sum_eq_bot_iff {α : Type*} (s : Finset α) (f : α → EReal) :
    ∑ a ∈ s, f a = ⊥ ↔ ∃ a ∈ s, f a = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ _ => simp [*, EReal.add_eq_bot_iff, or_and_right, exists_or]
private theorem sum_mulLogEReal_eq_coe {α : Type*} (s : Finset α) (w x : α → ℝ)
    (h : ∀ a ∈ s, w a ≠ 0 → 0 < x a) : ∑ a ∈ s, mulLogEReal (w a) (x a) =
      ((∑ a ∈ s, if w a = 0 then 0 else w a * Real.log (x a) : ℝ) : EReal) := by
  rw [EReal.coe_finsetSum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  by_cases hwa : w a = 0 <;> simp [hwa, mulLogEReal_of_pos_right, h a ha]
private theorem sum_mulLogEReal_eq_bot {α : Type*} {s : Finset α} {w x : α → ℝ}
    (hw : ∀ a ∈ s, 0 ≤ w a) (h : ¬∀ a ∈ s, w a ≠ 0 → 0 < x a) :
    ∑ a ∈ s, mulLogEReal (w a) (x a) = ⊥ := by
  push Not at h; obtain ⟨a, ha, hwa, hxa⟩ := h; rw [ereal_sum_eq_bot_iff]
  exact ⟨a, ha, mulLogEReal_of_pos_of_nonpos ((hw a ha).lt_of_ne' hwa) hxa⟩
private theorem ereal_sum_eq_coe_sum_iff {α : Type*} {s : Finset α} {f : α → EReal} {r : α → ℝ}
    (hle : ∀ a ∈ s, f a ≤ (r a : EReal)) :
    ∑ a ∈ s, f a = ∑ a ∈ s, (r a : EReal) ↔ ∀ a ∈ s, f a = (r a : EReal) := by
  refine ⟨fun hsum a ha ↦ ?_, fun h ↦ Finset.sum_congr rfl h⟩
  rw [← EReal.coe_finsetSum] at hsum
  have hcoe : ∀ x ∈ s, f x = ((f x).toReal : EReal) := fun x hx ↦ (EReal.coe_toReal
    (fun htx ↦ EReal.coe_ne_top _ (top_le_iff.mp (htx ▸ hle x hx))) fun hbx ↦
      EReal.bot_ne_coe _ (((ereal_sum_eq_bot_iff s f).mpr ⟨x, hx, hbx⟩).symm.trans hsum)).symm
  have hs : ∑ x ∈ s, (f x).toReal = ∑ x ∈ s, r x := EReal.coe_eq_coe_iff.mp
    (by rw [EReal.coe_finsetSum, ← hsum, ← Finset.sum_congr rfl hcoe])
  rw [hcoe a ha, EReal.coe_eq_coe_iff]
  exact (Finset.sum_eq_sum_iff_of_le fun x hx ↦
    EReal.coe_le_coe_iff.mp (hcoe x hx ▸ hle x hx)).mp hs a ha
private theorem exists_col_pos_of_isLeftStochastic [Fintype r] {Γ : Matrix r n ℝ}
    (hΓ : IsLeftStochastic Γ) (j : n) : ∃ k, 0 < Γ k j := by
  by_contra! hall; linarith [hΓ.col_sum j,
    Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ le_antisymm (hall k) (hΓ.nonneg k j)]
private theorem mul_hardAffiliation_apply [Fintype r] (lam : Matrix m r ℝ) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (i : m) (j : n) : (lam * Γ) i j = lam i (hΓ.assignment j) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (hΓ.assignment j)] <;>
    simp (config := { contextual := true }) [hΓ.apply_eq_ite_assignment]

/-- Positivity of $\Lambda_{ij}$ on the support of $N$. -/
def HasLogSupport (N : Matrix m n ℝ) (Λ : Matrix m n ℝ) : Prop := ∀ i j, N i j ≠ 0 → 0 < Λ i j
@[simp, grind =] theorem hasLogSupport_iff {N Λ : Matrix m n ℝ} :
    HasLogSupport N Λ ↔ ∀ i j, N i j ≠ 0 → 0 < Λ i j := Iff.rfl
/-- Positivity of $\lambda_{ik}$ whenever $N_{ij} \Gamma_{kj} \ne 0$. -/
def HasDBMRSupport (N : Matrix m n ℝ) (lam : Matrix m r ℝ) (Γ : Matrix r n ℝ) : Prop :=
  ∀ i j k, N i j * Γ k j ≠ 0 → 0 < lam i k
@[simp, grind =] theorem hasDBMRSupport_iff {N : Matrix m n ℝ} {lam : Matrix m r ℝ}
    {Γ : Matrix r n ℝ} : HasDBMRSupport N lam Γ ↔ ∀ i j k, N i j * Γ k j ≠ 0 → 0 < lam i k :=
  Iff.rfl
theorem HasDBMRSupport.hasLogSupport [Fintype r] {N : Matrix m n ℝ} (hN : ∀ i j, 0 ≤ N i j)
    {lam : Matrix m r ℝ} (hlam : ∀ i k, 0 ≤ lam i k) {Γ : Matrix r n ℝ} (hΓ : IsLeftStochastic Γ)
    (hsupp : HasDBMRSupport N lam Γ) : HasLogSupport N (lam * Γ) := fun i j hNij ↦ by
  obtain ⟨k₀, hk₀⟩ := exists_col_pos_of_isLeftStochastic hΓ j; rw [Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos (hsupp i j k₀ (mul_pos ((hN i j).lt_of_ne' hNij) hk₀).ne') hk₀)
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hlam i k) (hΓ.nonneg k j)) (Finset.mem_univ k₀))

section MN
variable [Fintype m] [Fintype n]
/-- Extended-real transition log-likelihood $\sum_{i, j} N_{ij} \log \Lambda_{ij}$. -/
noncomputable def restrictedLogLikelihoodEReal (N Λ : Matrix m n ℝ) : EReal :=
  ∑ i, ∑ j, mulLogEReal (N i j) (Λ i j)
theorem restrictedLogLikelihoodEReal_def (N Λ : Matrix m n ℝ) : restrictedLogLikelihoodEReal N Λ =
    ∑ i, ∑ j, mulLogEReal (N i j) (Λ i j) := by unfold restrictedLogLikelihoodEReal; rfl
/-- Real-valued transition log-likelihood
$\sum_{i, j : N_{ij} \ne 0} N_{ij} \log \Lambda_{ij}$. -/
noncomputable def restrictedLogLikelihoodReal (N Λ : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, if N i j = 0 then 0 else N i j * Real.log (Λ i j)
theorem restrictedLogLikelihoodReal_def (N Λ : Matrix m n ℝ) : restrictedLogLikelihoodReal N Λ =
    ∑ i, ∑ j, if N i j = 0 then 0 else N i j * Real.log (Λ i j) := by
  unfold restrictedLogLikelihoodReal; rfl
theorem restrictedLogLikelihoodEReal_eq_coe_of_hasLogSupport {N Λ : Matrix m n ℝ}
    (h : HasLogSupport N Λ) :
    restrictedLogLikelihoodEReal N Λ = (restrictedLogLikelihoodReal N Λ : EReal) := by
  rw [restrictedLogLikelihoodEReal_def, restrictedLogLikelihoodReal_def, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ sum_mulLogEReal_eq_coe _ _ _ fun j _ ↦ h i j
theorem restrictedLogLikelihoodEReal_eq_bot_of_not_hasLogSupport {N Λ : Matrix m n ℝ}
    (hN : ∀ i j, 0 ≤ N i j) (h : ¬HasLogSupport N Λ) : restrictedLogLikelihoodEReal N Λ = ⊥ := by
  rw [hasLogSupport_iff] at h; push Not at h; obtain ⟨i, j, hNij, hΛij⟩ := h
  rw [restrictedLogLikelihoodEReal_def, ereal_sum_eq_bot_iff]
  exact ⟨i, Finset.mem_univ i, sum_mulLogEReal_eq_bot (fun j' _ ↦ hN i j')
    fun hall ↦ not_lt_of_ge hΛij (hall j (Finset.mem_univ j) hNij)⟩
theorem hasLogSupport_empTransitionMatrix {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) :
    HasLogSupport N (empTransitionMatrix N) := fun i j hNij ↦
  empTransitionMatrix_apply N i j ▸ div_pos ((hN.nonneg i j).lt_of_ne' hNij) (hN.colCount_pos j)
theorem hasDBMRSupport_empTransitionMatrix_one [DecidableEq n] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) : HasDBMRSupport N (empTransitionMatrix N) (1 : Matrix n n ℝ) := by
  intro i j k hne; by_cases hkj : k = j
  · subst hkj; simp only [Matrix.one_apply_eq, mul_one] at hne
    exact hasLogSupport_empTransitionMatrix hN i k hne
  · simp [hkj] at hne
end MN

section MNR
variable [Fintype m] [Fintype n] [Fintype r]
/-- Extended-real factored log-likelihood $\ell(\lambda, \Gamma)$. -/
noncomputable def logLikelihoodEReal (N : Matrix m n ℝ) (lam : Matrix m r ℝ)
    (Γ : Matrix r n ℝ) : EReal := restrictedLogLikelihoodEReal N (lam * Γ)
theorem logLikelihoodEReal_def (N : Matrix m n ℝ) (lam : Matrix m r ℝ) (Γ : Matrix r n ℝ) :
    logLikelihoodEReal N lam Γ = restrictedLogLikelihoodEReal N (lam * Γ) := by
  unfold logLikelihoodEReal; rfl
/-- Real-valued factored log-likelihood $\ell(\lambda, \Gamma)$. -/
noncomputable def logLikelihoodReal (N : Matrix m n ℝ) (lam : Matrix m r ℝ)
    (Γ : Matrix r n ℝ) : ℝ := restrictedLogLikelihoodReal N (lam * Γ)
theorem logLikelihoodReal_def (N : Matrix m n ℝ) (lam : Matrix m r ℝ) (Γ : Matrix r n ℝ) :
    logLikelihoodReal N lam Γ = restrictedLogLikelihoodReal N (lam * Γ) := by
  unfold logLikelihoodReal; rfl
/-- Extended-real relaxed DBMR objective $\hat{\ell}(\lambda, \Gamma)$. -/
noncomputable def dbmrObjectiveEReal (N : Matrix m n ℝ) (lam : Matrix m r ℝ)
    (Γ : Matrix r n ℝ) : EReal := ∑ i, ∑ j, ∑ k, mulLogEReal (N i j * Γ k j) (lam i k)
theorem dbmrObjectiveEReal_def (N : Matrix m n ℝ) (lam : Matrix m r ℝ) (Γ : Matrix r n ℝ) :
    dbmrObjectiveEReal N lam Γ = ∑ i, ∑ j, ∑ k, mulLogEReal (N i j * Γ k j) (lam i k) := by
  unfold dbmrObjectiveEReal; rfl
/-- Real-valued relaxed DBMR objective $\hat{\ell}(\lambda, \Gamma)$. -/
noncomputable def dbmrObjectiveReal (N : Matrix m n ℝ) (lam : Matrix m r ℝ)
    (Γ : Matrix r n ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, if N i j * Γ k j = 0 then 0 else N i j * Γ k j * Real.log (lam i k)
theorem dbmrObjectiveReal_def (N : Matrix m n ℝ) (lam : Matrix m r ℝ) (Γ : Matrix r n ℝ) :
    dbmrObjectiveReal N lam Γ =
      ∑ i, ∑ j, ∑ k, if N i j * Γ k j = 0 then 0 else N i j * Γ k j * Real.log (lam i k) := by
  unfold dbmrObjectiveReal; rfl
theorem dbmrObjectiveEReal_eq_coe_of_hasDBMRSupport {N : Matrix m n ℝ} {lam : Matrix m r ℝ}
    {Γ : Matrix r n ℝ} (h : HasDBMRSupport N lam Γ) :
    dbmrObjectiveEReal N lam Γ = (dbmrObjectiveReal N lam Γ : EReal) := by
  rw [dbmrObjectiveEReal_def, dbmrObjectiveReal_def, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ sum_mulLogEReal_eq_coe _ _ _ fun k _ ↦ h i j k
theorem dbmrObjectiveEReal_eq_bot_of_not_hasDBMRSupport {N : Matrix m n ℝ} (hN : ∀ i j, 0 ≤ N i j)
    {lam : Matrix m r ℝ} {Γ : Matrix r n ℝ} (hΓ : ∀ k j, 0 ≤ Γ k j)
    (h : ¬HasDBMRSupport N lam Γ) : dbmrObjectiveEReal N lam Γ = ⊥ := by
  rw [hasDBMRSupport_iff] at h; push Not at h; obtain ⟨i, j, k, hne, hle⟩ := h
  rw [dbmrObjectiveEReal_def, ereal_sum_eq_bot_iff]
  exact ⟨i, Finset.mem_univ i, (ereal_sum_eq_bot_iff _ _).mpr ⟨j, Finset.mem_univ j,
    sum_mulLogEReal_eq_bot (fun k' _ ↦ mul_nonneg (hN i j) (hΓ k' j))
      fun hall ↦ not_lt_of_ge hle (hall k (Finset.mem_univ k) hne)⟩⟩
theorem dbmrObjectiveEReal_le_logLikelihoodEReal {N : Matrix m n ℝ} (hN : ∀ i j, 0 ≤ N i j)
    {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam) {Γ : Matrix r n ℝ}
    (hΓ : IsLeftStochastic Γ) : dbmrObjectiveEReal N lam Γ ≤ logLikelihoodEReal N lam Γ := by
  classical
  rw [dbmrObjectiveEReal_def, logLikelihoodEReal_def, restrictedLogLikelihoodEReal_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rcases eq_or_lt_of_le (hN i j) with hN0 | hNpos
  · simp [← hN0]
  · by_cases hbad : ∃ k, 0 < Γ k j ∧ lam i k ≤ 0
    · obtain ⟨k₀, hk₀, hlk₀⟩ := hbad
      rw [(ereal_sum_eq_bot_iff _ _).mpr ⟨k₀, Finset.mem_univ k₀,
        mulLogEReal_of_pos_of_nonpos (mul_pos hNpos hk₀) hlk₀⟩]; exact bot_le
    · push Not at hbad; let p : r → ℝ := fun k ↦ if Γ k j = 0 then 1 else lam i k
      have hp_pos : ∀ k, 0 < p k := fun k ↦ by
        by_cases h0 : Γ k j = 0
        · simp [p, h0]
        · simp [p, h0, hbad k ((hΓ.nonneg k j).lt_of_ne' h0)]
      obtain ⟨k₁, hk₁⟩ := exists_col_pos_of_isLeftStochastic hΓ j
      have hprod_pos : 0 < (lam * Γ) i j := (Matrix.mul_apply (M := lam) (N := Γ)).symm ▸
        lt_of_lt_of_le (mul_pos (hbad k₁ hk₁) hk₁) (Finset.single_le_sum
          (fun k _ ↦ mul_nonneg (hlam.nonneg i k) (hΓ.nonneg k j)) (Finset.mem_univ k₁))
      have hlhs : ∑ k, mulLogEReal (N i j * Γ k j) (lam i k) =
          ((N i j * ∑ k, Γ k j * Real.log (p k) : ℝ) : EReal) := by
        rw [Finset.mul_sum, EReal.coe_finsetSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases eq_or_lt_of_le (hΓ.nonneg k j) with h0 | hk
        · simp [← h0, p]
        · simp [p, hk.ne', mulLogEReal_of_pos_right _ (hbad k hk), mul_assoc]
      have hmul : (lam * Γ) i j = ∑ k, Γ k j * p k := Matrix.mul_apply.trans
        (Finset.sum_congr rfl fun k _ ↦ by dsimp [p]; split_ifs with h0 <;> simp [h0, mul_comm])
      rw [hlhs, hmul, mulLogEReal_of_pos_right _ (hmul ▸ hprod_pos), EReal.coe_le_coe_iff]
      simpa only [smul_eq_mul] using mul_le_mul_of_nonneg_left
        (strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
          (fun k _ ↦ hΓ.nonneg k j) (hΓ.col_sum j) (fun k _ ↦ hp_pos k)) hNpos.le
theorem dbmrObjectiveReal_le_logLikelihoodReal {N : Matrix m n ℝ} (hN : ∀ i j, 0 ≤ N i j)
    {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam) {Γ : Matrix r n ℝ}
    (hΓ : IsLeftStochastic Γ) (hsupp : HasDBMRSupport N lam Γ) :
    dbmrObjectiveReal N lam Γ ≤ logLikelihoodReal N lam Γ := by
  have hle := dbmrObjectiveEReal_le_logLikelihoodEReal hN hlam hΓ
  rwa [dbmrObjectiveEReal_eq_coe_of_hasDBMRSupport hsupp, logLikelihoodEReal_def,
    restrictedLogLikelihoodEReal_eq_coe_of_hasLogSupport
      (hsupp.hasLogSupport hN hlam.nonneg hΓ), ← logLikelihoodReal_def,
    EReal.coe_le_coe_iff] at hle
end MNR

theorem dbmrObjectiveReal_empTransitionMatrix_one [Fintype m] [Fintype n] [DecidableEq n]
    (N : Matrix m n ℝ) : dbmrObjectiveReal N (empTransitionMatrix N) (1 : Matrix n n ℝ) =
      restrictedLogLikelihoodReal N (empTransitionMatrix N) := by
  rw [dbmrObjectiveReal_def, restrictedLogLikelihoodReal_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_eq_single j] <;> simp (config := { contextual := true })

/-! ### 3. Closed-form partial maximizers and alternating maximization -/

private theorem sum_mulLogEReal_le_and_eq_iff {α : Type*} [Fintype α] {w v : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hD : 0 < ∑ a, w a) (hv : IsProbDist v) :
    let u : α → ℝ := fun a ↦ w a / ∑ b, w b
    (∑ a, mulLogEReal (w a) (v a) ≤
        ((∑ a, if w a = 0 then 0 else w a * Real.log (u a) : ℝ) : EReal)) ∧
      (∑ a, mulLogEReal (w a) (v a) =
        ((∑ a, if w a = 0 then 0 else w a * Real.log (u a) : ℝ) : EReal) ↔ v = u) := by
  intro u; set D := ∑ b, w b; have hD_ne : D ≠ 0 := hD.ne'
  by_cases hsupp : ∀ a ∈ (Finset.univ : Finset α), w a ≠ 0 → 0 < v a
  · let g : α → ℝ := fun a ↦ (if w a = 0 then 0 else w a * Real.log (u a)) -
      (if w a = 0 then 0 else w a * Real.log (v a)) + D * v a - w a
    have hg_kl : ∀ a, w a ≠ 0 → g a = D * v a * klFun (u a / v a) := fun a hwa ↦ by
      have hva := (hsupp a (Finset.mem_univ a) hwa).ne'
      have hu_ne : u a ≠ 0 := div_ne_zero hwa hD_ne
      have hdu : D * v a * (u a / v a) = w a := by
        change D * v a * (w a / D / v a) = w a; field_simp
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwa,
        ite_eq_right_iff.mpr fun h ↦ absurd h hwa, klFun_apply]
      calc
        w a * Real.log (u a) - w a * Real.log (v a) + D * v a - w a =
            w a * (Real.log (u a) - Real.log (v a)) + D * v a - w a := by ring
        _ = w a * Real.log (u a / v a) + D * v a - w a := by rw [Real.log_div hu_ne hva]
        _ = (D * v a * (u a / v a)) * Real.log (u a / v a) + D * v a -
              (D * v a * (u a / v a)) := by rw [hdu]
        _ = D * v a * (u a / v a * Real.log (u a / v a) + 1 - u a / v a) := by ring
    have hg_nn : ∀ a, 0 ≤ g a := fun a ↦ by
      by_cases hwa : w a = 0
      · simp [g, hwa, mul_nonneg hD.le (hv.nonneg a)]
      · exact hg_kl a hwa ▸ mul_nonneg (mul_nonneg hD.le (hsupp a (Finset.mem_univ a) hwa).le)
          (klFun_nonneg (div_nonneg (div_nonneg (hw a) hD.le)
            (hsupp a (Finset.mem_univ a) hwa).le))
    have hg_sum : ∑ a, g a = (∑ a, if w a = 0 then 0 else w a * Real.log (u a)) -
        ∑ a, if w a = 0 then 0 else w a * Real.log (v a) := by
      simp_rw [g, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, hv.sum_eq_one, mul_one]; dsimp [D]; ring
    rw [sum_mulLogEReal_eq_coe _ _ _ hsupp, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    refine ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ hg_nn a],
      ⟨fun heq ↦ funext fun a ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hg_nn x).mp (by linarith) a
      (Finset.mem_univ a)
    by_cases hwa : w a = 0
    · simp [g, hwa, hD_ne] at ha; simp [u, hwa, ha]
    · have hva := hsupp a (Finset.mem_univ a) hwa; rw [hg_kl a hwa, mul_eq_zero, mul_eq_zero] at ha
      exact ((klFun_eq_zero_iff (div_nonneg (div_nonneg (hw a) hD.le) hva.le)).mp
        (ha.resolve_left (not_or.mpr ⟨hD_ne, hva.ne'⟩)) |> (div_eq_one_iff_eq hva.ne').mp).symm
  · rw [sum_mulLogEReal_eq_bot (fun a _ ↦ hw a) hsupp]
    exact ⟨bot_le, ⟨fun h ↦ absurd h (EReal.bot_ne_coe _),
      fun h ↦ absurd (fun a _ hwa ↦ h ▸ div_pos ((hw a).lt_of_ne' hwa) hD) hsupp⟩⟩
private theorem matrix_sum_mulLogEReal_le_and_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    {W V U : Matrix α β ℝ} (hW : ∀ a b, 0 ≤ W a b) (hD : ∀ b, 0 < ∑ a, W a b)
    (hV : IsLeftStochastic V) (hU : ∀ a b, U a b = W a b / ∑ a', W a' b) :
    (∑ b, ∑ a, mulLogEReal (W a b) (V a b) ≤ ∑ b, ∑ a, mulLogEReal (W a b) (U a b)) ∧
      (∑ b, ∑ a, mulLogEReal (W a b) (V a b) = ∑ b, ∑ a, mulLogEReal (W a b) (U a b) ↔
        V = U) := by
  let r : β → ℝ := fun b ↦ ∑ a, if W a b = 0 then 0 else W a b * Real.log (U a b)
  have hr : ∀ b, ∑ a, mulLogEReal (W a b) (U a b) = (r b : EReal) := fun b ↦
    sum_mulLogEReal_eq_coe _ _ _ fun a _ h0 ↦ hU a b ▸ div_pos ((hW a b).lt_of_ne' h0) (hD b)
  have hcol : ∀ b, (∑ a, mulLogEReal (W a b) (V a b) ≤ (r b : EReal)) ∧
      (∑ a, mulLogEReal (W a b) (V a b) = (r b : EReal) ↔ ∀ a, V a b = U a b) := fun b ↦ by
    have hr_eq : (∑ a, if W a b = 0 then 0 else W a b * Real.log (W a b / ∑ b_1, W b_1 b)) =
        r b := Finset.sum_congr rfl fun a _ ↦ by rw [hU a b]
    simpa only [hr_eq, show (fun a ↦ W a b / ∑ a', W a' b) = fun a ↦ U a b from
      funext fun a ↦ (hU a b).symm, funext_iff] using
      sum_mulLogEReal_le_and_eq_iff (fun a ↦ hW a b) (hD b) (hV.col_isProbDist b)
  simp_rw [hr]; refine ⟨Finset.sum_le_sum fun b _ ↦ (hcol b).1, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
  · have hall := (ereal_sum_eq_coe_sum_iff fun b _ ↦ (hcol b).1).mp heq
    ext a b; exact ((hcol b).2.mp (hall b (Finset.mem_univ b))) a
  · subst h; exact Finset.sum_congr rfl fun b _ ↦ hr b

section EmpMax
variable [Fintype m] [Fintype n]
private theorem restrictedLogLikelihoodEReal_emp_le_and_eq_iff {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {Λ : Matrix m n ℝ} (hΛ : IsLeftStochastic Λ) :
    (restrictedLogLikelihoodEReal N Λ ≤ restrictedLogLikelihoodEReal N (empTransitionMatrix N)) ∧
      (restrictedLogLikelihoodEReal N Λ = restrictedLogLikelihoodEReal N (empTransitionMatrix N) ↔
        Λ = empTransitionMatrix N) := by
  rw [restrictedLogLikelihoodEReal_def, restrictedLogLikelihoodEReal_def, Finset.sum_comm,
    Finset.sum_comm (f := fun i j ↦ mulLogEReal (N i j) (empTransitionMatrix N i j))]
  exact matrix_sum_mulLogEReal_le_and_eq_iff hN.nonneg
    (fun j ↦ colCount_def N j ▸ hN.colCount_pos j)
    hΛ fun i j ↦ by rw [empTransitionMatrix_apply, colCount_def]
theorem restrictedLogLikelihoodEReal_le_empTransitionMatrix {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {Λ : Matrix m n ℝ} (hΛ : IsLeftStochastic Λ) :
    restrictedLogLikelihoodEReal N Λ ≤ restrictedLogLikelihoodEReal N (empTransitionMatrix N) :=
  (restrictedLogLikelihoodEReal_emp_le_and_eq_iff hN hΛ).1
theorem restrictedLogLikelihoodEReal_eq_empTransitionMatrix_iff {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {Λ : Matrix m n ℝ} (hΛ : IsLeftStochastic Λ) :
    restrictedLogLikelihoodEReal N Λ =
      restrictedLogLikelihoodEReal N (empTransitionMatrix N) ↔ Λ = empTransitionMatrix N :=
  (restrictedLogLikelihoodEReal_emp_le_and_eq_iff hN hΛ).2
theorem logLikelihoodEReal_le_empTransitionMatrix [Fintype r] [DecidableEq n] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam)
    {Γ : Matrix r n ℝ} (hΓ : IsLeftStochastic Γ) :
    logLikelihoodEReal N lam Γ ≤
      logLikelihoodEReal N (empTransitionMatrix N) (1 : Matrix n n ℝ) := by
  rw [logLikelihoodEReal_def, logLikelihoodEReal_def, Matrix.mul_one]
  exact restrictedLogLikelihoodEReal_le_empTransitionMatrix hN (hlam.mul hΓ)
end EmpMax

section LambdaMax
variable [Fintype m] [Fintype n]
private theorem dbmrColDenom_eq_sum_colCount (N : Matrix m n ℝ) (Γ : Matrix r n ℝ) (k : r) :
    (∑ i', ∑ j', Γ k j' * N i' j') = ∑ j', Γ k j' * colCount N j' :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, colCount_def])
private theorem dbmrColDenom_pos {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ}
    (hΓ_nn : ∀ k j, 0 ≤ Γ k j) {k : r} (hk : ∃ j, 0 < Γ k j) :
    0 < ∑ i', ∑ j', Γ k j' * N i' j' := by
  obtain ⟨j₀, hj₀⟩ := hk; rw [dbmrColDenom_eq_sum_colCount]
  exact lt_of_lt_of_le (mul_pos hj₀ (hN.colCount_pos j₀)) (Finset.single_le_sum
    (fun j' _ ↦ mul_nonneg (hΓ_nn k j') (hN.colCount_pos j').le) (Finset.mem_univ j₀))
private theorem row_eq_zero_of_dbmrColDenom_eq_zero {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) {k : r}
    (h0 : (∑ i', ∑ j', Γ k j' * N i' j') = 0) (j : n) : Γ k j = 0 := by
  rw [dbmrColDenom_eq_sum_colCount] at h0
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
    mul_nonneg (hΓ_nn k j') (hN.colCount_pos j').le).mp h0 j
    (Finset.mem_univ j))).resolve_right (hN.colCount_pos j).ne'
theorem isLeftStochastic_dbmrLambda {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) (hΓ_row : ∀ k, ∃ j, 0 < Γ k j) :
    IsLeftStochastic (dbmrLambda N Γ) := by
  rw [isLeftStochastic_iff]; refine ⟨fun i k ↦ ?_, fun k ↦ ?_⟩
  · rw [dbmrLambda_apply]; exact div_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΓ_nn k j) (hN.nonneg i j))
      (dbmrColDenom_pos hN hΓ_nn (hΓ_row k)).le
  · simp only [dbmrLambda_apply, ← Finset.sum_div]
    exact div_self (dbmrColDenom_pos hN hΓ_nn (hΓ_row k)).ne'
theorem hasDBMRSupport_dbmrLambda {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) (hΓ_row : ∀ k, ∃ j, 0 < Γ k j) :
    HasDBMRSupport N (dbmrLambda N Γ) Γ := fun i j k hne ↦ by
  have hpos : 0 < Γ k j * N i j := by
    rw [mul_comm]; exact (mul_nonneg (hN.nonneg i j) (hΓ_nn k j)).lt_of_ne' hne
  rw [dbmrLambda_apply]; exact div_pos (lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun j' _ ↦ mul_nonneg (hΓ_nn k j') (hN.nonneg i j')) (Finset.mem_univ j)))
    (dbmrColDenom_pos hN hΓ_nn (hΓ_row k))
/-- Zero-column-safe left-stochastic completion of `dbmrLambda`. -/
noncomputable def dbmrLambdaStoch (N : Matrix m n ℝ) (Γ : Matrix r n ℝ) : Matrix m r ℝ :=
  Matrix.of fun i k ↦
    if ∑ i', ∑ j', Γ k j' * N i' j' = 0 then empOutputDist N i else dbmrLambda N Γ i k
theorem dbmrLambdaStoch_def (N : Matrix m n ℝ) (Γ : Matrix r n ℝ) : dbmrLambdaStoch N Γ =
    Matrix.of fun i k ↦ if ∑ i', ∑ j', Γ k j' * N i' j' = 0 then empOutputDist N i
      else dbmrLambda N Γ i k := by unfold dbmrLambdaStoch; rfl
@[simp, grind =] theorem dbmrLambdaStoch_apply (N : Matrix m n ℝ) (Γ : Matrix r n ℝ) (i : m)
    (k : r) : dbmrLambdaStoch N Γ i k = if ∑ i', ∑ j', Γ k j' * N i' j' = 0 then empOutputDist N i
      else dbmrLambda N Γ i k := by unfold dbmrLambdaStoch; rfl
theorem isLeftStochastic_dbmrLambdaStoch [Nonempty m] {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) : IsLeftStochastic (dbmrLambdaStoch N Γ) := by
  have hq := hN.isPosProbDist_empOutputDist; rw [isLeftStochastic_iff]
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_⟩
  · rw [dbmrLambdaStoch_apply]; split_ifs with h0
    · exact hq.nonneg i
    · rw [dbmrLambda_apply]; exact div_nonneg
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΓ_nn k j) (hN.nonneg i j))
        (Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
          mul_nonneg (hΓ_nn k j') (hN.nonneg i' j'))
  · simp only [dbmrLambdaStoch_apply]; by_cases h0 : ∑ i', ∑ j', Γ k j' * N i' j' = 0
    · simp only [h0, ↓reduceIte]; exact hq.sum_eq_one
    · simp only [h0, ↓reduceIte, dbmrLambda_apply, ← Finset.sum_div]; exact div_self h0
theorem dbmrLambdaStoch_eq_dbmrLambda {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) (hΓ_row : ∀ k, ∃ j, 0 < Γ k j) :
    dbmrLambdaStoch N Γ = dbmrLambda N Γ := by
  ext i k; rw [dbmrLambdaStoch_apply,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (dbmrColDenom_pos hN hΓ_nn (hΓ_row k)).ne']
end LambdaMax

section LambdaMaxR
variable [Fintype m] [Fintype n] [Fintype r]
private theorem dbmrObjectiveEReal_eq_sum_col {N : Matrix m n ℝ} (hN : ∀ i j, 0 ≤ N i j)
    (L : Matrix m r ℝ) {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) :
    dbmrObjectiveEReal N L Γ = ∑ k, ∑ i, mulLogEReal (∑ j, Γ k j * N i j) (L i k) := by
  rw [dbmrObjectiveEReal_def, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΓ_nn k j) (hN i j)) with h0 | hp
  · have hall : ∀ j, N i j * Γ k j = 0 := fun j ↦ by linarith [(Finset.sum_eq_zero_iff_of_nonneg
      fun j' _ ↦ mul_nonneg (hΓ_nn k j') (hN i j')).mp h0.symm j (Finset.mem_univ j)]
    simp [← h0, hall]
  · by_cases hx : L i k ≤ 0
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
      rw [mulLogEReal_of_pos_of_nonpos hp hx, (ereal_sum_eq_bot_iff _ _).mpr ⟨j₀,
        Finset.mem_univ j₀, mulLogEReal_of_pos_of_nonpos
          ((mul_nonneg (hN i j₀) (hΓ_nn k j₀)).lt_of_ne' (by rwa [mul_comm])) hx⟩]
    · simp_rw [mulLogEReal_of_pos_right _ (not_le.mp hx), ← EReal.coe_finsetSum,
        EReal.coe_eq_coe_iff, Finset.sum_mul, mul_comm (N i _) (Γ k _)]
theorem dbmrLambdaStoch_mul_eq_dbmrLambda_mul {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) :
    dbmrLambdaStoch N Γ * Γ = dbmrLambda N Γ * Γ := by
  ext i j; simp only [Matrix.mul_apply, dbmrLambdaStoch_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    split_ifs with h0 <;> simp [h0, row_eq_zero_of_dbmrColDenom_eq_zero hN hΓ_nn]
theorem dbmrLambdaStoch_mul_eq_dbmrLambda_mul_of_isHardAffiliation {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    dbmrLambdaStoch N Γ * Γ = dbmrLambda N Γ * Γ :=
  dbmrLambdaStoch_mul_eq_dbmrLambda_mul hN hΓ.isLeftStochastic.nonneg
theorem dbmrObjectiveEReal_le_dbmrLambdaStoch {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam) {Γ : Matrix r n ℝ}
    (hΓ_nn : ∀ k j, 0 ≤ Γ k j) :
    dbmrObjectiveEReal N lam Γ ≤ dbmrObjectiveEReal N (dbmrLambdaStoch N Γ) Γ := by
  rw [dbmrObjectiveEReal_eq_sum_col hN.nonneg lam hΓ_nn,
    dbmrObjectiveEReal_eq_sum_col hN.nonneg (dbmrLambdaStoch N Γ) hΓ_nn]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases h0 : ∑ i', ∑ j', Γ k j' * N i' j' = 0
  · simp [row_eq_zero_of_dbmrColDenom_eq_zero hN hΓ_nn h0]
  · have hw : ∀ i, 0 ≤ ∑ j, Γ k j * N i j := fun i ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΓ_nn k j) (hN.nonneg i j)
    have hpos : 0 < ∑ i', ∑ j', Γ k j' * N i' j' :=
      (Finset.sum_nonneg fun i' _ ↦ hw i').lt_of_ne' h0
    simp_rw [show ∀ i, dbmrLambdaStoch N Γ i k = dbmrLambda N Γ i k from fun i ↦ by
      rw [dbmrLambdaStoch_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0]]
    refine ((sum_mulLogEReal_le_and_eq_iff hw hpos (hlam.col_isProbDist k)).1).trans_eq ?_
    simp_rw [dbmrLambda_apply]; exact (sum_mulLogEReal_eq_coe Finset.univ
      (fun i ↦ ∑ j, Γ k j * N i j) (fun i ↦ (∑ j, Γ k j * N i j) / ∑ i', ∑ j', Γ k j' * N i' j')
      fun i _ hi ↦ div_pos ((hw i).lt_of_ne' hi) hpos).symm
theorem dbmrObjectiveEReal_le_dbmrLambda {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam) {Γ : Matrix r n ℝ}
    (hΓ_nn : ∀ k j, 0 ≤ Γ k j) (hΓ_row : ∀ k, ∃ j, 0 < Γ k j) :
    dbmrObjectiveEReal N lam Γ ≤ dbmrObjectiveEReal N (dbmrLambda N Γ) Γ :=
  dbmrLambdaStoch_eq_dbmrLambda hN hΓ_nn hΓ_row ▸
    dbmrObjectiveEReal_le_dbmrLambdaStoch hN hlam hΓ_nn
theorem dbmrObjectiveEReal_eq_dbmrLambda_iff {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam) {Γ : Matrix r n ℝ}
    (hΓ_nn : ∀ k j, 0 ≤ Γ k j) (hΓ_row : ∀ k, ∃ j, 0 < Γ k j) :
    dbmrObjectiveEReal N lam Γ = dbmrObjectiveEReal N (dbmrLambda N Γ) Γ ↔
      lam = dbmrLambda N Γ := by
  rw [dbmrObjectiveEReal_eq_sum_col hN.nonneg lam hΓ_nn,
    dbmrObjectiveEReal_eq_sum_col hN.nonneg (dbmrLambda N Γ) hΓ_nn]
  exact (matrix_sum_mulLogEReal_le_and_eq_iff (W := Matrix.of fun i k ↦ ∑ j, Γ k j * N i j)
    (fun i k ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΓ_nn k j) (hN.nonneg i j))
    (fun k ↦ dbmrColDenom_pos hN hΓ_nn (hΓ_row k)) hlam fun i k ↦ dbmrLambda_apply N Γ i k).2
end LambdaMaxR

/-- Columnwise latent assignment choosing $k \in r$ maximizing
$\sum_i N_{ij} \log \lambda_{ik}$. -/
noncomputable def dbmrUpdateAssignment [Fintype m] [Fintype r] [Nonempty r] (N : Matrix m n ℝ)
    (lam : Matrix m r ℝ) : n → r := fun j ↦ (Finset.exists_max_image Finset.univ
  (fun k ↦ ∑ i, mulLogEReal (N i j) (lam i k)) Finset.univ_nonempty).choose
theorem dbmrUpdateAssignment_def [Fintype m] [Fintype r] [Nonempty r] (N : Matrix m n ℝ)
    (lam : Matrix m r ℝ) : dbmrUpdateAssignment N lam = fun j ↦
      (Finset.exists_max_image Finset.univ (fun k ↦ ∑ i, mulLogEReal (N i j) (lam i k))
        Finset.univ_nonempty).choose := by unfold dbmrUpdateAssignment; rfl
/-- Closed-form binary affiliation update $\Gamma_{kj} = \delta_{k, \gamma^*(j)}$. -/
noncomputable def dbmrUpdateGamma [Fintype m] [Fintype r] [DecidableEq r] [Nonempty r]
    (N : Matrix m n ℝ) (lam : Matrix m r ℝ) : Matrix r n ℝ :=
  affiliationOfAssignment (dbmrUpdateAssignment N lam)
theorem dbmrUpdateGamma_def [Fintype m] [Fintype r] [DecidableEq r] [Nonempty r]
    (N : Matrix m n ℝ) (lam : Matrix m r ℝ) :
    dbmrUpdateGamma N lam = affiliationOfAssignment (dbmrUpdateAssignment N lam) := by
  unfold dbmrUpdateGamma; rfl
theorem isHardAffiliation_dbmrUpdateGamma [Fintype m] [Fintype r] [DecidableEq r] [Nonempty r]
    (N : Matrix m n ℝ) (lam : Matrix m r ℝ) : IsHardAffiliation (dbmrUpdateGamma N lam) :=
  isHardAffiliation_affiliationOfAssignment (dbmrUpdateAssignment N lam)

section Iterates
variable [Fintype m] [Fintype n] [Fintype r] [DecidableEq r] [Nonempty r]
theorem dbmrObjectiveEReal_le_dbmrUpdateGamma {N : Matrix m n ℝ} (hN : ∀ i j, 0 ≤ N i j)
    (lam : Matrix m r ℝ) {Γ : Matrix r n ℝ} (hΓ : IsLeftStochastic Γ) :
    dbmrObjectiveEReal N lam Γ ≤ dbmrObjectiveEReal N lam (dbmrUpdateGamma N lam) := by
  have hswap : ∀ G : Matrix r n ℝ, dbmrObjectiveEReal N lam G =
      ∑ j, ∑ k, ∑ i, mulLogEReal (N i j * G k j) (lam i k) := fun G ↦
    dbmrObjectiveEReal_def N lam G ▸ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  rw [hswap Γ, hswap (dbmrUpdateGamma N lam)]; refine Finset.sum_le_sum fun j _ ↦ ?_
  let k_star := dbmrUpdateAssignment N lam j
  let M : EReal := ∑ i, mulLogEReal (N i j) (lam i k_star)
  have hk_max : ∀ k, (∑ i, mulLogEReal (N i j) (lam i k)) ≤ M := fun k ↦
    (Finset.exists_max_image Finset.univ (fun l ↦ ∑ i, mulLogEReal (N i j) (lam i l))
      Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ k)
  rw [show (∑ k, ∑ i, mulLogEReal (N i j * dbmrUpdateGamma N lam k j) (lam i k)) = M by
    rw [Finset.sum_eq_single k_star] <;> simp (config := { contextual := true })
      [dbmrUpdateGamma_def, k_star, M]]
  by_cases hsupp : ∀ k, 0 < Γ k j → ∀ i, N i j ≠ 0 → 0 < lam i k
  · let c : r → ℝ := fun k ↦ ∑ i, if N i j = 0 then 0 else N i j * Real.log (lam i k)
    have hck : ∀ k, 0 < Γ k j → ∑ i, mulLogEReal (N i j) (lam i k) = (c k : EReal) :=
      fun k hk ↦ sum_mulLogEReal_eq_coe _ _ _ fun i _ ↦ hsupp k hk i
    obtain ⟨k₁, hk₁⟩ := exists_col_pos_of_isLeftStochastic hΓ j
    have hM_eq : M = (c k_star : EReal) := sum_mulLogEReal_eq_coe _ _ _ (by
      by_contra hns; exact EReal.coe_ne_bot (c k₁) (le_bot_iff.mp
        (sum_mulLogEReal_eq_bot (fun i _ ↦ hN i j) hns ▸ hck k₁ hk₁ ▸ hk_max k₁)))
    rw [hM_eq, show (c k_star : EReal) = ∑ k, ((Γ k j * c k_star : ℝ) : EReal) by
      rw [← EReal.coe_finsetSum, ← Finset.sum_mul, hΓ.col_sum j, one_mul]]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases eq_or_lt_of_le (hΓ.nonneg k j) with h0 | hk
    · simp [← h0]
    · rw [sum_mulLogEReal_eq_coe _ _ _ fun i _ hne ↦ hsupp k hk i (left_ne_zero_of_mul hne),
        EReal.coe_le_coe_iff, show (∑ a, if N a j * Γ k j = 0 then 0 else N a j * Γ k j *
          Real.log (lam a k)) = Γ k j * c k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hNij : N i j = 0 <;> simp [hNij, hk.ne']; ring]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp (hck k hk ▸ hM_eq ▸ hk_max k))
        hk.le
  · push Not at hsupp; obtain ⟨k₀, hk₀, i₀, hNi₀, hli₀⟩ := hsupp
    rw [(ereal_sum_eq_bot_iff _ _).mpr ⟨k₀, Finset.mem_univ k₀, (ereal_sum_eq_bot_iff _ _).mpr
      ⟨i₀, Finset.mem_univ i₀, mulLogEReal_of_pos_of_nonpos
        (mul_pos ((hN i₀ j).lt_of_ne' hNi₀) hk₀) hli₀⟩⟩]; exact bot_le
/-- Alternating DBMR iterates $(\lambda^{(h)}, \Gamma^{(h)})$ initialized at $\Gamma^{(0)}$. -/
noncomputable def dbmrIterates (N : Matrix m n ℝ) (Γ₀ : Matrix r n ℝ) (h : ℕ) :
    Matrix m r ℝ × Matrix r n ℝ :=
  Nat.rec (dbmrLambdaStoch N Γ₀, Γ₀)
    (fun _ p ↦ (dbmrLambdaStoch N (dbmrUpdateGamma N p.1), dbmrUpdateGamma N p.1)) h
@[simp] theorem dbmrIterates_zero (N : Matrix m n ℝ) (Γ₀ : Matrix r n ℝ) :
    dbmrIterates N Γ₀ 0 = (dbmrLambdaStoch N Γ₀, Γ₀) := by unfold dbmrIterates; rfl
@[simp] theorem dbmrIterates_succ (N : Matrix m n ℝ) (Γ₀ : Matrix r n ℝ) (h : ℕ) :
    dbmrIterates N Γ₀ (h + 1) = (dbmrLambdaStoch N (dbmrUpdateGamma N (dbmrIterates N Γ₀ h).1),
      dbmrUpdateGamma N (dbmrIterates N Γ₀ h).1) := by unfold dbmrIterates; rfl
theorem isLeftStochastic_fst_dbmrIterates [Nonempty m] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {Γ₀ : Matrix r n ℝ} (hΓ₀ : ∀ k j, 0 ≤ Γ₀ k j) (h : ℕ) :
    IsLeftStochastic (dbmrIterates N Γ₀ h).1 := by
  cases h <;> exact isLeftStochastic_dbmrLambdaStoch hN
    (by first | exact hΓ₀ | exact (isHardAffiliation_dbmrUpdateGamma N _).isLeftStochastic.nonneg)
theorem isHardAffiliation_snd_dbmrIterates_succ (N : Matrix m n ℝ) (Γ₀ : Matrix r n ℝ) (h : ℕ) :
    IsHardAffiliation (dbmrIterates N Γ₀ (h + 1)).2 := isHardAffiliation_dbmrUpdateGamma N _
theorem dbmrObjectiveEReal_dbmrIterates_mono [Nonempty m] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {Γ₀ : Matrix r n ℝ} (hΓ₀ : IsLeftStochastic Γ₀) :
    Monotone fun h ↦ dbmrObjectiveEReal N (dbmrIterates N Γ₀ h).1 (dbmrIterates N Γ₀ h).2 :=
  monotone_nat_of_le_succ fun h ↦ (dbmrObjectiveEReal_le_dbmrUpdateGamma hN.nonneg _ (by
    cases h <;> first | exact hΓ₀ |
      exact (isHardAffiliation_dbmrUpdateGamma N _).isLeftStochastic)).trans
    (dbmrObjectiveEReal_le_dbmrLambdaStoch hN (isLeftStochastic_fst_dbmrIterates hN hΓ₀.nonneg h)
      (isHardAffiliation_dbmrUpdateGamma N _).isLeftStochastic.nonneg)
theorem exists_stationary_dbmrIterates [Nonempty m] {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ₀ : Matrix r n ℝ} (hΓ₀ : IsLeftStochastic Γ₀) :
    ∃ h ≤ Fintype.card r ^ Fintype.card n,
      dbmrObjectiveEReal N (dbmrIterates N Γ₀ (h + 1)).1 (dbmrIterates N Γ₀ (h + 1)).2 =
        dbmrObjectiveEReal N (dbmrIterates N Γ₀ h).1 (dbmrIterates N Γ₀ h).2 := by
  classical
  let g : Fin (Fintype.card r ^ Fintype.card n + 1) → (n → r) :=
    fun u ↦ dbmrUpdateAssignment N (dbmrIterates N Γ₀ u).1
  obtain ⟨u₁, u₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  obtain ⟨a, b, hab, hgab⟩ : ∃ a b : Fin (Fintype.card r ^ Fintype.card n + 1),
      (a : ℕ) < (b : ℕ) ∧ g a = g b :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h ↦ ⟨u₁, u₂, h, hgeq⟩)
      fun h ↦ ⟨u₂, u₁, h, hgeq.symm⟩
  have hmono := dbmrObjectiveEReal_dbmrIterates_mono hN hΓ₀
  have hit_eq : dbmrIterates N Γ₀ ((a : ℕ) + 1) = dbmrIterates N Γ₀ ((b : ℕ) + 1) := by
    simp only [dbmrIterates_succ, dbmrUpdateGamma_def]
    exact congrArg (fun γ ↦ (dbmrLambdaStoch N (affiliationOfAssignment γ),
      affiliationOfAssignment γ)) hgab
  exact ⟨(a : ℕ) + 1, by omega, le_antisymm (hit_eq ▸ hmono (by omega)) (hmono (Nat.le_succ _))⟩
end Iterates

/-! ### 4. Orthogonal NMF rescaling and constrained log-likelihood equivalence -/

theorem mul_transpose_self_eq_diagonal_card_clusterFiber [Fintype n] [Fintype r] [DecidableEq r]
    {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    Γ * Γᵀ = Matrix.diagonal fun k ↦ ((clusterFiber hΓ.assignment k).card : ℝ) := by
  ext k₁ k₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [Matrix.transpose_apply, hΓ.apply_eq_ite_assignment]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte, clusterFiber_def, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : hΓ.assignment j = k₁ <;> simp [hj, Ne.symm]
  · simp only [hk, ↓reduceIte]; exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases h1 : k₁ = hΓ.assignment j <;> [simp [h1, show k₂ ≠ hΓ.assignment j from
        fun h2 ↦ hk (h1.trans h2.symm)]; simp [h1]]
theorem orthNMF_factorization_of_surjective [Fintype n] [Fintype r] [DecidableEq r]
    {lam : Matrix m r ℝ} (hlam : ∀ i k, 0 ≤ lam i k) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ)
    (hsurj : Surjective hΓ.assignment) :
    let w : r → ℝ := fun k ↦ ((clusterFiber hΓ.assignment k).card : ℝ)
    (diagInvSqrt w * Γ) * (diagInvSqrt w * Γ)ᵀ = 1 ∧
      (lam * diagSqrt w) * (diagInvSqrt w * Γ) = lam * Γ ∧
      (∀ i k, 0 ≤ (lam * diagSqrt w) i k) ∧ (∀ k j, 0 ≤ (diagInvSqrt w * Γ) k j) := by
  intro w; have hw_pos : ∀ k, 0 < w k := fun k ↦ let ⟨j, hj⟩ := hsurj k
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, mem_clusterFiber_iff.mpr hj⟩)
  refine ⟨by rw [Matrix.transpose_mul, diagInvSqrt_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Γ, mul_transpose_self_eq_diagonal_card_clusterFiber hΓ,
      ← Matrix.mul_assoc, diagInvSqrt_mul_diagonal hw_pos, diagSqrt_mul_diagInvSqrt hw_pos],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagSqrt w), diagSqrt_mul_diagInvSqrt hw_pos,
      Matrix.one_mul],
    fun i k ↦ (Matrix.mul_apply (M := lam) (N := diagSqrt w)).symm ▸ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hlam i l) (by rw [diagSqrt_apply]; split_ifs <;> positivity),
    fun k j ↦ (Matrix.mul_apply (M := diagInvSqrt w) (N := Γ)).symm ▸ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (by rw [diagInvSqrt_apply]; split_ifs <;> positivity)
        (hΓ.isLeftStochastic.nonneg l j)⟩

section ConstrainedMNR
variable [Fintype m] [Fintype n] [Fintype r]
theorem dbmrObjectiveEReal_eq_logLikelihoodEReal_of_isHardAffiliation (N : Matrix m n ℝ)
    (lam : Matrix m r ℝ) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    dbmrObjectiveEReal N lam Γ = logLikelihoodEReal N lam Γ := by
  classical
  rw [dbmrObjectiveEReal_def, logLikelihoodEReal_def, restrictedLogLikelihoodEReal_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_hardAffiliation_apply lam hΓ i j, Finset.sum_eq_single (hΓ.assignment j)] <;>
    simp (config := { contextual := true }) [hΓ.apply_eq_ite_assignment]
theorem dbmrObjectiveReal_eq_logLikelihoodReal_of_isHardAffiliation (N : Matrix m n ℝ)
    (lam : Matrix m r ℝ) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    dbmrObjectiveReal N lam Γ = logLikelihoodReal N lam Γ := by
  classical
  rw [dbmrObjectiveReal_def, logLikelihoodReal_def, restrictedLogLikelihoodReal_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_hardAffiliation_apply lam hΓ i j, Finset.sum_eq_single (hΓ.assignment j)] <;>
    simp (config := { contextual := true }) [hΓ.apply_eq_ite_assignment]
theorem isMaximizer_dbmrObjectiveEReal_of_isMaximizer_dbmrConstraintSet {N : Matrix m n ℝ}
    (hN : ∀ i j, 0 ≤ N i j) (lam_star : Matrix m r ℝ) {Γ_star : Matrix r n ℝ}
    (hΓ_star : IsHardAffiliation Γ_star)
    (hmax : ∀ Λ ∈ dbmrConstraintSet m n r,
      restrictedLogLikelihoodEReal N Λ ≤ restrictedLogLikelihoodEReal N (lam_star * Γ_star))
    {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam) {Γ : Matrix r n ℝ}
    (hΓ : IsLeftStochastic Γ) :
    dbmrObjectiveEReal N lam Γ ≤ dbmrObjectiveEReal N lam_star Γ_star := by
  classical
  by_cases hr : Nonempty r
  · exact (dbmrObjectiveEReal_le_dbmrUpdateGamma hN lam hΓ).trans
      (((dbmrObjectiveEReal_eq_logLikelihoodEReal_of_isHardAffiliation N lam
        (isHardAffiliation_dbmrUpdateGamma N lam)).trans_le
        (hmax _ (mem_dbmrConstraintSet_iff.mpr ⟨lam, dbmrUpdateGamma N lam, hlam,
          isHardAffiliation_dbmrUpdateGamma N lam, rfl⟩))).trans_eq
        (dbmrObjectiveEReal_eq_logLikelihoodEReal_of_isHardAffiliation N lam_star hΓ_star).symm)
  · rw [not_nonempty_iff] at hr; by_cases hn : Nonempty n
    · obtain ⟨j₀⟩ := hn; have hcol := hΓ_star.isLeftStochastic.col_sum j₀; simp at hcol
    · rw [not_nonempty_iff] at hn; simp [dbmrObjectiveEReal_def]
theorem exists_maximizer_dbmrConstraintSet [Nonempty m] [Nonempty r] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) : ∃ Λ_star ∈ dbmrConstraintSet m n r, ∀ Λ ∈ dbmrConstraintSet m n r,
      restrictedLogLikelihoodEReal N Λ ≤ restrictedLogLikelihoodEReal N Λ_star := by
  classical
  let cand : (n → r) → Matrix m n ℝ := fun γ ↦
    dbmrLambdaStoch N (affiliationOfAssignment γ) * affiliationOfAssignment γ
  obtain ⟨γ_star, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun γ : n → r ↦ restrictedLogLikelihoodEReal N (cand γ)) Finset.univ_nonempty
  refine ⟨cand γ_star, mem_dbmrConstraintSet_iff.mpr ⟨_, _, isLeftStochastic_dbmrLambdaStoch hN
    (isHardAffiliation_affiliationOfAssignment γ_star).isLeftStochastic.nonneg,
    isHardAffiliation_affiliationOfAssignment γ_star, rfl⟩, fun Λ hΛ ↦ ?_⟩
  rcases mem_dbmrConstraintSet_iff.mp hΛ with ⟨lam, Γ, hlam, hΓ, rfl⟩
  exact (((dbmrObjectiveEReal_eq_logLikelihoodEReal_of_isHardAffiliation N lam hΓ).symm.trans_le
    (dbmrObjectiveEReal_le_dbmrLambdaStoch hN hlam hΓ.isLeftStochastic.nonneg)).trans_eq
    (by rw [dbmrObjectiveEReal_eq_logLikelihoodEReal_of_isHardAffiliation N _ hΓ,
      logLikelihoodEReal_def]; dsimp [cand]; rw [← hΓ.eq_affiliationOfAssignment])).trans
    (hmax _ (Finset.mem_univ _))
end ConstrainedMNR

/-! ### 5. Connection to Kullback–Leibler divergence -/

/-- Joint distribution $(A_{ij} p_j)_{(i, j) \in m \times n}$. -/
def jointDist (p : n → ℝ) (A : Matrix m n ℝ) : m × n → ℝ := fun x ↦ A x.1 x.2 * p x.2
theorem jointDist_def (p : n → ℝ) (A : Matrix m n ℝ) :
    jointDist p A = fun x ↦ A x.1 x.2 * p x.2 := by unfold jointDist; rfl
@[simp, grind =] theorem jointDist_apply (p : n → ℝ) (A : Matrix m n ℝ) (x : m × n) :
    jointDist p A x = A x.1 x.2 * p x.2 := by unfold jointDist; rfl

section KLMN
variable [Fintype m] [Fintype n]
theorem isProbDist_jointDist {p : n → ℝ} (hp : IsProbDist p) {A : Matrix m n ℝ}
    (hA : IsLeftStochastic A) : IsProbDist (jointDist p A) := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ mul_nonneg (hA.nonneg x.1 x.2) (hp.nonneg x.2), ?_⟩
  simp_rw [Fintype.sum_prod_type, jointDist_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_mul, hA.col_sum j, one_mul], hp.sum_eq_one]
theorem discreteKLDiv_jointDist_emp [Nonempty n] {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Λ : Matrix m n ℝ} (hsupp : HasLogSupport N Λ) :
    discreteKLDiv (jointDist (empInputDist N) (empTransitionMatrix N))
        (jointDist (empInputDist N) Λ) = (1 / sampleSize N) *
        (restrictedLogLikelihoodReal N (empTransitionMatrix N) -
          restrictedLogLikelihoodReal N Λ) := by
  have hp := hN.isPosProbDist_empInputDist; have hS := hN.sampleSize_pos.ne'
  rw [discreteKLDiv_def, Fintype.sum_prod_type, restrictedLogLikelihoodReal_def,
    restrictedLogLikelihoodReal_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : empTransitionMatrix N i j * empInputDist N j = N i j / sampleSize N := by
    have := hN.sampleSize_mul_empTransitionMatrix_mul_empInputDist i j
    field_simp at this ⊢; linarith
  simp only [jointDist_apply]; by_cases hNij : N i j = 0
  · rw [hprod]; simp [hNij]
  · have hP := hasLogSupport_empTransitionMatrix hN i j hNij
    have hne := mul_ne_zero hP.ne' (hp.ne_zero j)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hNij,
      ite_eq_right_iff.mpr fun h ↦ absurd h hNij, mul_div_mul_right _ _ (hp.ne_zero j),
      Real.log_div hP.ne' (hsupp i j hNij).ne', hprod]; field_simp
private theorem isVecAbsCont_jointDist_iff_hasLogSupport [Nonempty n] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {Λ : Matrix m n ℝ} (hΛ : ∀ i j, 0 ≤ Λ i j) :
    IsVecAbsCont (jointDist (empInputDist N) (empTransitionMatrix N))
      (jointDist (empInputDist N) Λ) ↔ HasLogSupport N Λ := by
  rw [isVecAbsCont_iff]; have hp := hN.isPosProbDist_empInputDist
  refine ⟨fun habs i j hNij ↦ ?_, fun hsupp x hx ↦ ?_⟩
  · have hP_ne : jointDist (empInputDist N) (empTransitionMatrix N) (i, j) ≠ 0 := fun h0 ↦ by
      have hfac := hN.sampleSize_mul_empTransitionMatrix_mul_empInputDist i j
      rw [jointDist_apply] at h0; rw [mul_assoc, h0, mul_zero] at hfac; exact hNij hfac.symm
    have hΛp := habs (i, j) hP_ne; simp only [jointDist_apply, mul_ne_zero_iff] at hΛp
    exact (hΛ i j).lt_of_ne' hΛp.1
  · simp only [jointDist_apply] at hx ⊢; exact mul_ne_zero (hsupp x.1 x.2 fun h0 ↦
      hx (by rw [empTransitionMatrix_apply, h0, zero_div, zero_mul])).ne' (hp.ne_zero x.2)
theorem discreteKLDivENNReal_jointDist_le_iff [Nonempty n] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) {Λ₁ Λ₂ : Matrix m n ℝ} (hΛ₁ : IsLeftStochastic Λ₁)
    (hΛ₂ : IsLeftStochastic Λ₂) :
    discreteKLDivENNReal (jointDist (empInputDist N) (empTransitionMatrix N))
        (jointDist (empInputDist N) Λ₁) ≤
      discreteKLDivENNReal (jointDist (empInputDist N) (empTransitionMatrix N))
        (jointDist (empInputDist N) Λ₂) ↔
      restrictedLogLikelihoodEReal N Λ₂ ≤ restrictedLogLikelihoodEReal N Λ₁ := by
  have hp := hN.isPosProbDist_empInputDist.isProbDist
  have hP := isProbDist_jointDist hp hN.isLeftStochastic_empTransitionMatrix
  have hiff1 := isVecAbsCont_jointDist_iff_hasLogSupport hN hΛ₁.nonneg
  have hiff2 := isVecAbsCont_jointDist_iff_hasLogSupport hN hΛ₂.nonneg
  by_cases hs2 : HasLogSupport N Λ₂
  · by_cases hs1 : HasLogSupport N Λ₁
    · have hJ2 := isProbDist_jointDist hp hΛ₂
      rw [discreteKLDivENNReal_of_isVecAbsCont (hiff1.mpr hs1),
        discreteKLDivENNReal_of_isVecAbsCont (hiff2.mpr hs2), ENNReal.ofReal_le_ofReal_iff
          (discreteKLDiv_nonneg hP.nonneg hJ2.nonneg hP.sum_eq_one hJ2.sum_eq_one
            fun x hx ↦ by_contra fun hxP ↦ isVecAbsCont_iff.mp (hiff2.mpr hs2) x hxP hx),
        discreteKLDiv_jointDist_emp hN hs1, discreteKLDiv_jointDist_emp hN hs2,
        restrictedLogLikelihoodEReal_eq_coe_of_hasLogSupport hs1,
        restrictedLogLikelihoodEReal_eq_coe_of_hasLogSupport hs2, EReal.coe_le_coe_iff,
        mul_le_mul_iff_right₀ (one_div_pos.mpr hN.sampleSize_pos)]
      constructor <;> intro h <;> linarith
    · simp [discreteKLDivENNReal_of_not_isVecAbsCont (mt hiff1.mp hs1),
        discreteKLDivENNReal_of_isVecAbsCont (hiff2.mpr hs2),
        restrictedLogLikelihoodEReal_eq_bot_of_not_hasLogSupport hN.nonneg hs1,
        restrictedLogLikelihoodEReal_eq_coe_of_hasLogSupport hs2]
  · simp [discreteKLDivENNReal_of_not_isVecAbsCont (mt hiff2.mp hs2),
      restrictedLogLikelihoodEReal_eq_bot_of_not_hasLogSupport hN.nonneg hs2]
end KLMN

theorem isMinOn_discreteKLDivENNReal_dbmrConstraintSet_iff [Fintype m] [Fintype n] [Fintype r]
    [Nonempty n] {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Λ₀ : Matrix m n ℝ}
    (hΛ₀ : Λ₀ ∈ dbmrConstraintSet m n r) :
    (∀ Λ ∈ dbmrConstraintSet m n r,
      discreteKLDivENNReal (jointDist (empInputDist N) (empTransitionMatrix N))
          (jointDist (empInputDist N) Λ₀) ≤
        discreteKLDivENNReal (jointDist (empInputDist N) (empTransitionMatrix N))
          (jointDist (empInputDist N) Λ)) ↔
      ∀ Λ ∈ dbmrConstraintSet m n r,
        restrictedLogLikelihoodEReal N Λ ≤ restrictedLogLikelihoodEReal N Λ₀ :=
  have hst : ∀ M ∈ dbmrConstraintSet m n r, IsLeftStochastic M := fun M hM ↦ by
    rcases mem_dbmrConstraintSet_iff.mp hM with ⟨lam, Γ, hlam, hΓ, rfl⟩
    exact hlam.mul hΓ.isLeftStochastic
  forall₂_congr fun Λ hΛ ↦ discreteKLDivENNReal_jointDist_le_iff hN (hst Λ₀ hΛ₀) (hst Λ hΛ)

/-! ### 6. Failure of automatic low-rank structure identification -/

/-- Three-column matrix $[a, (a + b) / 2, b] \in \mathbb{R}^{m \times 3}$. -/
noncomputable def threeColMidMatrix (a b : m → ℝ) : Matrix m (Fin 3) ℝ :=
  Matrix.of fun i ↦ ![a i, (a i + b i) / 2, b i]
theorem threeColMidMatrix_def (a b : m → ℝ) :
    threeColMidMatrix a b = Matrix.of fun i ↦ ![a i, (a i + b i) / 2, b i] := by
  unfold threeColMidMatrix; rfl
@[simp, grind =] theorem threeColMidMatrix_apply_zero (a b : m → ℝ) (i : m) :
    threeColMidMatrix a b i 0 = a i := by unfold threeColMidMatrix; rfl
@[simp, grind =] theorem threeColMidMatrix_apply_one (a b : m → ℝ) (i : m) :
    threeColMidMatrix a b i 1 = (a i + b i) / 2 := by unfold threeColMidMatrix; rfl
@[simp, grind =] theorem threeColMidMatrix_apply_two (a b : m → ℝ) (i : m) :
    threeColMidMatrix a b i 2 = b i := by unfold threeColMidMatrix; rfl
theorem isLeftStochastic_threeColMidMatrix [Fintype m] {a b : m → ℝ} (ha : IsProbDist a)
    (hb : IsProbDist b) : IsLeftStochastic (threeColMidMatrix a b) := by
  rw [isLeftStochastic_iff]; refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> simp [ha.nonneg i, hb.nonneg i, add_nonneg, div_nonneg]
  · fin_cases j <;> simp [← Finset.sum_div, Finset.sum_add_distrib, ha.sum_eq_one, hb.sum_eq_one]
theorem threeColMidMatrix_mem_dbmrConstraintSet_fin_three [Fintype m] {a b : m → ℝ}
    (ha : IsProbDist a) (hb : IsProbDist b) :
    threeColMidMatrix a b ∈ dbmrConstraintSet m (Fin 3) (Fin 3) :=
  mem_dbmrConstraintSet_iff.mpr ⟨threeColMidMatrix a b, affiliationOfAssignment id,
    isLeftStochastic_threeColMidMatrix ha hb, isHardAffiliation_affiliationOfAssignment id, by
    rw [show affiliationOfAssignment (id : Fin 3 → Fin 3) = 1 by ext; simp [Matrix.one_apply],
      Matrix.mul_one]⟩
theorem rank_threeColMidMatrix {a b : m → ℝ} (hlin : LinearIndependent ℝ ![a, b]) :
    (threeColMidMatrix a b).rank = 2 := by
  have hspan : Submodule.span ℝ (Set.range (threeColMidMatrix a b).col) =
      Submodule.span ℝ (Set.range ![a, b]) := le_antisymm
    (Submodule.span_le.mpr <| by
      rintro _ ⟨j, rfl⟩; fin_cases j
      · exact Submodule.subset_span ⟨0, funext fun i ↦ by simp [Matrix.col_apply]⟩
      · change (threeColMidMatrix a b).col 1 ∈ _
        rw [show (threeColMidMatrix a b).col 1 = (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b from
          funext fun i ↦ by simp [Matrix.col_apply]; ring]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      · exact Submodule.subset_span ⟨1, funext fun i ↦ by simp [Matrix.col_apply]⟩)
    (Submodule.span_le.mpr <| by
      rintro _ ⟨k, rfl⟩; fin_cases k
      · exact Submodule.subset_span ⟨0, funext fun i ↦ by simp [Matrix.col_apply]⟩
      · exact Submodule.subset_span ⟨2, funext fun i ↦ by simp [Matrix.col_apply]⟩)
  rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_span_eq_card hlin, Fintype.card_fin]
theorem mul_ne_threeColMidMatrix_of_not_injective [Fintype r] {a b : m → ℝ}
    (hlin : LinearIndependent ℝ ![a, b]) (lam : Matrix m r ℝ) {Γ : Matrix r (Fin 3) ℝ}
    (hΓ : IsHardAffiliation Γ) (hninj : ¬Injective hΓ.assignment) :
    lam * Γ ≠ threeColMidMatrix a b := by
  intro hEq; rw [Injective] at hninj; push Not at hninj; obtain ⟨j₁, j₂, hγeq, hjne⟩ := hninj
  have hab : a = b := by
    ext i; have heq : threeColMidMatrix a b i j₁ = threeColMidMatrix a b i j₂ := by
      rw [← hEq, mul_hardAffiliation_apply lam hΓ, mul_hardAffiliation_apply lam hΓ, hγeq]
    fin_cases j₁ <;> fin_cases j₂
    all_goals first | exact absurd rfl hjne | (simp at heq; linarith)
  have h01 : (0 : Fin 2) = 1 := hlin.injective (by simp [hab]); norm_num at h01
theorem threeColMidMatrix_notMem_dbmrConstraintSet_fin_two [Fintype m] {a b : m → ℝ}
    (hlin : LinearIndependent ℝ ![a, b]) :
    threeColMidMatrix a b ∉ dbmrConstraintSet m (Fin 3) (Fin 2) := by
  intro hmem; rcases mem_dbmrConstraintSet_iff.mp hmem with ⟨lam, Γ, _, hΓ, hEq⟩
  exact mul_ne_threeColMidMatrix_of_not_injective hlin lam hΓ
    (fun hinj ↦ absurd (Fintype.card_le_of_injective _ hinj) (by simp)) hEq.symm
theorem eq_perm_of_mul_eq_threeColMidMatrix {a b : m → ℝ}
    (hlin : LinearIndependent ℝ ![a, b]) (lam : Matrix m (Fin 3) ℝ)
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsHardAffiliation Γ)
    (hEq : lam * Γ = threeColMidMatrix a b) :
    ∃ σ : Equiv.Perm (Fin 3), Γ = affiliationOfAssignment σ ∧
      lam = Matrix.of fun i k ↦ threeColMidMatrix a b i (σ.symm k) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective hΓ.assignment (Finite.injective_iff_bijective.mp
    (by_contra fun hninj ↦ mul_ne_threeColMidMatrix_of_not_injective hlin lam hΓ hninj hEq))
  refine ⟨σ, hΓ.eq_affiliationOfAssignment, ?_⟩
  ext i k; simp only [Matrix.of_apply, ← hEq, mul_hardAffiliation_apply lam hΓ]
  exact congrArg (lam i) (σ.apply_symm_apply k).symm
theorem isLeftStochastic_and_isHardAffiliation_and_mul_eq_threeColMidMatrix_iff [Fintype m]
    {a b : m → ℝ} (ha : IsProbDist a) (hb : IsProbDist b) (hlin : LinearIndependent ℝ ![a, b])
    (lam : Matrix m (Fin 3) ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    (IsLeftStochastic lam ∧ IsHardAffiliation Γ ∧ lam * Γ = threeColMidMatrix a b) ↔
      ∃ σ : Equiv.Perm (Fin 3), Γ = affiliationOfAssignment σ ∧
        lam = Matrix.of fun i k ↦ threeColMidMatrix a b i (σ.symm k) := by
  refine ⟨fun ⟨_, hΓ, hEq⟩ ↦ eq_perm_of_mul_eq_threeColMidMatrix hlin lam hΓ hEq, ?_⟩
  rintro ⟨σ, rfl, rfl⟩; have hP := isLeftStochastic_threeColMidMatrix ha hb
  refine ⟨isLeftStochastic_iff.mpr ⟨fun i k ↦ hP.nonneg i (σ.symm k), fun k ↦
    hP.col_sum (σ.symm k)⟩, isHardAffiliation_affiliationOfAssignment σ, ?_⟩
  ext i j; rw [mul_hardAffiliation_apply _ (isHardAffiliation_affiliationOfAssignment σ),
    assignment_affiliationOfAssignment]; simp

/-- First concrete probability vector $a = (1/2, 1/2, 0)^\top$ for the $3 \times 3$ example. -/
noncomputable def rankIdentVecA : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
theorem rankIdentVecA_def : rankIdentVecA = ![1 / 2, 1 / 2, 0] := by unfold rankIdentVecA; rfl
/-- Second concrete probability vector $b = (0, 1/2, 1/2)^\top$ for the $3 \times 3$ example. -/
noncomputable def rankIdentVecB : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
theorem rankIdentVecB_def : rankIdentVecB = ![0, 1 / 2, 1 / 2] := by unfold rankIdentVecB; rfl
/-- Explicit $3 \times 3$ count matrix $N = 4 [a, (a+b)/2, b]$ with rank $2$. -/
def rankIdentCountMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 2, 2, 2; 0, 1, 2]
theorem rankIdentCountMatrix_def : rankIdentCountMatrix = !![2, 1, 0; 2, 2, 2; 0, 1, 2] := by
  unfold rankIdentCountMatrix; rfl
theorem isPosCountMatrix_rankIdentCountMatrix : IsPosCountMatrix rankIdentCountMatrix := by
  rw [isPosCountMatrix_iff]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [rankIdentCountMatrix_def]
  · fin_cases i <;>
      simp [rowCount_def, Fin.sum_univ_three, rankIdentCountMatrix_def] <;> norm_num
  · fin_cases j <;> simp [colCount_def, Fin.sum_univ_three, rankIdentCountMatrix_def]; norm_num
theorem rankIdentification_counterexample :
    IsPosCountMatrix rankIdentCountMatrix ∧ rankIdentCountMatrix.rank = 2 ∧
      empTransitionMatrix rankIdentCountMatrix = threeColMidMatrix rankIdentVecA rankIdentVecB ∧
      (empTransitionMatrix rankIdentCountMatrix).rank = 2 ∧
      empTransitionMatrix rankIdentCountMatrix ∈ dbmrConstraintSet (Fin 3) (Fin 3) (Fin 3) ∧
      empTransitionMatrix rankIdentCountMatrix ∉ dbmrConstraintSet (Fin 3) (Fin 3) (Fin 2) ∧
      ∀ Λ_star ∈ dbmrConstraintSet (Fin 3) (Fin 3) (Fin 3),
        (∀ Λ ∈ dbmrConstraintSet (Fin 3) (Fin 3) (Fin 3),
          restrictedLogLikelihoodEReal rankIdentCountMatrix Λ ≤
            restrictedLogLikelihoodEReal rankIdentCountMatrix Λ_star) →
        Λ_star = empTransitionMatrix rankIdentCountMatrix ∧
          Λ_star ∉ dbmrConstraintSet (Fin 3) (Fin 3) (Fin 2) := by
  have hN := isPosCountMatrix_rankIdentCountMatrix
  have hpd : ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → v 0 + v 1 + v 2 = 1 → IsProbDist v := fun v h0 h1 ↦
    isProbDist_iff.mpr ⟨h0, by simpa [Fin.sum_univ_three, add_assoc] using h1⟩
  have hli : ∀ u v : Fin 3 → ℝ, u 0 ≠ 0 → u 2 = 0 → v 0 = 0 → v 2 ≠ 0 →
      LinearIndependent ℝ ![u, v] := fun u v hu0 hu2 hv0 hv2 ↦
    Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
      have h0 := congr_fun hg 0; have h2 := congr_fun hg 2
      simp [Fin.sum_univ_two, hu0, hu2, hv0, hv2] at h0 h2; fin_cases k <;> simp [h0, h2]
  have hlin := hli rankIdentVecA rankIdentVecB (by simp [rankIdentVecA_def]) rfl rfl
    (by simp [rankIdentVecB_def])
  have hemp : empTransitionMatrix rankIdentCountMatrix =
      threeColMidMatrix rankIdentVecA rankIdentVecB := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [empTransitionMatrix_apply, colCount_def,
      Fin.sum_univ_three, rankIdentCountMatrix_def, rankIdentVecA_def, rankIdentVecB_def] <;>
      norm_num
  have hmem3 := hemp ▸ threeColMidMatrix_mem_dbmrConstraintSet_fin_three
    (hpd _ (fun i ↦ by fin_cases i <;> simp [rankIdentVecA_def])
      (by simp [rankIdentVecA_def]; norm_num))
    (hpd _ (fun i ↦ by fin_cases i <;> simp [rankIdentVecB_def])
      (by simp [rankIdentVecB_def]; norm_num))
  have hnmem2 := hemp ▸ threeColMidMatrix_notMem_dbmrConstraintSet_fin_two hlin
  refine ⟨hN, (show rankIdentCountMatrix = threeColMidMatrix ![2, 2, 0] ![0, 2, 2] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rankIdentCountMatrix_def]) ▸
    rank_threeColMidMatrix (hli ![2, 2, 0] ![0, 2, 2] (by norm_num) rfl rfl (by norm_num)),
    hemp, hemp ▸ rank_threeColMidMatrix hlin, hmem3, hnmem2, fun Λ_star hΛ_mem hmax ↦ ?_⟩
  rcases mem_dbmrConstraintSet_iff.mp hΛ_mem with ⟨lam, Γ, hlam, hΓ, rfl⟩
  have hst := hlam.mul hΓ.isLeftStochastic
  have heq := (restrictedLogLikelihoodEReal_eq_empTransitionMatrix_iff hN hst).mp
    (le_antisymm (restrictedLogLikelihoodEReal_le_empTransitionMatrix hN hst) (hmax _ hmem3))
  exact ⟨heq, heq ▸ hnmem2⟩

end Papers.arxiv_2308_07663
