module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horațiu Cheval, "Rates of asymptotic
   regularity of the Tikhonov-Mann iteration for families of mappings", arXiv:2304.11366,
   https://arxiv.org/abs/2304.11366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ForwardBackward
public import Papers.arxiv_2304_11366.GeneralRates
public import Papers.arxiv_2304_11366.LinearRatesAndHalpern

/-!
# Rates of Asymptotic Regularity for the Tikhonov–Forward–Backward Algorithm

This module formalizes Section 4 (`Rates of asymptotic regularity for the Tikhonov-forward-backward
algorithm with variable step-size`, Corollary 4.1) of Horațiu Cheval,
*Rates of asymptotic regularity of the Tikhonov-Mann iteration for families of mappings*
(`arXiv:2304.11366`), together with concrete Hilbert-space non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2304_11366.tikhonovForwardBackwardSeq`,
  `Papers.arxiv_2304_11366.tikhonovForwardBackwardAnchorSeq`: the Tikhonov–forward–backward
  algorithm with variable step sizes $(\gamma_n)$ associated to a maximally monotone operator $A$
  and a $\beta$-cocoercive operator $B$ on a real Hilbert space (Section 4).
- `Papers.arxiv_2304_11366.forwardBackwardOp_lipschitzWith_one`,
  `Papers.arxiv_2304_11366.forwardBackwardOp_condJP2`: nonexpansiveness and condition Eq. (9)
  for the variable-step-size forward-backward family
  $T_n = J_{\gamma_n A} \circ (\mathrm{Id} - \gamma_n B)$.
- `Papers.arxiv_2304_11366.tikhonovForwardBackward_isRateOfAsymptoticRegularity`,
  `Papers.arxiv_2304_11366.tikhonovForwardBackward_isRateOfFamilyAsymptoticRegularity`:
  rates of asymptotic and $(T_n)$-asymptotic regularity (Corollary 4.1).
- `Papers.arxiv_2304_11366.witness_tikhonovForwardBackward`: concrete joint non-vacuity witness
  on `ℝ` verifying that all hypotheses of the main theorems are jointly satisfiable on a
  non-degenerate problem instance.

## Source correspondence

- `main.tex`:
  - Iteration in Section 4: `tikhonovForwardBackwardSeq`,
    `tikhonovForwardBackwardAnchorSeq`.
  - Corollary 4.1:
    `tikhonovForwardBackward_isRateOfAsymptoticRegularity`,
    `tikhonovForwardBackward_isRateOfFamilyAsymptoticRegularity`.

## Formalization notes

- In Section 4, the step-size range for $(\lambda_n)$ is written as
  $\lambda_n \in (0, 1/\alpha_n]$ where $\alpha_n = \frac{2\beta}{4\beta - \gamma_n} \in (1/2, 1)$,
  which permits $\lambda_n > 1$, whereas Theorem 3.5 requires
  $\lambda_n \in [0, 1]$. Formalizing `tikhonovForwardBackward_isRateOfAsymptoticRegularity` with
  $\lambda_n \in [0, 1]$ ensures Theorem 3.5 applies directly.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2304_11366

/-! ### 1. Tikhonov–Forward–Backward Algorithm with Variable Step Size -/

section ForwardBackwardIteration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Tikhonov–forward–backward sequence $(x_n)_{n \ge 0}$ with variable step sizes
$(\gamma_n)$ associated to a maximally monotone operator $A : H \to \mathcal{P}(H)$ and a
single-valued operator $B : H \to H$:
$u_n = (1 - \beta_n) u + \beta_n x_n$ and
$x_{n+1} = (1 - \lambda_n) u_n + \lambda_n J_{\gamma_n A}(u_n - \gamma_n B(u_n))$. -/
noncomputable def tikhonovForwardBackwardSeq (A : H → Set H) (B : H → H)
    (gamma lam beta : ℕ → ℝ) (u x₀ : H) : ℕ → H :=
  tikhonovMannSeq (Metric.WHyperbolicSpace.ofNormedSpace H)
    (fun n ↦ MonotoneOperator.forwardBackwardOp A B (gamma n)) lam beta u x₀

/-- The auxiliary anchor-interpolated sequence
$u_n = (1 - \beta_n) u + \beta_n x_n$ for the Tikhonov–forward–backward algorithm. -/
noncomputable def tikhonovForwardBackwardAnchorSeq (A : H → Set H) (B : H → H)
    (gamma lam beta : ℕ → ℝ) (u x₀ : H) (n : ℕ) : H :=
  tikhonovMannAnchorSeq (Metric.WHyperbolicSpace.ofNormedSpace H)
    (fun n ↦ MonotoneOperator.forwardBackwardOp A B (gamma n)) lam beta u x₀ n

/-- Definitional unfolding of `tikhonovForwardBackwardSeq`. -/
theorem tikhonovForwardBackwardSeq_def (A : H → Set H) (B : H → H)
    (gamma lam beta : ℕ → ℝ) (u x₀ : H) :
    tikhonovForwardBackwardSeq A B gamma lam beta u x₀ =
      tikhonovMannSeq (Metric.WHyperbolicSpace.ofNormedSpace H)
        (fun n ↦ MonotoneOperator.forwardBackwardOp A B (gamma n)) lam beta u x₀ :=
  rfl

/-- Initial value of `tikhonovForwardBackwardSeq`. -/
@[simp, grind =]
theorem tikhonovForwardBackwardSeq_zero (A : H → Set H) (B : H → H)
    (gamma lam beta : ℕ → ℝ) (u x₀ : H) :
    tikhonovForwardBackwardSeq A B gamma lam beta u x₀ 0 = x₀ := rfl

/-- One-step recurrence for `tikhonovForwardBackwardSeq`. -/
@[simp, grind =]
theorem tikhonovForwardBackwardSeq_succ (A : H → Set H) (B : H → H)
    (gamma lam beta : ℕ → ℝ) (u x₀ : H) (n : ℕ) :
    tikhonovForwardBackwardSeq A B gamma lam beta u x₀ (n + 1) =
      Metric.WHyperbolicSpace.ofNormedSpace H
        (tikhonovForwardBackwardAnchorSeq A B gamma lam beta u x₀ n)
        (MonotoneOperator.forwardBackwardOp A B (gamma n)
          (tikhonovForwardBackwardAnchorSeq A B gamma lam beta u x₀ n)) (lam n) := rfl

/-- Evaluation formula for `tikhonovForwardBackwardAnchorSeq`. -/
@[simp, grind =]
theorem tikhonovForwardBackwardAnchorSeq_apply (A : H → Set H) (B : H → H)
    (gamma lam beta : ℕ → ℝ) (u x₀ : H) (n : ℕ) :
    tikhonovForwardBackwardAnchorSeq A B gamma lam beta u x₀ n =
      Metric.WHyperbolicSpace.ofNormedSpace H u
        (tikhonovForwardBackwardSeq A B gamma lam beta u x₀ n) (beta n) := rfl

variable [CompleteSpace H]

/-- For maximally monotone $A$, $\beta$-cocoercive $B$ ($\beta > 0$), and
$\gamma_n \in (0, 2\beta)$, each forward-backward operator
$T_n = J_{\gamma_n A} \circ (\mathrm{Id} - \gamma_n B)$ is nonexpansive (`1`-Lipschitz). -/
theorem forwardBackwardOp_lipschitzWith_one {A : H → Set H} {B : H → H} {beta : ℝ}
    {gamma : ℕ → ℝ} (hA : MonotoneOperator.IsMaximalMonotone A) (hB : IsCocoercive beta B)
    (hbeta_pos : 0 < beta) (hgamma : ∀ n, gamma n ∈ Ioo 0 (2 * beta)) (n : ℕ) :
    LipschitzWith 1 (MonotoneOperator.forwardBackwardOp A B (gamma n)) :=
  MonotoneOperator.lipschitzWith_one_forwardBackwardOp hA hB hbeta_pos (hgamma n).1 (hgamma n).2

/-- For maximally monotone $A$ and positive step sizes $(\gamma_n)$, the forward-backward family
$T_n = J_{\gamma_n A} \circ (\mathrm{Id} - \gamma_n B)$ satisfies `\eqref{eq:jP2-consequence}`
with respect to $(\gamma_n)$ (Boț–Meier Lemma 3.2). -/
theorem forwardBackwardOp_condJP2 {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (B : H → H) {gamma : ℕ → ℝ} (hgamma_pos : ∀ n, 0 < gamma n) :
    CondJP2 (fun n ↦ MonotoneOperator.forwardBackwardOp A B (gamma n)) gamma := by
  rw [condJP2_iff]
  intro x m n
  exact MonotoneOperator.dist_forwardBackwardOp_le hA B (hgamma_pos m) (hgamma_pos n) x

/-- **Corollary 4.1**: let $A$ be maximally monotone, $B$ be
$\beta$-cocoercive ($\beta > 0$), $p \in \mathrm{zer}(A + \widehat{B})$, $(\beta_n) \subset [0, 1]$,
$(\lambda_n) \subset [0, 1]$, and $(\gamma_n) \subset (0, 2\beta)$. Under $(\mathrm{C}1_q)$,
$(\mathrm{C}2_q)$, $(\mathrm{C}3_q)$, $(\mathrm{C}7_q)$, and $(\mathrm{C}8_q)$ with lower-bound
witness $\psi_0$, the Tikhonov–forward–backward sequence $(x_n)$ is asymptotically regular with
rate `generalARRate M sigma (cauchyTModulusOfJP2 M Gamma NGamma chiGamma) chiLam chiBeta psi₀`. -/
theorem tikhonovForwardBackward_isRateOfAsymptoticRegularity {A : H → Set H} {B : H → H}
    {beta_coc : ℝ} {gamma lam beta : ℕ → ℝ} {u x₀ p : H}
    {Gamma NGamma : ℕ} {sigma chiLam chiBeta chiGamma psi₀ : ℕ → ℕ}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : IsCocoercive beta_coc B)
    (hbeta_coc : 0 < beta_coc)
    (hp : p ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    (hgamma : ∀ n, gamma n ∈ Ioo 0 (2 * beta_coc))
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC1 : CondC1q beta sigma) (hC2 : CondC2q beta chiBeta)
    (hC3 : CondC3q lam chiLam) (hC7 : CondC7q gamma chiGamma)
    (hC8 : CondC8q gamma Gamma NGamma)
    (hpsi₀_pos : ∀ k, 0 < psi₀ k)
    (hpsi₀ : ∀ k,
      1 / (psi₀ k : ℝ) ≤
        ∏ n ∈ Finset.range (combinedCauchyModulus (tmBound x₀ u p)
          (cauchyTModulusOfJP2 (tmBound x₀ u p) Gamma NGamma chiGamma)
          chiLam chiBeta (3 * k + 2) + 1), beta (n + 1)) :
    IsRateOfAsymptoticRegularity
      (tikhonovForwardBackwardSeq A B gamma lam beta u x₀)
      (generalARRate (tmBound x₀ u p) sigma
        (cauchyTModulusOfJP2 (tmBound x₀ u p) Gamma NGamma chiGamma)
        chiLam chiBeta psi₀) := by
  have hT_lip : ∀ n, LipschitzWith 1 (MonotoneOperator.forwardBackwardOp A B (gamma n)) :=
    forwardBackwardOp_lipschitzWith_one hA hB hbeta_coc hgamma
  have hp_fix : ∀ n, MonotoneOperator.forwardBackwardOp A B (gamma n) p = p := fun n ↦
    (MonotoneOperator.isFixedPt_forwardBackwardOp_iff hA B (hgamma n).1).2 hp
  have hC6 := condC6q_of_condJP2 (Metric.WHyperbolicSpace.ofNormedSpace H)
    (u := u) (x₀ := x₀) (p := p) hT_lip hp_fix hlam hbeta
    hC7 hC8 (forwardBackwardOp_condJP2 hA B fun n ↦ (hgamma n).1)
  exact isRateOfAsymptoticRegularity_tikhonovMannSeq (Metric.WHyperbolicSpace.ofNormedSpace H)
    hT_lip hp_fix hlam hbeta hC1 hC2 hC3 hC6 hpsi₀_pos hpsi₀

/-- Corollary 4.1 extension to $(T_n)$-asymptotic regularity: when $(\mathrm{C}4_q)$ and
$(\mathrm{C}5_q)$ also hold, $(x_n)$ is $(T_n)$-asymptotically regular for
$T_n = J_{\gamma_n A} \circ (\mathrm{Id} - \gamma_n B)$ with rate `generalFamilyARRate`. -/
theorem tikhonovForwardBackward_isRateOfFamilyAsymptoticRegularity {A : H → Set H} {B : H → H}
    {beta_coc : ℝ} {gamma lam beta : ℕ → ℝ} {u x₀ p : H}
    {Lambda NLambda Gamma NGamma : ℕ} {sigma chiLam chiBeta eta chiGamma psi₀ : ℕ → ℕ}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : IsCocoercive beta_coc B)
    (hbeta_coc : 0 < beta_coc)
    (hp : p ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    (hgamma : ∀ n, gamma n ∈ Ioo 0 (2 * beta_coc))
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC1 : CondC1q beta sigma) (hC2 : CondC2q beta chiBeta)
    (hC3 : CondC3q lam chiLam) (hC4 : CondC4q beta eta)
    (hC5 : CondC5q lam Lambda NLambda) (hC7 : CondC7q gamma chiGamma)
    (hC8 : CondC8q gamma Gamma NGamma)
    (hpsi₀_pos : ∀ k, 0 < psi₀ k)
    (hpsi₀ : ∀ k,
      1 / (psi₀ k : ℝ) ≤
        ∏ n ∈ Finset.range (combinedCauchyModulus (tmBound x₀ u p)
          (cauchyTModulusOfJP2 (tmBound x₀ u p) Gamma NGamma chiGamma)
          chiLam chiBeta (3 * k + 2) + 1), beta (n + 1)) :
    QuantitativeRates.IsRateOfFamilyAsymptoticRegularity
      (fun n ↦ MonotoneOperator.forwardBackwardOp A B (gamma n))
      (tikhonovForwardBackwardSeq A B gamma lam beta u x₀)
      (generalFamilyARRate (tmBound x₀ u p) Lambda NLambda sigma
        (cauchyTModulusOfJP2 (tmBound x₀ u p) Gamma NGamma chiGamma)
        chiLam chiBeta eta psi₀) :=
  isRateOfFamilyAsymptoticRegularity_of_isRateOfAsymptoticRegularity
    (Metric.WHyperbolicSpace.ofNormedSpace H)
    (forwardBackwardOp_lipschitzWith_one hA hB hbeta_coc hgamma)
    (fun n ↦ (MonotoneOperator.isFixedPt_forwardBackwardOp_iff hA B (hgamma n).1).2 hp)
    hlam hbeta
    (tikhonovForwardBackward_isRateOfAsymptoticRegularity hA hB hbeta_coc hp hgamma hlam hbeta
      hC1 hC2 hC3 hC7 hC8 hpsi₀_pos hpsi₀)
    hC4 hC5

end ForwardBackwardIteration

/-! ### 2. Non-Vacuity Witness on a Concrete Nontrivial Hilbert Space -/

section NonVacuity

/-- Concrete non-vacuity witness on `ℝ`: taking $A = \widehat{\mathrm{Id}}$,
$B(x) = \frac{1}{2} x$ (`2`-cocoercive), $p = 0$, $x_0 = 1$, $u = 0$ (so $M = 1 > 0$),
$\lambda_n = \frac{1}{2}$, $\beta_n = 1 - \frac{1}{n + 1}$, and $\gamma_n = 1 + \frac{1}{n + 1}$,
all hypotheses of Example 3.8 and Corollary 4.1 are jointly satisfied and yield an explicit
asymptotic regularity rate for the Tikhonov–forward–backward sequence. -/
theorem witness_tikhonovForwardBackward :
    ∃ (x : ℕ → ℝ) (φ : ℕ → ℕ),
      x 0 = 1 ∧
      IsRateOfAsymptoticRegularity x φ := by
  let A : ℝ → Set ℝ := MonotoneOperator.ofFun id
  let B : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) • z
  let gamma : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  let beta : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  let lam : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hB : IsCocoercive 2 B := MonotoneOperator.isCocoercive_half_smul_id
  have hp :
      (0 : ℝ) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    exact ⟨0, rfl, 0, by simp [B], add_zero 0⟩
  have hgamma : ∀ n, gamma n ∈ Ioo (0 : ℝ) (2 * 2) := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp only [gamma]
    linarith
  have hlam : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hT_lip : ∀ n, LipschitzWith 1 (MonotoneOperator.forwardBackwardOp A B (gamma n)) :=
    forwardBackwardOp_lipschitzWith_one hA hB (by norm_num) hgamma
  have hp_fix : ∀ n, MonotoneOperator.forwardBackwardOp A B (gamma n) 0 = 0 := fun n ↦
    (MonotoneOperator.isFixedPt_forwardBackwardOp_iff hA B (hgamma n).1).2 hp
  have hJP2 : CondJP2 (fun n ↦ MonotoneOperator.forwardBackwardOp A B (gamma n)) gamma :=
    forwardBackwardOp_condJP2 hA B fun n ↦ (hgamma n).1
  refine ⟨tikhonovForwardBackwardSeq A B gamma lam beta 0 1,
    exampleQuadARRate (tmBound (1 : ℝ) 0 0), rfl, ?_⟩
  exact example_isRateOfAsymptoticRegularity (Metric.WHyperbolicSpace.ofNormedSpace ℝ)
    hT_lip hp_fix hlam hJP2

end NonVacuity

/-! ### 3. Compiled Counterexamples for Source Discrepancies -/

section ErrataWitnesses

/-- **Erratum 1 witness** (`main.tex:579`, Theorem 3.5): taking $X = \mathbb{R}$, $T_n(x) = 0$
(nonexpansive with common fixed point $p = 0$), $x_0 = 1$, $u = 1$,
$\beta_n = 1 - \frac{1}{n + 1}$, and $\lambda_n = 0$, every hypothesis of Theorem 3.5 is
satisfied (with $M = 1$, $\sigma = \chi_\beta = \chi_T = \mathrm{id}$, $\chi_\lambda \equiv 0$,
and $\psi_0(k) = \chi(3k + 2) + 2$), and `generalARRate` is indeed a rate of asymptotic
regularity (`d(x_n, x_{n+1}) → 0`), yet $(x_n)$ is identically $1$ and fails to be
$(T_n)$-asymptotically regular (`d(x_n, T_n x_n) = 1` for all $n$). -/
theorem erratum1_generalARRate_not_familyAR :
    let W := Metric.WHyperbolicSpace.ofNormedSpace ℝ
    let T : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    let beta : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
    let lam : ℕ → ℝ := fun _ ↦ 0
    let M := tmBound (1 : ℝ) 1 0
    let chi := combinedCauchyModulus M id (fun _ ↦ 0) id
    let psi₀ := fun k ↦ chi (3 * k + 2) + 2
    IsRateOfAsymptoticRegularity (tikhonovMannSeq W T lam beta 1 1)
      (generalARRate M id id (fun _ ↦ 0) id psi₀) ∧
    ¬ QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T (tikhonovMannSeq W T lam beta 1 1)
      (generalARRate M id id (fun _ ↦ 0) id psi₀) := by
  intro W T beta lam M chi psi₀
  have hconst (n : ℕ) : tikhonovMannSeq W T lam beta 1 1 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [tikhonovMannSeq_succ, ih, lam, W, Metric.WHyperbolicSpace.ofNormedSpace_apply]
  refine ⟨?_, ?_⟩
  · rw [isRateOfAsymptoticRegularity_iff]
    intro k n _
    rw [hconst n, hconst (n + 1), dist_self]
    positivity
  · intro hfam
    have hbd := (QuantitativeRates.isRateOfFamilyAsymptoticRegularity_iff_le.1 hfam) 1
      (generalARRate M id id (fun _ ↦ 0) id psi₀ 1) le_rfl
    rw [hconst] at hbd
    simp only [T, Real.dist_eq, sub_zero, abs_one, Nat.cast_one] at hbd
    norm_num at hbd

/-- **Erratum 2 witness** (`main.tex:786`, Example 3.8 proof step): for $M \ge 1$ and $k \ge 0$,
setting $\psi_0(k) = \chi(3k + 2) = 24M(k + 1) - 1$ violates the Theorem 3.5 product lower bound
$\frac{1}{\psi_0(k)} \le \prod_{n=0}^{\chi(3k+2)} \beta_{n+1} = \frac{1}{24M(k + 1) + 1}$. -/
theorem erratum2_psi0_inequality_counterexample {M k : ℕ} (hM : 1 ≤ M) :
    ¬ (1 / ((24 * M * (k + 1) - 1 : ℕ) : ℝ) ≤ 1 / ((24 * M * (k + 1) + 1 : ℕ) : ℝ)) := by
  have hge : 2 ≤ 24 * M * (k + 1) := by nlinarith [Nat.succ_pos k]
  have hpos1 : (0 : ℝ) < ((24 * M * (k + 1) - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 24 * M * (k + 1) - 1 := by omega
    exact Nat.cast_pos.2 this
  have hlt : ((24 * M * (k + 1) - 1 : ℕ) : ℝ) < ((24 * M * (k + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 24 * M * (k + 1) - 1 < 24 * M * (k + 1) + 1)
  intro hle
  rw [div_le_div_iff₀ hpos1 (by positivity)] at hle
  linarith

/-- **Erratum 3 witness** (`main.tex:1058, 1091`, Corollary 4.1): for $\beta = 1$ and
$\gamma = 1 \in (0, 2\beta)$, the averagedness parameter of the forward-backward operator is
$\alpha = \frac{2\beta}{4\beta - \gamma} = \frac{2}{3}$, so $1/\alpha = \frac{3}{2} > 1$;
taking $\lambda = \frac{3}{2} \in (0, 1/\alpha]$ exceeds $[0, 1]$ and violates the inequality
$(1 - \lambda) \cdot 1 + \lambda \cdot 2 \le 1$ used in `main.tex:395`. -/
theorem erratum3_overrelaxation_step_counterexample :
    let beta_coc : ℝ := 1
    let gamma : ℝ := 1
    let alpha : ℝ := 2 * beta_coc / (4 * beta_coc - gamma)
    let lam : ℝ := 1 / alpha
    gamma ∈ Ioo (0 : ℝ) (2 * beta_coc) ∧
    lam ∈ Ioc (0 : ℝ) (1 / alpha) ∧
    ¬ (lam ≤ 1) ∧
    ¬ ((1 - lam) * 1 + lam * 2 ≤ 1) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩, by norm_num, by norm_num⟩

end ErrataWitnesses

end Papers.arxiv_2304_11366
