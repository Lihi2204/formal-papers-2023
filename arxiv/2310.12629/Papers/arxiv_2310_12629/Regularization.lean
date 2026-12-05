module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Online Combinatorial Linear Optimization via a Frank-Wolfe-based Metarounding
   Algorithm", arXiv:2310.12629, https://arxiv.org/abs/2310.12629. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12629.FenchelDuality

import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Entropy Regularization, Conjugate Smoothness, and Refutation (`arXiv:2310.12629`)

Formalizes Section 4.2 (`main.tex:898–984`) of Mitsuboshi, Hatano, and Takimoto (`arXiv:2310.12629`)
under standard Lean axioms, reusing `Cslib.Probability.PMF.dist_eq` and
`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div` (Pinsker's inequality) from `Cslib`
and `CslibFrontier`.

## Main results

- `klReg_nonneg`, `klReg_le_log`: $0 \le \Delta(\ell) \le \ln n$ on $\mathcal{L}$
  (`main.tex:934–938`).
- `softmaxWeight`, `dualMaximizer`, `logSumExpWeighted`: closed-form Gibbs maximizer and
  conjugate $H^\star(\theta) = \frac{1}{\eta} \ln(\frac{1}{n}\sum_i e^{\eta \theta_i / x_i})$.
- `regFuncConj_eq_logSumExp`, `dualMaximizer_isMaxOn`, `dualMaximizer_unique`,
  `klReg_quadraticGrowth_weighted`: exact conjugate evaluation and Pinsker quadratic growth
  with respect to the $x$-weighted $\ell_1$-norm.
- `regFuncConj_isSmoothWrt_weighted`, `regFuncConj_isSmoothWrt_lInf_Msq`,
  `regFuncConj_hasFDerivAt`, `regFuncConj_continuous`: true smoothness of $H^\star$ ($\eta$-smooth
  w.r.t. $\|\cdot\|_{\infty, 1/x}$, $\eta M^2$-smooth w.r.t. $\|\cdot\|_\infty$) and gradient
  identity $\nabla H^\star(\theta) = \mathrm{dualMaximizer}\, x\, \eta\, \theta$.
- `fenchelConj_regFuncConj_eq`, `regularized_primal_dual_eq`: biconjugate and Fenchel duality
  between (`eq:main-dual-entropy-02`) and (`eq:main-primal-entropy`) (`main.tex:966–979`).
- `regFunc_not_stronglyConvex_l1`, `regFuncConj_not_smooth_lInf`,
  `regFuncConj_not_differentiable_of_zero_coord`: refutations of the paper's smoothness and
  strong-convexity claims (`main.tex:980–981`).
-/

public section

namespace Papers.arxiv_2310_12629

open scoped Matrix Cslib.Probability.PMF

/-! ### Discrete Pinsker Inequality via `Cslib` / `CslibFrontier` -/

/-- Construct a `PMF` from a vector `p ∈ probSimplex ι`. -/
private noncomputable def pmfOfProbSimplex {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ probSimplex ι) : PMF ι :=
  PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one])

private lemma pmfOfProbSimplex_toReal {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ probSimplex ι) (i : ι) :
    (pmfOfProbSimplex hp i).toReal = p i := by
  simp only [pmfOfProbSimplex, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 i)]

/-- Discrete Pinsker's inequality on `probSimplex (Fin n)`:
$\frac{1}{2} \|p - q\|_1^2 \le \sum_i p_i \ln(p_i / q_i)$, proved directly from
`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div` and `Cslib.Probability.PMF.dist_eq`. -/
public theorem half_l1Norm_sq_le_sum_mul_log_div {n : ℕ} {p q : Fin n → ℝ}
    (hp : p ∈ probSimplex (Fin n)) (hq : q ∈ probSimplex (Fin n))
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    (1 / 2) * (l1Norm (p - q)) ^ 2 ≤ ∑ i : Fin n, p i * Real.log (p i / q i) := by
  let P := pmfOfProbSimplex hp
  let Q := pmfOfProbSimplex hq
  have hPQ : P.support ⊆ Q.support := by
    intro i hi
    rw [PMF.mem_support_iff] at hi ⊢
    intro hQi
    apply hi
    have hq0 : q i = 0 := by
      have := congr_arg ENNReal.toReal hQi
      simpa [Q, pmfOfProbSimplex_toReal] using this
    have hp0 : p i = 0 := hsupp i hq0
    simp [P, pmfOfProbSimplex, hp0]
  have hpinsker := Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div hPQ
  have hdist : dist P Q = l1Norm (p - q) / 2 := by
    rw [Cslib.Probability.PMF.dist_eq, l1Norm_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [P, Q, pmfOfProbSimplex_toReal, Pi.sub_apply]
  have hkl : ∑ i : Fin n, (P i).toReal * Real.log ((P i).toReal / (Q i).toReal) =
      ∑ i : Fin n, p i * Real.log (p i / q i) :=
    Finset.sum_congr rfl fun i _ => by simp [P, Q, pmfOfProbSimplex_toReal]
  rw [hdist, hkl] at hpinsker
  linarith [show 2 * (l1Norm (p - q) / 2) ^ 2 = (1 / 2) * (l1Norm (p - q)) ^ 2 by ring]

/-! ### Properties of `lossSet` and `klReg` (`main.tex:865, 908–938`) -/

/-- Convexity of the bounded dual set $\mathcal{L} = \text{lossSet } x$. -/
public theorem convex_lossSet {n : ℕ} (x : Fin n → ℝ) : Convex ℝ (lossSet x) := by
  intro ℓ₁ h₁ ℓ₂ h₂ a b ha hb hab
  refine ⟨fun i => ⟨add_nonneg (mul_nonneg ha (h₁.1 i).1) (mul_nonneg hb (h₂.1 i).1), ?_⟩, ?_⟩
  · calc
      a * ℓ₁ i + b * ℓ₂ i ≤ a * dualBoundM x + b * dualBoundM x :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁.1 i).2 ha)
          (mul_le_mul_of_nonneg_left (h₂.1 i).2 hb)
      _ = (a + b) * dualBoundM x := by ring
      _ = dualBoundM x := by rw [hab, one_mul]
  · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, h₁.2, h₂.2]
    linarith

/-- Compactness of $\mathcal{L} = \text{lossSet } x$. -/
public theorem isCompact_lossSet {n : ℕ} (x : Fin n → ℝ) : IsCompact (lossSet x) := by
  have hsub : lossSet x ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) (dualBoundM x)) :=
    fun ℓ hℓ i _ => hℓ.1 i
  have hclosed : IsClosed (lossSet x) := by
    have h1 : IsClosed {ℓ : Fin n → ℝ | ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ dualBoundM x} := by
      have : {ℓ : Fin n → ℝ | ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ dualBoundM x} =
          ⋂ i, ({ℓ : Fin n → ℝ | 0 ≤ ℓ i} ∩ {ℓ : Fin n → ℝ | ℓ i ≤ dualBoundM x}) := by
        ext ℓ; simp
      rw [this]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
    have h2 : IsClosed {ℓ : Fin n → ℝ | ℓ ⬝ᵥ x = 1} := by
      have hcont : Continuous (fun ℓ : Fin n → ℝ => ℓ ⬝ᵥ x) := by
        change Continuous (fun ℓ : Fin n → ℝ => ∑ i : Fin n, ℓ i * x i)
        fun_prop
      exact isClosed_eq hcont continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- For nonnegative `x` and `ℓ ∈ lossSet x`, the coordinatewise product `i ↦ ℓ i * x i` lies
in `probSimplex (Fin n)`. -/
public theorem mul_mem_probSimplex_of_mem_lossSet {n : ℕ} {x ℓ : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hℓ : ℓ ∈ lossSet x) :
    (fun i => ℓ i * x i) ∈ probSimplex (Fin n) :=
  ⟨fun i => mul_nonneg (hℓ.1 i).1 (hx i), hℓ.2⟩

/-- When all entries of `x` are strictly positive, every `p ∈ probSimplex (Fin n)` maps to
`i ↦ p i / x i` in `lossSet x`. -/
public theorem div_mem_lossSet_of_mem_probSimplex {n : ℕ} {x p : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hp : p ∈ probSimplex (Fin n)) :
    (fun i => p i / x i) ∈ lossSet x := by
  refine ⟨fun i => ⟨div_nonneg (hp.1 i) (le_of_lt (hx i)), ?_⟩, ?_⟩
  · have hpi : p i ≤ 1 := (mem_Icc_of_mem_probSimplex hp i).2
    calc
      p i / x i ≤ 1 / x i := div_le_div_of_nonneg_right hpi (le_of_lt (hx i))
      _ ≤ dualBoundM x := one_div_le_dualBoundM (ne_of_gt (hx i))
  · simp only [dotProduct]
    have hsum : ∑ i : Fin n, p i / x i * x i = ∑ i : Fin n, p i :=
      Finset.sum_congr rfl fun i _ => div_mul_cancel₀ (p i) (ne_of_gt (hx i))
    rw [hsum, hp.2]

/-- Nonnegativity $\Delta(\ell) \ge 0$ for all $\ell \in \mathcal{L}$ (`main.tex:908–914`). -/
public theorem klReg_nonneg {n : ℕ} (hn : 0 < n) {x ℓ : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hℓ : ℓ ∈ lossSet x) :
    0 ≤ klReg x ℓ := by
  have hp : (fun i => ℓ i * x i) ∈ probSimplex (Fin n) := mul_mem_probSimplex_of_mem_lossSet hx hℓ
  have hq : (fun _ : Fin n => (1 : ℝ) / (n : ℝ)) ∈ probSimplex (Fin n) := by
    refine ⟨fun _ => by positivity, ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp [hn0]
  have hsupp : ∀ i : Fin n, (1 : ℝ) / (n : ℝ) = 0 → ℓ i * x i = 0 := fun _ h => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (ne_of_gt (div_pos one_pos hn_pos) h).elim
  have hpin := half_l1Norm_sq_le_sum_mul_log_div hp hq hsupp
  rw [klReg_eq_sum]
  have hnn : 0 ≤ (1 / 2) * (l1Norm ((fun i => ℓ i * x i) - fun _ => (1 : ℝ) / (n : ℝ))) ^ 2 := by
    positivity
  linarith

/-- Upper bound $\Delta(\ell) \le \ln n$ for all $\ell \in \mathcal{L}$ (`main.tex:934–938`). -/
public theorem klReg_le_log {n : ℕ} (hn : 0 < n) {x ℓ : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hℓ : ℓ ∈ lossSet x) :
    klReg x ℓ ≤ Real.log n := by
  have hp : (fun i => ℓ i * x i) ∈ probSimplex (Fin n) := mul_mem_probSimplex_of_mem_lossSet hx hℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [klReg_eq_sum]
  have hsplit :
      ∑ i : Fin n, (ℓ i * x i) * Real.log ((ℓ i * x i) / (1 / (n : ℝ))) =
        (∑ i : Fin n, (ℓ i * x i) * Real.log (ℓ i * x i)) + Real.log n := by
    have hterm : ∀ i : Fin n,
        (ℓ i * x i) * Real.log ((ℓ i * x i) / (1 / (n : ℝ))) =
          (ℓ i * x i) * Real.log (ℓ i * x i) + (ℓ i * x i) * Real.log n := by
      intro i
      by_cases h0 : ℓ i * x i = 0
      · simp [h0]
      · have hpos : 0 < ℓ i * x i := lt_of_le_of_ne (hp.1 i) (Ne.symm h0)
        rw [div_div_eq_mul_div, div_one, Real.log_mul (ne_of_gt hpos) (ne_of_gt hn_pos)]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
  rw [hsplit]
  have hneg : ∑ i : Fin n, (ℓ i * x i) * Real.log (ℓ i * x i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    have hmem := mem_Icc_of_mem_probSimplex hp i
    by_cases h0 : ℓ i * x i = 0
    · simp [h0]
    · have hpos : 0 < ℓ i * x i := lt_of_le_of_ne hmem.1 (Ne.symm h0)
      exact mul_nonpos_of_nonneg_of_nonpos hmem.1 (Real.log_nonpos hmem.1 hmem.2)
  linarith

/-- Continuity of `klReg x` on `Fin n → ℝ`. -/
public theorem continuous_klReg {n : ℕ} (x : Fin n → ℝ) : Continuous (klReg x) := by
  have heq : klReg x = fun ℓ =>
      ∑ i : Fin n, ((ℓ i * x i) * Real.log (ℓ i * x i) +
        (ℓ i * x i) * Real.log (n : ℝ)) := by
    ext ℓ
    rw [klReg_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hn : n = 0
    · subst hn; exact Fin.elim0 i
    · by_cases h0 : ℓ i * x i = 0
      · simp [h0]
      · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rw [div_div_eq_mul_div, div_one, Real.log_mul h0 hn0]
        ring
  rw [heq]
  have hterm : ∀ i : Fin n,
      Continuous (fun ℓ : Fin n → ℝ =>
        (ℓ i * x i) * Real.log (ℓ i * x i) + (ℓ i * x i) * Real.log (n : ℝ)) := fun i => by
    have h1 : Continuous (fun ℓ : Fin n → ℝ => ℓ i * x i) := by fun_prop
    have h2 : Continuous (fun ℓ : Fin n → ℝ => (ℓ i * x i) * Real.log (ℓ i * x i)) :=
      Real.continuous_mul_log.comp h1
    have h3 : Continuous (fun ℓ : Fin n → ℝ => (ℓ i * x i) * Real.log (n : ℝ)) := by fun_prop
    exact h2.add h3
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun ℓ : Fin n → ℝ =>
        ∑ i ∈ s, ((ℓ i * x i) * Real.log (ℓ i * x i) + (ℓ i * x i) * Real.log (n : ℝ))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : ℝ))
    | @insert a t ha ih =>
      have heq_ins : (fun ℓ : Fin n → ℝ =>
          ∑ i ∈ insert a t,
            ((ℓ i * x i) * Real.log (ℓ i * x i) + (ℓ i * x i) * Real.log (n : ℝ))) =
          fun ℓ => ((ℓ a * x a) * Real.log (ℓ a * x a) + (ℓ a * x a) * Real.log (n : ℝ)) +
            ∑ i ∈ t, ((ℓ i * x i) * Real.log (ℓ i * x i) + (ℓ i * x i) * Real.log (n : ℝ)) := by
        ext ℓ; exact Finset.sum_insert ha
      rw [heq_ins]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-! ### Closed-Form Conjugate $H^\star$, Unique Maximizer, and Weighted Smoothness -/

/-- Softmax probability weights $p^\star_i(\theta) = \frac{e^{\eta \theta_i / x_i}}
{\sum_j e^{\eta \theta_j / x_j}}$. -/
public noncomputable def softmaxWeight {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (θ : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (η * (θ i / x i)) / ∑ j : Fin n, Real.exp (η * (θ j / x j))

/-- Unique dual maximizer $\ell^\star_i(\theta) = p^\star_i(\theta) / x_i \in \mathcal{L}$
for strictly positive `x` and `η > 0`. -/
public noncomputable def dualMaximizer {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (θ : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  softmaxWeight x η θ i / x i

/-- Closed-form weighted log-sum-exp value
$\frac{1}{\eta} \ln\left(\frac{1}{n} \sum_{i=1}^n e^{\eta \theta_i / x_i}\right)$. -/
public noncomputable def logSumExpWeighted {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (θ : Fin n → ℝ) : ℝ :=
  (1 / η) * Real.log ((∑ i : Fin n, Real.exp (η * (θ i / x i))) / (n : ℝ))

/-- Explicit formula for `softmaxWeight`. -/
public theorem softmaxWeight_apply {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    softmaxWeight x η θ i =
      Real.exp (η * (θ i / x i)) / ∑ j : Fin n, Real.exp (η * (θ j / x j)) := by
  rfl

/-- Explicit formula for `dualMaximizer`. -/
public theorem dualMaximizer_apply {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    dualMaximizer x η θ i = softmaxWeight x η θ i / x i := by
  rfl

/-- Explicit formula for `logSumExpWeighted`. -/
public theorem logSumExpWeighted_eq {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (θ : Fin n → ℝ) :
    logSumExpWeighted x η θ =
      (1 / η) * Real.log ((∑ i : Fin n, Real.exp (η * (θ i / x i))) / (n : ℝ)) := by
  rfl

/-- `softmaxWeight` is strictly positive when `0 < n`. -/
public theorem softmaxWeight_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (η : ℝ) (θ : Fin n → ℝ)
    (i : Fin n) : 0 < softmaxWeight x η θ i := by
  rw [softmaxWeight_apply]
  have hZ : 0 < ∑ j : Fin n, Real.exp (η * (θ j / x j)) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
  exact div_pos (Real.exp_pos _) hZ

/-- `softmaxWeight x η θ` belongs to `probSimplex (Fin n)` when `0 < n`. -/
public theorem softmaxWeight_mem_probSimplex {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (η : ℝ)
    (θ : Fin n → ℝ) : softmaxWeight x η θ ∈ probSimplex (Fin n) := by
  have hZ : 0 < ∑ j : Fin n, Real.exp (η * (θ j / x j)) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
  refine ⟨fun i => le_of_lt (softmaxWeight_pos hn x η θ i), ?_⟩
  simp only [softmaxWeight_apply, ← Finset.sum_div, div_self (ne_of_gt hZ)]

/-- `dualMaximizer x η θ` belongs to `lossSet x` when `0 < n` and all `x i > 0`. -/
public theorem dualMaximizer_mem_lossSet {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (η : ℝ) (θ : Fin n → ℝ) :
    dualMaximizer x η θ ∈ lossSet x :=
  div_mem_lossSet_of_mem_probSimplex hx (softmaxWeight_mem_probSimplex hn x η θ)

/-- Exact Gibbs variational identity: for `0 < n`, `∀ i, 0 < x i`, `0 < η`, and every
`ℓ ∈ lossSet x`,
`logSumExpWeighted x η θ - (ℓ ⬝ᵥ θ - (1 / η) * klReg x ℓ) = (1 / η) * KL(p ‖ pStar)`. -/
public theorem logSumExpWeighted_sub_eq_kl {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∈ lossSet x) :
    logSumExpWeighted x η θ - (ℓ ⬝ᵥ θ - (1 / η) * klReg x ℓ) =
      (1 / η) * ∑ i : Fin n, (ℓ i * x i) * Real.log ((ℓ i * x i) / softmaxWeight x η θ i) := by
  have hp := mul_mem_probSimplex_of_mem_lossSet (fun i => le_of_lt (hx i)) hℓ
  set Z : ℝ := ∑ j : Fin n, Real.exp (η * (θ j / x j))
  have hZ : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hη0 : η ≠ 0 := ne_of_gt hη
  have hkl_diff :
      ∑ i : Fin n, (ℓ i * x i) * Real.log ((ℓ i * x i) / softmaxWeight x η θ i) =
        klReg x ℓ - η * (ℓ ⬝ᵥ θ) + Real.log (Z / (n : ℝ)) := by
    rw [klReg_eq_sum]
    have hterm : ∀ i : Fin n,
        (ℓ i * x i) * Real.log ((ℓ i * x i) / softmaxWeight x η θ i) =
          (ℓ i * x i) * Real.log ((ℓ i * x i) / (1 / (n : ℝ))) -
            η * (ℓ i * θ i) + (ℓ i * x i) * Real.log (Z / (n : ℝ)) := by
      intro i
      by_cases h0 : ℓ i * x i = 0
      · have hℓ0 : ℓ i = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt (hx i))
        simp [hℓ0]
      · have hpos : 0 < ℓ i * x i := lt_of_le_of_ne (hp.1 i) (Ne.symm h0)
        have hsw_pos : 0 < softmaxWeight x η θ i := softmaxWeight_pos hn x η θ i
        have hxi0 : x i ≠ 0 := ne_of_gt (hx i)
        have hlog1 : Real.log ((ℓ i * x i) / softmaxWeight x η θ i) =
            Real.log (ℓ i * x i) - η * (θ i / x i) + Real.log Z := by
          rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hsw_pos), softmaxWeight_apply,
            Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ), Real.log_exp]
          ring
        have hlog2 : Real.log ((ℓ i * x i) / (1 / (n : ℝ))) =
            Real.log (ℓ i * x i) + Real.log (n : ℝ) := by
          rw [div_div_eq_mul_div, div_one, Real.log_mul (ne_of_gt hpos) (ne_of_gt hn_pos)]
        have hlog3 : Real.log (Z / (n : ℝ)) = Real.log Z - Real.log (n : ℝ) :=
          Real.log_div (ne_of_gt hZ) (ne_of_gt hn_pos)
        rw [hlog1, hlog2, hlog3]
        have hcancel : (ℓ i * x i) * (η * (θ i / x i)) = η * (ℓ i * θ i) := by
          field_simp [hxi0]
        linarith
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp.2, one_mul]
    rfl
  rw [hkl_diff, logSumExpWeighted_eq]
  change (1 / η) * Real.log (Z / (n : ℝ)) - (ℓ ⬝ᵥ θ - (1 / η) * klReg x ℓ) =
    (1 / η) * (klReg x ℓ - η * (ℓ ⬝ᵥ θ) + Real.log (Z / (n : ℝ)))
  field_simp [hη0]
  ring

/-- At `ℓStar = dualMaximizer x η θ`, the dual objective equals `logSumExpWeighted x η θ`. -/
public theorem dualMaximizer_obj_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) :
    dualMaximizer x η θ ⬝ᵥ θ - (1 / η) * klReg x (dualMaximizer x η θ) =
      logSumExpWeighted x η θ := by
  have hmem := dualMaximizer_mem_lossSet hn hx η θ
  have hgap := logSumExpWeighted_sub_eq_kl hn hx hη θ hmem
  have hzero :
      ∑ i : Fin n, (dualMaximizer x η θ i * x i) *
        Real.log ((dualMaximizer x η θ i * x i) / softmaxWeight x η θ i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmul : dualMaximizer x η θ i * x i = softmaxWeight x η θ i :=
      div_mul_cancel₀ _ (ne_of_gt (hx i))
    rw [hmul, div_self (ne_of_gt (softmaxWeight_pos hn x η θ i)), Real.log_one, mul_zero]
  rw [hzero, mul_zero] at hgap
  linarith

/-- Quadratic growth of `(1 / η) * klReg x - (· ⬝ᵥ θ)` around `dualMaximizer x η θ` with
respect to `weightedL1Norm x`, proved from Pinsker's inequality
(`half_l1Norm_sq_le_sum_mul_log_div`). -/
public theorem klReg_quadraticGrowth_weighted {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∈ lossSet x) :
    ((1 / η) * klReg x (dualMaximizer x η θ) - dualMaximizer x η θ ⬝ᵥ θ) +
        (1 / (2 * η)) * (weightedL1Norm x (ℓ - dualMaximizer x η θ)) ^ 2 ≤
      (1 / η) * klReg x ℓ - ℓ ⬝ᵥ θ := by
  have hgap := logSumExpWeighted_sub_eq_kl hn hx hη θ hℓ
  have hobj := dualMaximizer_obj_eq hn hx hη θ
  have hp := mul_mem_probSimplex_of_mem_lossSet (fun i => le_of_lt (hx i)) hℓ
  have hq := softmaxWeight_mem_probSimplex hn x η θ
  have hsupp : ∀ i, softmaxWeight x η θ i = 0 → ℓ i * x i = 0 := fun i h =>
    (ne_of_gt (softmaxWeight_pos hn x η θ i) h).elim
  have hpin := half_l1Norm_sq_le_sum_mul_log_div hp hq hsupp
  have hnorm : l1Norm ((fun i => ℓ i * x i) - softmaxWeight x η θ) =
      weightedL1Norm x (ℓ - dualMaximizer x η θ) := by
    rw [l1Norm_eq_sum, weightedL1Norm_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, dualMaximizer_apply]
    have hxi : x i ≠ 0 := ne_of_gt (hx i)
    have hsub : ℓ i * x i - softmaxWeight x η θ i =
        x i * (ℓ i - softmaxWeight x η θ i / x i) := by field_simp [hxi]
    rw [hsub, abs_mul, abs_of_pos (hx i)]
  rw [hnorm] at hpin
  have hscaled : (1 / (2 * η)) * (weightedL1Norm x (ℓ - dualMaximizer x η θ)) ^ 2 ≤
      (1 / η) * ∑ i : Fin n, (ℓ i * x i) * Real.log ((ℓ i * x i) / softmaxWeight x η θ i) := by
    have h := mul_le_mul_of_nonneg_left hpin (le_of_lt (div_pos one_pos hη))
    have hcoeff : (1 / η) * ((1 / 2) * (weightedL1Norm x (ℓ - dualMaximizer x η θ)) ^ 2) =
        (1 / (2 * η)) * (weightedL1Norm x (ℓ - dualMaximizer x η θ)) ^ 2 := by ring
    linarith
  linarith

/-- `dualMaximizer x η θ` maximizes `ℓ ↦ ℓ ⬝ᵥ θ - (1 / η) * klReg x ℓ` over `lossSet x`. -/
public theorem dualMaximizer_isMaxOn {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∈ lossSet x) :
    ℓ ⬝ᵥ θ - (1 / η) * klReg x ℓ ≤
      dualMaximizer x η θ ⬝ᵥ θ - (1 / η) * klReg x (dualMaximizer x η θ) := by
  have hqg := klReg_quadraticGrowth_weighted hn hx hη θ hℓ
  have hnn : 0 ≤ (1 / (2 * η)) * (weightedL1Norm x (ℓ - dualMaximizer x η θ)) ^ 2 := by positivity
  linarith

/-- Uniqueness of the dual maximizer in Algorithm 1 Line 9 (`main.tex:682–685`): any `ℓ ∈ lossSet x`
maximizing `ℓ' ↦ ℓ' ⬝ᵥ θ - (1 / η) * klReg x ℓ'` equals `dualMaximizer x η θ`. -/
public theorem dualMaximizer_unique {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∈ lossSet x)
    (hopt : ∀ ℓ' ∈ lossSet x, ℓ' ⬝ᵥ θ - (1 / η) * klReg x ℓ' ≤ ℓ ⬝ᵥ θ - (1 / η) * klReg x ℓ) :
    ℓ = dualMaximizer x η θ := by
  have hqg := klReg_quadraticGrowth_weighted hn hx hη θ hℓ
  have hge := hopt (dualMaximizer x η θ) (dualMaximizer_mem_lossSet hn hx η θ)
  have hsq0 : (weightedL1Norm x (ℓ - dualMaximizer x η θ)) ^ 2 ≤ 0 := by
    have hcoeff : 0 < 1 / (2 * η) := by positivity
    nlinarith
  have hnorm0 : weightedL1Norm x (ℓ - dualMaximizer x η θ) = 0 := by
    have hnn := weightedL1Norm_nonneg (fun i => le_of_lt (hx i)) (ℓ - dualMaximizer x η θ)
    nlinarith
  rw [weightedL1Norm_eq_sum] at hnorm0
  ext i
  have hterm : x i * |(ℓ - dualMaximizer x η θ) i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (le_of_lt (hx j)) (abs_nonneg _)).mp hnorm0 i (Finset.mem_univ i)
  have habs0 : |ℓ i - dualMaximizer x η θ i| = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hx i))
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

/-- Closed-form evaluation of the conjugate $H^\star(\theta)$ when `0 < n`, `∀ i, 0 < x i`,
and `0 < η`. -/
public theorem regFuncConj_eq_logSumExp {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) :
    regFuncConj x η θ = ((logSumExpWeighted x η θ : ℝ) : EReal) := by
  have hfun : regFunc x η =
      fun ℓ => barrierFn (lossSet x) ℓ + (((1 / η) * klReg x ℓ : ℝ) : EReal) :=
    funext fun ℓ => regFunc_eq x η ℓ
  rw [regFuncConj_eq_fenchelConj, hfun,
    fenchelConj_eq_of_isMaxOn (dualMaximizer_mem_lossSet hn hx η θ)
      (fun y hy => dualMaximizer_isMaxOn hn hx hη θ hy),
    dualMaximizer_obj_eq hn hx hη θ]

/-- Real-valued form of `regFuncConj_eq_logSumExp`. -/
public theorem regFuncConj_toReal_eq_logSumExp {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) :
    (regFuncConj x η θ).toReal = logSumExpWeighted x η θ := by
  rw [regFuncConj_eq_logSumExp hn hx hη θ]
  rfl

/-- True smoothness of $H^\star$: when all `x i > 0` and `η > 0`, `(regFuncConj x η).toReal`
is `η`-smooth with respect to the weighted dual norm `weightedLInfNorm x`. -/
public theorem regFuncConj_isSmoothWrt_weighted {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) :
    IsSmoothWrt Set.univ (weightedLInfNorm x) η
      (fun θ => (regFuncConj x η θ).toReal) (dualMaximizer x η) := by
  have hfun : regFunc x η =
      fun ℓ => barrierFn (lossSet x) ℓ + (((1 / η) * klReg x ℓ : ℝ) : EReal) :=
    funext fun ℓ => regFunc_eq x η ℓ
  rw [show (fun θ => (regFuncConj x η θ).toReal) =
      (fun θ => (fenchelConj (fun ℓ => barrierFn (lossSet x) ℓ +
        (((1 / η) * klReg x ℓ : ℝ) : EReal)) θ).toReal) by
      ext θ; rw [regFuncConj_eq_fenchelConj, hfun]]
  exact fenchelConj_isSmoothWrt_of_quadraticGrowth hη
    (dotProduct_le_weightedL1Norm_mul_weightedLInfNorm hx)
    (fun θ => dualMaximizer_mem_lossSet hn hx η θ)
    (fun θ y hy => klReg_quadraticGrowth_weighted hn hx hη θ hy)

/-- True $\ell_\infty$-smoothness of $H^\star$: when all `x i > 0` and `η > 0`,
`(regFuncConj x η).toReal` is `η * (dualBoundM x) ^ 2`-smooth with respect to `lInfNorm`. -/
public theorem regFuncConj_isSmoothWrt_lInf_Msq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) :
    IsSmoothWrt Set.univ lInfNorm (η * (dualBoundM x) ^ 2)
      (fun θ => (regFuncConj x η θ).toReal) (dualMaximizer x η) := by
  intro θ _ θ' _
  have hsm := regFuncConj_isSmoothWrt_weighted hn hx hη θ (Set.mem_univ θ) θ' (Set.mem_univ θ')
  have hnorm := weightedLInfNorm_le_dualBoundM_mul_lInfNorm hx (θ' - θ)
  have hsq : weightedLInfNorm x (θ' - θ) ^ 2 ≤ (dualBoundM x * lInfNorm (θ' - θ)) ^ 2 :=
    pow_le_pow_left₀ (weightedLInfNorm_nonneg hx _) hnorm 2
  have hcoeff : η / 2 * (dualBoundM x * lInfNorm (θ' - θ)) ^ 2 =
      η * (dualBoundM x) ^ 2 / 2 * lInfNorm (θ' - θ) ^ 2 := by ring
  nlinarith

/-- Gradient identity $\nabla H^\star(\theta) = \mathrm{dualMaximizer}\, x\, \eta\, \theta$
(`main.tex:682–685`). -/
public theorem regFuncConj_hasFDerivAt {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) :
    HasFDerivAt (fun τ => (regFuncConj x η τ).toReal)
      ((dotProductBilin (Fin n) (dualMaximizer x η θ)).toContinuousLinearMap) θ := by
  have hfun : regFunc x η =
      fun ℓ => barrierFn (lossSet x) ℓ + (((1 / η) * klReg x ℓ : ℝ) : EReal) :=
    funext fun ℓ => regFunc_eq x η ℓ
  rw [show (fun τ => (regFuncConj x η τ).toReal) =
      (fun τ => (fenchelConj (fun ℓ => barrierFn (lossSet x) ℓ +
        (((1 / η) * klReg x ℓ : ℝ) : EReal)) τ).toReal) by
      ext τ; rw [regFuncConj_eq_fenchelConj, hfun]]
  exact fenchelConj_hasFDerivAt_of_quadraticGrowth hη
    (weightedLInfNorm_nonneg hx)
    (weightedLInfNorm_le_dualBoundM_mul_lInfNorm hx)
    (dotProduct_le_weightedL1Norm_mul_weightedLInfNorm hx)
    (fun τ => dualMaximizer_mem_lossSet hn hx η τ)
    (fun τ y hy => klReg_quadraticGrowth_weighted hn hx hη τ hy) θ

/-- Continuity of `θ ↦ (regFuncConj x η θ).toReal` when `0 < n`, `∀ i, 0 < x i`, `0 < η`. -/
public theorem regFuncConj_continuous {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) :
    Continuous (fun θ => (regFuncConj x η θ).toReal) :=
  continuous_iff_continuousAt.mpr fun θ => (regFuncConj_hasFDerivAt hn hx hη θ).continuousAt

/-! ### Biconjugate and Regularized Fenchel Duality (`main.tex:966–979`) -/

/-- Biconjugate identity `(regFunc x η)⋆⋆ = regFunc x η` for `0 < n`, `∀ i, 0 < x i`, `0 < η`. -/
public theorem fenchelConj_regFuncConj_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (ℓ : Fin n → ℝ) :
    fenchelConj (regFuncConj x η) ℓ = regFunc x η ℓ := by
  apply le_antisymm
  · have hle := TauCeti.fenchelConjugate_flip_fenchelConjugate_le
      (dotProductBilin (Fin n)) (regFunc x η) ℓ
    simpa only [dotProductBilin_flip] using hle
  · by_cases hℓ : ℓ ∈ lossSet x
    · rw [regFunc_of_mem hℓ]
      have hp := mul_mem_probSimplex_of_mem_lossSet (fun i => le_of_lt (hx i)) hℓ
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      -- For every `ε ∈ (0, 1)`, form interior approximation `p_ε = (1 - ε) p + ε u` and
      -- corresponding `θ_ε` so `ℓ ⬝ᵥ θ_ε - H⋆(θ_ε) ≥ (1 / η) * Δ(ℓ) + (1 / η) * log(1 - ε)`.
      have happrox : ∀ ε : ℝ, 0 < ε → ε < 1 →
          (((1 / η) * klReg x ℓ + (1 / η) * Real.log (1 - ε) : ℝ) : EReal) ≤
            fenchelConj (regFuncConj x η) ℓ := by
        intro ε hε0 hε1
        have h1m : 0 < 1 - ε := sub_pos.mpr hε1
        let pε : Fin n → ℝ := fun i => (1 - ε) * (ℓ i * x i) + ε / (n : ℝ)
        have hpε_pos : ∀ i, 0 < pε i := fun i => by
          have h1 : 0 ≤ (1 - ε) * (ℓ i * x i) := mul_nonneg (le_of_lt h1m) (hp.1 i)
          have h2 : 0 < ε / (n : ℝ) := div_pos hε0 hn_pos
          linarith
        have hpε_sum : ∑ i : Fin n, pε i = 1 := by
          simp only [pε, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          field_simp [hn0]
          ring
        let θ : Fin n → ℝ := fun i => (1 / η) * x i * Real.log ((n : ℝ) * pε i)
        have hexp_eq : ∀ i, Real.exp (η * (θ i / x i)) = (n : ℝ) * pε i := fun i => by
          have hxi0 : x i ≠ 0 := ne_of_gt (hx i)
          have hη0 : η ≠ 0 := ne_of_gt hη
          have harg : η * (θ i / x i) = Real.log ((n : ℝ) * pε i) := by
            simp only [θ]; field_simp [hxi0, hη0]
          rw [harg, Real.exp_log (mul_pos hn_pos (hpε_pos i))]
        have hsum_exp : (∑ i : Fin n, Real.exp (η * (θ i / x i))) / (n : ℝ) = 1 := by
          simp_rw [hexp_eq, ← Finset.mul_sum, hpε_sum, mul_one]
          exact div_self (ne_of_gt hn_pos)
        have hHstar0 : regFuncConj x η θ = (0 : EReal) := by
          rw [regFuncConj_eq_logSumExp hn hx hη θ, logSumExpWeighted_eq, hsum_exp, Real.log_one,
            mul_zero]
          rfl
        have hdot_ge : (1 / η) * klReg x ℓ + (1 / η) * Real.log (1 - ε) ≤ ℓ ⬝ᵥ θ := by
          have hdot_eq : ℓ ⬝ᵥ θ =
              (1 / η) * ∑ i : Fin n, (ℓ i * x i) * Real.log ((n : ℝ) * pε i) := by
            simp only [dotProduct, θ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hdot_eq, klReg_eq_sum]
          have hdiff :
              (∑ i : Fin n, (ℓ i * x i) * Real.log ((ℓ i * x i) / (1 / (n : ℝ)))) -
                (∑ i : Fin n, (ℓ i * x i) * Real.log ((n : ℝ) * pε i)) ≤
                -Real.log (1 - ε) := by
            rw [← Finset.sum_sub_distrib]
            calc
              ∑ i : Fin n, ((ℓ i * x i) * Real.log ((ℓ i * x i) / (1 / (n : ℝ))) -
                  (ℓ i * x i) * Real.log ((n : ℝ) * pε i))
                ≤ ∑ i : Fin n, (ℓ i * x i) * (-Real.log (1 - ε)) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  by_cases h0 : ℓ i * x i = 0
                  · simp [h0]
                  · have hpos : 0 < ℓ i * x i := lt_of_le_of_ne (hp.1 i) (Ne.symm h0)
                    have hle_p : (1 - ε) * (ℓ i * x i) ≤ pε i := by
                      dsimp [pε]; linarith [div_pos hε0 hn_pos]
                    have hlog_le : Real.log ((n : ℝ) * ((1 - ε) * (ℓ i * x i))) ≤
                        Real.log ((n : ℝ) * pε i) :=
                      Real.log_le_log (mul_pos hn_pos (mul_pos h1m hpos))
                        (mul_le_mul_of_nonneg_left hle_p (le_of_lt hn_pos))
                    have hlog_split :
                        Real.log ((n : ℝ) * ((1 - ε) * (ℓ i * x i))) =
                          Real.log (1 - ε) + Real.log ((ℓ i * x i) / (1 / (n : ℝ))) := by
                      rw [div_div_eq_mul_div, div_one,
                        show (n : ℝ) * ((1 - ε) * (ℓ i * x i)) =
                          (1 - ε) * ((ℓ i * x i) * (n : ℝ)) by ring,
                        Real.log_mul (ne_of_gt h1m) (ne_of_gt (mul_pos hpos hn_pos))]
                    have hlog_diff :
                        Real.log ((ℓ i * x i) / (1 / (n : ℝ))) - Real.log ((n : ℝ) * pε i) ≤
                          -Real.log (1 - ε) := by linarith
                    have := mul_le_mul_of_nonneg_left hlog_diff (le_of_lt hpos)
                    linarith
              _ = (∑ i : Fin n, ℓ i * x i) * (-Real.log (1 - ε)) := (Finset.sum_mul _ _ _).symm
              _ = -Real.log (1 - ε) := by rw [hp.2, one_mul]
          have hmul := mul_le_mul_of_nonneg_left hdiff (le_of_lt (div_pos one_pos hη))
          linarith
        have hsub := TauCeti.sub_le_fenchelConjugate (dotProductBilin (Fin n))
          (regFuncConj x η) θ ℓ
        rw [dotProductBilin_apply, dotProduct_comm θ ℓ, hHstar0, sub_zero] at hsub
        exact le_trans (by exact_mod_cast hdot_ge) hsub
      by_contra hlt
      push Not at hlt
      have hnb : fenchelConj (regFuncConj x η) ℓ ≠ ⊥ := by
        have h0 := happrox (1 / 2) (by norm_num) (by norm_num)
        intro hbot; rw [hbot] at h0; exact not_lt_of_ge h0 (EReal.bot_lt_coe _)
      have hnt : fenchelConj (regFuncConj x η) ℓ ≠ ⊤ :=
        ne_of_lt (lt_trans hlt (EReal.coe_lt_top _))
      set a : ℝ := (fenchelConj (regFuncConj x η) ℓ).toReal
      have ha_eq : (a : EReal) = fenchelConj (regFuncConj x η) ℓ := EReal.coe_toReal hnt hnb
      rw [← ha_eq] at hlt
      have hreal_lt : a < (1 / η) * klReg x ℓ := by exact_mod_cast hlt
      set δ : ℝ := (1 / η) * klReg x ℓ - a
      have hδ : 0 < δ := sub_pos.mpr hreal_lt
      let ε : ℝ := min (1 / 2) (1 - Real.exp (-(η * δ / 2)))
      have hexp_lt : Real.exp (-(η * δ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hε0 : 0 < ε := lt_min (by norm_num) (sub_pos.mpr hexp_lt)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hle_exp : Real.exp (-(η * δ / 2)) ≤ 1 - ε := by
        have : ε ≤ 1 - Real.exp (-(η * δ / 2)) := min_le_right _ _
        linarith
      have hlog_ge : -(η * δ / 2) ≤ Real.log (1 - ε) := by
        rw [← Real.log_exp (-(η * δ / 2))]
        exact Real.log_le_log (Real.exp_pos _) hle_exp
      have happ := happrox ε hε0 hε1
      rw [← ha_eq] at happ
      have happ_r : (1 / η) * klReg x ℓ + (1 / η) * Real.log (1 - ε) ≤ a := by
        exact_mod_cast happ
      have hscaled : -(δ / 2) ≤ (1 / η) * Real.log (1 - ε) := by
        have h := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt (div_pos one_pos hη))
        have hη0 : η ≠ 0 := ne_of_gt hη
        have heq : (1 / η) * -(η * δ / 2) = -(δ / 2) := by field_simp [hη0]
        linarith
      linarith
    · rw [regFunc_of_notMem hℓ, top_le_iff, EReal.eq_top_iff_forall_lt]
      intro r
      obtain ⟨L, u, hLu, huL⟩ := geometric_hahn_banach_closed_point (convex_lossSet x)
        (isCompact_lossSet x).isClosed hℓ
      let v : Fin n → ℝ := fun i => L (Pi.single i (1 : ℝ))
      have hLv : ∀ z : Fin n → ℝ, L z = z ⬝ᵥ v := by
        intro z
        have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        conv_lhs => rw [hz]
        rw [map_sum]
        simp only [dotProduct, v, map_smul, smul_eq_mul]
      have hgap : 0 < ℓ ⬝ᵥ v - u := by rw [← hLv ℓ]; linarith
      let t : ℝ := max 0 ((r + 1) / (ℓ ⬝ᵥ v - u))
      have ht : 0 ≤ t := le_max_left _ _
      have hH_le : regFuncConj x η (t • v) ≤ ((t * u : ℝ) : EReal) := by
        apply TauCeti.fenchelConjugate_le
        intro ℓ'
        by_cases hℓ' : ℓ' ∈ lossSet x
        · rw [dotProductBilin_apply, regFunc_of_mem hℓ']
          have hdot : ℓ' ⬝ᵥ (t • v) ≤ t * u := by
            rw [dotProduct_smul, smul_eq_mul]
            have h1 : ℓ' ⬝ᵥ v ≤ u := le_of_lt (hLv ℓ' ▸ hLu ℓ' hℓ')
            exact mul_le_mul_of_nonneg_left h1 ht
          have hkl : 0 ≤ (1 / η) * klReg x ℓ' :=
            mul_nonneg (le_of_lt (div_pos one_pos hη))
              (klReg_nonneg hn (fun i => le_of_lt (hx i)) hℓ')
          exact_mod_cast (show ℓ' ⬝ᵥ (t • v) - (1 / η) * klReg x ℓ' ≤ t * u by linarith)
        · rw [regFunc_of_notMem hℓ']; simp
      have hsub := TauCeti.sub_le_fenchelConjugate (dotProductBilin (Fin n))
        (regFuncConj x η) (t • v) ℓ
      rw [dotProductBilin_apply, dotProduct_comm (t • v) ℓ, dotProduct_smul, smul_eq_mul] at hsub
      have hval_ge : r + 1 ≤ t * (ℓ ⬝ᵥ v) - t * u := by
        have ht2 : (r + 1) / (ℓ ⬝ᵥ v - u) ≤ t := le_max_right _ _
        have hmul : r + 1 ≤ t * (ℓ ⬝ᵥ v - u) := (div_le_iff₀ hgap).1 ht2
        linarith
      have hlt_r : (r : EReal) < ((t * (ℓ ⬝ᵥ v) : ℝ) : EReal) - ((t * u : ℝ) : EReal) := by
        exact_mod_cast (show r < t * (ℓ ⬝ᵥ v) - t * u by linarith)
      have hmono : ((t * (ℓ ⬝ᵥ v) : ℝ) : EReal) - ((t * u : ℝ) : EReal) ≤
          ((t * (ℓ ⬝ᵥ v) : ℝ) : EReal) - regFuncConj x η (t • v) :=
        EReal.sub_le_sub le_rfl hH_le
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt_r hmono) hsub

/-- Fenchel duality between the regularized primal (`eq:main-primal-entropy`) and regularized dual
(`eq:main-dual-entropy-02`) (`main.tex:966–979`), deduced directly from Theorem 1
(`fenchel_strong_duality`). -/
public theorem regularized_primal_dual_eq {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → ℝ)}
    (hC : C.Nonempty) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) :
    (⨅ lam : C → ℝ, (barrierFn (probSimplex C) lam + regFuncConj x η (expectedComb C lam))) =
      ⨆ ℓ : Fin n → ℝ,
        (((C.inf' hC (fun c => ℓ ⬝ᵥ c) : ℝ) : EReal) - regFunc x η ℓ) := by
  classical
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let A : Matrix (Fin C.card) (Fin n) ℝ := Matrix.of fun j i => (e j).1 i
  let f : (Fin C.card → ℝ) → EReal := barrierFn (probSimplex (Fin C.card))
  let g : (Fin n → ℝ) → EReal := regFuncConj x η
  have hf_conv : Convex ℝ {p : (Fin C.card → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    have heq : {p : (Fin C.card → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)} =
        probSimplex (Fin C.card) ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨u, r⟩
      by_cases hu : u ∈ probSimplex (Fin C.card)
      · simp [f, hu]
      · simp [f, hu, not_le.mpr (EReal.coe_lt_top r)]
    rw [heq]
    exact (convex_probSimplex _).prod (convex_Ici 0)
  have hg_bot : ∀ θ, g θ ≠ ⊥ := fun θ => by
    rw [show g θ = ((logSumExpWeighted x η θ : ℝ) : EReal) from
      regFuncConj_eq_logSumExp hn hx hη θ]
    exact EReal.coe_ne_bot _
  have hg_conv : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate (dotProductBilin (Fin n)) (regFunc x η)
  have hqual : (0 : Fin n → ℝ) ∈ algInterior
      ((fun p : (Fin n → ℝ) × (Fin C.card → ℝ) => p.1 - Aᵀ *ᵥ p.2) ''
        (effectiveDomain g ×ˢ effectiveDomain f)) := by
    have hdom_g : effectiveDomain g = Set.univ := by
      ext θ
      simp only [mem_effectiveDomain_iff, Set.mem_univ, iff_true]
      rw [show g θ = ((logSumExpWeighted x η θ : ℝ) : EReal) from
        regFuncConj_eq_logSumExp hn hx hη θ]
      exact EReal.coe_lt_top _
    have hdom_f : (effectiveDomain f).Nonempty := by
      rw [effectiveDomain_barrierFn]
      have : Nonempty (Fin C.card) := Fin.pos_iff_nonempty.mp (Finset.Nonempty.card_pos hC)
      exact probSimplex_nonempty (Fin C.card)
    obtain ⟨d₀, hd₀⟩ := hdom_f
    have himg : ((fun p : (Fin n → ℝ) × (Fin C.card → ℝ) => p.1 - Aᵀ *ᵥ p.2) ''
        (effectiveDomain g ×ˢ effectiveDomain f)) = Set.univ := by
      ext u
      simp only [Set.mem_image, Set.mem_prod, hdom_g, Set.mem_univ, true_and, iff_true]
      exact ⟨(u + Aᵀ *ᵥ d₀, d₀), hd₀, add_sub_cancel_right u (Aᵀ *ᵥ d₀)⟩
    rw [himg]
    exact ⟨Set.mem_univ _, fun _ => ⟨1, zero_lt_one, fun _ _ => Set.mem_univ _⟩⟩
  have hstrong := (fenchel_strong_duality A (barrierFn_ne_bot _) hg_bot hf_conv hg_conv hqual).1
  -- Transport along `e : Fin C.card ≃ C`.
  have hprimal_eq : fenchelPrimalVal f g A =
      ⨅ lam : C → ℝ, (barrierFn (probSimplex C) lam + regFuncConj x η (expectedComb C lam)) := by
    rw [fenchelPrimalVal_eq]
    apply le_antisymm
    · refine le_iInf fun lam => ?_
      let d : Fin C.card → ℝ := lam ∘ e
      have hmem_iff : d ∈ probSimplex (Fin C.card) ↔ lam ∈ probSimplex C := by
        constructor
        · rintro ⟨hnn, hsum⟩
          refine ⟨fun c => ?_, ?_⟩
          · simpa [d] using hnn (e.symm c)
          · rw [← e.sum_comp lam]; exact hsum
        · rintro ⟨hnn, hsum⟩
          exact ⟨fun j => hnn (e j), by rw [← hsum]; exact e.sum_comp lam⟩
      have hbar : f d = barrierFn (probSimplex C) lam := by
        by_cases h : lam ∈ probSimplex C
        · rw [show f d = 0 from barrierFn_of_mem (hmem_iff.mpr h), barrierFn_of_mem h]
        · rw [show f d = ⊤ from barrierFn_of_notMem (mt hmem_iff.mp h), barrierFn_of_notMem h]
      have hAt : Aᵀ *ᵥ d = expectedComb C lam := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
          expectedComb_apply, d, Function.comp_apply]
        rw [← e.sum_comp (fun c : C => lam c * c.1 i)]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [← hbar, ← hAt]
      exact iInf_le _ d
    · refine le_iInf fun d => ?_
      let lam : C → ℝ := d ∘ e.symm
      have hmem_iff : d ∈ probSimplex (Fin C.card) ↔ lam ∈ probSimplex C := by
        constructor
        · rintro ⟨hnn, hsum⟩
          exact ⟨fun c => hnn (e.symm c), by rw [← hsum]; exact e.symm.sum_comp d⟩
        · rintro ⟨hnn, hsum⟩
          refine ⟨fun j => ?_, ?_⟩
          · simpa [lam] using hnn (e j)
          · rw [← e.symm.sum_comp d]; exact hsum
      have hbar : f d = barrierFn (probSimplex C) lam := by
        by_cases h : d ∈ probSimplex (Fin C.card)
        · rw [show f d = 0 from barrierFn_of_mem h, barrierFn_of_mem (hmem_iff.mp h)]
        · rw [show f d = ⊤ from barrierFn_of_notMem h, barrierFn_of_notMem (mt hmem_iff.mpr h)]
      have hAt : Aᵀ *ᵥ d = expectedComb C lam := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
          expectedComb_apply, lam, Function.comp_apply]
        rw [← e.sum_comp (fun c : C => d (e.symm c) * c.1 i)]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [hbar, hAt]
      exact iInf_le _ lam
  have hdual_eq : fenchelDualVal f g A =
      ⨆ ℓ : Fin n → ℝ, (((C.inf' hC (fun c => ℓ ⬝ᵥ c) : ℝ) : EReal) - regFunc x η ℓ) := by
    have : Nonempty (Fin C.card) := Fin.pos_iff_nonempty.mp (Finset.Nonempty.card_pos hC)
    rw [fenchelDualVal_eq]
    refine iSup_congr fun ℓ => ?_
    have hfstar : -fenchelConj f (-(A *ᵥ ℓ)) = ((C.inf' hC (fun c => ℓ ⬝ᵥ c) : ℝ) : EReal) := by
      rw [show fenchelConj f (-(A *ᵥ ℓ)) = maxFunc (-(A *ᵥ ℓ)) from
        fenchelConj_barrier_probSimplex_eq_maxFunc (-(A *ᵥ ℓ)), maxFunc_eq_coe_sup']
      rw [← EReal.coe_neg]
      congr 1
      apply le_antisymm
      · rw [Finset.le_inf'_iff]
        intro c hc
        have heq : -(ℓ ⬝ᵥ c) = (-(A *ᵥ ℓ)) (e.symm ⟨c, hc⟩) := by
          simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
            Equiv.apply_symm_apply]
          congr 1
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hle := Finset.le_sup' (f := -(A *ᵥ ℓ)) (Finset.mem_univ (e.symm ⟨c, hc⟩))
        linarith
      · rw [le_neg, Finset.sup'_le_iff]
        intro j _
        have heq : (-(A *ᵥ ℓ)) j = -(ℓ ⬝ᵥ (e j).1) := by
          simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply]
          congr 1
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hge := Finset.inf'_le (f := fun c => ℓ ⬝ᵥ c) (e j).2
        linarith
    rw [hfstar, fenchelConj_regFuncConj_eq hn hx hη ℓ]
  rw [← hprimal_eq, ← hdual_eq]
  exact hstrong

/-! ### Refutation of Unweighted Smoothness and Strong Convexity (`main.tex:980–981`) -/

/-- Refutation of the claim (`main.tex:980–981`) that $H^\star$ is $\eta$-smooth with respect to
the unweighted $\ell_\infty$-norm: for $n = 2$, $x = (1/10, 9/10) \in \mathcal{P}^2$, and EVERY
$\eta > 0$, `(regFuncConj x η).toReal` fails to be $\eta$-smooth with respect to `lInfNorm`. -/
public theorem regFuncConj_not_smooth_lInf {η : ℝ} (hη : 0 < η) :
    let x : Fin 2 → ℝ := ![1 / 10, 9 / 10]
    (∀ i, 0 < x i ∧ x i < 1) ∧
    ¬IsSmoothWrt Set.univ lInfNorm η
      (fun θ => (regFuncConj x η θ).toReal) (dualMaximizer x η) := by
  dsimp only
  set x : Fin 2 → ℝ := ![1 / 10, 9 / 10]
  have hx_pos : ∀ i : Fin 2, 0 < x i := fun i => by fin_cases i <;> norm_num [x]
  refine ⟨fun i => by fin_cases i <;> norm_num [x], fun hsm => ?_⟩
  let θ₀ : Fin 2 → ℝ := ![0, 0]
  let θ₁ : Fin 2 → ℝ := ![1 / η, 0]
  have h1 := hsm θ₀ (Set.mem_univ _) θ₁ (Set.mem_univ _)
  have hH0 : (regFuncConj x η θ₀).toReal = 0 := by
    rw [regFuncConj_toReal_eq_logSumExp (by norm_num) hx_pos hη θ₀, logSumExpWeighted_eq]
    norm_num [Fin.sum_univ_two, θ₀]
  have hH1 : (regFuncConj x η θ₁).toReal = (1 / η) * Real.log ((Real.exp 10 + 1) / 2) := by
    rw [regFuncConj_toReal_eq_logSumExp (by norm_num) hx_pos hη θ₁, logSumExpWeighted_eq]
    have hη0 : η ≠ 0 := ne_of_gt hη
    simp only [Fin.sum_univ_two, θ₁, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_div, mul_zero, Real.exp_zero, Nat.cast_ofNat]
    congr 3
    field_simp [hη0]
  have hgrad0 : dualMaximizer x η θ₀ 0 = 5 := by
    rw [dualMaximizer_apply, softmaxWeight_apply]
    norm_num [Fin.sum_univ_two, θ₀, x]
  have hdot : (θ₁ - θ₀) ⬝ᵥ dualMaximizer x η θ₀ = 5 / η := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, θ₁, θ₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, zero_mul, add_zero, hgrad0]
    ring
  have hnorm : lInfNorm (θ₁ - θ₀) = 1 / η := by
    have hdiff : θ₁ - θ₀ = θ₁ := by ext i; fin_cases i <;> simp [θ₁, θ₀]
    rw [lInfNorm_eq_norm, hdiff]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i
      · simp [θ₁, Real.norm_eq_abs, abs_of_pos hη]
      · change ‖(0 : ℝ)‖ ≤ 1 / η; rw [norm_zero]; positivity
    · have h0 := norm_le_pi_norm θ₁ 0
      simpa [θ₁, Real.norm_eq_abs, abs_of_pos hη] using h0
  -- Show `log ((exp 10 + 1) / 2) > 9`, whereas RHS is `5.5 / η`.
  have hlog_gt : (9 : ℝ) < Real.log ((Real.exp 10 + 1) / 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp10 : Real.exp 10 = Real.exp 9 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 9]
  have hLHS : 9 / η < (regFuncConj x η θ₁).toReal := by
    rw [hH1]
    have hmul := mul_lt_mul_of_pos_left hlog_gt (div_pos one_pos hη)
    have h9 : (1 / η) * 9 = 9 / η := by ring
    linarith
  have hRHS : (regFuncConj x η θ₀).toReal + (θ₁ - θ₀) ⬝ᵥ dualMaximizer x η θ₀ +
      η / 2 * lInfNorm (θ₁ - θ₀) ^ 2 = (11 / 2) / η := by
    rw [hH0, hdot, hnorm]
    have hη0 : η ≠ 0 := ne_of_gt hη
    field_simp [hη0]
    ring
  have hcontra : 9 / η < (11 / 2) / η := by linarith
  have hmul := (div_lt_div_iff_of_pos_right hη).mp hcontra
  linarith

/-- Refutation of the claim (`main.tex:980`) that $H = I_{\mathcal{L}} + \frac{1}{\eta}\Delta$ is
$(1/\eta)$-strongly convex with respect to the unweighted $\ell_1$-norm: for $n = 2$,
$x = (1/10, 9/10) \in \mathcal{P}^2$, and EVERY $\eta > 0$, midpoint $(1/\eta)$-strong convexity
of $\frac{1}{\eta}\Delta$ on $\mathcal{L}$ with respect to `l1Norm` fails. -/
public theorem regFunc_not_stronglyConvex_l1 {η : ℝ} (hη : 0 < η) :
    let x : Fin 2 → ℝ := ![1 / 10, 9 / 10]
    ∃ ℓ₁ ∈ lossSet x, ∃ ℓ₂ ∈ lossSet x,
      ¬((1 / η) * klReg x (((1 / 2 : ℝ) • ℓ₁) + ((1 / 2 : ℝ) • ℓ₂)) ≤
        (1 / 2) * ((1 / η) * klReg x ℓ₁) + (1 / 2) * ((1 / η) * klReg x ℓ₂) -
          (1 / (8 * η)) * (l1Norm (ℓ₂ - ℓ₁)) ^ 2) := by
  dsimp only
  set x : Fin 2 → ℝ := ![1 / 10, 9 / 10]
  have hx_pos : ∀ i : Fin 2, 0 < x i := fun i => by fin_cases i <;> norm_num [x]
  let ℓ₁ : Fin 2 → ℝ := ![5, 5 / 9]
  let ℓ₂ : Fin 2 → ℝ := ![10, 0]
  have hM : dualBoundM x = 10 := by
    apply le_antisymm
    · refine dualBoundM_le_of_forall (by norm_num) fun i _ => ?_
      fin_cases i <;> norm_num [x]
    · simpa [x] using one_div_le_dualBoundM (x := x) (i := 0) (by norm_num [x])
  have hℓ₁ : ℓ₁ ∈ lossSet x := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [ℓ₁, hM]
    · norm_num [dotProduct, Fin.sum_univ_two, ℓ₁, x]
  have hℓ₂ : ℓ₂ ∈ lossSet x := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [ℓ₂, hM]
    · norm_num [dotProduct, Fin.sum_univ_two, ℓ₂, x]
  refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun hsc => ?_⟩
  have hmid_mem : (1 / 2 : ℝ) • ℓ₁ + (1 / 2 : ℝ) • ℓ₂ ∈ lossSet x :=
    convex_lossSet x hℓ₁ hℓ₂ (by norm_num) (by norm_num) (by norm_num)
  have hmid_nn : 0 ≤ (1 / η) * klReg x ((1 / 2 : ℝ) • ℓ₁ + (1 / 2 : ℝ) • ℓ₂) :=
    mul_nonneg (le_of_lt (div_pos one_pos hη))
      (klReg_nonneg (by norm_num) (fun i => le_of_lt (hx_pos i)) hmid_mem)
  have hkl₁ : klReg x ℓ₁ = 0 := by
    rw [klReg_eq_sum]
    norm_num [Fin.sum_univ_two, ℓ₁, x]
  have hkl₂ : klReg x ℓ₂ = Real.log 2 := by
    rw [klReg_eq_sum]
    norm_num [Fin.sum_univ_two, ℓ₂, x]
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hl1 : 5 ≤ l1Norm (ℓ₂ - ℓ₁) := by
    rw [l1Norm_eq_sum]
    simp only [Fin.sum_univ_two, Pi.sub_apply, ℓ₁, ℓ₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : |(10 : ℝ) - 5| = 5 := by norm_num
    have h2 : 0 ≤ |(0 : ℝ) - 5 / 9| := abs_nonneg _
    linarith
  have hl1_sq : (25 : ℝ) ≤ (l1Norm (ℓ₂ - ℓ₁)) ^ 2 := by nlinarith
  have hRHS_neg :
      (1 / 2) * ((1 / η) * klReg x ℓ₁) + (1 / 2) * ((1 / η) * klReg x ℓ₂) -
        (1 / (8 * η)) * (l1Norm (ℓ₂ - ℓ₁)) ^ 2 < 0 := by
    rw [hkl₁, hkl₂]
    have hη_inv : 0 < 1 / η := div_pos one_pos hη
    have h1 : (1 / 2) * ((1 / η) * Real.log 2) < (1 / 2) * (1 / η) := by nlinarith
    have h2 : (25 / 8) * (1 / η) ≤ (1 / (8 * η)) * (l1Norm (ℓ₂ - ℓ₁)) ^ 2 := by
      have hcoeff : (1 / (8 * η)) = (1 / 8) * (1 / η) := by ring
      rw [hcoeff]
      nlinarith
    linarith
  linarith

/-- Non-differentiability of $H^\star$ when a coordinate of `x` is zero: for $n = 2$,
$x = (0, 1)$, and any $\eta \in \mathbb{R}$, we have $H^\star(\theta) = \max(\theta_0, 0) +
\theta_1 - \frac{\ln 2}{\eta}$, which is not Fréchet differentiable at `0`. -/
public theorem regFuncConj_not_differentiable_of_zero_coord (η : ℝ) :
    let x : Fin 2 → ℝ := ![0, 1]
    (∀ θ : Fin 2 → ℝ,
      (regFuncConj x η θ).toReal = max (θ 0) 0 + θ 1 - (1 / η) * Real.log 2) ∧
    ¬DifferentiableAt ℝ (fun θ => (regFuncConj x η θ).toReal) (0 : Fin 2 → ℝ) := by
  dsimp only
  set x : Fin 2 → ℝ := ![0, 1]
  have hM : dualBoundM x = 1 := by
    apply le_antisymm
    · refine dualBoundM_le_of_forall zero_le_one fun i hi => ?_
      fin_cases i
      · exact (hi (by simp [x])).elim
      · norm_num [x]
    · simpa [x] using one_div_le_dualBoundM (x := x) (i := 1) (by norm_num [x])
  have hloss_iff : ∀ ℓ : Fin 2 → ℝ, ℓ ∈ lossSet x ↔ 0 ≤ ℓ 0 ∧ ℓ 0 ≤ 1 ∧ ℓ 1 = 1 := by
    intro ℓ
    constructor
    · rintro ⟨hb, hdot⟩
      have h1 : ℓ 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two, x] using hdot
      exact ⟨(hb 0).1, hM ▸ (hb 0).2, h1⟩
    · rintro ⟨h0l, h0u, h1⟩
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact ⟨h0l, hM.symm ▸ h0u⟩
        · change 0 ≤ ℓ 1 ∧ ℓ 1 ≤ dualBoundM x; rw [h1, hM]; exact ⟨zero_le_one, le_rfl⟩
      · simp [dotProduct, Fin.sum_univ_two, x, h1]
  have hkl_const : ∀ ℓ ∈ lossSet x, klReg x ℓ = Real.log 2 := by
    intro ℓ hℓ
    have h1 : ℓ 1 = 1 := ((hloss_iff ℓ).mp hℓ).2.2
    rw [klReg_eq_sum]
    norm_num [Fin.sum_univ_two, x, h1]
  have hformula : ∀ θ : Fin 2 → ℝ,
      (regFuncConj x η θ).toReal = max (θ 0) 0 + θ 1 - (1 / η) * Real.log 2 := by
    intro θ
    let ℓStar : Fin 2 → ℝ := ![if 0 ≤ θ 0 then 1 else 0, 1]
    have hℓStar : ℓStar ∈ lossSet x := by
      rw [hloss_iff]
      refine ⟨?_, ?_, by simp [ℓStar]⟩ <;> dsimp [ℓStar] <;> split_ifs <;> norm_num
    have hval : regFuncConj x η θ =
        ((max (θ 0) 0 + θ 1 - (1 / η) * Real.log 2 : ℝ) : EReal) := by
      apply le_antisymm
      · apply TauCeti.fenchelConjugate_le
        intro ℓ
        by_cases hℓ : ℓ ∈ lossSet x
        · rw [dotProductBilin_apply, regFunc_of_mem hℓ, hkl_const ℓ hℓ]
          obtain ⟨h0l, h0u, h1⟩ := (hloss_iff ℓ).mp hℓ
          have hdot : ℓ ⬝ᵥ θ = ℓ 0 * θ 0 + θ 1 := by
            simp [dotProduct, Fin.sum_univ_two, h1]
          have hbound : ℓ 0 * θ 0 ≤ max (θ 0) 0 := by
            by_cases hθ : 0 ≤ θ 0
            · rw [max_eq_left hθ]
              nlinarith
            · rw [max_eq_right (le_of_not_ge hθ)]
              nlinarith
          exact_mod_cast (show ℓ ⬝ᵥ θ - (1 / η) * Real.log 2 ≤
            max (θ 0) 0 + θ 1 - (1 / η) * Real.log 2 by linarith)
        · rw [regFunc_of_notMem hℓ]; simp
      · have hsub := TauCeti.sub_le_fenchelConjugate (dotProductBilin (Fin 2))
          (regFunc x η) ℓStar θ
        rw [dotProductBilin_apply, regFunc_of_mem hℓStar, hkl_const ℓStar hℓStar] at hsub
        have hdot : ℓStar ⬝ᵥ θ = max (θ 0) 0 + θ 1 := by
          simp only [dotProduct, Fin.sum_univ_two, ℓStar, Matrix.cons_val_zero, Matrix.cons_val_one,
            one_mul]
          split_ifs with hθ
          · rw [one_mul, max_eq_left hθ]
          · rw [zero_mul, max_eq_right (le_of_not_ge hθ)]
        rw [hdot] at hsub
        exact hsub
    rw [hval]
    rfl
  refine ⟨hformula, fun hdiff => ?_⟩
  -- Restrict to the 1D ray `t ↦ ![t, 0]`: `t ↦ max t 0 - c` is not differentiable at 0.
  let e : ℝ →L[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun t => ![t, 0]
        map_add' := fun a b => by ext i; fin_cases i <;> simp
        map_smul' := fun a b => by ext i; fin_cases i <;> simp })
  have hcomp : DifferentiableAt ℝ ((fun θ => (regFuncConj x η θ).toReal) ∘ e) 0 := by
    have he0 : e 0 = 0 := map_zero e
    have hdiff' : DifferentiableAt ℝ (fun θ => (regFuncConj x η θ).toReal) (e 0) := by
      rw [he0]; exact hdiff
    exact hdiff'.comp 0 e.differentiableAt
  have hcomp_eq : ((fun θ => (regFuncConj x η θ).toReal) ∘ e) =
      fun t : ℝ => max t 0 - (1 / η) * Real.log 2 := by
    ext t
    simp [Function.comp_apply, hformula, e]
  rw [hcomp_eq] at hcomp
  have hd := hcomp.hasDerivAt
  have hpos : HasDerivWithinAt (fun t : ℝ => max t 0 - (1 / η) * Real.log 2) 1
      (Set.Ioi 0) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => t - (1 / η) * Real.log 2) 1 (Set.Ioi 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).sub_const ((1 / η) * Real.log 2) |>.hasDerivWithinAt
    refine h1.congr (fun t ht => ?_) (by simp)
    rw [max_eq_left (le_of_lt ht)]
  have hneg : HasDerivWithinAt (fun t : ℝ => max t 0 - (1 / η) * Real.log 2) 0
      (Set.Iio 0) 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => -(1 / η) * Real.log 2) 0 (Set.Iio 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (-(1 / η) * Real.log 2)).hasDerivWithinAt
    refine h0.congr (fun t ht => ?_) (by simp)
    rw [max_eq_right (le_of_lt ht)]; ring
  have hd1 : deriv (fun t : ℝ => max t 0 - (1 / η) * Real.log 2) 0 = 1 :=
    (uniqueDiffWithinAt_Ioi 0).eq_deriv (Set.Ioi 0) (hd.hasDerivWithinAt (s := Set.Ioi 0)) hpos
  have hd0 : deriv (fun t : ℝ => max t 0 - (1 / η) * Real.log 2) 0 = 0 :=
    (uniqueDiffWithinAt_Iio 0).eq_deriv (Set.Iio 0) (hd.hasDerivWithinAt (s := Set.Iio 0)) hneg
  linarith

end Papers.arxiv_2310_12629
