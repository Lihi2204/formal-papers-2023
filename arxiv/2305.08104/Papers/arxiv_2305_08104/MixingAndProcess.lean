module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Aritra Mitra, George J.
   Pappas, "Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
   Markovian Sampling", arXiv:2305.08104 (v1), https://arxiv.org/abs/2305.08104v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08104.ChannelAndProbability
public import Papers.arxiv_2305_08104.MDPFoundations
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Geometric Mixing, TD Mixing Time, and the QFedTD Stochastic Process

Constructs the geometric mixing bounds, temporal-difference mixing time $\tau_\epsilon$, and
joint multi-agent Markovian–quantized–erasure probability space for `QFedTD` (`arXiv:2305.08104v1`):

1. **Dobrushin contraction and geometric total-variation mixing**: explicit contraction factor
   $1 - |S|\varepsilon_0$ for strictly positive stochastic matrices and exponential convergence
   $d_{\mathrm{TV}}((P_\mu^k)_s, \pi) \le C \rho^k$ ($\rho \in [0, 1)$) for irreducible, aperiodic
   finite stochastic matrices (`exists_geom_tvDistVec_pow_le`).
2. **Conditional TD expectation and mixing time $\tau_\epsilon$**: $k$-step conditional expected
   TD update direction `condTDDir`, total-variation error bound `norm_condTDDir_sub_steadyTDDir_le`,
   mixing time predicate `IsTDMixingTime` and infimum `tdMixingTime`, well-definedness for all
   $\epsilon > 0$, and logarithmic scaling $\tau_\epsilon \le K \log(1 / \epsilon)$
   (`exists_tdMixingTime_le_mul_log`).
3. **Joint `QFedTD` stochastic process**: canonical path law `agentTrajMeasure` via
   `TauCeti.Probability.markovChainLaw`, independent multi-agent trajectory, quantization, and
   Bernoulli erasure product measure `qfedTDMeasure`, recursive `QFedTD` iterates
   `qfedTDIterate`, and Markov conditional expectation identities.

## Main declarations

- `tvDistVec_vecMul_le_of_pos`, `exists_geom_tvDistVec_pow_le`.
- `condTDDir`, `norm_condTDDir_sub_steadyTDDir_le`, `IsTDMixingTime`, `tdMixingTime`,
  `isTDMixingTime_tdMixingTime`, `exists_tdMixingTime_le_mul_log`.
- `mrpKernel`, `agentTrajMeasure`, `jointTrajMeasure`, `fullQuantMeasure`, `fullErasureMeasure`,
  `QFedTDProbSpace`, `qfedTDMeasure`, `obsAt`, `aggDirAt`, `qfedTDIterate`, `localTDAt`,
  `quantTDAt`, `steadyFedDirAt`, `psiAt`, `δSqAt`, `δDiffSqAt`,
  `agentTrajMeasure_integral_tdDir_eq_condTDDir`,
  `agentTrajMeasure_integral_prefix_shift_tdDir`, `summable_pow_mul_mrpReward`,
  `policyValue_eq_integral_tsum`.

## Source correspondence

Corresponds to `ExtendedTechnicalReport.tex` (`arXiv:2305.08104v1`):
- , , : `mrpKernel`,
  `agentTrajMeasure`, `jointTrajMeasure`, `fullQuantMeasure`, `fullErasureMeasure`,
  `QFedTDProbSpace`, `qfedTDMeasure`, `obsAt`, `aggDirAt`, `qfedTDIterate`, `localTDAt`,
  `quantTDAt`, `policyValue_eq_integral_tsum`.
- , : `exists_geom_tvDistVec_pow_le`, `condTDDir`,
  `norm_condTDDir_sub_steadyTDDir_le`, `IsTDMixingTime`, `tdMixingTime`,
  `isTDMixingTime_tdMixingTime`, `exists_tdMixingTime_le_mul_log`.
- , : `steadyFedDirAt`, `psiAt`, `δSqAt`, `δDiffSqAt`,
  `agentTrajMeasure_integral_prefix_shift_tdDir`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2305_08104

/-! ### 1. Dobrushin Contraction & Geometric Mixing -/

section GeometricMixing

variable {S : Type*} [Fintype S]

/-- **Dobrushin total-variation contraction** for a stochastic matrix $Q$ whose entries are
uniformly bounded below by $\varepsilon_0 \ge 0$: whenever $\sum_x \mu(x) = \sum_x \nu(x)$,
$d_{\mathrm{TV}}(\mu Q, \nu Q) \le (1 - |S|\varepsilon_0)\,d_{\mathrm{TV}}(\mu, \nu)$. -/
theorem tvDistVec_vecMul_le_of_pos {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    {ε₀ : ℝ} (hε₀ : ∀ x y : S, ε₀ ≤ Q x y) {μ ν : S → ℝ}
    (heq : ∑ x : S, μ x = ∑ x : S, ν x) :
    tvDistVec (μ ᵥ* Q) (ν ᵥ* Q) ≤ (1 - (Fintype.card S : ℝ) * ε₀) * tvDistVec μ ν := by
  let R : Matrix S S ℝ := fun x y ↦ Q x y - ε₀
  have hR_nonneg : ∀ x y : S, 0 ≤ R x y := fun x y ↦ sub_nonneg.mpr (hε₀ x y)
  have hR_row : ∀ x : S, ∑ y : S, R x y = 1 - (Fintype.card S : ℝ) * ε₀ := fun x ↦ by
    simp [R, Finset.sum_sub_distrib, hQ.row_sum x, mul_comm]
  have hdiff_zero : ∑ x : S, (μ x - ν x) = 0 := by
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have hentry (y : S) :
      (μ ᵥ* Q) y - (ν ᵥ* Q) y = ∑ x : S, (μ x - ν x) * R x y := by
    simp only [Matrix.vecMul, dotProduct, R, ← Finset.sum_sub_distrib, ← sub_mul]
    calc
      ∑ x : S, (μ x - ν x) * Q x y
          = ∑ x : S, ((μ x - ν x) * (Q x y - ε₀) + (μ x - ν x) * ε₀) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : S, (μ x - ν x) * (Q x y - ε₀) + (∑ x : S, (μ x - ν x)) * ε₀ := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ x : S, (μ x - ν x) * (Q x y - ε₀) := by rw [hdiff_zero, zero_mul, add_zero]
  have hsum :
      ∑ y : S, |(μ ᵥ* Q) y - (ν ᵥ* Q) y| ≤
        (1 - (Fintype.card S : ℝ) * ε₀) * ∑ x : S, |μ x - ν x| := by
    calc
      ∑ y : S, |(μ ᵥ* Q) y - (ν ᵥ* Q) y|
          = ∑ y : S, |∑ x : S, (μ x - ν x) * R x y| :=
            Finset.sum_congr rfl fun y _ ↦ congrArg abs (hentry y)
      _ ≤ ∑ y : S, ∑ x : S, |(μ x - ν x) * R x y| :=
            Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : S, ∑ y : S, |μ x - ν x| * R x y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hR_nonneg x y)]
      _ = ∑ x : S, |μ x - ν x| * ∑ y : S, R x y :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (1 - (Fintype.card S : ℝ) * ε₀) * ∑ x : S, |μ x - ν x| := by
            simp_rw [hR_row, ← Finset.sum_mul, mul_comm]
  simp only [tvDistVec_apply]
  calc
    (1 / 2 : ℝ) * ∑ y : S, |(μ ᵥ* Q) y - (ν ᵥ* Q) y|
        ≤ (1 / 2 : ℝ) * ((1 - (Fintype.card S : ℝ) * ε₀) * ∑ x : S, |μ x - ν x|) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (1 - (Fintype.card S : ℝ) * ε₀) * ((1 / 2 : ℝ) * ∑ x : S, |μ x - ν x|) := by ring

private lemma row_isProbDist_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (s : S) : IsProbDist (P s) :=
  ⟨hP.nonneg s, hP.row_sum s⟩

/-- **Geometric total-variation mixing** under Assumption 1: every irreducible, aperiodic
row-stochastic matrix $P_\mu$ on a nonempty finite state space converges exponentially fast in total
variation to its stationary distribution $\pi$. -/
theorem exists_geom_tvDistVec_pow_le [DecidableEq S] [Nonempty S] {Pμ : Matrix S S ℝ}
    (hP : IsStochasticMatrix Pμ) (hIrr : Pμ.IsIrreducible) (hAp : Pμ.IsAperiodic)
    {π : S → ℝ} (hπ : IsStationaryMeasure Pμ π) (hπ_prob : IsProbDist π) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, ρ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ (k : ℕ) (s : S), tvDistVec ((Pμ ^ k) s) π ≤ C * ρ ^ k := by
  have hPrim : Pμ.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic Pμ).mpr ⟨hIrr, hAp⟩
  obtain ⟨n₀, hn₀_pos, hn₀_entry⟩ := hPrim.exists_pos_pow
  let Q : Matrix S S ℝ := Pμ ^ n₀
  have hQ : IsStochasticMatrix Q := hP.pow n₀
  have hQ_stat : IsStationaryMeasure Q π := hπ.pow n₀
  let ε₀ : ℝ :=
    (Finset.univ : Finset (S × S)).inf' Finset.univ_nonempty fun p ↦ Q p.1 p.2
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hn₀_entry p.1 p.2
  have hε₀_le : ∀ x y : S, ε₀ ≤ Q x y := fun x y ↦
    Finset.inf'_le (fun p : S × S ↦ Q p.1 p.2) (Finset.mem_univ (x, y))
  let δ : ℝ := (Fintype.card S : ℝ) * ε₀
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < δ := mul_pos hcard_pos hε₀_pos
  have hδ_le_one : δ ≤ 1 := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    calc
      δ = ∑ _y : S, ε₀ := by simp [δ, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y : S, Q x₀ y := Finset.sum_le_sum fun y _ ↦ hε₀_le x₀ y
      _ = 1 := hQ.row_sum x₀
  have hblock (q : ℕ) (s : S) : tvDistVec ((Pμ ^ (q * n₀)) s) π ≤ (1 - δ) ^ q := by
    induction q with
    | zero =>
      simp only [Nat.zero_mul, pow_zero]
      exact tvDistVec_le_one (row_isProbDist_of_isStochasticMatrix (hP.pow 0) s) hπ_prob
    | succ q ih =>
      have hmul_row : (Pμ ^ ((q + 1) * n₀)) s = ((Pμ ^ (q * n₀)) s) ᵥ* Q := by
        rw [Nat.add_mul, Nat.one_mul, pow_add]
        ext y
        simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct]
      have hsum_eq : ∑ x : S, (Pμ ^ (q * n₀)) s x = ∑ x : S, π x := by
        rw [(hP.pow (q * n₀)).row_sum s, hπ_prob.sum_eq_one]
      rw [hmul_row, ← (isStationaryMeasure_iff Q π).mp hQ_stat]
      calc
        tvDistVec (((Pμ ^ (q * n₀)) s) ᵥ* Q) (π ᵥ* Q)
            ≤ (1 - δ) * tvDistVec ((Pμ ^ (q * n₀)) s) π :=
              tvDistVec_vecMul_le_of_pos hQ hε₀_le hsum_eq
        _ ≤ (1 - δ) * (1 - δ) ^ q :=
              mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ_le_one)
        _ = (1 - δ) ^ (q + 1) := (pow_succ' (1 - δ) q).symm
  let r : ℝ := max (1 - δ) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt_one : r < 1 := max_lt (by linarith) (by norm_num)
  have hn₀_cast_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
  let ρ : ℝ := r ^ ((1 : ℝ) / (n₀ : ℝ))
  have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg hr_pos.le _
  have hρ_lt_one : ρ < 1 := Real.rpow_lt_one hr_pos.le hr_lt_one (by positivity)
  have hρ_pow_n₀ : ρ ^ n₀ = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    have hne : (n₀ : ℝ) ≠ 0 := hn₀_cast_pos.ne'
    simp [hne]
  refine ⟨r⁻¹, inv_pos.mpr hr_pos, ρ, ⟨hρ_nonneg, hρ_lt_one⟩, fun k s ↦ ?_⟩
  let q : ℕ := k / n₀
  have hq_le : q * n₀ ≤ k := Nat.div_mul_le_self k n₀
  have hk_le : k ≤ (q + 1) * n₀ := by
    dsimp [q]
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ k hn₀_pos).le
  have hanti : tvDistVec ((Pμ ^ k) s) π ≤ tvDistVec ((Pμ ^ (q * n₀)) s) π := by
    have hdirac : ∀ t : ℕ, (Pμ ^ t) s = Pi.single s (1 : ℝ) ᵥ* (Pμ ^ t) := fun t ↦ by
      ext y
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [hdirac k, hdirac (q * n₀)]
    exact hP.tvDistVec_vecMul_pow_antitone hπ (Pi.single s 1) hq_le
  have hpow_le : (1 - δ) ^ q ≤ r ^ q :=
    pow_le_pow_left₀ (sub_nonneg.mpr hδ_le_one) (le_max_left _ _) q
  have hρ_mono : ρ ^ ((q + 1) * n₀) ≤ ρ ^ k :=
    pow_le_pow_of_le_one hρ_nonneg hρ_lt_one.le hk_le
  have hr_eq : r ^ q = r⁻¹ * ρ ^ ((q + 1) * n₀) := by
    rw [pow_mul', hρ_pow_n₀, pow_succ', ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
  calc
    tvDistVec ((Pμ ^ k) s) π
        ≤ tvDistVec ((Pμ ^ (q * n₀)) s) π := hanti
    _ ≤ (1 - δ) ^ q := hblock q s
    _ ≤ r ^ q := hpow_le
    _ = r⁻¹ * ρ ^ ((q + 1) * n₀) := hr_eq
    _ ≤ r⁻¹ * ρ ^ k := mul_le_mul_of_nonneg_left hρ_mono (inv_nonneg.mpr hr_pos.le)

end GeometricMixing

/-! ### 2. Conditional TD Expectation & Mixing Time -/

section TDMixingTime

variable {S : Type*} {m : ℕ}

/-- $k$-step conditional expected $\mathrm{TD}(0)$ update direction starting from state $s_0$:
$\mathbb{E}[\mathbf{g}(\theta, o_k) \mid s_0 = s_0] = \sum_{s, s'} (P_\mu^k)_{s_0, s} P_\mu(s, s')\,
\mathbf{g}(\theta, (s, r_\mu(s), s'))$. -/
noncomputable def condTDDir [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ)
    (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (k : ℕ) (s₀ : S)
    (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∑ s : S, (Pμ ^ k) s₀ s • ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s')

/-- Definitional unfolding of `condTDDir`. -/
lemma condTDDir_def [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (k : ℕ) (s₀ : S) (θ : EuclideanSpace ℝ (Fin m)) :
    condTDDir Φ Pμ rμ γ k s₀ θ =
      ∑ s : S, (Pμ ^ k) s₀ s • ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s') :=
  rfl

/-- Total-variation error bound between `condTDDir` and `steadyTDDir`. -/
theorem norm_condTDDir_sub_steadyTDDir_le [Fintype S] [DecidableEq S] {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) {Pμ : Matrix S S ℝ} (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s : S, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (π : S → ℝ) (k : ℕ) (s₀ : S)
    (θ : EuclideanSpace ℝ (Fin m)) :
    ‖condTDDir Φ Pμ rμ γ k s₀ θ - steadyTDDir Φ Pμ rμ γ π θ‖ ≤
      4 * max 1 rbar * (‖θ‖ + 1) * tvDistVec ((Pμ ^ k) s₀) π := by
  let gavg (s : S) : EuclideanSpace ℝ (Fin m) :=
    ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s')
  have hgavg_norm (s : S) : ‖gavg s‖ ≤ 2 * ‖θ‖ + rbar := by
    calc
      ‖gavg s‖ ≤ ∑ s' : S, ‖Pμ s s' • tdDir Φ γ θ (s, rμ s, s')‖ := norm_sum_le _ _
      _ = ∑ s' : S, Pμ s s' * ‖tdDir Φ γ θ (s, rμ s, s')‖ := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hP.nonneg s s')]
      _ ≤ ∑ s' : S, Pμ s s' * (2 * ‖θ‖ + rbar) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (norm_tdDir_le hΦ hγ₀ hγ₁ θ (hr s)) (hP.nonneg s s')
      _ = 2 * ‖θ‖ + rbar := by rw [← Finset.sum_mul, hP.row_sum s, one_mul]
  have hdiff :
      condTDDir Φ Pμ rμ γ k s₀ θ - steadyTDDir Φ Pμ rμ γ π θ =
        ∑ s : S, ((Pμ ^ k) s₀ s - π s) • gavg s := by
    rw [condTDDir_def, steadyTDDir_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ (sub_smul _ _ _).symm
  have hbound1 :
      ‖condTDDir Φ Pμ rμ γ k s₀ θ - steadyTDDir Φ Pμ rμ γ π θ‖ ≤
        2 * (2 * ‖θ‖ + rbar) * tvDistVec ((Pμ ^ k) s₀) π := by
    rw [hdiff]
    calc
      ‖∑ s : S, ((Pμ ^ k) s₀ s - π s) • gavg s‖
          ≤ ∑ s : S, ‖((Pμ ^ k) s₀ s - π s) • gavg s‖ := norm_sum_le _ _
      _ = ∑ s : S, |(Pμ ^ k) s₀ s - π s| * ‖gavg s‖ := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ s : S, |(Pμ ^ k) s₀ s - π s| * (2 * ‖θ‖ + rbar) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hgavg_norm s) (abs_nonneg _)
      _ = 2 * (2 * ‖θ‖ + rbar) * tvDistVec ((Pμ ^ k) s₀) π := by
            rw [← Finset.sum_mul, tvDistVec_apply]
            ring
  have hlin : 2 * ‖θ‖ + rbar ≤ 2 * max 1 rbar * (‖θ‖ + 1) := by
    have h1 : (1 : ℝ) ≤ max 1 rbar := le_max_left _ _
    have hr1 : rbar ≤ max 1 rbar := le_max_right _ _
    nlinarith [norm_nonneg θ]
  have htv_nn : 0 ≤ tvDistVec ((Pμ ^ k) s₀) π := tvDistVec_nonneg _ _
  calc
    ‖condTDDir Φ Pμ rμ γ k s₀ θ - steadyTDDir Φ Pμ rμ γ π θ‖
        ≤ 2 * (2 * ‖θ‖ + rbar) * tvDistVec ((Pμ ^ k) s₀) π := hbound1
    _ ≤ 2 * (2 * max 1 rbar * (‖θ‖ + 1)) * tvDistVec ((Pμ ^ k) s₀) π :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by norm_num)) htv_nn
    _ = 4 * max 1 rbar * (‖θ‖ + 1) * tvDistVec ((Pμ ^ k) s₀) π := by ring

/-- Mixing-time predicate: $\tau \ge 1$ is a valid $\epsilon$-mixing time for the TD update
direction if for every $k \ge \tau$, initial post-transition state $s_1 \in S$, and parameter
$\theta \in \mathbb{R}^m$,
$\|\mathbb{E}[\mathbf{g}(\theta, o_k) \mid o_0] - \bar{\mathbf{g}}(\theta)\| \le
\epsilon (\|\theta\| + 1)$. -/
def IsTDMixingTime [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) (τ : ℕ) (ε : ℝ) : Prop :=
  1 ≤ τ ∧ ∀ k : ℕ, τ ≤ k → ∀ (s₁ : S) (θ : EuclideanSpace ℝ (Fin m)),
    ‖condTDDir Φ Pμ rμ γ (k - 1) s₁ θ - steadyTDDir Φ Pμ rμ γ π θ‖ ≤ ε * (‖θ‖ + 1)

/-- Canonical minimum $\epsilon$-mixing time $\tau_\epsilon$ for the TD update direction. -/
noncomputable def tdMixingTime [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ)
    (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {τ : ℕ | IsTDMixingTime Φ Pμ rμ γ π τ ε}

/-- Definitional unfolding of `tdMixingTime`. -/
lemma tdMixingTime_def [Fintype S] [DecidableEq S] (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ) (ε : ℝ) :
    tdMixingTime Φ Pμ rμ γ π ε = sInf {τ : ℕ | IsTDMixingTime Φ Pμ rμ γ π τ ε} :=
  rfl

/-- Under Assumption 1, `tdMixingTime Φ Pμ rμ γ π ε` satisfies `IsTDMixingTime` for every
$\epsilon > 0$. -/
theorem isTDMixingTime_tdMixingTime [Fintype S] [DecidableEq S] [Nonempty S]
    {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) {Pμ : Matrix S S ℝ}
    (hP : IsStochasticMatrix Pμ) (hIrr : Pμ.IsIrreducible) (hAp : Pμ.IsAperiodic)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s : S, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {π : S → ℝ} (hπ : IsStationaryMeasure Pμ π) (hπ_prob : IsProbDist π)
    {ε : ℝ} (hε : 0 < ε) :
    IsTDMixingTime Φ Pμ rμ γ π (tdMixingTime Φ Pμ rμ γ π ε) ε := by
  obtain ⟨C, hC_pos, ρ, ⟨hρ_nn, hρ_lt⟩, hgeom⟩ :=
    exists_geom_tvDistVec_pow_le hP hIrr hAp hπ hπ_prob
  let M : ℝ := 4 * max 1 rbar * C
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ max 1 rbar := le_max_left _ _
    positivity
  have ht : Tendsto (fun j : ℕ ↦ M * ρ ^ j) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul M
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ε hε
  have hex : ∃ τ : ℕ, IsTDMixingTime Φ Pμ rμ γ π τ ε := by
    refine ⟨N + 1, by omega, fun k hk s₁ θ ↦ ?_⟩
    have hj : N ≤ k - 1 := by omega
    have hρ_pow : ρ ^ (k - 1) ≤ ρ ^ N := pow_le_pow_of_le_one hρ_nn hρ_lt.le hj
    have hN_le : M * ρ ^ N ≤ ε := by
      have hdist := (hN N le_rfl).le
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_pos.le (pow_nonneg hρ_nn N))] at
        hdist
    calc
      ‖condTDDir Φ Pμ rμ γ (k - 1) s₁ θ - steadyTDDir Φ Pμ rμ γ π θ‖
          ≤ 4 * max 1 rbar * (‖θ‖ + 1) * tvDistVec ((Pμ ^ (k - 1)) s₁) π :=
            norm_condTDDir_sub_steadyTDDir_le hΦ hP hr hγ₀ hγ₁ π (k - 1) s₁ θ
      _ ≤ 4 * max 1 rbar * (‖θ‖ + 1) * (C * ρ ^ (k - 1)) := by
            have h1 : 0 ≤ 4 * max 1 rbar * (‖θ‖ + 1) := by
              have : (1 : ℝ) ≤ max 1 rbar := le_max_left _ _
              positivity
            exact mul_le_mul_of_nonneg_left (hgeom (k - 1) s₁) h1
      _ = (M * ρ ^ (k - 1)) * (‖θ‖ + 1) := by dsimp [M]; ring
      _ ≤ (M * ρ ^ N) * (‖θ‖ + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_pow hM_pos.le) (by positivity)
      _ ≤ ε * (‖θ‖ + 1) := mul_le_mul_of_nonneg_right hN_le (by positivity)
  exact Nat.sInf_mem (show {τ : ℕ | IsTDMixingTime Φ Pμ rμ γ π τ ε}.Nonempty from hex)

/-- **Logarithmic mixing-time upper bound**: under Assumption 1, there exists a
constant $K \ge 1$ independent of $\epsilon$ such that $\tau_\epsilon \le K \log(1 / \epsilon)$
for all $\epsilon \in (0, 1 / 2]$. -/
theorem exists_tdMixingTime_le_mul_log [Fintype S] [DecidableEq S] [Nonempty S]
    {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) {Pμ : Matrix S S ℝ}
    (hP : IsStochasticMatrix Pμ) (hIrr : Pμ.IsIrreducible) (hAp : Pμ.IsAperiodic)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s : S, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {π : S → ℝ} (hπ : IsStationaryMeasure Pμ π) (hπ_prob : IsProbDist π) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (tdMixingTime Φ Pμ rμ γ π ε : ℝ) ≤ K * Real.log (1 / ε) := by
  obtain ⟨C, hC_pos, ρ, ⟨hρ_nn, hρ_lt⟩, hgeom⟩ :=
    exists_geom_tvDistVec_pow_le hP hIrr hAp hπ hπ_prob
  let ρ₁ : ℝ := max ρ (1 / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ₁_lt : ρ₁ < 1 := max_lt hρ_lt (by norm_num)
  have hinv_gt : 1 < 1 / ρ₁ := one_lt_one_div hρ₁_pos hρ₁_lt
  have hlog_ρ₁_pos : 0 < Real.log (1 / ρ₁) := Real.log_pos hinv_gt
  let M₁ : ℝ := max (4 * max 1 rbar * C) 1
  have hM₁_ge_one : 1 ≤ M₁ := le_max_right _ _
  have hlog_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := (Real.log M₁ / Real.log 2 + 1) / Real.log (1 / ρ₁) + 2 / Real.log 2
  refine ⟨max 1 c₁, le_max_left _ _, fun ε hε hε_half ↦ ?_⟩
  have htwo_le : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hlog_eps_ge : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) htwo_le
  have hlog_eps_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le hlog_two_pos hlog_eps_ge
  let x : ℝ := Real.log (M₁ / ε) / Real.log (1 / ρ₁)
  let N : ℕ := Nat.ceil x
  have hM₁_div_pos : 0 < M₁ / ε := div_pos (by positivity) hε
  have hN_ge : x ≤ (N : ℝ) := Nat.le_ceil x
  have hN_lt : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by
    have : 1 ≤ M₁ / ε := (le_div_iff₀ hε).mpr (by nlinarith)
    exact div_nonneg (Real.log_nonneg this) hlog_ρ₁_pos.le)
  have hmix : IsTDMixingTime Φ Pμ rμ γ π (N + 1) ε := by
    refine ⟨by omega, fun k hk s₁ θ ↦ ?_⟩
    have hj : N ≤ k - 1 := by omega
    have hρ_pow : ρ ^ (k - 1) ≤ ρ₁ ^ N :=
      (pow_le_pow_left₀ hρ_nn (le_max_left _ _) (k - 1)).trans
        (pow_le_pow_of_le_one hρ₁_pos.le hρ₁_lt.le hj)
    have hρ₁_N : ρ₁ ^ N ≤ ε / M₁ := by
      rw [← Real.rpow_natCast]
      have hlog_eq : Real.log (ρ₁ ^ (N : ℝ)) = -(N : ℝ) * Real.log (1 / ρ₁) := by
        rw [Real.log_rpow hρ₁_pos, Real.log_div one_ne_zero hρ₁_pos.ne', Real.log_one]
        ring
      have hneg_le : -(N : ℝ) * Real.log (1 / ρ₁) ≤ Real.log (ε / M₁) := by
        have hmul : x * Real.log (1 / ρ₁) ≤ (N : ℝ) * Real.log (1 / ρ₁) :=
          mul_le_mul_of_nonneg_right hN_ge hlog_ρ₁_pos.le
        have hxmul : x * Real.log (1 / ρ₁) = Real.log (M₁ / ε) :=
          div_mul_cancel₀ _ hlog_ρ₁_pos.ne'
        rw [hxmul] at hmul
        have hinv_log : Real.log (ε / M₁) = -Real.log (M₁ / ε) := by
          rw [Real.log_div hε.ne' (by positivity), Real.log_div (by positivity) hε.ne']
          ring
        linarith
      rw [← Real.exp_log (Real.rpow_pos_of_pos hρ₁_pos _),
        ← Real.exp_log (div_pos hε (by positivity)), hlog_eq]
      exact Real.exp_le_exp.mpr hneg_le
    calc
      ‖condTDDir Φ Pμ rμ γ (k - 1) s₁ θ - steadyTDDir Φ Pμ rμ γ π θ‖
          ≤ 4 * max 1 rbar * (‖θ‖ + 1) * tvDistVec ((Pμ ^ (k - 1)) s₁) π :=
            norm_condTDDir_sub_steadyTDDir_le hΦ hP hr hγ₀ hγ₁ π (k - 1) s₁ θ
      _ ≤ 4 * max 1 rbar * (‖θ‖ + 1) * (C * ρ ^ (k - 1)) := by
            have h1 : 0 ≤ 4 * max 1 rbar * (‖θ‖ + 1) := by
              have : (1 : ℝ) ≤ max 1 rbar := le_max_left _ _
              positivity
            exact mul_le_mul_of_nonneg_left (hgeom (k - 1) s₁) h1
      _ = (4 * max 1 rbar * C) * ρ ^ (k - 1) * (‖θ‖ + 1) := by ring
      _ ≤ M₁ * ρ₁ ^ N * (‖θ‖ + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (le_max_left _ _) hρ_pow (pow_nonneg hρ_nn _) (by positivity)
      _ ≤ M₁ * (ε / M₁) * (‖θ‖ + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ₁_N (by positivity))
              (by positivity)
      _ = ε * (‖θ‖ + 1) := by
            rw [mul_div_cancel₀ _ (by positivity)]
  have htau_le : (tdMixingTime Φ Pμ rμ γ π ε : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.sInf_le hmix
  have hlog_split : Real.log (M₁ / ε) = Real.log M₁ + Real.log (1 / ε) := by
    rw [Real.log_div (by positivity) hε.ne', Real.log_div one_ne_zero hε.ne', Real.log_one]
    ring
  have hlog_M₁_le : Real.log M₁ ≤ (Real.log M₁ / Real.log 2) * Real.log (1 / ε) := by
    calc
      Real.log M₁ = (Real.log M₁ / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog_two_pos.ne').symm
      _ ≤ (Real.log M₁ / Real.log 2) * Real.log (1 / ε) :=
        mul_le_mul_of_nonneg_left hlog_eps_ge
          (div_nonneg (Real.log_nonneg hM₁_ge_one) hlog_two_pos.le)
  have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (1 / ε) := by
    calc
      (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog_two_pos.ne').symm
      _ ≤ (2 / Real.log 2) * Real.log (1 / ε) :=
        mul_le_mul_of_nonneg_left hlog_eps_ge (by positivity)
  have hc₁_bound : x + 2 ≤ c₁ * Real.log (1 / ε) := by
    dsimp [c₁, x]
    rw [hlog_split, add_div]
    have hdiv1 :
        Real.log M₁ / Real.log (1 / ρ₁) ≤
          ((Real.log M₁ / Real.log 2) / Real.log (1 / ρ₁)) * Real.log (1 / ε) := by
      calc
        Real.log M₁ / Real.log (1 / ρ₁)
            ≤ ((Real.log M₁ / Real.log 2) * Real.log (1 / ε)) / Real.log (1 / ρ₁) :=
              div_le_div_of_nonneg_right hlog_M₁_le hlog_ρ₁_pos.le
        _ = ((Real.log M₁ / Real.log 2) / Real.log (1 / ρ₁)) * Real.log (1 / ε) := by ring
    have hdiv2 :
        Real.log (1 / ε) / Real.log (1 / ρ₁) = (1 / Real.log (1 / ρ₁)) * Real.log (1 / ε) := by
      ring
    calc
      Real.log M₁ / Real.log (1 / ρ₁) + Real.log (1 / ε) / Real.log (1 / ρ₁) + 2
          ≤ ((Real.log M₁ / Real.log 2) / Real.log (1 / ρ₁)) * Real.log (1 / ε) +
              (1 / Real.log (1 / ρ₁)) * Real.log (1 / ε) +
              (2 / Real.log 2) * Real.log (1 / ε) := by linarith
      _ = ((Real.log M₁ / Real.log 2 + 1) / Real.log (1 / ρ₁) + 2 / Real.log 2) *
            Real.log (1 / ε) := by ring
  calc
    (tdMixingTime Φ Pμ rμ γ π ε : ℝ) ≤ (N : ℝ) + 1 := htau_le
    _ ≤ x + 2 := by linarith
    _ ≤ c₁ * Real.log (1 / ε) := hc₁_bound
    _ ≤ max 1 c₁ * Real.log (1 / ε) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_eps_pos.le

end TDMixingTime

/-! ### 3. Joint QFedTD Stochastic Process -/

section QFedTDProcess

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Markov transition kernel `ProbabilityTheory.Kernel S S` induced by a finite row-stochastic
matrix $P_\mu$. -/
noncomputable def mrpKernel (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) : Kernel S S :=
  let f : S → S → ℝ≥0 := fun s s' ↦ ⟨Pμ s s', hP.nonneg s s'⟩
  let M : Matrix.rowStochastic ℝ≥0 S :=
    ⟨f, (isStochasticMatrix_iff_mem_rowStochastic _).mp
      ⟨fun _ _ ↦ zero_le, fun s ↦ NNReal.eq (by
        have hsum : ((∑ y : S, f s y : ℝ≥0) : ℝ) = ∑ y : S, Pμ s y := by
          induction (Finset.univ : Finset S) using Finset.induction_on with
          | empty => simp
          | @insert a s' ha ih =>
            rw [Finset.sum_insert ha, NNReal.coe_add, ih, Finset.sum_insert ha]; rfl
        rw [hsum, hP.row_sum s, NNReal.coe_one])⟩⟩
  Matrix.rowStochastic.toKernel M

/-- `mrpKernel Pμ hP` is a Markov kernel. -/
instance instIsMarkovKernelMrpKernel (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) :
    IsMarkovKernel (mrpKernel Pμ hP) := by
  dsimp [mrpKernel]
  infer_instance

/-- The transition matrix of `mrpKernel Pμ hP` has real entries equal to $P_\mu$. -/
lemma mrpKernel_toMatrix_real (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (s s' : S) :
    ((mrpKernel Pμ hP).toMatrix s s' : ℝ) = Pμ s s' := by
  rw [mrpKernel, Matrix.rowStochastic.toMatrix_toKernel]
  rfl

/-- Single-agent Markov chain path law started from $s_0 \in S$. -/
noncomputable def agentTrajMeasure (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (s₀ : S) :
    Measure (ℕ → S) :=
  markovChainLaw (Measure.dirac s₀) (mrpKernel Pμ hP)

/-- `agentTrajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAgentTrajMeasure (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (s₀ : S) : IsProbabilityMeasure (agentTrajMeasure Pμ hP s₀) := by
  dsimp [agentTrajMeasure]
  infer_instance

/-- Joint path measure across $N$ independent agents interacting with $P_\mu$ from $s_0$. -/
noncomputable def jointTrajMeasure (N : ℕ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (s₀ : S) : Measure (Fin N → ℕ → S) :=
  Measure.infinitePi fun _ : Fin N ↦ agentTrajMeasure Pμ hP s₀

/-- Definitional unfolding of `jointTrajMeasure`. -/
lemma jointTrajMeasure_def (N : ℕ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (s₀ : S) :
    jointTrajMeasure N Pμ hP s₀ = Measure.infinitePi fun _ : Fin N ↦ agentTrajMeasure Pμ hP s₀ :=
  rfl

/-- `jointTrajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureJointTrajMeasure (N : ℕ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (s₀ : S) :
    IsProbabilityMeasure (jointTrajMeasure N Pμ hP s₀) := by
  dsimp [jointTrajMeasure]
  infer_instance

/-- Full time-indexed product quantization noise measure across $N$ agents. -/
noncomputable def fullQuantMeasure (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq) :
    Measure (ℕ → Fin N → Ωq) :=
  Measure.infinitePi fun _ : ℕ ↦ agentQuantMeasure N μq

/-- Definitional unfolding of `fullQuantMeasure`. -/
lemma fullQuantMeasure_def (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq) :
    fullQuantMeasure N μq = Measure.infinitePi fun _ : ℕ ↦ agentQuantMeasure N μq :=
  rfl

/-- `fullQuantMeasure` is a probability measure whenever `μq` is. -/
instance instIsProbabilityMeasureFullQuantMeasure (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq]
    (μq : Measure Ωq) [IsProbabilityMeasure μq] :
    IsProbabilityMeasure (fullQuantMeasure N μq) := by
  dsimp [fullQuantMeasure]
  infer_instance

/-- Full time-indexed product Bernoulli erasure measure across $N$ agents. -/
noncomputable def fullErasureMeasure (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (ℕ → Fin N → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ agentErasureMeasure N p hp0 hp1

/-- Definitional unfolding of `fullErasureMeasure`. -/
lemma fullErasureMeasure_def (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fullErasureMeasure N p hp0 hp1 =
      Measure.infinitePi fun _ : ℕ ↦ agentErasureMeasure N p hp0 hp1 :=
  rfl

/-- `fullErasureMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFullErasureMeasure (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (fullErasureMeasure N p hp0 hp1) := by
  dsimp [fullErasureMeasure]
  infer_instance

/-- Joint sample space $\Omega = S^{\mathrm{Fin}\,N \times \mathbb{N}} \times
\Omega_q^{\mathbb{N} \times \mathrm{Fin}\,N} \times \mathrm{Bool}^{\mathbb{N} \times
\mathrm{Fin}\,N}$ carrying the Markovian trajectories, quantization randomness, and Bernoulli
packet-drop processes. -/
abbrev QFedTDProbSpace (N : ℕ) (S Ωq : Type*) : Type _ :=
  (Fin N → ℕ → S) × (ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool)

/-- Joint probability measure for `QFedTD` combining independent Markovian trajectories,
independent quantization noise, and independent Bernoulli erasure channels. -/
noncomputable def qfedTDMeasure (N : ℕ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : Measure (QFedTDProbSpace N S Ωq) :=
  (jointTrajMeasure N Pμ hP s₀).prod
    ((fullQuantMeasure N μq).prod (fullErasureMeasure N p hp0 hp1))

/-- Definitional unfolding of `qfedTDMeasure`. -/
lemma qfedTDMeasure_def (N : ℕ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 =
      (jointTrajMeasure N Pμ hP s₀).prod
        ((fullQuantMeasure N μq).prod (fullErasureMeasure N p hp0 hp1)) :=
  rfl

/-- `qfedTDMeasure` is a probability measure. -/
instance instIsProbabilityMeasureQFedTDMeasure (N : ℕ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq)
    [IsProbabilityMeasure μq] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  dsimp [qfedTDMeasure]
  infer_instance

/-- Observation tuple $o_{i,k} = (s_{i,k}, R_\mu(s_{i,k}), s_{i,k+1})$ of agent $i$ at step $k$. -/
def obsAt {N : ℕ} {Ωq : Type*} (rμ : S → ℝ) (ω : QFedTDProbSpace N S Ωq) (i : Fin N) (k : ℕ) :
    S × ℝ × S :=
  (ω.1 i k, rμ (ω.1 i k), ω.1 i (k + 1))

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `obsAt`. -/
lemma obsAt_def {N : ℕ} {Ωq : Type*} (rμ : S → ℝ) (ω : QFedTDProbSpace N S Ωq) (i : Fin N)
    (k : ℕ) :
    obsAt rμ ω i k = (ω.1 i k, rμ (ω.1 i k), ω.1 i (k + 1)) :=
  rfl

/-- Server-aggregated update vector $\mathbf{v}_k(\theta) = \frac{1}{N} \sum_{i=1}^N b_{i,k}\,
\mathcal{Q}(\mathbf{g}_{i,k}(\theta, o_{i,k}))$ evaluated at an arbitrary parameter $\theta$. -/
noncomputable def aggDirAt {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (ω : QFedTDProbSpace N S Ωq) (k : ℕ) (θ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N,
    erasureIndicator (ω.2.2 k i) • Q (tdDir Φ γ θ (obsAt rμ ω i k)) (ω.2.1 k i)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `aggDirAt`. -/
lemma aggDirAt_def {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (ω : QFedTDProbSpace N S Ωq) (k : ℕ) (θ : EuclideanSpace ℝ (Fin m)) :
    aggDirAt Φ rμ γ Q ω k θ =
      ((N : ℝ)⁻¹) • ∑ i : Fin N,
        erasureIndicator (ω.2.2 k i) • Q (tdDir Φ γ θ (obsAt rμ ω i k)) (ω.2.1 k i) :=
  rfl

/-- Recursive `QFedTD` iterate sequence $\theta_k(\omega)$ starting from $\theta_0$ with constant
step-size $\alpha$: $\theta_{k+1} = \theta_k + \alpha \mathbf{v}_k(\theta_k)$. -/
noncomputable def qfedTDIterate {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ)
    (γ : ℝ) (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    ℕ → QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m)
  | 0, _ => θ₀
  | k + 1, ω =>
    qfedTDIterate Φ rμ γ Q θ₀ α k ω +
      α • aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional base case `qfedTDIterate ... 0 ω = θ₀`. -/
@[simp, grind =]
lemma qfedTDIterate_zero {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ω : QFedTDProbSpace N S Ωq) :
    qfedTDIterate Φ rμ γ Q θ₀ α 0 ω = θ₀ :=
  rfl

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional recursive step `qfedTDIterate ... (k + 1) ω`. -/
@[simp, grind =]
lemma qfedTDIterate_succ {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) (ω : QFedTDProbSpace N S Ωq) :
    qfedTDIterate Φ rμ γ Q θ₀ α (k + 1) ω =
      qfedTDIterate Φ rμ γ Q θ₀ α k ω +
        α • aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) :=
  rfl

/-- Local $\mathrm{TD}(0)$ direction $\mathbf{g}_{i,k}(\theta_k)$ of agent $i$ at step $k$. -/
noncomputable def localTDAt {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ω : QFedTDProbSpace N S Ωq) (i : Fin N) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `localTDAt`. -/
lemma localTDAt_def {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ω : QFedTDProbSpace N S Ωq) (i : Fin N) (k : ℕ) :
    localTDAt Φ rμ γ Q θ₀ α ω i k =
      tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k) :=
  rfl

/-- Quantized local direction $\mathbf{h}_{i,k}(\theta_k) = \mathcal{Q}(\mathbf{g}_{i,k}(\theta_k))$
of agent $i$ at step $k$. -/
noncomputable def quantTDAt {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ω : QFedTDProbSpace N S Ωq) (i : Fin N) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  Q (localTDAt Φ rμ γ Q θ₀ α ω i k) (ω.2.1 k i)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `quantTDAt`. -/
lemma quantTDAt_def {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ω : QFedTDProbSpace N S Ωq) (i : Fin N) (k : ℕ) :
    quantTDAt Φ rμ γ Q θ₀ α ω i k = Q (localTDAt Φ rμ γ Q θ₀ α ω i k) (ω.2.1 k i) :=
  rfl

/-- Erasure-weighted steady-state direction $\bar{\mathbf{g}}_N(\theta_k) =
\frac{1}{N}\sum_{i=1}^N b_{i,k} \bar{\mathbf{g}}(\theta_k)$. -/
noncomputable def steadyFedDirAt {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ)
    (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ω : QFedTDProbSpace N S Ωq) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N,
    erasureIndicator (ω.2.2 k i) • steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `steadyFedDirAt`. -/
lemma steadyFedDirAt_def {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ)
    (Pμ : Matrix S S ℝ) (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ω : QFedTDProbSpace N S Ωq) (k : ℕ) :
    steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k =
      ((N : ℝ)⁻¹) • ∑ i : Fin N,
        erasureIndicator (ω.2.2 k i) • steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω) :=
  rfl

/-- Residual pairing $\psi_k = \langle \mathbf{v}_k - \bar{\mathbf{g}}_N(\theta_k),
\theta_k - \theta^* \rangle$. -/
noncomputable def psiAt {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (θStar : EuclideanSpace ℝ (Fin m))
    (ω : QFedTDProbSpace N S Ωq) (k : ℕ) : ℝ :=
  ⟪aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) -
      steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k,
    qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `psiAt`. -/
lemma psiAt_def {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (rμ : S → ℝ) (γ : ℝ) (π : S → ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (θStar : EuclideanSpace ℝ (Fin m))
    (ω : QFedTDProbSpace N S Ωq) (k : ℕ) :
    psiAt Φ Pμ rμ γ π Q θ₀ α θStar ω k =
      ⟪aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) -
          steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k,
        qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ :=
  rfl

/-- Squared parameter error $\delta_k^2 = \|\theta^* - \theta_k\|^2$. -/
noncomputable def δSqAt {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (θStar : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (ω : QFedTDProbSpace N S Ωq) : ℝ :=
  ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω‖ ^ 2

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `δSqAt`. -/
lemma δSqAt_def {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (θStar : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (ω : QFedTDProbSpace N S Ωq) :
    δSqAt Φ rμ γ Q θ₀ α θStar k ω = ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω‖ ^ 2 :=
  rfl

/-- Squared $\tau$-step iterate displacement $\delta_{k,\tau}^2 = \|\theta_k - \theta_{k-\tau}\|^2$.
-/
noncomputable def δDiffSqAt {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k τ : ℕ) (ω : QFedTDProbSpace N S Ωq) : ℝ :=
  ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `δDiffSqAt`. -/
lemma δDiffSqAt_def {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k τ : ℕ) (ω : QFedTDProbSpace N S Ωq) :
    δDiffSqAt Φ rμ γ Q θ₀ α k τ ω =
      ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 :=
  rfl

/-- Expectation of `tdDir Φ γ θ (traj k, rμ (traj k), traj (k + 1))` under
`agentTrajMeasure Pμ hP s₀` equals `condTDDir Φ Pμ rμ γ k s₀ θ`. -/
theorem agentTrajMeasure_integral_tdDir_eq_condTDDir {m : ℕ} (Φ : Matrix S (Fin m) ℝ)
    (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) (γ : ℝ) (k : ℕ) (s₀ : S)
    (θ : EuclideanSpace ℝ (Fin m)) :
    ∫ traj : ℕ → S, tdDir Φ γ θ (traj k, rμ (traj k), traj (k + 1))
      ∂agentTrajMeasure Pμ hP s₀ = condTDDir Φ Pμ rμ γ k s₀ θ := by
  let κ := mrpKernel Pμ hP
  have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac s₀) κ k
  have hmeas_pair : Measurable (fun traj : ℕ → S ↦ (traj k, traj (k + 1))) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  have hmeas_f : Measurable (fun p : S × S ↦ tdDir Φ γ θ (p.1, rμ p.1, p.2)) :=
    measurable_of_finite _
  have hmap := integral_map (μ := agentTrajMeasure Pμ hP s₀) hmeas_pair.aemeasurable
    hmeas_f.aestronglyMeasurable
  change ∫ traj : ℕ → S, (fun p : S × S ↦ tdDir Φ γ θ (p.1, rμ p.1, p.2)) (traj k, traj (k + 1))
    ∂agentTrajMeasure Pμ hP s₀ = _
  rw [← hmap, agentTrajMeasure, hpair,
    integral_fintype (Integrable.of_finite : Integrable _ _)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hmass :
      ((((κ ^ k : Kernel S S) ∘ₘ Measure.dirac s₀) ⊗ₘ κ).real {(s, s')}) =
        (Pμ ^ k) s₀ s * Pμ s s' := by
    have hset : ({(s, s')} : Set (S × S)) = {s} ×ˢ {s'} := Set.singleton_prod_singleton.symm
    rw [Measure.real, hset,
      Measure.compProd_apply_prod (measurableSet_singleton s) (measurableSet_singleton s')]
    have hconst : ∀ x ∈ ({s} : Set S), κ x {s'} = κ s {s'} := fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
    rw [setLIntegral_congr_fun (measurableSet_singleton s) hconst,
      MeasureTheory.setLIntegral_const, Measure.dirac_bind (Kernel.measurable _),
      ENNReal.toReal_mul]
    have hpow_entry (n : ℕ) : ∀ a b : S, ((κ.toMatrix ^ n) a b : ℝ) = (Pμ ^ n) a b := by
      induction n with
      | zero =>
        intro a b
        by_cases hab : a = b <;> simp [hab]
      | succ n ih =>
        intro a b
        simp only [pow_succ, Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [ih a j, mrpKernel_toMatrix_real]
    have h1 : (((κ ^ k : Kernel S S) s₀) {s}).toReal = (Pμ ^ k) s₀ s := by
      rw [← Kernel.coe_toMatrix_apply, Kernel.toMatrix_pow, ENNReal.coe_toReal]
      exact hpow_entry k s₀ s
    have h2 : (κ s {s'}).toReal = Pμ s s' := by
      rw [← Kernel.coe_toMatrix_apply, ENNReal.coe_toReal]
      exact mrpKernel_toMatrix_real Pμ hP s s'
    rw [h1, h2, mul_comm]
  rw [Measure.markovChainLaw_map_eval]
  exact hmass

/-- Markov conditioning identity for `agentTrajMeasure`: for any function `F` depending only on
the prefix `(traj 0, …, traj d)` and `k ≥ d`, integrating `⟪F (prefix), tdDir Φ γ (G (prefix))
(traj k, rμ (traj k), traj (k + 1))⟫` replaces `tdDir` by `condTDDir Φ Pμ rμ γ (k - d) (traj d)`.
-/
theorem agentTrajMeasure_integral_prefix_shift_tdDir {m : ℕ} (Φ : Matrix S (Fin m) ℝ)
    (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) (γ : ℝ) (s₀ : S)
    {d k : ℕ} (hdk : d ≤ k)
    (F G : (Fin (d + 1) → S) → EuclideanSpace ℝ (Fin m)) :
    ∫ traj : ℕ → S,
      ⟪F (fun i : Fin (d + 1) ↦ traj i.1),
        tdDir Φ γ (G (fun i : Fin (d + 1) ↦ traj i.1)) (traj k, rμ (traj k), traj (k + 1))⟫_ℝ
      ∂agentTrajMeasure Pμ hP s₀ =
    ∫ traj : ℕ → S,
      ⟪F (fun i : Fin (d + 1) ↦ traj i.1),
        condTDDir Φ Pμ rμ γ (k - d) (traj d) (G (fun i : Fin (d + 1) ↦ traj i.1))⟫_ℝ
      ∂agentTrajMeasure Pμ hP s₀ := by
  have : Nonempty S := ⟨s₀⟩
  let κ := mrpKernel Pμ hP
  let pre : (ℕ → S) → (Fin (d + 1) → S) := fun traj i ↦ traj i.1
  have hpre_meas : Measurable pre := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hshift_meas : Measurable ((shift S)^[d]) := measurable_shift_iterate d
  let H : (Fin (d + 1) → S) × (ℕ → S) → ℝ := fun p ↦
    ⟪F p.1, tdDir Φ γ (G p.1) (p.2 (k - d), rμ (p.2 (k - d)), p.2 (k - d + 1))⟫_ℝ
  have hH_meas : Measurable H := by
    have h1 : Measurable F := measurable_of_finite _
    have hG : Measurable G := measurable_of_finite _
    have hs : Measurable (fun p : (Fin (d + 1) → S) × (ℕ → S) ↦ p.2 (k - d)) :=
      (measurable_pi_apply (k - d)).comp measurable_snd
    have hs' : Measurable (fun p : (Fin (d + 1) → S) × (ℕ → S) ↦ p.2 (k - d + 1)) :=
      (measurable_pi_apply (k - d + 1)).comp measurable_snd
    have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × (S × S) ↦
        tdDir Φ γ q.1 (q.2.1, rμ q.2.1, q.2.2)) := by
      refine measurable_from_prod_countable_left fun p ↦ ?_
      have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦
          tdDir Φ γ θ (p.1, rμ p.1, p.2)) := by
        rw [funext fun θ ↦ tdDir_def Φ γ θ _]
        fun_prop
      exact hcont.measurable
    have h2 : Measurable (fun p : (Fin (d + 1) → S) × (ℕ → S) ↦
        tdDir Φ γ (G p.1) (p.2 (k - d), rμ (p.2 (k - d)), p.2 (k - d + 1))) :=
      hstep.comp ((hG.comp measurable_fst).prodMk (hs.prodMk hs'))
    exact continuous_inner.measurable.comp ((h1.comp measurable_fst).prodMk h2)
  have hrewL :
      (fun traj : ℕ → S ↦
        ⟪F (pre traj), tdDir Φ γ (G (pre traj)) (traj k, rμ (traj k), traj (k + 1))⟫_ℝ) =
      fun traj ↦ H (pre traj, (shift S)^[d] traj) := by
    ext traj
    dsimp [H]
    have hk1 : (shift S)^[d] traj (k - d) = traj k := by
      simp only [shift_iterate_apply]
      congr 1
      omega
    have hk2 : (shift S)^[d] traj (k - d + 1) = traj (k + 1) := by
      simp only [shift_iterate_apply]
      congr 1
      omega
    rw [hk1, hk2]
  have hjoint := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (Measure.dirac s₀) κ d
  have hH_int : Integrable H
      (((markovChainLaw (Measure.dirac s₀) κ).map pre) ⊗ₘ
        κ.markovChainKernel.comap (fun w : Fin (d + 1) → S ↦ w (Fin.last d))
          (measurable_pi_apply _)) := by
    let B_F : ℝ := (Finset.univ : Finset (Fin (d + 1) → S)).sup' Finset.univ_nonempty
      fun u ↦ ‖F u‖
    let B_g : ℝ := (Finset.univ : Finset ((Fin (d + 1) → S) × S × S)).sup' Finset.univ_nonempty
      fun q ↦ ‖tdDir Φ γ (G q.1) (q.2.1, rμ q.2.1, q.2.2)‖
    refine Integrable.of_bound hH_meas.aestronglyMeasurable (B_F * B_g) (ae_of_all _ fun p ↦ ?_)
    dsimp [H]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul
      (Finset.le_sup' (fun u ↦ ‖F u‖) (Finset.mem_univ p.1))
      (Finset.le_sup' (fun q : (Fin (d + 1) → S) × S × S ↦
        ‖tdDir Φ γ (G q.1) (q.2.1, rμ q.2.1, q.2.2)‖)
        (Finset.mem_univ (p.1, p.2 (k - d), p.2 (k - d + 1))))
      (norm_nonneg _)
      ((norm_nonneg (F p.1)).trans (Finset.le_sup' (fun u ↦ ‖F u‖) (Finset.mem_univ p.1)))
  have hmapL := integral_map (μ := agentTrajMeasure Pμ hP s₀)
    (hpre_meas.prodMk hshift_meas).aemeasurable
    (by rw [agentTrajMeasure, hjoint]; exact hH_int.1)
  have hmapR := integral_map (μ := agentTrajMeasure Pμ hP s₀) hpre_meas.aemeasurable
    (measurable_of_finite (fun u : Fin (d + 1) → S ↦
      ⟪F u, condTDDir Φ Pμ rμ γ (k - d) (u (Fin.last d)) (G u)⟫_ℝ)).aestronglyMeasurable
  rw [hrewL, ← hmapL, agentTrajMeasure, hjoint, Measure.integral_compProd hH_int]
  have hinner (u : Fin (d + 1) → S) :
      ∫ y : ℕ → S, H (u, y)
        ∂κ.markovChainKernel.comap (fun w : Fin (d + 1) → S ↦ w (Fin.last d))
          (measurable_pi_apply _) u =
        ⟪F u, condTDDir Φ Pμ rμ γ (k - d) (u (Fin.last d)) (G u)⟫_ℝ := by
    have hKu :
        κ.markovChainKernel.comap (fun w : Fin (d + 1) → S ↦ w (Fin.last d))
          (measurable_pi_apply _) u = agentTrajMeasure Pμ hP (u (Fin.last d)) := by
      simp [Kernel.comap_apply, agentTrajMeasure, κ]
    rw [hKu]
    dsimp [H]
    have hint_td :
        Integrable
          (fun y : ℕ → S ↦ tdDir Φ γ (G u) (y (k - d), rμ (y (k - d)), y (k - d + 1)))
          (agentTrajMeasure Pμ hP (u (Fin.last d))) := by
      let B : ℝ := (Finset.univ : Finset (S × S)).sup' Finset.univ_nonempty
        fun q ↦ ‖tdDir Φ γ (G u) (q.1, rμ q.1, q.2)‖
      let g : S × S → EuclideanSpace ℝ (Fin m) := fun q ↦ tdDir Φ γ (G u) (q.1, rμ q.1, q.2)
      have hmeas : Measurable
          (fun y : ℕ → S ↦ g (y (k - d), y (k - d + 1))) :=
        (measurable_of_finite g).comp
          ((measurable_pi_apply (k - d)).prodMk (measurable_pi_apply (k - d + 1)))
      refine Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ fun y ↦ ?_)
      exact Finset.le_sup' (fun q : S × S ↦ ‖tdDir Φ γ (G u) (q.1, rμ q.1, q.2)‖)
        (Finset.mem_univ (y (k - d), y (k - d + 1)))
    calc
      ∫ y : ℕ → S,
          ⟪F u, tdDir Φ γ (G u) (y (k - d), rμ (y (k - d)), y (k - d + 1))⟫_ℝ
          ∂agentTrajMeasure Pμ hP (u (Fin.last d))
          = ∫ y : ℕ → S,
              innerSL ℝ (F u) (tdDir Φ γ (G u) (y (k - d), rμ (y (k - d)), y (k - d + 1)))
              ∂agentTrajMeasure Pμ hP (u (Fin.last d)) := by
            simp only [innerSL_apply_apply]
      _ = innerSL ℝ (F u)
            (∫ y : ℕ → S,
              tdDir Φ γ (G u) (y (k - d), rμ (y (k - d)), y (k - d + 1))
              ∂agentTrajMeasure Pμ hP (u (Fin.last d))) :=
            (innerSL ℝ (F u)).integral_comp_comm hint_td
      _ = ⟪F u, condTDDir Φ Pμ rμ γ (k - d) (u (Fin.last d)) (G u)⟫_ℝ := by
            rw [innerSL_apply_apply, agentTrajMeasure_integral_tdDir_eq_condTDDir]
  simp_rw [hinner]
  exact hmapR

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- For a finite state space and discount factor $\gamma \in [0, 1)$, the discounted reward series
$\sum_{k=0}^\infty \gamma^k r_\mu(s_k)$ is summable along every trajectory. -/
theorem summable_pow_mul_mrpReward [Finite S] (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (traj : ℕ → S) :
    Summable (fun k : ℕ ↦ γ ^ k * rμ (traj k)) := by
  have : Fintype S := Fintype.ofFinite S
  let M : ℝ := ∑ x : S, |rμ x|
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ M * γ ^ k)
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left M) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k), mul_comm M]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun x _ ↦ abs_nonneg (rμ x)) (Finset.mem_univ (traj k)))
    (pow_nonneg hγ₀ k)

/-- Trajectory-expectation characterization of the policy value function:
$V_\mu(s) = \mathbb{E}\bigl[\sum_{k=0}^\infty \gamma^k R_\mu(s_k) \mid s_0 = s\bigr]$. -/
theorem policyValue_eq_integral_tsum {A : Type*} (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → A) (s : S) :
    policyValue P r hγ₀ hγ₁ μ s =
      ∫ traj : ℕ → S, (∑' k : ℕ, γ ^ k * mrpReward r μ (traj k))
        ∂agentTrajMeasure (mrpTransition P μ) (isStochasticMatrix_mrpTransition P μ) s := by
  let Pμ := mrpTransition P μ
  let hP := isStochasticMatrix_mrpTransition P μ
  let rμ := mrpReward r μ
  let κ := mrpKernel Pμ hP
  let F : (ℕ → S) → ℝ := fun traj ↦ ∑' k : ℕ, γ ^ k * rμ (traj k)
  let v : S → ℝ := fun x ↦ ∫ traj : ℕ → S, F traj ∂agentTrajMeasure Pμ hP x
  let M : ℝ := ∑ x : S, |rμ x|
  have hrμ_le : ∀ x : S, |rμ x| ≤ M := fun x ↦
    Finset.single_le_sum (fun y _ ↦ abs_nonneg (rμ y)) (Finset.mem_univ x)
  have hF_meas : Measurable F :=
    Measurable.tsum fun k ↦
      ((measurable_of_finite rμ).comp (measurable_pi_apply k)).const_mul (γ ^ k)
  have hF_bound : ∀ traj : ℕ → S, ‖F traj‖ ≤ M * (1 - γ)⁻¹ := fun traj ↦ by
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖γ ^ k * rμ (traj k)‖) :=
      (summable_pow_mul_mrpReward rμ hγ₀ hγ₁ traj).norm
    have hgeom : Summable (fun k : ℕ ↦ M * γ ^ k) :=
      (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left M
    calc
      ‖F traj‖ ≤ ∑' k : ℕ, ‖γ ^ k * rμ (traj k)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, M * γ ^ k :=
        Summable.tsum_le_tsum (fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hrμ_le (traj k)) (pow_nonneg hγ₀ k)) hnorm_sum hgeom
      _ = M * (1 - γ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁]
  have hF_int : ∀ (ν : Measure (ℕ → S)) [IsFiniteMeasure ν], Integrable F ν := fun ν _ ↦
    Integrable.of_bound hF_meas.aestronglyMeasurable (M * (1 - γ)⁻¹) (ae_of_all _ hF_bound)
  have hfix : policyBellmanOp P r γ μ v = v := by
    ext x
    rw [policyBellmanOp_apply, bellmanActionVal_def]
    have hsplit : ∀ traj : ℕ → S, F traj = rμ (traj 0) + γ * F ((shift S)^[1] traj) := fun traj ↦ by
      dsimp [F]
      rw [(summable_pow_mul_mrpReward rμ hγ₀ hγ₁ traj).tsum_eq_zero_add, pow_zero, one_mul]
      congr 1
      rw [← tsum_mul_left]
      congr 1
      ext k
      rw [pow_succ', mul_assoc]
    have hint₀ : Integrable (fun traj : ℕ → S ↦ rμ (traj 0)) (agentTrajMeasure Pμ hP x) := by
      refine Integrable.of_bound
        ((measurable_of_finite rμ).comp (measurable_pi_apply 0)).aestronglyMeasurable M
        (ae_of_all _ fun traj ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hrμ_le (traj 0)
    have hint₁ :
        Integrable (fun traj : ℕ → S ↦ γ * F ((shift S)^[1] traj)) (agentTrajMeasure Pμ hP x) := by
      refine Integrable.of_bound
        ((hF_meas.comp (measurable_shift_iterate 1)).const_mul γ).aestronglyMeasurable
        (γ * (M * (1 - γ)⁻¹)) (ae_of_all _ fun traj ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg hγ₀]
      exact mul_le_mul_of_nonneg_left (hF_bound ((shift S)^[1] traj)) hγ₀
    have hvx :
        v x = (∫ traj : ℕ → S, rμ (traj 0) ∂agentTrajMeasure Pμ hP x) +
          γ * ∫ traj : ℕ → S, F ((shift S)^[1] traj) ∂agentTrajMeasure Pμ hP x := by
      change ∫ traj : ℕ → S, F traj ∂agentTrajMeasure Pμ hP x = _
      rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hint₀ hint₁, integral_const_mul]
    have hterm0 : ∫ traj : ℕ → S, rμ (traj 0) ∂agentTrajMeasure Pμ hP x = rμ x := by
      have hae : ∀ᵐ traj : ℕ → S ∂agentTrajMeasure Pμ hP x, rμ (traj 0) = rμ x :=
        (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x).mono fun traj h ↦ by rw [h]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    have hterm1 :
        ∫ traj : ℕ → S, F ((shift S)^[1] traj) ∂agentTrajMeasure Pμ hP x =
          ∑ x' : S, Pμ x x' * v x' := by
      have hmap := integral_map (μ := agentTrajMeasure Pμ hP x)
        (measurable_shift_iterate 1).aemeasurable hF_meas.aestronglyMeasurable
      have hlaw :
          Measure.map (shift S)^[1] (agentTrajMeasure Pμ hP x) = κ.markovChainKernel ∘ₘ (κ x) := by
        rw [agentTrajMeasure, Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1,
          pow_one, Measure.dirac_bind κ.measurable, Measure.markovChainLaw_eq_comp]
      rw [← hmap, hlaw,
        Measure.integral_bind κ.markovChainKernel.measurable.aemeasurable
          (hF_int (κ.markovChainKernel ∘ₘ (κ x)))]
      have hinner : ∀ x' : S, ∫ traj : ℕ → S, F traj ∂κ.markovChainKernel x' = v x' := fun x' ↦ by
        simp [v, agentTrajMeasure, κ]
      simp_rw [hinner]
      rw [integral_fintype (Integrable.of_finite : Integrable v (κ x))]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [smul_eq_mul, Measure.real, ← Kernel.coe_toMatrix_apply, ENNReal.coe_toReal,
        mrpKernel_toMatrix_real]
    rw [hvx, hterm0, hterm1]
    simp only [rμ, Pμ, mrpReward_apply, mrpTransition_apply]
  exact congrFun (policyValue_unique P r hγ₀ hγ₁ μ hfix).symm s

end QFedTDProcess

end Papers.arxiv_2305_08104
