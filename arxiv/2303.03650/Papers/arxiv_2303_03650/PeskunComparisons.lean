module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2303_03650.AsymptoticVariance
public import Papers.arxiv_2303_03650.ReversiblizationFamilies

/-!
# Peskun Ordering of Mean Reversiblizations and Mixing Comparisons

Establishes Peskun off-diagonal dominance hierarchies, equality characterizations, and hitting-time,
spectral-gap, relaxation-time, and asymptotic-variance inequalities across power-mean,
Cauchy–logarithmic, dual-mean, and total-variation reversiblizations of finite-state continuous-time
Markov generators from Michael C. H. Choi and Geoffrey Wolfer,
*Systematic Approaches to Generate Reversiblizations of Markov Chains* (`arXiv:2303.03650v4`).

## Main declarations

* `genAsympVar_eq_neg_two_l2Inner_of_mulVec_eq`, `peskunDominates_powerMeanRev`,
  `l2Inner_neg_powerMeanRev_mono`,
  `forall_l2Inner_neg_powerMeanRev_eq_iff_of_posOffDiag`,
  `forall_l2Inner_neg_powerMeanRev_eq_iff_of_zero_lt_right`,
  `unidirCyclicGeneratorFinThree`,
  `unidirCyclicGeneratorFinThree_powerMeanRev_nonpos_counterexample`.
* `ctmcHittingLaplace_powerMeanRev_mono`,
  `ctmcExpectedHittingTime_powerMeanRev_antitone`,
  `ctmcAvgHittingTime_powerMeanRev_antitone`,
  `ctmcAvgHittingTime_toReal_powerMeanRev_antitone`,
  `ctmcAvgHittingTime_toReal_powerMeanRev_antitone_of_posOffDiag`,
  `genSpectralGap_powerMeanRev_mono`,
  `genRelaxationTimeENNReal_powerMeanRev_antitone`,
  `genRelaxationTime_powerMeanRev_antitone`,
  `genRelaxationTime_powerMeanRev_antitone_of_posOffDiag`,
  `genAsympVar_powerMeanRev_antitone`,
  `genAsympVar_powerMeanRev_antitone_of_posOffDiag`.
* `peskunDominates_chain_amgmhm`, `ctmcHittingLaplace_chain_amgmhm`,
  `ctmcExpectedHittingTime_chain_amgmhm`,
  `ctmcAvgHittingTime_chain_amgmhm`, `genSpectralGap_chain_amgmhm`,
  `genRelaxationTimeENNReal_chain_amgmhm`,
  `genRelaxationTime_chain_amgmhm_of_posOffDiag`, `genAsympVar_chain_amgmhm`,
  `genAsympVar_chain_amgmhm_of_posOffDiag`,
  `powerMeanRev_chain_amgmhm_eq_self_of_reversible`.
* `peskunDominates_am_lorentz_log_gm`,
  `am_lorentz_log_gm_eq_iff_isReversibleGenerator`,
  `logMeanRev_one_eq_powerMeanRev_zero_iff_of_posOffDiag`,
  `powerMeanRev_third_eq_logMeanRev_one_iff_of_posOffDiag`,
  `ctmcHittingLaplace_am_lorentz_log_gm`,
  `ctmcExpectedHittingTime_am_lorentz_log_gm`,
  `ctmcAvgHittingTime_am_lorentz_log_gm`,
  `genSpectralGap_am_lorentz_log_gm`, `genRelaxationTimeENNReal_am_lorentz_log_gm`,
  `genRelaxationTime_am_lorentz_log_gm_of_posOffDiag`,
  `genAsympVar_am_lorentz_log_gm`, `genAsympVar_am_lorentz_log_gm_of_posOffDiag`.
* `peskunDominates_dualMeanRev`, `peskunDominates_dualPowerMeanRev`,
  `peskunDominates_dualPowerMeanRev_of_posOffDiag`,
  `peskunDominates_dual_gm_log_lorentz_barker`,
  `genSpectralGap_powerMeanRev_bot_add_tvRev_le_top`,
  `cyclicGeneratorFinThree_strict_peskun_chains`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2303.03650v4`):
* Section 3.5 (Theorem 3.7 and Corollary 3.3, lines 1109–1205).
* Section 4.1.2 (Theorem 4.3, lines 1572–1605).
* Sections 4.2.1 & 4.2.3 (lines 1645–1670) and Section 4.3 (Eq. (4.10), line 1692).
-/

public section
open scoped BigOperators Matrix ENNReal NNReal Topology

/-! ### 1. Direct Poisson Identity, Power-Mean Peskun Dominance, and Equality Rigidity -/

namespace Papers.arxiv_2303_03650

section MatrixBlock1
open Matrix ProbabilityTheory
open ProbabilityTheory

section PoissonAndPowerMeanPeskun
variable {X : Type*} [Fintype X]
/-- Direct Poisson equation representation of asymptotic variance: if $L \in \mathcal{L}(\pi)$ has
positive spectral gap, $\sum_x \pi(x) h(x) = 0$, and $L g = h$, then
$\sigma^2(h, L, \pi) = -2\langle h, g \rangle_\pi$. -/
theorem genAsympVar_eq_neg_two_l2Inner_of_mulVec_eq [Nontrivial X] {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (hgap : 0 < genSpectralGap π L) {h g : X → ℝ}
    (hh : ∑ x, π x * h x = 0) (hg : L *ᵥ g = h) :
    genAsympVar hπ hπ_pos hL hgap h = -2 * l2Inner π h g := by
  let c : ℝ := ∑ z, π z * g z
  let g₀ : X → ℝ := fun x ↦ c - g x
  have hg₀_mean : ∑ x, π x * g₀ x = 0 := by
    simp only [g₀, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul, c,
      sub_self]
  have hsub : (h - fun _ : X ↦ ∑ z, π z * h z) = h := by ext x; simp [hh]
  have hg₀_eq : (-L) *ᵥ g₀ = h - fun _ ↦ ∑ z, π z * h z := by
    have hconst : (-L) *ᵥ (fun _ : X ↦ c) = 0 := by
      rw [Matrix.neg_mulVec, hL.isMarkovGenerator.mulVec_const c, neg_zero]
    rw [show g₀ = (fun _ ↦ c) - g from rfl, Matrix.mulVec_sub, hconst, Matrix.neg_mulVec,
      zero_sub, neg_neg, hg, hsub]
  rw [genAsympVar_def, hsub, ← eq_genPoissonSol_of hπ hπ_pos hL hgap hg₀_mean hg₀_eq]
  have hinner : l2Inner π g₀ h = -l2Inner π h g := by
    rw [l2Inner_def, l2Inner_def]
    calc ∑ x, π x * ((c - g x) * h x)
        = ∑ x, (c * (π x * h x) - π x * (h x * g x)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * (∑ x, π x * h x) - ∑ x, π x * (h x * g x) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = -∑ x, π x * (h x * g x) := by rw [hh, mul_zero, zero_sub]
  rw [hinner]; ring
/-- **Peskun monotonicity of power-mean reversiblizations**: for $\pi > 0$, any Markov generator
$L$, and $p \le q$ in $[-\infty, +\infty]$, $P_q \succeq P_p$. -/
theorem peskunDominates_powerMeanRev {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) {p q : EReal}
    (hpq : p ≤ q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    PeskunDominates (powerMeanRev π q L) (powerMeanRev π p L) :=
  fun _ _ hxy ↦ powerMeanRev_mono_of_ne hπ_pos hpq hL hxy
/-- Monotonicity of the Dirichlet quadratic form $\langle -P_p f, f \rangle_\pi$ in $p$. -/
theorem l2Inner_neg_powerMeanRev_mono {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) {p q : EReal}
    (hpq : p ≤ q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (f : X → ℝ) :
    l2Inner π (-(powerMeanRev π p L) *ᵥ f) f ≤ l2Inner π (-(powerMeanRev π q L) *ᵥ f) f :=
  l2Inner_neg_mulVec_le_of_peskunDominates (fun x ↦ (hπ_pos x).le)
    (isReversibleGenerator_powerMeanRev hπ_pos q hL)
    (isReversibleGenerator_powerMeanRev hπ_pos p hL) (peskunDominates_powerMeanRev hπ_pos hpq hL) f
/-- Sharp Dirichlet-form equality characterization under `HasPosOffDiag`: for all $p < q$,
the Dirichlet forms of $P_p$ and $P_q$ coincide iff $L \in \mathcal{L}(\pi)$. -/
theorem forall_l2Inner_neg_powerMeanRev_eq_iff_of_posOffDiag {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {p q : EReal} (hpq : p < q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) :
    (∀ f : X → ℝ, l2Inner π (-(powerMeanRev π p L) *ᵥ f) f =
      l2Inner π (-(powerMeanRev π q L) *ᵥ f) f) ↔ IsReversibleGenerator π L :=
  (forall_l2Inner_neg_mulVec_eq_iff hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos p hL)
    (isReversibleGenerator_powerMeanRev hπ_pos q hL)).trans
    (powerMeanRev_eq_iff_isReversibleGenerator_of_pos_offDiag hπ_pos hpq hL hpos)
/-- Sharp Dirichlet-form equality characterization on general Markov generators when $0 < q$. -/
theorem forall_l2Inner_neg_powerMeanRev_eq_iff_of_zero_lt_right {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p < q) (hq0 : (0 : EReal) < q)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    (∀ f : X → ℝ, l2Inner π (-(powerMeanRev π p L) *ᵥ f) f =
      l2Inner π (-(powerMeanRev π q L) *ᵥ f) f) ↔ IsReversibleGenerator π L :=
  (forall_l2Inner_neg_mulVec_eq_iff hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos p hL)
    (isReversibleGenerator_powerMeanRev hπ_pos q hL)).trans
    (powerMeanRev_eq_iff_isReversibleGenerator_of_zero_lt_right hπ_pos hpq hq0 hL)
end PoissonAndPowerMeanPeskun

section UnidirectionalCycleBoundary
/-- Irreducible unidirectional continuous-time 3-cycle generator on `Fin 3` with rate $1$ along
$x \to x + 1$, rate $0$ along $x \to x + 2$, and diagonal $-1$. -/
def unidirCyclicGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun x y ↦ if x = y then -1 else if y = x + 1 then 1 else 0
/-- Definitional expansion of `unidirCyclicGeneratorFinThree`. -/
theorem unidirCyclicGeneratorFinThree_def :
    unidirCyclicGeneratorFinThree =
      Matrix.of fun x y ↦ if x = y then -1 else if y = x + 1 then 1 else 0 := by rfl
@[simp, grind =]
theorem unidirCyclicGeneratorFinThree_apply (x y : Fin 3) :
    unidirCyclicGeneratorFinThree x y = if x = y then -1 else if y = x + 1 then 1 else 0 := by rfl
/-- `unidirCyclicGeneratorFinThree` is a uniformly stationary, non-reversible Markov
generator on `Fin 3`. -/
theorem unidirCyclicGeneratorFinThree_properties :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let L := unidirCyclicGeneratorFinThree
    ProbabilityTheory.IsProbDist π ∧ (∀ x, 0 < π x) ∧
      L.IsMarkovGenerator ∧ π ᵥ* L = 0 ∧ ¬ IsReversibleGenerator π L := by
  refine ⟨⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩, fun _ ↦ by norm_num,
    ⟨fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all,
      fun x ↦ by fin_cases x <;> norm_num [Fin.sum_univ_three]⟩,
    by ext y; fin_cases y <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three],
    fun hrev ↦ by have h01 := hrev.detailed_balance 0 1; norm_num at h01⟩
/-- On `unidirCyclicGeneratorFinThree` with uniform $\pi$, $P_p = 0$ for every $p \le 0$. -/
theorem unidirCyclicGeneratorFinThree_powerMeanRev_eq_zero_of_nonpos {p : EReal} (hp : p ≤ 0) :
    powerMeanRev (fun _ ↦ (1 / 3 : ℝ)) p unidirCyclicGeneratorFinThree = 0 := by
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  obtain ⟨_, hπ_pos, hL, _, _⟩ := unidirCyclicGeneratorFinThree_properties
  have hP0 : powerMeanRev π 0 unidirCyclicGeneratorFinThree = 0 := by
    refine eq_of_offDiag_eq_of_row_sum_eq (fun _ ↦ by simp [sum_powerMeanRev_row]) fun x y hxy ↦ ?_
    rw [powerMeanRev_zero_of_ne hπ_pos hL hxy, piDual_of_ne _ _ hxy, Matrix.zero_apply]
    have hprod : unidirCyclicGeneratorFinThree x y *
        ((1 / 3 : ℝ) / (1 / 3 : ℝ) * unidirCyclicGeneratorFinThree y x) = 0 := by
      fin_cases x <;> fin_cases y <;> simp_all
    rw [hprod, Real.sqrt_zero]
  exact PeskunDominates.antisymm_of_row_sum
    (isMarkovGenerator_powerMeanRev π p unidirCyclicGeneratorFinThree)
    ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by simp⟩
    (fun _ _ hxy ↦ (isMarkovGenerator_powerMeanRev π p unidirCyclicGeneratorFinThree).offDiag hxy)
    (hP0 ▸ peskunDominates_powerMeanRev hπ_pos hp hL)
/-- Boundary counterexample on `Fin 3` showing that without `HasPosOffDiag` (or symmetric
off-diagonal support), $P_\bot = P_{-1} = P_0 = C_{1, \ln} = 0$ and the Dirichlet forms coincide at
$p < q \le 0$ even though $L$ is not $\pi$-reversible. -/
theorem unidirCyclicGeneratorFinThree_powerMeanRev_nonpos_counterexample :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let L := unidirCyclicGeneratorFinThree
    powerMeanRev π ⊥ L = 0 ∧ powerMeanRev π (-1) L = 0 ∧ powerMeanRev π 0 L = 0 ∧
      logMeanRev π 1 L = 0 ∧
      (∀ f, l2Inner π (-(powerMeanRev π ⊥ L) *ᵥ f) f = l2Inner π (-(powerMeanRev π 0 L) *ᵥ f) f) ∧
      (∀ f, l2Inner π (-(powerMeanRev π (-1) L) *ᵥ f) f =
        l2Inner π (-(powerMeanRev π 0 L) *ᵥ f) f) ∧ ¬ IsReversibleGenerator π L := by
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hbot := unidirCyclicGeneratorFinThree_powerMeanRev_eq_zero_of_nonpos (p := ⊥) bot_le
  have hneg1 := unidirCyclicGeneratorFinThree_powerMeanRev_eq_zero_of_nonpos
    (by norm_num : (-1 : EReal) ≤ 0)
  have h0 := unidirCyclicGeneratorFinThree_powerMeanRev_eq_zero_of_nonpos (p := 0) le_rfl
  have hlog : logMeanRev π 1 unidirCyclicGeneratorFinThree = 0 := by
    refine eq_of_offDiag_eq_of_row_sum_eq (fun _ ↦ by simp [sum_logMeanRev_row]) fun x y hxy ↦ ?_
    rw [logMeanRev_one_of_ne _ _ hxy, piDual_of_ne _ _ hxy, Matrix.zero_apply]
    fin_cases x <;> fin_cases y <;> simp_all
  exact ⟨hbot, hneg1, h0, hlog, fun f ↦ by rw [hbot, h0], fun f ↦ by rw [hneg1, h0],
    unidirCyclicGeneratorFinThree_properties.2.2.2.2⟩
/-- On the positive-off-diagonal biased 3-cycle `cyclicGeneratorFinThree` with uniform $\pi$,
`(powerMeanRev π p L) ≠ powerMeanRev π q L` for every $p < q$ in $[-\infty, +\infty]$. -/
theorem cyclicGeneratorFinThree_powerMeanRev_ne_of_lt {p q : EReal} (hpq : p < q) :
    powerMeanRev (fun _ ↦ (1 / 3 : ℝ)) p cyclicGeneratorFinThree ≠
      powerMeanRev (fun _ ↦ (1 / 3 : ℝ)) q cyclicGeneratorFinThree := by
  obtain ⟨_, hπ_pos, hL, hpos, _, hnot_rev, _⟩ := cyclicGeneratorFinThree_properties
  exact fun heq ↦ hnot_rev ((powerMeanRev_eq_iff_isReversibleGenerator_of_pos_offDiag hπ_pos hpq
    hL hpos).mp heq)
end UnidirectionalCycleBoundary
end MatrixBlock1

/-! ### 2. Power-Mean Monotonicity and the Six-Level AM–GM–HM–MH Hierarchy -/

section ProbabilityTheoryBlock2
open ProbabilityTheory

section PowerMeanHitting
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]
/-- Monotonicity of $\mathbb{E}_\pi[e^{-\lambda \tau_A(P_p)}]$ in $p$ for $\lambda > 0$. -/
theorem ctmcHittingLaplace_powerMeanRev_mono {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    ctmcHittingLaplace π hπ (powerMeanRev π p L) (isMarkovGenerator_powerMeanRev π p L) A lam ≤
      ctmcHittingLaplace π hπ (powerMeanRev π q L) (isMarkovGenerator_powerMeanRev π q L) A lam :=
  ctmcHittingLaplace_le_of_peskunDominates hπ (isReversibleGenerator_powerMeanRev hπ_pos q hL)
    (isReversibleGenerator_powerMeanRev hπ_pos p hL)
    (peskunDominates_powerMeanRev hπ_pos hpq hL) A hlam
/-- Antitonicity of $\mathbb{E}_\pi[\tau_A(P_q)] \le \mathbb{E}_\pi[\tau_A(P_p)]$ for $p \le q$. -/
theorem ctmcExpectedHittingTime_powerMeanRev_antitone {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (A : Set X) :
    ctmcExpectedHittingTime π hπ (powerMeanRev π q L) (isMarkovGenerator_powerMeanRev π q L) A ≤
      ctmcExpectedHittingTime π hπ (powerMeanRev π p L) (isMarkovGenerator_powerMeanRev π p L) A :=
  ctmcExpectedHittingTime_ge_of_peskunDominates hπ
    (isReversibleGenerator_powerMeanRev hπ_pos q hL)
    (isReversibleGenerator_powerMeanRev hπ_pos p hL)
    (peskunDominates_powerMeanRev hπ_pos hpq hL) A
/-- Antitonicity of $t_{\mathrm{av}}(P_q, \pi) \le t_{\mathrm{av}}(P_p, \pi)$ for $p \le q$. -/
theorem ctmcAvgHittingTime_powerMeanRev_antitone {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    ctmcAvgHittingTime π hπ (powerMeanRev π q L) (isMarkovGenerator_powerMeanRev π q L) ≤
      ctmcAvgHittingTime π hπ (powerMeanRev π p L) (isMarkovGenerator_powerMeanRev π p L) :=
  ctmcAvgHittingTime_ge_of_peskunDominates hπ (isReversibleGenerator_powerMeanRev hπ_pos q hL)
    (isReversibleGenerator_powerMeanRev hπ_pos p hL)
    (peskunDominates_powerMeanRev hπ_pos hpq hL)
/-- Six-level Laplace transform hierarchy across $\{-\infty, -1, 0, 1, 2, +\infty\}$. -/
theorem ctmcHittingLaplace_chain_amgmhm {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    let f (p : EReal) :=
      ctmcHittingLaplace π hπ (powerMeanRev π p L) (isMarkovGenerator_powerMeanRev π p L) A lam
    f ⊥ ≤ f (-1) ∧ f (-1) ≤ f 0 ∧ f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f ⊤ :=
  ⟨ctmcHittingLaplace_powerMeanRev_mono hπ hπ_pos bot_le hL A hlam,
    ctmcHittingLaplace_powerMeanRev_mono hπ hπ_pos (by norm_num : (-1 : EReal) ≤ 0) hL A hlam,
    ctmcHittingLaplace_powerMeanRev_mono hπ hπ_pos (by norm_num : (0 : EReal) ≤ 1) hL A hlam,
    ctmcHittingLaplace_powerMeanRev_mono hπ hπ_pos (by norm_num : (1 : EReal) ≤ 2) hL A hlam,
    ctmcHittingLaplace_powerMeanRev_mono hπ hπ_pos le_top hL A hlam⟩
/-- Six-level expected hitting-time hierarchy across $\{-\infty, -1, 0, 1, 2, +\infty\}$. -/
theorem ctmcExpectedHittingTime_chain_amgmhm {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X) :
    let f (p : EReal) :=
      ctmcExpectedHittingTime π hπ (powerMeanRev π p L) (isMarkovGenerator_powerMeanRev π p L) A
    f ⊤ ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0 ∧ f 0 ≤ f (-1) ∧ f (-1) ≤ f ⊥ :=
  ⟨ctmcExpectedHittingTime_powerMeanRev_antitone hπ hπ_pos le_top hL A,
    ctmcExpectedHittingTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (1 : EReal) ≤ 2) hL A,
    ctmcExpectedHittingTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (0 : EReal) ≤ 1) hL A,
    ctmcExpectedHittingTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (-1 : EReal) ≤ 0) hL A,
    ctmcExpectedHittingTime_powerMeanRev_antitone hπ hπ_pos bot_le hL A⟩
/-- Six-level average hitting-time hierarchy across $\{-\infty, -1, 0, 1, 2, +\infty\}$. -/
theorem ctmcAvgHittingTime_chain_amgmhm {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    let f (p : EReal) :=
      ctmcAvgHittingTime π hπ (powerMeanRev π p L) (isMarkovGenerator_powerMeanRev π p L)
    f ⊤ ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0 ∧ f 0 ≤ f (-1) ∧ f (-1) ≤ f ⊥ :=
  ⟨ctmcAvgHittingTime_powerMeanRev_antitone hπ hπ_pos le_top hL,
    ctmcAvgHittingTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (1 : EReal) ≤ 2) hL,
    ctmcAvgHittingTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (0 : EReal) ≤ 1) hL,
    ctmcAvgHittingTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (-1 : EReal) ≤ 0) hL,
    ctmcAvgHittingTime_powerMeanRev_antitone hπ hπ_pos bot_le hL⟩
/-- Reversible collapse of all hitting-time functionals across `p : EReal`. -/
theorem ctmcHitting_powerMeanRev_eq_of_reversible {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (p : EReal) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (A : Set X) (lam : ℝ) :
    ctmcHittingLaplace π hπ (powerMeanRev π p L) (isMarkovGenerator_powerMeanRev π p L) A lam =
        ctmcHittingLaplace π hπ L hL.isMarkovGenerator A lam ∧
      ctmcExpectedHittingTime π hπ (powerMeanRev π p L)
          (isMarkovGenerator_powerMeanRev π p L) A =
        ctmcExpectedHittingTime π hπ L hL.isMarkovGenerator A ∧
      ctmcAvgHittingTime π hπ (powerMeanRev π p L) (isMarkovGenerator_powerMeanRev π p L) =
        ctmcAvgHittingTime π hπ L hL.isMarkovGenerator := by
  have heq : powerMeanRev π p L = L := powerMeanRev_eq_self_of_reversible hπ_pos p hL
  exact ⟨by congr 1, by congr 1, by congr 1⟩
end PowerMeanHitting

section PowerMeanAvgHittingReal
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
  [MeasurableSpace X] [MeasurableSingletonClass X]
/-- Real-valued average hitting time antitonicity when $p \le q$ and $\lambda_2(P_p, \pi) > 0$. -/
theorem ctmcAvgHittingTime_toReal_powerMeanRev_antitone {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hgap : 0 < genSpectralGap π (powerMeanRev π p L)) :
    (ctmcAvgHittingTime π hπ (powerMeanRev π q L) (isMarkovGenerator_powerMeanRev π q L)).toReal ≤
      (ctmcAvgHittingTime π hπ (powerMeanRev π p L)
        (isMarkovGenerator_powerMeanRev π p L)).toReal :=
  ENNReal.toReal_mono
    (ctmcAvgHittingTime_lt_top hπ hπ_pos
      (isReversibleGenerator_powerMeanRev hπ_pos p hL) hgap).ne
    (ctmcAvgHittingTime_powerMeanRev_antitone hπ hπ_pos hpq hL)
/-- Real-valued average hitting time antitonicity under `HasPosOffDiag`. -/
theorem ctmcAvgHittingTime_toReal_powerMeanRev_antitone_of_posOffDiag {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    (ctmcAvgHittingTime π hπ (powerMeanRev π q L) (isMarkovGenerator_powerMeanRev π q L)).toReal ≤
      (ctmcAvgHittingTime π hπ (powerMeanRev π p L)
        (isMarkovGenerator_powerMeanRev π p L)).toReal :=
  ctmcAvgHittingTime_toReal_powerMeanRev_antitone hπ hπ_pos hpq hL
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_powerMeanRev hπ_pos p hL hpos))
end PowerMeanAvgHittingReal
end ProbabilityTheoryBlock2

section MatrixBlock3
open Matrix ProbabilityTheory
open ProbabilityTheory

section ChainAMGMHM
variable {X : Type*} [Fintype X]
/-- Six-level Peskun dominance hierarchy across $p \in \{-\infty, -1, 0, 1, 2, +\infty\}$. -/
theorem peskunDominates_chain_amgmhm {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    PeskunDominates (powerMeanRev π (-1) L) (powerMeanRev π ⊥ L) ∧
      PeskunDominates (powerMeanRev π 0 L) (powerMeanRev π (-1) L) ∧
      PeskunDominates (powerMeanRev π 1 L) (powerMeanRev π 0 L) ∧
      PeskunDominates (powerMeanRev π 2 L) (powerMeanRev π 1 L) ∧
      PeskunDominates (powerMeanRev π ⊤ L) (powerMeanRev π 2 L) :=
  ⟨peskunDominates_powerMeanRev hπ_pos bot_le hL,
    peskunDominates_powerMeanRev hπ_pos (by norm_num : (-1 : EReal) ≤ 0) hL,
    peskunDominates_powerMeanRev hπ_pos (by norm_num : (0 : EReal) ≤ 1) hL,
    peskunDominates_powerMeanRev hπ_pos (by norm_num : (1 : EReal) ≤ 2) hL,
    peskunDominates_powerMeanRev hπ_pos le_top hL⟩
/-- Reversible collapse of the six-level power-mean hierarchy when $L \in \mathcal{L}(\pi)$. -/
theorem powerMeanRev_chain_amgmhm_eq_self_of_reversible {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) :
    powerMeanRev π ⊥ L = L ∧ powerMeanRev π (-1) L = L ∧ powerMeanRev π 0 L = L ∧
      powerMeanRev π 1 L = L ∧ powerMeanRev π 2 L = L ∧ powerMeanRev π ⊤ L = L :=
  ⟨powerMeanRev_eq_self_of_reversible hπ_pos ⊥ hL,
    powerMeanRev_eq_self_of_reversible hπ_pos (-1) hL,
    powerMeanRev_eq_self_of_reversible hπ_pos 0 hL,
    powerMeanRev_eq_self_of_reversible hπ_pos 1 hL,
    powerMeanRev_eq_self_of_reversible hπ_pos 2 hL,
    powerMeanRev_eq_self_of_reversible hπ_pos ⊤ hL⟩
end ChainAMGMHM

section PowerMeanMixingAndChain
variable {X : Type*} [Fintype X] [Nontrivial X]
/-- Monotonicity of the spectral gap $\lambda_2(P_p, \pi) \le \lambda_2(P_q, \pi)$ for $p \le q$. -/
theorem genSpectralGap_powerMeanRev_mono {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genSpectralGap π (powerMeanRev π p L) ≤ genSpectralGap π (powerMeanRev π q L) :=
  genSpectralGap_le_of_peskunDominates hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos q hL)
    (isReversibleGenerator_powerMeanRev hπ_pos p hL) (peskunDominates_powerMeanRev hπ_pos hpq hL)
/-- Antitonicity of $t_{\mathrm{rel}}(P_q, \pi) \le t_{\mathrm{rel}}(P_p, \pi)$ in `ℝ≥0∞`. -/
theorem genRelaxationTimeENNReal_powerMeanRev_antitone {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    genRelaxationTimeENNReal π (powerMeanRev π q L) ≤
      genRelaxationTimeENNReal π (powerMeanRev π p L) :=
  genRelaxationTimeENNReal_ge_of_peskunDominates hπ hπ_pos
    (isReversibleGenerator_powerMeanRev hπ_pos q hL)
    (isReversibleGenerator_powerMeanRev hπ_pos p hL) (peskunDominates_powerMeanRev hπ_pos hpq hL)
/-- Antitonicity of the real relaxation time when $p \le q$ and $\lambda_2(P_p, \pi) > 0$. -/
theorem genRelaxationTime_powerMeanRev_antitone {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hgap : 0 < genSpectralGap π (powerMeanRev π p L)) :
    genRelaxationTime π (powerMeanRev π q L) ≤ genRelaxationTime π (powerMeanRev π p L) :=
  genRelaxationTime_ge_of_peskunDominates hπ hπ_pos
    (isReversibleGenerator_powerMeanRev hπ_pos q hL)
    (isReversibleGenerator_powerMeanRev hπ_pos p hL)
    (peskunDominates_powerMeanRev hπ_pos hpq hL) hgap
/-- Antitonicity of the real relaxation time along `powerMeanRev` under
`HasPosOffDiag`. -/
theorem genRelaxationTime_powerMeanRev_antitone_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    genRelaxationTime π (powerMeanRev π q L) ≤ genRelaxationTime π (powerMeanRev π p L) :=
  genRelaxationTime_powerMeanRev_antitone hπ hπ_pos hpq hL
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_powerMeanRev hπ_pos p hL hpos))
/-- Antitonicity of asymptotic variance $\sigma^2(h, P_q, \pi) \le \sigma^2(h, P_p, \pi)$ when
$p \le q$ and $\lambda_2(P_p, \pi) > 0$. -/
theorem genAsympVar_powerMeanRev_antitone {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hgap : 0 < genSpectralGap π (powerMeanRev π p L)) (h : X → ℝ) :
    genAsympVar hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos q hL)
        (lt_of_lt_of_le hgap (genSpectralGap_powerMeanRev_mono hπ hπ_pos hpq hL)) h ≤
      genAsympVar hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos p hL) hgap h :=
  genAsympVar_le_of_peskunDominates hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos q hL)
    (isReversibleGenerator_powerMeanRev hπ_pos p hL) hgap
    (peskunDominates_powerMeanRev hπ_pos hpq hL) h
/-- Antitonicity of asymptotic variance along `powerMeanRev` under `HasPosOffDiag`. -/
theorem genAsympVar_powerMeanRev_antitone_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) (h : X → ℝ) :
    genAsympVar hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos q hL)
        (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
          (isPosReversibleGenerator_powerMeanRev hπ_pos q hL hpos)) h ≤
      genAsympVar hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos p hL)
        (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
          (isPosReversibleGenerator_powerMeanRev hπ_pos p hL hpos)) h :=
  genAsympVar_powerMeanRev_antitone hπ hπ_pos hpq hL
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_powerMeanRev hπ_pos p hL hpos)) h
/-- Six-level spectral-gap hierarchy across $p \in \{-\infty, -1, 0, 1, 2, +\infty\}$. -/
theorem genSpectralGap_chain_amgmhm {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    let f (p : EReal) := genSpectralGap π (powerMeanRev π p L)
    f ⊥ ≤ f (-1) ∧ f (-1) ≤ f 0 ∧ f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f ⊤ :=
  ⟨genSpectralGap_powerMeanRev_mono hπ hπ_pos bot_le hL,
    genSpectralGap_powerMeanRev_mono hπ hπ_pos (by norm_num : (-1 : EReal) ≤ 0) hL,
    genSpectralGap_powerMeanRev_mono hπ hπ_pos (by norm_num : (0 : EReal) ≤ 1) hL,
    genSpectralGap_powerMeanRev_mono hπ hπ_pos (by norm_num : (1 : EReal) ≤ 2) hL,
    genSpectralGap_powerMeanRev_mono hπ hπ_pos le_top hL⟩
/-- Six-level extended-real relaxation-time hierarchy across $\{-\infty, -1, 0, 1, 2, +\infty\}$. -/
theorem genRelaxationTimeENNReal_chain_amgmhm {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    let f (p : EReal) := genRelaxationTimeENNReal π (powerMeanRev π p L)
    f ⊤ ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0 ∧ f 0 ≤ f (-1) ∧ f (-1) ≤ f ⊥ :=
  ⟨genRelaxationTimeENNReal_powerMeanRev_antitone hπ hπ_pos le_top hL,
    genRelaxationTimeENNReal_powerMeanRev_antitone hπ hπ_pos (by norm_num : (1 : EReal) ≤ 2) hL,
    genRelaxationTimeENNReal_powerMeanRev_antitone hπ hπ_pos (by norm_num : (0 : EReal) ≤ 1) hL,
    genRelaxationTimeENNReal_powerMeanRev_antitone hπ hπ_pos (by norm_num : (-1 : EReal) ≤ 0) hL,
    genRelaxationTimeENNReal_powerMeanRev_antitone hπ hπ_pos bot_le hL⟩
/-- Six-level real relaxation-time hierarchy when $\lambda_2(P_\bot, \pi) > 0$. -/
theorem genRelaxationTime_chain_amgmhm {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hgap : 0 < genSpectralGap π (powerMeanRev π ⊥ L)) :
    let f (p : EReal) := genRelaxationTime π (powerMeanRev π p L)
    f ⊤ ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0 ∧ f 0 ≤ f (-1) ∧ f (-1) ≤ f ⊥ :=
  have hg (p : EReal) : 0 < genSpectralGap π (powerMeanRev π p L) :=
    lt_of_lt_of_le hgap (genSpectralGap_powerMeanRev_mono hπ hπ_pos bot_le hL)
  ⟨genRelaxationTime_powerMeanRev_antitone hπ hπ_pos le_top hL (hg 2),
    genRelaxationTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (1 : EReal) ≤ 2) hL (hg 1),
    genRelaxationTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (0 : EReal) ≤ 1) hL (hg 0),
    genRelaxationTime_powerMeanRev_antitone hπ hπ_pos (by norm_num : (-1 : EReal) ≤ 0) hL
      (hg (-1)),
    genRelaxationTime_powerMeanRev_antitone hπ hπ_pos bot_le hL hgap⟩
/-- Six-level real relaxation-time hierarchy under `HasPosOffDiag`. -/
theorem genRelaxationTime_chain_amgmhm_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) :
    let f (p : EReal) := genRelaxationTime π (powerMeanRev π p L)
    f ⊤ ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0 ∧ f 0 ≤ f (-1) ∧ f (-1) ≤ f ⊥ :=
  genRelaxationTime_chain_amgmhm hπ hπ_pos hL
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_powerMeanRev hπ_pos ⊥ hL hpos))
/-- Six-level asymptotic-variance hierarchy when $\lambda_2(P_\bot, \pi) > 0$. -/
theorem genAsympVar_chain_amgmhm {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hgap : 0 < genSpectralGap π (powerMeanRev π ⊥ L)) (h : X → ℝ) :
    let f (p : EReal) := genAsympVar hπ hπ_pos
      (isReversibleGenerator_powerMeanRev hπ_pos p hL)
      (lt_of_lt_of_le hgap (genSpectralGap_powerMeanRev_mono hπ hπ_pos bot_le hL)) h
    f ⊤ ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0 ∧ f 0 ≤ f (-1) ∧ f (-1) ≤ f ⊥ :=
  have hg (p : EReal) : 0 < genSpectralGap π (powerMeanRev π p L) :=
    lt_of_lt_of_le hgap (genSpectralGap_powerMeanRev_mono hπ hπ_pos bot_le hL)
  ⟨genAsympVar_powerMeanRev_antitone hπ hπ_pos le_top hL (hg 2) h,
    genAsympVar_powerMeanRev_antitone hπ hπ_pos (by norm_num : (1 : EReal) ≤ 2) hL (hg 1) h,
    genAsympVar_powerMeanRev_antitone hπ hπ_pos (by norm_num : (0 : EReal) ≤ 1) hL (hg 0) h,
    genAsympVar_powerMeanRev_antitone hπ hπ_pos (by norm_num : (-1 : EReal) ≤ 0) hL (hg (-1)) h,
    genAsympVar_powerMeanRev_antitone hπ hπ_pos bot_le hL hgap h⟩
/-- Six-level asymptotic-variance hierarchy under `HasPosOffDiag`. -/
theorem genAsympVar_chain_amgmhm_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) (h : X → ℝ) :
    let f (p : EReal) := genAsympVar hπ hπ_pos
      (isReversibleGenerator_powerMeanRev hπ_pos p hL)
      (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
        (isPosReversibleGenerator_powerMeanRev hπ_pos p hL hpos)) h
    f ⊤ ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0 ∧ f 0 ≤ f (-1) ∧ f (-1) ≤ f ⊥ :=
  genAsympVar_chain_amgmhm hπ hπ_pos hL
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_powerMeanRev hπ_pos ⊥ hL hpos)) h
/-- Reversible collapse of spectral gap, relaxation times, and asymptotic variance across `p`. -/
theorem mixing_powerMeanRev_eq_of_reversible {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (p : EReal) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) :
    genSpectralGap π (powerMeanRev π p L) = genSpectralGap π L ∧
      genRelaxationTimeENNReal π (powerMeanRev π p L) = genRelaxationTimeENNReal π L ∧
      genRelaxationTime π (powerMeanRev π p L) = genRelaxationTime π L ∧
      genAsympVar hπ hπ_pos
          (isReversibleGenerator_powerMeanRev hπ_pos p hL.isMarkovGenerator)
          (by rwa [powerMeanRev_eq_self_of_reversible hπ_pos p hL]) h =
        genAsympVar hπ hπ_pos hL hgap h := by
  have heq : powerMeanRev π p L = L := powerMeanRev_eq_self_of_reversible hπ_pos p hL
  exact ⟨by rw [heq], by rw [heq], by rw [heq], by congr 1⟩
end PowerMeanMixingAndChain

/-! ### 3. Arithmetic–Lorentz–Logarithmic–Geometric and Dual Mean Hierarchies -/

section MeanHierarchies
variable {X : Type*} [Fintype X]
private lemma sqrt_mul_lt_logarithmicMean_of_pos_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) : √(a * b) < Real.logarithmicMean a b := by
  let x : ℝ := √a; let y : ℝ := √b
  have hx : 0 < x := Real.sqrt_pos.mpr ha; have hy : 0 < y := Real.sqrt_pos.mpr hb
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha.le; have hy2 : y ^ 2 = b := Real.sq_sqrt hb.le
  have hxy : x ≠ y := fun h ↦ hab (by rw [← hx2, ← hy2, h])
  have hlog_ne : Real.log x - Real.log y ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hxy (Real.log_injOn_pos hx hy h)
  have hfac : Real.logarithmicMean a b = ((x + y) / 2) * Real.logarithmicMean x y := by
    rw [Real.logarithmicMean_of_pos_ne ha hb hab, Real.logarithmicMean_of_pos_ne hx hy hxy,
      ← hx2, ← hy2, Real.log_pow, Real.log_pow]; push_cast; field_simp [hlog_ne]; ring
  have h2 : √(x * y) < (x + y) / 2 := by
    nlinarith [Real.sq_sqrt (mul_pos hx hy).le, sq_pos_of_ne_zero (sub_ne_zero.mpr hxy),
      Real.sqrt_nonneg (x * y)]
  rw [show √(a * b) = √(x * y) * √(x * y) by
      rw [Real.mul_self_sqrt (mul_pos hx hy).le, Real.sqrt_mul ha.le], hfac]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h2 (Real.sqrt_pos.mpr (mul_pos hx hy)))
    (mul_le_mul_of_nonneg_left (Real.sqrt_mul_le_logarithmicMean hx.le hy.le) (by positivity))
/-- **Markov-chain arithmetic–Lorentz–logarithmic–geometric Peskun hierarchy**:
$P_1 \succeq P_{1/3} \succeq C_{1, \ln} \succeq P_0$. -/
theorem peskunDominates_am_lorentz_log_gm {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    PeskunDominates (powerMeanRev π 1 L) (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ∧
      PeskunDominates (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) (logMeanRev π 1 L) ∧
      PeskunDominates (logMeanRev π 1 L) (powerMeanRev π 0 L) :=
  ⟨peskunDominates_powerMeanRev hπ_pos (EReal.coe_le_coe_iff.mpr (by norm_num)) hL,
    fun _ _ hxy ↦ logMeanRev_one_le_powerMeanRev_third_of_ne hπ_pos hL hxy,
    fun _ _ hxy ↦ powerMeanRev_zero_le_logMeanRev_one_of_ne hπ_pos hL hxy⟩
/-- Unconditional joint equality characterization: for any Markov generator $L$ and $\pi > 0$,
$P_1 = P_{1/3} = C_{1, \ln} = P_0 \iff L \in \mathcal{L}(\pi)$. -/
theorem am_lorentz_log_gm_eq_iff_isReversibleGenerator {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    (powerMeanRev π 1 L = powerMeanRev π ((1 / 3 : ℝ) : EReal) L ∧
      powerMeanRev π ((1 / 3 : ℝ) : EReal) L = logMeanRev π 1 L ∧
      logMeanRev π 1 L = powerMeanRev π 0 L) ↔ IsReversibleGenerator π L := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ (powerMeanRev_eq_iff_isReversibleGenerator_of_zero_lt_right
    hπ_pos zero_lt_one zero_lt_one hL).mp (h1.trans (h2.trans h3)).symm, fun hrev ↦ ?_⟩
  rw [powerMeanRev_eq_self_of_reversible hπ_pos 1 hrev,
    powerMeanRev_eq_self_of_reversible hπ_pos ((1 / 3 : ℝ) : EReal) hrev,
    logMeanRev_eq_self_of_reversible hπ_pos 1 hrev,
    powerMeanRev_eq_self_of_reversible hπ_pos 0 hrev]
  exact ⟨rfl, rfl, rfl⟩
/-- Pairwise equality characterization $C_{1, \ln} = P_0 \iff L \in \mathcal{L}(\pi)$ under
`HasPosOffDiag`. -/
theorem logMeanRev_one_eq_powerMeanRev_zero_iff_of_posOffDiag {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    logMeanRev π 1 L = powerMeanRev π 0 L ↔ IsReversibleGenerator π L := by
  refine ⟨fun heq ↦ (piDual_eq_self_iff hπ_pos hL).mp ?_, fun hrev ↦ ?_⟩
  · refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [sum_piDual_row, hL.row_sum])
      fun x y hxy ↦ ?_
    by_contra hne
    have hxy_eq : logMeanRev π 1 L x y = powerMeanRev π 0 L x y := congrFun (congrFun heq x) y
    rw [logMeanRev_one_of_ne _ _ hxy, powerMeanRev_zero_of_ne hπ_pos hL hxy] at hxy_eq
    exact (sqrt_mul_lt_logarithmicMean_of_pos_ne (hpos hxy) ((hpos.piDual hπ_pos) hxy)
      (Ne.symm hne)).ne' hxy_eq
  · rw [logMeanRev_eq_self_of_reversible hπ_pos 1 hrev,
      powerMeanRev_eq_self_of_reversible hπ_pos 0 hrev]
/-- Unconditional pairwise equality characterization $P_{1/3} = C_{1, \ln} \iff L \in
\mathcal{L}(\pi)$ for every Markov generator $L$ and $\pi > 0$. -/
theorem powerMeanRev_third_eq_logMeanRev_one_iff {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    powerMeanRev π ((1 / 3 : ℝ) : EReal) L = logMeanRev π 1 L ↔ IsReversibleGenerator π L := by
  refine ⟨fun heq ↦ (piDual_eq_self_iff hπ_pos hL).mp ?_, fun hrev ↦ ?_⟩
  · refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [sum_piDual_row, hL.row_sum])
      fun x y hxy ↦ ?_
    have ha : 0 ≤ L x y := hL.offDiag hxy
    have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ_pos hL).offDiag hxy
    have hxy_eq : powerMeanRev π ((1 / 3 : ℝ) : EReal) L x y = logMeanRev π 1 L x y :=
      congrFun (congrFun heq x) y
    rw [powerMeanRev_coe_of_pos_of_ne hπ_pos (by norm_num) hL hxy,
      logMeanRev_one_of_ne _ _ hxy] at hxy_eq
    rcases eq_or_lt_of_le ha with ha0 | hap
    · rcases eq_or_lt_of_le hb with hb0 | hbp
      · rw [← ha0, ← hb0]
      · rw [← ha0, Real.logarithmicMean_of_nonpos_left le_rfl] at hxy_eq
        have hbp3 : 0 < piDual π L x y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hbp _
        exact absurd hxy_eq (by positivity : 0 < ((0 ^ (1 / 3 : ℝ) +
          piDual π L x y ^ (1 / 3 : ℝ)) / 2) ^ (1 / (1 / 3 : ℝ))).ne'
    · rcases eq_or_lt_of_le hb with hb0 | hbp
      · rw [← hb0, Real.logarithmicMean_of_nonpos_right _ le_rfl] at hxy_eq
        have hap3 : 0 < L x y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hap _
        exact absurd hxy_eq (by positivity : 0 < ((L x y ^ (1 / 3 : ℝ) + 0 ^ (1 / 3 : ℝ)) / 2) ^
          (1 / (1 / 3 : ℝ))).ne'
      · by_contra hne
        have hlt := logarithmicMean_lt_binPowerMean_third hap hbp (Ne.symm hne)
        rw [binPowerMean_coe_of_pos (by norm_num) ha hb] at hlt
        exact hlt.ne' hxy_eq
  · rw [powerMeanRev_eq_self_of_reversible hπ_pos ((1 / 3 : ℝ) : EReal) hrev,
      logMeanRev_eq_self_of_reversible hπ_pos 1 hrev]
/-- Pairwise equality characterization $P_{1/3} = C_{1, \ln} \iff L \in \mathcal{L}(\pi)$ under
`HasPosOffDiag`. -/
theorem powerMeanRev_third_eq_logMeanRev_one_iff_of_posOffDiag {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    powerMeanRev π ((1 / 3 : ℝ) : EReal) L = logMeanRev π 1 L ↔ IsReversibleGenerator π L :=
  powerMeanRev_third_eq_logMeanRev_one_iff hπ_pos hL
/-- Order-reversing Peskun dominance for dual-mean reversiblizations: if $M_1 \le M_2$ on
$(0, \infty)^2$ for positively homogeneous binary means, then $D_{M_1} \succeq D_{M_2}$. -/
theorem peskunDominates_dualMeanRev {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {M₁ M₂ : ℝ → ℝ → ℝ} (hM₁ : IsBinaryMean M₁) (hHom₁ : IsHomogBinaryMean M₁)
    (hM₂ : IsBinaryMean M₂) (hHom₂ : IsHomogBinaryMean M₂)
    (hle : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → M₁ a b ≤ M₂ a b)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    PeskunDominates (dualMeanRev π M₁ L) (dualMeanRev π M₂ L) := fun x y hxy ↦ by
  rw [dualMeanRev_of_ne_eq_dualBinaryMean hM₁ hHom₁ hπ_pos hL hxy,
    dualMeanRev_of_ne_eq_dualBinaryMean hM₂ hHom₂ hπ_pos hL hxy]
  exact dualBinaryMean_le_dualBinaryMean (fun _ _ ha hb ↦ hM₁.pos ha hb) hle
    (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ_pos hL).offDiag hxy)
/-- Self-duality of the geometric-mean reversiblization: `(dualPowerMeanRev π 0 L) =
powerMeanRev π 0 L`. -/
theorem dualPowerMeanRev_zero_eq {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : dualPowerMeanRev π 0 L = powerMeanRev π 0 L := by
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by rw [dualPowerMeanRev_def, sum_dualMeanRev_row, sum_powerMeanRev_row])
    fun x y hxy ↦ ?_
  have ha : 0 ≤ L x y := hL.offDiag hxy
  have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ_pos hL).offDiag hxy
  rw [dualPowerMeanRev_def,
    dualMeanRev_of_ne_eq_dualBinaryMean (instIsBinaryMean_binPowerMean _)
      (instIsHomogBinaryMean_binPowerMean _) hπ_pos hL hxy,
    EReal.coe_zero, powerMeanRev_zero_of_ne hπ_pos hL hxy]
  by_cases hp : 0 < L x y ∧ 0 < piDual π L x y
  · rw [dualBinaryMean_of_pos_or_pos _ (Or.inl hp.1), binPowerMean_zero ha hb,
      div_eq_iff (Real.sqrt_pos.mpr (mul_pos hp.1 hp.2)).ne',
      Real.mul_self_sqrt (mul_nonneg ha hb)]
  · rcases not_and_or.mp hp with ha0 | hb0
    · rw [le_antisymm (not_lt.mp ha0) ha, zero_mul, Real.sqrt_zero]
      rcases eq_or_lt_of_le hb with hb' | hbp
      · rw [← hb', dualBinaryMean_zero_zero]
      · rw [dualBinaryMean_of_pos_or_pos _ (Or.inr hbp), zero_mul, zero_div]
    · rw [le_antisymm (not_lt.mp hb0) hb, mul_zero, Real.sqrt_zero]
      rcases eq_or_lt_of_le ha with ha' | hap
      · rw [← ha', dualBinaryMean_zero_zero]
      · rw [dualBinaryMean_of_pos_or_pos _ (Or.inl hap), mul_zero, zero_div]
/-- **Dual power-mean Peskun dominance**: for $\pi > 0$ and $0 < p \le q$,
`(dualPowerMeanRev π p L)` dominates `(dualPowerMeanRev π q L)` off-diagonally. -/
theorem peskunDominates_dualPowerMeanRev {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    PeskunDominates (dualPowerMeanRev π p L) (dualPowerMeanRev π q L) := by
  rw [dualPowerMeanRev_eq_powerMeanRev_neg hp hπ_pos hL,
    dualPowerMeanRev_eq_powerMeanRev_neg (lt_of_lt_of_le hp hpq) hπ_pos hL]
  exact peskunDominates_powerMeanRev hπ_pos (EReal.coe_le_coe_iff.mpr (neg_le_neg hpq)) hL
/-- Dual power-mean Peskun dominance for $p \le q$ ($p \ne 0, q \ne 0$) under
`HasPosOffDiag`. -/
theorem peskunDominates_dualPowerMeanRev_of_posOffDiag {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    PeskunDominates (dualPowerMeanRev π p L) (dualPowerMeanRev π q L) := by
  rw [dualPowerMeanRev_eq_powerMeanRev_neg_of_pos_offDiag hp hπ_pos hpos,
    dualPowerMeanRev_eq_powerMeanRev_neg_of_pos_offDiag hq hπ_pos hpos]
  exact peskunDominates_powerMeanRev hπ_pos (EReal.coe_le_coe_iff.mpr (neg_le_neg hpq)) hL
/-- Equality characterization for dual power-mean reversiblizations under `HasPosOffDiag`. -/
theorem dualPowerMeanRev_eq_iff_isReversibleGenerator_of_posOffDiag {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p < q)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    dualPowerMeanRev π p L = dualPowerMeanRev π q L ↔ IsReversibleGenerator π L := by
  rw [dualPowerMeanRev_eq_powerMeanRev_neg_of_pos_offDiag hp hπ_pos hpos,
    dualPowerMeanRev_eq_powerMeanRev_neg_of_pos_offDiag hq hπ_pos hpos, eq_comm]
  exact powerMeanRev_eq_iff_isReversibleGenerator_of_pos_offDiag hπ_pos
    (EReal.coe_lt_coe_iff.mpr (neg_lt_neg hpq)) hL hpos
/-- **Dual geometric–logarithmic–Lorentz–Barker Peskun hierarchy**:
$P_0 \succeq D_{C_{1, \ln}} \succeq D_{P_{1/3}} \succeq D_{P_1}$. -/
theorem peskunDominates_dual_gm_log_lorentz_barker {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    PeskunDominates (powerMeanRev π 0 L) (dualLogMeanRev π 1 L) ∧
      PeskunDominates (dualLogMeanRev π 1 L) (dualPowerMeanRev π (1 / 3) L) ∧
      PeskunDominates (dualPowerMeanRev π (1 / 3) L) (dualPowerMeanRev π 1 L) := by
  refine ⟨?_, ?_, peskunDominates_dualPowerMeanRev hπ_pos (by norm_num) (by norm_num) hL⟩
  · rw [← dualPowerMeanRev_zero_eq hπ_pos hL, dualPowerMeanRev_def, dualLogMeanRev_def,
      EReal.coe_zero]
    exact peskunDominates_dualMeanRev hπ_pos
      (instIsBinaryMean_binPowerMean 0) (instIsHomogBinaryMean_binPowerMean 0)
      (isBinaryMean_genLogarithmicMean one_pos)
      (isHomogBinaryMean_genLogarithmicMean 1)
      (fun a b ha hb ↦ by
        rw [genLogarithmicMean_one_eq_logarithmicMean]
        exact binPowerMean_zero_le_logarithmicMean ha.le hb.le) hL
  · rw [dualLogMeanRev_def, dualPowerMeanRev_def]
    exact peskunDominates_dualMeanRev hπ_pos
      (isBinaryMean_genLogarithmicMean one_pos)
      (isHomogBinaryMean_genLogarithmicMean 1)
      (instIsBinaryMean_binPowerMean ((1 / 3 : ℝ) : EReal))
      (instIsHomogBinaryMean_binPowerMean ((1 / 3 : ℝ) : EReal))
      (fun a b ha hb ↦ by
        rw [genLogarithmicMean_one_eq_logarithmicMean]
        exact logarithmicMean_le_binPowerMean_third ha.le hb.le) hL
/-- Positive off-diagonal preservation for `dualPowerMeanRev`. -/
theorem isPosReversibleGenerator_dualPowerMeanRev {π : X → ℝ} (p : ℝ) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    IsPosReversibleGenerator π (dualPowerMeanRev π p L) := by
  refine ⟨isReversibleGenerator_dualPowerMeanRev p hπ_pos hL, ?_⟩
  rw [dualPowerMeanRev_def]
  exact hasPosOffDiag_dualMeanRev (instIsBinaryMean_binPowerMean _)
    (instIsHomogBinaryMean_binPowerMean _) hπ_pos hpos
/-- Positive off-diagonal preservation for `dualLogMeanRev` when $0 < p$. -/
theorem isPosReversibleGenerator_dualLogMeanRev {π : X → ℝ} {p : ℝ} (hp : 0 < p)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) :
    IsPosReversibleGenerator π (dualLogMeanRev π p L) := by
  refine ⟨isReversibleGenerator_dualLogMeanRev hp hπ_pos hL, ?_⟩
  rw [dualLogMeanRev_def]
  exact hasPosOffDiag_dualMeanRev (isBinaryMean_genLogarithmicMean hp)
    (isHomogBinaryMean_genLogarithmicMean p) hπ_pos hpos
/-- **Total-variation spectral-gap superadditivity**:
$\lambda_2(P_{-\infty}, \pi) + \lambda_2(\mathrm{TV}, \pi) \le \lambda_2(P_\infty, \pi)$. -/
theorem genSpectralGap_powerMeanRev_bot_add_tvRev_le_top [Nontrivial X] {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    genSpectralGap π (powerMeanRev π ⊥ L) + genSpectralGap π (tvRev π L) ≤
      genSpectralGap π (powerMeanRev π ⊤ L) := by
  rw [powerMeanRev_top_eq_bot_add_tvRev hπ_pos hL]
  exact genSpectralGap_add_ge hπ hπ_pos (powerMeanRev π ⊥ L) (tvRev π L)
end MeanHierarchies
end MatrixBlock3

/-! ### 4. Consequence Chains for Hitting, Spectral, and Asymptotic Variance Parameters -/

section ProbabilityTheoryBlock4
open ProbabilityTheory
section FourChainHittingCorollaries
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]
private lemma ctmcHitting_four_chain {π : X → ℝ} (hπ : IsProbDist π)
    {M₀ M₁ M₂ M₃ : Matrix X X ℝ}
    (h₀ : IsReversibleGenerator π M₀) (h₁ : IsReversibleGenerator π M₁)
    (h₂ : IsReversibleGenerator π M₂) (h₃ : IsReversibleGenerator π M₃)
    (hd : PeskunDominates M₃ M₂ ∧ PeskunDominates M₂ M₁ ∧ PeskunDominates M₁ M₀)
    (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    (let lp {M : Matrix X X ℝ} (hr : IsReversibleGenerator π M) :=
      ctmcHittingLaplace π hπ M hr.isMarkovGenerator A lam;
      lp h₀ ≤ lp h₁ ∧ lp h₁ ≤ lp h₂ ∧ lp h₂ ≤ lp h₃) ∧
    (let eh {M : Matrix X X ℝ} (hr : IsReversibleGenerator π M) :=
      ctmcExpectedHittingTime π hπ M hr.isMarkovGenerator A;
      eh h₃ ≤ eh h₂ ∧ eh h₂ ≤ eh h₁ ∧ eh h₁ ≤ eh h₀) ∧
    (let av {M : Matrix X X ℝ} (hr : IsReversibleGenerator π M) :=
      ctmcAvgHittingTime π hπ M hr.isMarkovGenerator;
      av h₃ ≤ av h₂ ∧ av h₂ ≤ av h₁ ∧ av h₁ ≤ av h₀) :=
  ⟨⟨ctmcHittingLaplace_le_of_peskunDominates hπ h₁ h₀ hd.2.2 A hlam,
      ctmcHittingLaplace_le_of_peskunDominates hπ h₂ h₁ hd.2.1 A hlam,
      ctmcHittingLaplace_le_of_peskunDominates hπ h₃ h₂ hd.1 A hlam⟩,
    ⟨ctmcExpectedHittingTime_ge_of_peskunDominates hπ h₃ h₂ hd.1 A,
      ctmcExpectedHittingTime_ge_of_peskunDominates hπ h₂ h₁ hd.2.1 A,
      ctmcExpectedHittingTime_ge_of_peskunDominates hπ h₁ h₀ hd.2.2 A⟩,
    ⟨ctmcAvgHittingTime_ge_of_peskunDominates hπ h₃ h₂ hd.1,
      ctmcAvgHittingTime_ge_of_peskunDominates hπ h₂ h₁ hd.2.1,
      ctmcAvgHittingTime_ge_of_peskunDominates hπ h₁ h₀ hd.2.2⟩⟩
/-- Stationary hitting-time Laplace transform hierarchy across $P_0, C_{1, \ln}, P_{1/3}, P_1$. -/
theorem ctmcHittingLaplace_am_lorentz_log_gm {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X)
    {lam : ℝ} (hlam : 0 < lam) :
    let lp (M : Matrix X X ℝ) (hM : M.IsMarkovGenerator) := ctmcHittingLaplace π hπ M hM A lam
    let p3 : EReal := ((1 / 3 : ℝ) : EReal)
    lp (powerMeanRev π 0 L) (isMarkovGenerator_powerMeanRev π 0 L) ≤
        lp (logMeanRev π 1 L) (isMarkovGenerator_logMeanRev π 1 L) ∧
      lp (logMeanRev π 1 L) (isMarkovGenerator_logMeanRev π 1 L) ≤
        lp (powerMeanRev π p3 L) (isMarkovGenerator_powerMeanRev π p3 L) ∧
      lp (powerMeanRev π p3 L) (isMarkovGenerator_powerMeanRev π p3 L) ≤
        lp (powerMeanRev π 1 L) (isMarkovGenerator_powerMeanRev π 1 L) :=
  (ctmcHitting_four_chain hπ (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 1 hL)
    (peskunDominates_am_lorentz_log_gm hπ_pos hL) A hlam).1
/-- Expected hitting-time hierarchy across $P_1, P_{1/3}, C_{1, \ln}, P_0$. -/
theorem ctmcExpectedHittingTime_am_lorentz_log_gm {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X) :
    let eh (M : Matrix X X ℝ) (hM : M.IsMarkovGenerator) := ctmcExpectedHittingTime π hπ M hM A
    let p3 : EReal := ((1 / 3 : ℝ) : EReal)
    eh (powerMeanRev π 1 L) (isMarkovGenerator_powerMeanRev π 1 L) ≤
        eh (powerMeanRev π p3 L) (isMarkovGenerator_powerMeanRev π p3 L) ∧
      eh (powerMeanRev π p3 L) (isMarkovGenerator_powerMeanRev π p3 L) ≤
        eh (logMeanRev π 1 L) (isMarkovGenerator_logMeanRev π 1 L) ∧
      eh (logMeanRev π 1 L) (isMarkovGenerator_logMeanRev π 1 L) ≤
        eh (powerMeanRev π 0 L) (isMarkovGenerator_powerMeanRev π 0 L) :=
  (ctmcHitting_four_chain hπ (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 1 hL)
    (peskunDominates_am_lorentz_log_gm hπ_pos hL) A one_pos).2.1
/-- Stationary-weighted average hitting-time hierarchy across $P_1, P_{1/3}, C_{1, \ln}, P_0$. -/
theorem ctmcAvgHittingTime_am_lorentz_log_gm {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    let av (M : Matrix X X ℝ) (hM : M.IsMarkovGenerator) := ctmcAvgHittingTime π hπ M hM
    let p3 : EReal := ((1 / 3 : ℝ) : EReal)
    av (powerMeanRev π 1 L) (isMarkovGenerator_powerMeanRev π 1 L) ≤
        av (powerMeanRev π p3 L) (isMarkovGenerator_powerMeanRev π p3 L) ∧
      av (powerMeanRev π p3 L) (isMarkovGenerator_powerMeanRev π p3 L) ≤
        av (logMeanRev π 1 L) (isMarkovGenerator_logMeanRev π 1 L) ∧
      av (logMeanRev π 1 L) (isMarkovGenerator_logMeanRev π 1 L) ≤
        av (powerMeanRev π 0 L) (isMarkovGenerator_powerMeanRev π 0 L) :=
  (ctmcHitting_four_chain hπ (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 1 hL)
    (peskunDominates_am_lorentz_log_gm hπ_pos hL) ∅ one_pos).2.2
/-- Antitonicity of Laplace transforms along `dualPowerMeanRev` for $0 < p \le q$. -/
theorem ctmcHittingLaplace_dualPowerMeanRev_antitone {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    ctmcHittingLaplace π hπ (dualPowerMeanRev π q L)
        (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL).isMarkovGenerator A lam ≤
      ctmcHittingLaplace π hπ (dualPowerMeanRev π p L)
        (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL).isMarkovGenerator A lam :=
  ctmcHittingLaplace_le_of_peskunDominates hπ
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
    (peskunDominates_dualPowerMeanRev hπ_pos hp hpq hL) A hlam
/-- Monotonicity of expected hitting times along `dualPowerMeanRev` for $0 < p \le q$. -/
theorem ctmcExpectedHittingTime_dualPowerMeanRev_mono {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (A : Set X) :
    ctmcExpectedHittingTime π hπ (dualPowerMeanRev π p L)
        (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL).isMarkovGenerator A ≤
      ctmcExpectedHittingTime π hπ (dualPowerMeanRev π q L)
        (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL).isMarkovGenerator A :=
  ctmcExpectedHittingTime_ge_of_peskunDominates hπ
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
    (peskunDominates_dualPowerMeanRev hπ_pos hp hpq hL) A
/-- Monotonicity of average hitting times along `dualPowerMeanRev` for $0 < p \le q$. -/
theorem ctmcAvgHittingTime_dualPowerMeanRev_mono {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    ctmcAvgHittingTime π hπ (dualPowerMeanRev π p L)
        (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL).isMarkovGenerator ≤
      ctmcAvgHittingTime π hπ (dualPowerMeanRev π q L)
        (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL).isMarkovGenerator :=
  ctmcAvgHittingTime_ge_of_peskunDominates hπ
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
    (peskunDominates_dualPowerMeanRev hπ_pos hp hpq hL)
/-- Stationary hitting-time Laplace transform hierarchy across
$D_{P_1}, D_{P_{1/3}}, D_{C_{1, \ln}}, P_0$. -/
theorem ctmcHittingLaplace_dual_gm_log_lorentz_barker {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X)
    {lam : ℝ} (hlam : 0 < lam) :
    let lp {M : Matrix X X ℝ} (hr : IsReversibleGenerator π M) :=
      ctmcHittingLaplace π hπ M hr.isMarkovGenerator A lam
    lp (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL) ≤
        lp (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL) ∧
      lp (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL) ≤
        lp (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL) ∧
      lp (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL) ≤
        lp (isReversibleGenerator_powerMeanRev hπ_pos 0 hL) :=
  (ctmcHitting_four_chain hπ (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL)
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (peskunDominates_dual_gm_log_lorentz_barker hπ_pos hL) A hlam).1
/-- Expected hitting-time hierarchy across $P_0, D_{C_{1, \ln}}, D_{P_{1/3}}, D_{P_1}$. -/
theorem ctmcExpectedHittingTime_dual_gm_log_lorentz_barker {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X) :
    let eh {M : Matrix X X ℝ} (hr : IsReversibleGenerator π M) :=
      ctmcExpectedHittingTime π hπ M hr.isMarkovGenerator A
    eh (isReversibleGenerator_powerMeanRev hπ_pos 0 hL) ≤
        eh (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL) ∧
      eh (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL) ≤
        eh (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL) ∧
      eh (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL) ≤
        eh (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL) :=
  (ctmcHitting_four_chain hπ (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL)
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (peskunDominates_dual_gm_log_lorentz_barker hπ_pos hL) A one_pos).2.1
/-- Average hitting-time hierarchy across $P_0, D_{C_{1, \ln}}, D_{P_{1/3}}, D_{P_1}$. -/
theorem ctmcAvgHittingTime_dual_gm_log_lorentz_barker {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    let av {M : Matrix X X ℝ} (hr : IsReversibleGenerator π M) :=
      ctmcAvgHittingTime π hπ M hr.isMarkovGenerator
    av (isReversibleGenerator_powerMeanRev hπ_pos 0 hL) ≤
        av (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL) ∧
      av (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL) ≤
        av (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL) ∧
      av (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL) ≤
        av (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL) :=
  (ctmcHitting_four_chain hπ (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL)
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (peskunDominates_dual_gm_log_lorentz_barker hπ_pos hL) ∅ one_pos).2.2
end FourChainHittingCorollaries
end ProbabilityTheoryBlock4

section MatrixBlock5
open Matrix ProbabilityTheory
open ProbabilityTheory

section FourChainMixingCorollaries
variable {X : Type*} [Fintype X] [Nontrivial X]
private lemma mixing_four_chain {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {M₀ M₁ M₂ M₃ : Matrix X X ℝ}
    (h₀ : IsReversibleGenerator π M₀) (h₁ : IsReversibleGenerator π M₁)
    (h₂ : IsReversibleGenerator π M₂) (h₃ : IsReversibleGenerator π M₃)
    (hd : PeskunDominates M₃ M₂ ∧ PeskunDominates M₂ M₁ ∧ PeskunDominates M₁ M₀) :
    (genSpectralGap π M₀ ≤ genSpectralGap π M₁ ∧ genSpectralGap π M₁ ≤ genSpectralGap π M₂ ∧
      genSpectralGap π M₂ ≤ genSpectralGap π M₃) ∧
    (genRelaxationTimeENNReal π M₃ ≤ genRelaxationTimeENNReal π M₂ ∧
      genRelaxationTimeENNReal π M₂ ≤ genRelaxationTimeENNReal π M₁ ∧
      genRelaxationTimeENNReal π M₁ ≤ genRelaxationTimeENNReal π M₀) :=
  ⟨⟨genSpectralGap_le_of_peskunDominates hπ hπ_pos h₁ h₀ hd.2.2,
      genSpectralGap_le_of_peskunDominates hπ hπ_pos h₂ h₁ hd.2.1,
      genSpectralGap_le_of_peskunDominates hπ hπ_pos h₃ h₂ hd.1⟩,
    ⟨genRelaxationTimeENNReal_ge_of_peskunDominates hπ hπ_pos h₃ h₂ hd.1,
      genRelaxationTimeENNReal_ge_of_peskunDominates hπ hπ_pos h₂ h₁ hd.2.1,
      genRelaxationTimeENNReal_ge_of_peskunDominates hπ hπ_pos h₁ h₀ hd.2.2⟩⟩
private lemma real_mixing_four_chain {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {M₀ M₁ M₂ M₃ : Matrix X X ℝ}
    (h₀ : IsReversibleGenerator π M₀) (h₁ : IsReversibleGenerator π M₁)
    (h₂ : IsReversibleGenerator π M₂) (h₃ : IsReversibleGenerator π M₃)
    (hd : PeskunDominates M₃ M₂ ∧ PeskunDominates M₂ M₁ ∧ PeskunDominates M₁ M₀)
    (hg₀ : 0 < genSpectralGap π M₀) (h : X → ℝ) :
    let hg₁ := lt_of_lt_of_le hg₀ (genSpectralGap_le_of_peskunDominates hπ hπ_pos h₁ h₀ hd.2.2)
    let hg₂ := lt_of_lt_of_le hg₁ (genSpectralGap_le_of_peskunDominates hπ hπ_pos h₂ h₁ hd.2.1)
    let hg₃ := lt_of_lt_of_le hg₂ (genSpectralGap_le_of_peskunDominates hπ hπ_pos h₃ h₂ hd.1)
    (genRelaxationTime π M₃ ≤ genRelaxationTime π M₂ ∧
      genRelaxationTime π M₂ ≤ genRelaxationTime π M₁ ∧
      genRelaxationTime π M₁ ≤ genRelaxationTime π M₀) ∧
    (genAsympVar hπ hπ_pos h₃ hg₃ h ≤ genAsympVar hπ hπ_pos h₂ hg₂ h ∧
      genAsympVar hπ hπ_pos h₂ hg₂ h ≤ genAsympVar hπ hπ_pos h₁ hg₁ h ∧
      genAsympVar hπ hπ_pos h₁ hg₁ h ≤ genAsympVar hπ hπ_pos h₀ hg₀ h) := by
  intro hg₁ hg₂ hg₃
  exact ⟨⟨genRelaxationTime_ge_of_peskunDominates hπ hπ_pos h₃ h₂ hd.1 hg₂,
      genRelaxationTime_ge_of_peskunDominates hπ hπ_pos h₂ h₁ hd.2.1 hg₁,
      genRelaxationTime_ge_of_peskunDominates hπ hπ_pos h₁ h₀ hd.2.2 hg₀⟩,
    ⟨genAsympVar_le_of_peskunDominates hπ hπ_pos h₃ h₂ hg₂ hd.1 h,
      genAsympVar_le_of_peskunDominates hπ hπ_pos h₂ h₁ hg₁ hd.2.1 h,
      genAsympVar_le_of_peskunDominates hπ hπ_pos h₁ h₀ hg₀ hd.2.2 h⟩⟩
/-- Spectral-gap hierarchy across $P_0, C_{1, \ln}, P_{1/3}, P_1$. -/
theorem genSpectralGap_am_lorentz_log_gm {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genSpectralGap π (powerMeanRev π 0 L) ≤ genSpectralGap π (logMeanRev π 1 L) ∧
      genSpectralGap π (logMeanRev π 1 L) ≤
        genSpectralGap π (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ∧
      genSpectralGap π (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ≤
        genSpectralGap π (powerMeanRev π 1 L) :=
  (mixing_four_chain hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 1 hL)
    (peskunDominates_am_lorentz_log_gm hπ_pos hL)).1
/-- Extended-real relaxation-time hierarchy across $P_1, P_{1/3}, C_{1, \ln}, P_0$. -/
theorem genRelaxationTimeENNReal_am_lorentz_log_gm {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genRelaxationTimeENNReal π (powerMeanRev π 1 L) ≤
        genRelaxationTimeENNReal π (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ∧
      genRelaxationTimeENNReal π (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ≤
        genRelaxationTimeENNReal π (logMeanRev π 1 L) ∧
      genRelaxationTimeENNReal π (logMeanRev π 1 L) ≤
        genRelaxationTimeENNReal π (powerMeanRev π 0 L) :=
  (mixing_four_chain hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 1 hL)
    (peskunDominates_am_lorentz_log_gm hπ_pos hL)).2
/-- Real relaxation-time hierarchy across $P_1, P_{1/3}, C_{1, \ln}, P_0$ when
$\lambda_2(P_0, \pi) > 0$. -/
theorem genRelaxationTime_am_lorentz_log_gm {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hgap : 0 < genSpectralGap π (powerMeanRev π 0 L)) :
    genRelaxationTime π (powerMeanRev π 1 L) ≤
        genRelaxationTime π (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ∧
      genRelaxationTime π (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ≤
        genRelaxationTime π (logMeanRev π 1 L) ∧
      genRelaxationTime π (logMeanRev π 1 L) ≤ genRelaxationTime π (powerMeanRev π 0 L) :=
  (real_mixing_four_chain hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 1 hL)
    (peskunDominates_am_lorentz_log_gm hπ_pos hL) hgap 0).1
/-- Real relaxation-time hierarchy across $P_1, P_{1/3}, C_{1, \ln}, P_0$ under
`HasPosOffDiag`. -/
theorem genRelaxationTime_am_lorentz_log_gm_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) :
    genRelaxationTime π (powerMeanRev π 1 L) ≤
        genRelaxationTime π (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ∧
      genRelaxationTime π (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ≤
        genRelaxationTime π (logMeanRev π 1 L) ∧
      genRelaxationTime π (logMeanRev π 1 L) ≤ genRelaxationTime π (powerMeanRev π 0 L) :=
  genRelaxationTime_am_lorentz_log_gm hπ hπ_pos hL
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_powerMeanRev hπ_pos 0 hL hpos))
/-- Asymptotic-variance hierarchy across $P_1, P_{1/3}, C_{1, \ln}, P_0$ when
$\lambda_2(P_0, \pi) > 0$. -/
theorem genAsympVar_am_lorentz_log_gm {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hgap : 0 < genSpectralGap π (powerMeanRev π 0 L)) (h : X → ℝ) :
    let h₀ := isReversibleGenerator_powerMeanRev hπ_pos 0 hL
    let h₁ := isReversibleGenerator_logMeanRev one_pos hπ_pos hL
    let h₂ := isReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL
    let h₃ := isReversibleGenerator_powerMeanRev hπ_pos 1 hL
    let hg₁ := lt_of_lt_of_le hgap (genSpectralGap_am_lorentz_log_gm hπ hπ_pos hL).1
    let hg₂ := lt_of_lt_of_le hg₁ (genSpectralGap_am_lorentz_log_gm hπ hπ_pos hL).2.1
    let hg₃ := lt_of_lt_of_le hg₂ (genSpectralGap_am_lorentz_log_gm hπ hπ_pos hL).2.2
    genAsympVar hπ hπ_pos h₃ hg₃ h ≤ genAsympVar hπ hπ_pos h₂ hg₂ h ∧
      genAsympVar hπ hπ_pos h₂ hg₂ h ≤ genAsympVar hπ hπ_pos h₁ hg₁ h ∧
      genAsympVar hπ hπ_pos h₁ hg₁ h ≤ genAsympVar hπ hπ_pos h₀ hgap h :=
  (real_mixing_four_chain hπ hπ_pos (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 1 hL)
    (peskunDominates_am_lorentz_log_gm hπ_pos hL) hgap h).2
/-- Asymptotic-variance hierarchy across $P_1, P_{1/3}, C_{1, \ln}, P_0$ under
`HasPosOffDiag`. -/
theorem genAsympVar_am_lorentz_log_gm_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) (h : X → ℝ) :
    let av {M : Matrix X X ℝ} (hp : IsPosReversibleGenerator π M) :=
      genAsympVar hπ hπ_pos hp.isReversibleGenerator
        (genSpectralGap_pos_of_posOffDiag hπ hπ_pos hp) h
    av (isPosReversibleGenerator_powerMeanRev hπ_pos 1 hL hpos) ≤
        av (isPosReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL hpos) ∧
      av (isPosReversibleGenerator_powerMeanRev hπ_pos ((1 / 3 : ℝ) : EReal) hL hpos) ≤
        av (isPosReversibleGenerator_logMeanRev one_pos hπ_pos hL hpos) ∧
      av (isPosReversibleGenerator_logMeanRev one_pos hπ_pos hL hpos) ≤
        av (isPosReversibleGenerator_powerMeanRev hπ_pos 0 hL hpos) :=
  genAsympVar_am_lorentz_log_gm hπ hπ_pos hL
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_powerMeanRev hπ_pos 0 hL hpos)) h
/-- Antitonicity of the spectral gap along `dualPowerMeanRev` for $0 < p \le q$. -/
theorem genSpectralGap_dualPowerMeanRev_antitone {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    genSpectralGap π (dualPowerMeanRev π q L) ≤ genSpectralGap π (dualPowerMeanRev π p L) :=
  genSpectralGap_le_of_peskunDominates hπ hπ_pos
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
    (peskunDominates_dualPowerMeanRev hπ_pos hp hpq hL)
/-- Antitonicity of the spectral gap along `dualPowerMeanRev` for $p \le q$
($p \ne 0, q \ne 0$) under `HasPosOffDiag`. -/
theorem genSpectralGap_dualPowerMeanRev_antitone_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≤ q)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    genSpectralGap π (dualPowerMeanRev π q L) ≤ genSpectralGap π (dualPowerMeanRev π p L) :=
  genSpectralGap_le_of_peskunDominates hπ hπ_pos
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
    (peskunDominates_dualPowerMeanRev_of_posOffDiag hπ_pos hp hq hpq hL hpos)
/-- Monotonicity of `genRelaxationTimeENNReal` along `dualPowerMeanRev` for $0 < p \le q$. -/
theorem genRelaxationTimeENNReal_dualPowerMeanRev_mono {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    genRelaxationTimeENNReal π (dualPowerMeanRev π p L) ≤
      genRelaxationTimeENNReal π (dualPowerMeanRev π q L) :=
  genRelaxationTimeENNReal_ge_of_peskunDominates hπ hπ_pos
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
    (peskunDominates_dualPowerMeanRev hπ_pos hp hpq hL)
/-- Monotonicity of `genRelaxationTime` along `dualPowerMeanRev` under `HasPosOffDiag`. -/
theorem genRelaxationTime_dualPowerMeanRev_mono_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≤ q)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    genRelaxationTime π (dualPowerMeanRev π p L) ≤ genRelaxationTime π (dualPowerMeanRev π q L) :=
  genRelaxationTime_ge_of_peskunDominates hπ hπ_pos
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
    (peskunDominates_dualPowerMeanRev_of_posOffDiag hπ_pos hp hq hpq hL hpos)
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_dualPowerMeanRev q hπ_pos hL hpos))
/-- Monotonicity of `genAsympVar` along `dualPowerMeanRev` for $0 < p \le q$. -/
theorem genAsympVar_dualPowerMeanRev_mono {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hgap : 0 < genSpectralGap π (dualPowerMeanRev π q L)) (h : X → ℝ) :
    genAsympVar hπ hπ_pos (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
        (lt_of_lt_of_le hgap (genSpectralGap_dualPowerMeanRev_antitone hπ hπ_pos hp hpq hL)) h ≤
      genAsympVar hπ hπ_pos (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL) hgap h :=
  genAsympVar_le_of_peskunDominates hπ hπ_pos
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL) hgap
    (peskunDominates_dualPowerMeanRev hπ_pos hp hpq hL) h
/-- Monotonicity of `genAsympVar` along `dualPowerMeanRev` under `HasPosOffDiag`. -/
theorem genAsympVar_dualPowerMeanRev_mono_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≤ q)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) (h : X → ℝ) :
    genAsympVar hπ hπ_pos (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
        (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
          (isPosReversibleGenerator_dualPowerMeanRev p hπ_pos hL hpos)) h ≤
      genAsympVar hπ hπ_pos (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
        (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
          (isPosReversibleGenerator_dualPowerMeanRev q hπ_pos hL hpos)) h :=
  genAsympVar_le_of_peskunDominates hπ hπ_pos
    (isReversibleGenerator_dualPowerMeanRev p hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev q hπ_pos hL)
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_dualPowerMeanRev q hπ_pos hL hpos))
    (peskunDominates_dualPowerMeanRev_of_posOffDiag hπ_pos hp hq hpq hL hpos) h
/-- Spectral-gap hierarchy across $D_{P_1}, D_{P_{1/3}}, D_{C_{1, \ln}}, P_0$. -/
theorem genSpectralGap_dual_gm_log_lorentz_barker {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genSpectralGap π (dualPowerMeanRev π 1 L) ≤ genSpectralGap π (dualPowerMeanRev π (1 / 3) L) ∧
      genSpectralGap π (dualPowerMeanRev π (1 / 3) L) ≤ genSpectralGap π (dualLogMeanRev π 1 L) ∧
      genSpectralGap π (dualLogMeanRev π 1 L) ≤ genSpectralGap π (powerMeanRev π 0 L) :=
  (mixing_four_chain hπ hπ_pos (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL)
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (peskunDominates_dual_gm_log_lorentz_barker hπ_pos hL)).1
/-- Extended-real relaxation-time hierarchy across $P_0, D_{C_{1, \ln}}, D_{P_{1/3}}, D_{P_1}$. -/
theorem genRelaxationTimeENNReal_dual_gm_log_lorentz_barker {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genRelaxationTimeENNReal π (powerMeanRev π 0 L) ≤
        genRelaxationTimeENNReal π (dualLogMeanRev π 1 L) ∧
      genRelaxationTimeENNReal π (dualLogMeanRev π 1 L) ≤
        genRelaxationTimeENNReal π (dualPowerMeanRev π (1 / 3) L) ∧
      genRelaxationTimeENNReal π (dualPowerMeanRev π (1 / 3) L) ≤
        genRelaxationTimeENNReal π (dualPowerMeanRev π 1 L) :=
  (mixing_four_chain hπ hπ_pos (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL)
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (peskunDominates_dual_gm_log_lorentz_barker hπ_pos hL)).2
/-- Real relaxation-time hierarchy across $P_0, D_{C_{1, \ln}}, D_{P_{1/3}}, D_{P_1}$ under
`HasPosOffDiag`. -/
theorem genRelaxationTime_dual_gm_log_lorentz_barker_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) :
    genRelaxationTime π (powerMeanRev π 0 L) ≤ genRelaxationTime π (dualLogMeanRev π 1 L) ∧
      genRelaxationTime π (dualLogMeanRev π 1 L) ≤
        genRelaxationTime π (dualPowerMeanRev π (1 / 3) L) ∧
      genRelaxationTime π (dualPowerMeanRev π (1 / 3) L) ≤
        genRelaxationTime π (dualPowerMeanRev π 1 L) :=
  (real_mixing_four_chain hπ hπ_pos (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL)
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (peskunDominates_dual_gm_log_lorentz_barker hπ_pos hL)
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL hpos)) 0).1
/-- Asymptotic-variance hierarchy across $P_0, D_{C_{1, \ln}}, D_{P_{1/3}}, D_{P_1}$ under
`HasPosOffDiag`. -/
theorem genAsympVar_dual_gm_log_lorentz_barker_of_posOffDiag {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) (h : X → ℝ) :
    let av {M : Matrix X X ℝ} (hp : IsPosReversibleGenerator π M) :=
      genAsympVar hπ hπ_pos hp.isReversibleGenerator
        (genSpectralGap_pos_of_posOffDiag hπ hπ_pos hp) h
    av (isPosReversibleGenerator_powerMeanRev hπ_pos 0 hL hpos) ≤
        av (isPosReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL hpos) ∧
      av (isPosReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL hpos) ≤
        av (isPosReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL hpos) ∧
      av (isPosReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL hpos) ≤
        av (isPosReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL hpos) :=
  (real_mixing_four_chain hπ hπ_pos (isReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL)
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL)
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL)
    (isReversibleGenerator_powerMeanRev hπ_pos 0 hL)
    (peskunDominates_dual_gm_log_lorentz_barker hπ_pos hL)
    (genSpectralGap_pos_of_posOffDiag hπ hπ_pos
      (isPosReversibleGenerator_dualPowerMeanRev 1 hπ_pos hL hpos)) h).2
end FourChainMixingCorollaries

/-! ### 5. Intended-Domain Strict-Separation Benchmark on `Fin 3` -/

section FinThreeStrictBenchmark
open ProbabilityTheory
private lemma finThree_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  fin_cases x
  · exact h0
  · exact h1
  · exact h2
private lemma constOffDiag_finThree_diag {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R.IsMarkovGenerator) {c : ℝ} (hoff : ∀ ⦃x y : Fin 3⦄, x ≠ y → R x y = c) (x : Fin 3) :
    R x x = -2 * c :=
  finThree_cases (fun z ↦ R z z = -2 * c)
    (by have h := hR.row_sum 0; rw [Fin.sum_univ_three] at h
        linarith [hoff (by decide : (0 : Fin 3) ≠ 1), hoff (by decide : (0 : Fin 3) ≠ 2)])
    (by have h := hR.row_sum 1; rw [Fin.sum_univ_three] at h
        linarith [hoff (by decide : (1 : Fin 3) ≠ 0), hoff (by decide : (1 : Fin 3) ≠ 2)])
    (by have h := hR.row_sum 2; rw [Fin.sum_univ_three] at h
        linarith [hoff (by decide : (2 : Fin 3) ≠ 0), hoff (by decide : (2 : Fin 3) ≠ 1)]) x
private lemma constOffDiag_finThree_neg_mulVec_meanZero {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R.IsMarkovGenerator) {c : ℝ} (hoff : ∀ ⦃x y : Fin 3⦄, x ≠ y → R x y = c)
    {f : Fin 3 → ℝ} (hf : ∑ x : Fin 3, (1 / 3 : ℝ) * f x = 0) :
    (-R) *ᵥ f = (3 * c) • f := by
  have hf0 : f 0 + f 1 + f 2 = 0 := by rw [Fin.sum_univ_three] at hf; linarith
  ext x; refine finThree_cases (fun z ↦ ((-R) *ᵥ f) z = ((3 * c) • f) z) ?_ ?_ ?_ x <;>
    rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · rw [constOffDiag_finThree_diag hR hoff 0, hoff (by decide : (0 : Fin 3) ≠ 1),
      hoff (by decide : (0 : Fin 3) ≠ 2)]; linear_combination -c * hf0
  · rw [hoff (by decide : (1 : Fin 3) ≠ 0), constOffDiag_finThree_diag hR hoff 1,
      hoff (by decide : (1 : Fin 3) ≠ 2)]; linear_combination -c * hf0
  · rw [hoff (by decide : (2 : Fin 3) ≠ 0), hoff (by decide : (2 : Fin 3) ≠ 1),
      constOffDiag_finThree_diag hR hoff 2]; linear_combination -c * hf0
private lemma constOffDiag_finThree_mixing {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : IsReversibleGenerator (fun _ ↦ (1 / 3 : ℝ)) R) {c : ℝ} (hc : 0 < c)
    (hoff : ∀ ⦃x y : Fin 3⦄, x ≠ y → R x y = c) :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩
    let hπ_pos : ∀ x : Fin 3, 0 < π x := fun _ ↦ by norm_num
    let h₀ : Fin 3 → ℝ := fun x ↦ if x = 0 then 1 else if x = 1 then -1 else 0
    genSpectralGap π R = 3 * c ∧ genRelaxationTime π R = 1 / (3 * c) ∧
      (∀ hgap : 0 < genSpectralGap π R, genAsympVar hπ hπ_pos hR hgap h₀ = 4 / (9 * c)) := by
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hπ_pos : ∀ x : Fin 3, 0 < π x := fun _ ↦ by norm_num
  have hgap_eq : genSpectralGap π R = 3 * c := by
    obtain ⟨f, hf_mean, hf_sq, hf_val⟩ := exists_eq_genSpectralGap hπ hπ_pos R
    have hl2 : l2Inner π f f = 1 :=
      (l2Inner_def π f f).trans ((Finset.sum_congr rfl fun _ _ ↦ by ring).trans hf_sq)
    rw [← hf_val, constOffDiag_finThree_neg_mulVec_meanZero hR.isMarkovGenerator hoff hf_mean,
      l2Inner_smul_left, hl2, mul_one]
  refine ⟨hgap_eq, by rw [genRelaxationTime_def, hgap_eq], fun hgap ↦ ?_⟩
  let h₀ : Fin 3 → ℝ := fun x ↦ if x = 0 then 1 else if x = 1 then -1 else 0
  have hh₀ : ∑ x : Fin 3, π x * h₀ x = 0 := by norm_num [π, h₀, Fin.sum_univ_three]
  let g₀ : Fin 3 → ℝ := (-1 / (3 * c)) • h₀
  have hg₀ : R *ᵥ g₀ = h₀ := by
    have hact := constOffDiag_finThree_neg_mulVec_meanZero hR.isMarkovGenerator hoff hh₀
    rw [Matrix.neg_mulVec] at hact; dsimp only [g₀]
    rw [Matrix.mulVec_smul, neg_eq_iff_eq_neg.mp hact, ← neg_smul, smul_smul,
      show (-1 / (3 * c)) * -(3 * c) = 1 by field_simp [hc.ne'], one_smul]
  rw [genAsympVar_eq_neg_two_l2Inner_of_mulVec_eq hπ hπ_pos hR hgap hh₀ hg₀]
  simp only [l2Inner_def, π, g₀, h₀, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num; field_simp [hc.ne']; ring
private lemma constOffDiag_finThree_hitting {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R.IsMarkovGenerator) {c : ℝ} (hc : 0 < c)
    (hoff : ∀ ⦃x y : Fin 3⦄, x ≠ y → R x y = c) :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩
    ctmcHittingLaplace π hπ R hR {(0 : Fin 3)} 1 = (3 * c + 1) / (3 * (c + 1)) ∧
      ctmcExpectedHittingTime π hπ R hR {(0 : Fin 3)} = ENNReal.ofReal (2 / (3 * c)) := by
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩
  let u : Fin 3 → ℝ := fun x ↦
    ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) R hR {(0 : Fin 3)} 1
  have hu0 : u 0 = 1 := ctmcHittingLaplace_point_of_mem R hR (Set.mem_singleton 0) 1
  have hu1_eq : 1 * u 1 - (R *ᵥ u) 1 = 0 :=
    ctmcHittingLaplace_dirichlet_eq R hR {(0 : Fin 3)} one_pos (x := 1) (by decide)
  have hu2_eq : 1 * u 2 - (R *ᵥ u) 2 = 0 :=
    ctmcHittingLaplace_dirichlet_eq R hR {(0 : Fin 3)} one_pos (x := 2) (by decide)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hoff (by decide : (1 : Fin 3) ≠ 0),
    constOffDiag_finThree_diag hR hoff 1, hoff (by decide : (1 : Fin 3) ≠ 2), hu0] at hu1_eq
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hoff (by decide : (2 : Fin 3) ≠ 0),
    hoff (by decide : (2 : Fin 3) ≠ 1), constOffDiag_finThree_diag hR hoff 2, hu0] at hu2_eq
  have hu12 : u 1 = u 2 := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : (3 * c + 1) * (u 1 - u 2) = 0)).resolve_left (by positivity))
  have hu1_val : u 1 = c / (c + 1) := by rw [eq_div_iff (by positivity : c + 1 ≠ 0)]; linarith
  refine ⟨?_, ?_⟩
  · rw [ctmcHittingLaplace_eq_sum π hπ R hR {(0 : Fin 3)} one_pos]
    change ∑ x : Fin 3, π x * u x = _
    rw [Fin.sum_univ_three, hu0, ← hu12, hu1_val]
    dsimp only [π]; field_simp [(by positivity : c + 1 ≠ 0)]; ring
  · let w : Fin 3 → ℝ := fun x ↦ if x = 0 then 0 else 1 / c
    have hw_mem : ∀ x ∈ ({(0 : Fin 3)} : Set (Fin 3)), w x = 0 := fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; rfl
    have hw_nn : ∀ x : Fin 3, 0 ≤ w x :=
      finThree_cases (fun z ↦ 0 ≤ w z) (by simp [w]) (by simp [w, hc.le]) (by simp [w, hc.le])
    have hw_eq : ∀ x ∉ ({(0 : Fin 3)} : Set (Fin 3)), ((-R) *ᵥ w) x = 1 :=
      finThree_cases (fun z ↦ z ∉ ({(0 : Fin 3)} : Set (Fin 3)) → ((-R) *ᵥ w) z = 1)
        (fun h0 ↦ absurd (Set.mem_singleton 0) h0)
        (fun _ ↦ by
          rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            hoff (by decide : (1 : Fin 3) ≠ 0), constOffDiag_finThree_diag hR hoff 1,
            hoff (by decide : (1 : Fin 3) ≠ 2)]
          dsimp only [w]; norm_num; field_simp [hc.ne']; ring)
        (fun _ ↦ by
          rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            hoff (by decide : (2 : Fin 3) ≠ 0), hoff (by decide : (2 : Fin 3) ≠ 1),
            constOffDiag_finThree_diag hR hoff 2]
          dsimp only [w]; norm_num; field_simp [hc.ne']; ring)
    rw [ctmcExpectedHittingTime_eq_sum π hπ R hR {(0 : Fin 3)}]
    simp_rw [ctmcExpectedHittingTime_eq_ofReal_of_poisson hR {(0 : Fin 3)} hw_mem hw_nn hw_eq,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ π _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (by norm_num) (hw_nn x)]
    congr 1; simp only [Fin.sum_univ_three, π, w]; norm_num; field_simp [hc.ne']; ring
private lemma cyclicGeneratorFinThree_rev_constOffDiag {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : IsReversibleGenerator (fun _ ↦ (1 / 3 : ℝ)) R) (K : ℝ → ℝ → ℝ)
    (hoff : ∀ ⦃x y : Fin 3⦄, x ≠ y → R x y =
      K (cyclicGeneratorFinThree x y)
        (piDual (fun _ ↦ (1 / 3 : ℝ)) cyclicGeneratorFinThree x y)) :
    ∀ ⦃x y : Fin 3⦄, x ≠ y → R x y = R 0 1 := by
  have hdef : cyclicGeneratorFinThree =
      Matrix.of fun x y ↦ if x = y then -3 else if y = x + 1 then (2 : ℝ) else 1 := by rfl
  have hsymm : ∀ a b : Fin 3, R a b = R b a := fun a b ↦ by linarith [hR.detailed_balance a b]
  have h01 : R 0 1 = K 2 1 := by
    rw [hoff (by decide : (0 : Fin 3) ≠ 1), piDual_of_ne _ _ (by decide), hdef]; norm_num
  have h12 : R 1 2 = R 0 1 := by
    rw [hoff (by decide : (1 : Fin 3) ≠ 2), piDual_of_ne _ _ (by decide), h01, hdef]; norm_num
  have h20 : R 2 0 = R 0 1 := by
    rw [hoff (by decide : (2 : Fin 3) ≠ 0), piDual_of_ne _ _ (by decide), h01, hdef]; norm_num
  exact finThree_cases (fun x ↦ ∀ ⦃y : Fin 3⦄, x ≠ y → R x y = R 0 1)
    (finThree_cases (fun y ↦ (0 : Fin 3) ≠ y → R 0 y = R 0 1)
      (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ (hsymm 0 2).trans h20))
    (finThree_cases (fun y ↦ (1 : Fin 3) ≠ y → R 1 y = R 0 1)
      (fun _ ↦ hsymm 1 0) (fun h ↦ absurd rfl h) (fun _ ↦ h12))
    (finThree_cases (fun y ↦ (2 : Fin 3) ≠ y → R 2 y = R 0 1)
      (fun _ ↦ h20) (fun _ ↦ (hsymm 2 1).trans h12) (fun h ↦ absurd rfl h))
/-- Intended-domain strict-separation witness on `cyclicGeneratorFinThree` (`Fin 3`,
uniform $\pi = (1/3, 1/3, 1/3)$): all power-mean, logarithmic-mean, and dual-mean reversiblizations
strictly separate in spectral gap, real relaxation time, asymptotic variance, hitting-time Laplace
transform, and expected hitting time across the AM–GM–HM–MH, AM–Lorentz–Log–GM, and dual
GM–Log–Lorentz–Barker chains, with total-variation spectral gaps $3 + 3 = 6$. -/
theorem cyclicGeneratorFinThree_strict_peskun_chains :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩
    let hπ_pos : ∀ x : Fin 3, 0 < π x := fun _ ↦ by norm_num
    let L := cyclicGeneratorFinThree
    let hL : L.IsMarkovGenerator := cyclicGeneratorFinThree_properties.2.2.1
    let hpos : HasPosOffDiag L := cyclicGeneratorFinThree_properties.2.2.2.1
    let h₀ : Fin 3 → ℝ := fun x ↦ if x = 0 then 1 else if x = 1 then -1 else 0
    let sg (M : Matrix (Fin 3) (Fin 3) ℝ) := genSpectralGap π M
    let rt (M : Matrix (Fin 3) (Fin 3) ℝ) := genRelaxationTime π M
    let av {M : Matrix (Fin 3) (Fin 3) ℝ} (hp : IsPosReversibleGenerator π M) :=
      genAsympVar hπ hπ_pos hp.isReversibleGenerator
        (genSpectralGap_pos_of_posOffDiag hπ hπ_pos hp) h₀
    let lp (p : EReal) := ctmcHittingLaplace π hπ (powerMeanRev π p L)
      (isMarkovGenerator_powerMeanRev π p L) {(0 : Fin 3)} 1
    let eh (p : EReal) := ctmcExpectedHittingTime π hπ (powerMeanRev π p L)
      (isMarkovGenerator_powerMeanRev π p L) {(0 : Fin 3)}
    (sg (powerMeanRev π ⊥ L) < sg (powerMeanRev π (-1) L) ∧
      sg (powerMeanRev π (-1) L) < sg (dualPowerMeanRev π (1 / 3) L) ∧
      sg (dualPowerMeanRev π (1 / 3) L) < sg (dualLogMeanRev π 1 L) ∧
      sg (dualLogMeanRev π 1 L) < sg (powerMeanRev π 0 L) ∧
      sg (powerMeanRev π 0 L) < sg (logMeanRev π 1 L) ∧
      sg (logMeanRev π 1 L) < sg (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) ∧
      sg (powerMeanRev π ((1 / 3 : ℝ) : EReal) L) < sg (powerMeanRev π 1 L) ∧
      sg (powerMeanRev π 1 L) < sg (powerMeanRev π 2 L) ∧
      sg (powerMeanRev π 2 L) < sg (powerMeanRev π ⊤ L)) ∧
    (rt (powerMeanRev π ⊤ L) < rt (powerMeanRev π 1 L) ∧
      rt (powerMeanRev π 1 L) < rt (logMeanRev π 1 L) ∧
      rt (logMeanRev π 1 L) < rt (powerMeanRev π 0 L) ∧
      rt (powerMeanRev π 0 L) < rt (dualLogMeanRev π 1 L) ∧
      rt (dualLogMeanRev π 1 L) < rt (powerMeanRev π ⊥ L)) ∧
    (av (isPosReversibleGenerator_powerMeanRev hπ_pos ⊤ hL hpos) <
        av (isPosReversibleGenerator_powerMeanRev hπ_pos 1 hL hpos) ∧
      av (isPosReversibleGenerator_powerMeanRev hπ_pos 1 hL hpos) <
        av (isPosReversibleGenerator_powerMeanRev hπ_pos 0 hL hpos) ∧
      av (isPosReversibleGenerator_powerMeanRev hπ_pos 0 hL hpos) <
        av (isPosReversibleGenerator_powerMeanRev hπ_pos ⊥ hL hpos)) ∧
    (lp ⊥ < lp 0 ∧ lp 0 < lp ⊤) ∧ (eh ⊤ < eh 0 ∧ eh 0 < eh ⊥) ∧
    (sg (powerMeanRev π ⊥ L) = 3 ∧ sg (tvRev π L) = 3 ∧ sg (powerMeanRev π ⊤ L) = 6) := by
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hπ_pos : ∀ x : Fin 3, 0 < π x := fun _ ↦ by norm_num
  let L := cyclicGeneratorFinThree
  have hL : L.IsMarkovGenerator := cyclicGeneratorFinThree_properties.2.2.1
  have hpos : HasPosOffDiag L := cyclicGeneratorFinThree_properties.2.2.2.1
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hdef : cyclicGeneratorFinThree =
      Matrix.of fun x y ↦ if x = y then -3 else if y = x + 1 then (2 : ℝ) else 1 := by rfl
  have hL01 : L 0 1 = 2 := by change cyclicGeneratorFinThree 0 1 = 2; rw [hdef]; simp
  have hLπ01 : piDual π L 0 1 = 1 := by
    rw [piDual_of_ne _ _ h01, show L 1 0 = 1 by
      change cyclicGeneratorFinThree 1 0 = 1; rw [hdef]; simp]; norm_num [π]
  have hp01 : 0 < L 0 1 := hL01 ▸ two_pos; have hpπ01 : 0 < piDual π L 0 1 := hLπ01 ▸ one_pos
  have hne01 : L 0 1 ≠ piDual π L 0 1 := by rw [hL01, hLπ01]; norm_num
  obtain ⟨_, _, _, _, _, hc_bot_m1, hc_m1_0, hc_0_log, hc_log_third, hc_third_1, hc_1_top,
    htv01, _⟩ := cyclicGeneratorFinThree_reversiblizations
  have hc_m1_d3 : powerMeanRev π (-1) L 0 1 < dualPowerMeanRev π (1 / 3) L 0 1 := by
    rw [dualPowerMeanRev_eq_powerMeanRev_neg (by norm_num) hπ_pos hL,
      powerMeanRev_of_ne _ _ _ h01, powerMeanRev_of_ne _ _ _ h01]
    exact binPowerMean_strictMono_of_pos hp01 hpπ01 hne01
      (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hc_d3_dlog : dualPowerMeanRev π (1 / 3) L 0 1 < dualLogMeanRev π 1 L 0 1 := by
    rw [dualPowerMeanRev_def,
      dualMeanRev_of_ne_eq_dualBinaryMean (instIsBinaryMean_binPowerMean _)
        (instIsHomogBinaryMean_binPowerMean _) hπ_pos hL h01,
      dualLogMeanRev_of_ne_eq_dualBinaryMean one_pos hπ_pos hL h01,
      dualBinaryMean_of_pos_or_pos _ (Or.inl hp01),
      dualBinaryMean_of_pos_or_pos _ (Or.inl hp01),
      genLogarithmicMean_one_eq_logarithmicMean]
    exact div_lt_div_of_pos_left (mul_pos hp01 hpπ01) (Real.logarithmicMean_pos hp01 hpπ01)
      (logarithmicMean_lt_binPowerMean_third hp01 hpπ01 hne01)
  have hc_dlog_0 : dualLogMeanRev π 1 L 0 1 < powerMeanRev π 0 L 0 1 := by
    rw [← dualPowerMeanRev_zero_eq hπ_pos hL, dualPowerMeanRev_def,
      dualMeanRev_of_ne_eq_dualBinaryMean (instIsBinaryMean_binPowerMean _)
        (instIsHomogBinaryMean_binPowerMean _) hπ_pos hL h01,
      dualLogMeanRev_of_ne_eq_dualBinaryMean one_pos hπ_pos hL h01,
      dualBinaryMean_of_pos_or_pos _ (Or.inl hp01),
      dualBinaryMean_of_pos_or_pos _ (Or.inl hp01),
      EReal.coe_zero, binPowerMean_zero hp01.le hpπ01.le,
      genLogarithmicMean_one_eq_logarithmicMean]
    exact div_lt_div_of_pos_left (mul_pos hp01 hpπ01) (Real.sqrt_pos.mpr (mul_pos hp01 hpπ01))
      (sqrt_mul_lt_logarithmicMean_of_pos_ne hp01 hpπ01 hne01)
  have hc_1_2 : powerMeanRev π 1 L 0 1 < powerMeanRev π 2 L 0 1 := by
    rw [powerMeanRev_of_ne _ _ _ h01, powerMeanRev_of_ne _ _ _ h01]
    exact binPowerMean_strictMono_of_pos hp01 hpπ01 hne01 (by norm_num : (1 : EReal) < 2)
  have hc_2_top : powerMeanRev π 2 L 0 1 < powerMeanRev π ⊤ L 0 1 := by
    rw [powerMeanRev_of_ne _ _ _ h01, powerMeanRev_of_ne _ _ _ h01]
    exact binPowerMean_strictMono_of_pos hp01 hpπ01 hne01 (EReal.coe_lt_top 2)
  have hconstP (p : EReal) := cyclicGeneratorFinThree_rev_constOffDiag
    (isReversibleGenerator_powerMeanRev hπ_pos p hL) _ fun _ _ hxy ↦ powerMeanRev_of_ne π p L hxy
  have hconstLog := cyclicGeneratorFinThree_rev_constOffDiag
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL) _
    fun _ _ hxy ↦ logMeanRev_of_ne π 1 L hxy
  have hconstDLog := cyclicGeneratorFinThree_rev_constOffDiag
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL) _
    fun _ _ hxy ↦ by rw [dualLogMeanRev_def]; exact dualMeanRev_of_ne π _ L hxy
  have hconstD3 := cyclicGeneratorFinThree_rev_constOffDiag
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL) _
    fun _ _ hxy ↦ by rw [dualPowerMeanRev_def]; exact dualMeanRev_of_ne π _ L hxy
  have hconstTV := cyclicGeneratorFinThree_rev_constOffDiag
    (isReversibleGenerator_tvRev hπ_pos hL) (fun a b ↦ |a - b|)
    fun _ _ hxy ↦ tvRev_of_ne hπ_pos hL hxy
  have hP_pos (p : EReal) : 0 < powerMeanRev π p L 0 1 :=
    (hasPosOffDiag_powerMeanRev hπ_pos p hpos) h01
  have hLog_pos : 0 < logMeanRev π 1 L 0 1 :=
    (hasPosOffDiag_logMeanRev one_pos hπ_pos hpos) h01
  have hDLog_pos : 0 < dualLogMeanRev π 1 L 0 1 :=
    (isPosReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL hpos).hasPosOffDiag h01
  have hD3_pos : 0 < dualPowerMeanRev π (1 / 3) L 0 1 :=
    (isPosReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL hpos).hasPosOffDiag h01
  have hmP (p : EReal) := constOffDiag_finThree_mixing
    (isReversibleGenerator_powerMeanRev hπ_pos p hL) (hP_pos p) (hconstP p)
  have hmLog := constOffDiag_finThree_mixing
    (isReversibleGenerator_logMeanRev one_pos hπ_pos hL) hLog_pos hconstLog
  have hmDLog := constOffDiag_finThree_mixing
    (isReversibleGenerator_dualLogMeanRev one_pos hπ_pos hL) hDLog_pos hconstDLog
  have hmD3 := constOffDiag_finThree_mixing
    (isReversibleGenerator_dualPowerMeanRev (1 / 3) hπ_pos hL) hD3_pos hconstD3
  have hmTV := constOffDiag_finThree_mixing (isReversibleGenerator_tvRev hπ_pos hL)
    (htv01 ▸ one_pos) hconstTV
  have hhP (p : EReal) := constOffDiag_finThree_hitting
    (isMarkovGenerator_powerMeanRev π p L) (hP_pos p) (hconstP p)
  have hbot01 : powerMeanRev π ⊥ L 0 1 = 1 := by
    rw [powerMeanRev_bot_of_ne hπ_pos hL h01, hL01, hLπ01]; norm_num
  have htop01 : powerMeanRev π ⊤ L 0 1 = 2 := by
    rw [powerMeanRev_top_of_ne hπ_pos hL h01, hL01, hLπ01]; norm_num
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hmP ⊥).1, (hmP (-1)).1, hmD3.1, hmDLog.1, (hmP 0).1, hmLog.1,
      (hmP ((1 / 3 : ℝ) : EReal)).1, (hmP 1).1, (hmP 2).1, (hmP ⊤).1]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  · rw [(hmP ⊤).2.1, (hmP 1).2.1, hmLog.2.1, (hmP 0).2.1, hmDLog.2.1, (hmP ⊥).2.1]
    exact ⟨one_div_lt_one_div_of_lt (mul_pos (by norm_num) (hP_pos 1)) (by linarith),
      one_div_lt_one_div_of_lt (mul_pos (by norm_num) hLog_pos) (by linarith),
      one_div_lt_one_div_of_lt (mul_pos (by norm_num) (hP_pos 0)) (by linarith),
      one_div_lt_one_div_of_lt (mul_pos (by norm_num) hDLog_pos) (by linarith),
      one_div_lt_one_div_of_lt (mul_pos (by norm_num) (hP_pos ⊥)) (by linarith)⟩
  · rw [(hmP ⊤).2.2 _, (hmP 1).2.2 _, (hmP 0).2.2 _, (hmP ⊥).2.2 _]
    exact ⟨div_lt_div_of_pos_left (by norm_num) (mul_pos (by norm_num) (hP_pos 1)) (by linarith),
      div_lt_div_of_pos_left (by norm_num) (mul_pos (by norm_num) (hP_pos 0)) (by linarith),
      div_lt_div_of_pos_left (by norm_num) (mul_pos (by norm_num) (hP_pos ⊥)) (by linarith)⟩
  · rw [(hhP ⊥).1, (hhP 0).1, (hhP ⊤).1]
    have hlap : ∀ {a b : ℝ}, 0 < a → a < b →
        (3 * a + 1) / (3 * (a + 1)) < (3 * b + 1) / (3 * (b + 1)) := fun {a b} ha hab ↦ by
      have hb : 0 < b := ha.trans hab
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact ⟨hlap (hP_pos ⊥) (hc_bot_m1.trans hc_m1_0),
      hlap (hP_pos 0) (hc_0_log.trans (hc_log_third.trans (hc_third_1.trans hc_1_top)))⟩
  · rw [(hhP ⊤).2, (hhP 0).2, (hhP ⊥).2]
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff (div_pos two_pos (mul_pos (by norm_num) (hP_pos 0)))).mpr
        (div_lt_div_of_pos_left two_pos (mul_pos (by norm_num) (hP_pos 0))
          (by linarith [hc_0_log, hc_log_third, hc_third_1, hc_1_top])),
      (ENNReal.ofReal_lt_ofReal_iff (div_pos two_pos (mul_pos (by norm_num) (hP_pos ⊥)))).mpr
        (div_lt_div_of_pos_left two_pos (mul_pos (by norm_num) (hP_pos ⊥))
          (by linarith [hc_bot_m1, hc_m1_0]))⟩
  · rw [(hmP ⊥).1, hmTV.1, (hmP ⊤).1, hbot01, htv01, htop01]; norm_num
end FinThreeStrictBenchmark
end MatrixBlock5
end Papers.arxiv_2303_03650

end

