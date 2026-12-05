module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Papers.arxiv_2302_00760.LazyWalkMajorization
public import Papers.arxiv_2302_00760.ProcessCounterexample
public import Papers.arxiv_2302_00760.TreeWalkRadial

import PaperLib.Probability.TreeHeatKernel.Boundary
import Mathlib.Probability.BorelCantelli

/-!
# Main Theorems and Remarks for Permuted Lazy Random Walks

Formalizes Section 1.1 and the inductive consequences of Section 3 of Angel–Richey–Spinka–Yehudayoff
(`arXiv:2302.00760`):

* `Papers.arxiv_2302_00760.thm_moreCenterWithT` and
  `Papers.arxiv_2302_00760.thm_moreCenterWithT_gamma`: $p_t$ is greedily arranged and majorizes
  $q_t$ for all $t \ge 0$ (`\label{thm:moreCenterWithT}` and $\gamma$-lazy extension).
* `Papers.arxiv_2302_00760.eq_pt_qt` and `Papers.arxiv_2302_00760.eq_pt_qt_gamma`:
  quasi-ball inequality $q_t(J) \le p_t(B)$ (`\eqref{eq:pt_qt}`).
* `Papers.arxiv_2302_00760.thm_lazy_gamma` and `Papers.arxiv_2302_00760.thm_lazy`: stochastic
  domination of $|Y_t|$ over $|X_t|$, expectation inequality $\mathbb{E}|Y_t| \ge \mathbb{E}|X_t|$,
  and almost sure lower bound on $\liminf_{t \to \infty} t^{-1}|Y_t|$ (`\label{thm:lazy}` and
  $\gamma$-lazy remark).
* `Papers.arxiv_2302_00760.shannonEntropy_lazy_le_permutedLazy`: Shannon entropy monotonicity
  $H(X_t) \le H(Y_t)$ deduced from $p_t \succ q_t$ (correcting the reversed inequality stated in
  prose at lines 165–166 of `permuted-RW-20.tex`; see `Errata.lean` for the counterexample to the
  reversed claim).
* `Papers.arxiv_2302_00760.exists_single_perm_coupling_lazy`: single random permutation $\sigma_t$
  independent of $X_t$ realizing the law of $Y_t$ (`permuted-RW-20.tex`, lines 168–173).
* `Papers.arxiv_2302_00760.exists_permutedSimpleWalk_expected_dist_lt`: counterexample showing
  that laziness is necessary, giving $\mathbb{E}|Z_t| < \mathbb{E}|S_t|$ for every $t \ge 1$ and
  $d \ge 2$ (`permuted-RW-20.tex`, lines 144–145).

## Source correspondence

* `permuted-RW-20.tex`:
  * `\label{thm:lazy}` (lines 126–134): `thm_lazy`.
  * Section 1.1 $\gamma$-lazy remark (lines 136–141) and Section 3 remark (lines 568–580):
    `thm_lazy_gamma`, `thm_moreCenterWithT_gamma`, `eq_pt_qt_gamma`.
  * Section 1.1 non-lazy counterexample remark (lines 144–145):
    `exists_permutedSimpleWalk_expected_dist_lt`.
  * `\label{thm:moreCenterWithT}` (lines 158–161): `thm_moreCenterWithT`.
  * Section 1.1 Shannon entropy remark (lines 163–166): `shannonEntropy_lazy_le_permutedLazy`
    (repaired direction; see `README.md#formalization-notes`).
  * Section 1.1 single-permutation coupling remark (lines 168–173):
    `exists_single_perm_coupling_lazy`.
  * `\eqref{eq:pt_qt}` (lines 196–198): `eq_pt_qt`.

## Formalization Notes

* In `permuted-RW-20.tex` lines 165–166, the authors conclude from $p_t$ majorizes $q_t$'' that
  the Shannon entropy of $Y_t$ is at most that of $X_t$; in fact majorization ($p_t^*(j) \ge
  q_t^*(j)$) implies the opposite inequality $H(X_t) \le H(Y_t)$ by Schur-concavity of entropy
  (proven here), and $H(Y_2) > H(X_2)$ holds strictly for suitable permutations (proven in
  `Errata.lean`).
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section InductionAndQuasiBall

/-- A point-mass distribution `PMF.pure v₀` is greedily arranged along any children-preserving
ordering rooted at `v₀`. -/
theorem isGreedilyArranged_pure {V : Type*} (T : SimpleGraph V) (hTree : T.IsTree) {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) :
    IsGreedilyArranged vseq (PMF.pure v₀) := by
  rw [isGreedilyArranged_def]
  intro i
  have hv0 : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
  have hne : vseq (i + 1) ≠ v₀ := fun h ↦ by
    have := vseq.injective (h.trans hv0.symm); omega
  simp [PMF.pure_apply, hne]

/-- Permuting a distribution preserves `topMass` and hence preserves being majorized by `p`. -/
theorem majorizes_permutePMF {V : Type*} {p q : PMF V} (h : Majorizes p q) (σ : Equiv.Perm V) :
    Majorizes p (permutePMF σ q) := by
  classical
  rw [majorizes_def] at h ⊢
  intro s
  rcases Nat.eq_zero_or_pos s with rfl | _
  · simp
  · by_cases hne : {r : ℝ | ∃ J : Finset V, J.card = s ∧
        r = ∑ v ∈ J, (permutePMF σ q v).toReal}.Nonempty
    · rw [topMass_def]
      refine (csSup_le hne ?_).trans (h s)
      rintro _ ⟨J, hJc, rfl⟩
      let J' : Finset V := J.image σ.symm
      have hJ'c : J'.card = s :=
        (Finset.card_image_of_injective J σ.symm.injective).trans hJc
      have hsum : ∑ v ∈ J, (permutePMF σ q v).toReal = ∑ u ∈ J', (q u).toReal := by
        simp_rw [permutePMF_apply]
        exact (Finset.sum_image (f := fun u ↦ (q u).toReal)
          fun _ _ _ _ he ↦ σ.symm.injective he).symm
      rw [hsum, ← hJ'c]
      exact sum_toReal_le_topMass q J'
    · have hem : {r : ℝ | ∃ J : Finset V, J.card = s ∧
          r = ∑ v ∈ J, (permutePMF σ q v).toReal} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      rw [topMass_def, hem, Real.sSup_empty]
      exact topMass_nonneg p s

private lemma permutePMF_refl {V : Type*} (p : PMF V) : permutePMF (Equiv.refl V) p = p := by
  ext v; rw [permutePMF_apply]; rfl

private lemma permutedDist_id_lazyStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (v₀ : V) (t : ℕ) :
    permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ (t + 1) =
      stepDist (lazyStep T) (permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t) := by
  rw [permutedDist_succ, permutePMF_refl]

private lemma permutedDist_id_gammaLazyStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (v₀ : V) (t : ℕ) :
    permutedDist (gammaLazyStep T hdeg γ hγ0 hγ1) (fun _ ↦ Equiv.refl V) v₀ (t + 1) =
      stepDist (gammaLazyStep T hdeg γ hγ0 hγ1)
        (permutedDist (gammaLazyStep T hdeg γ hγ0 hγ1) (fun _ ↦ Equiv.refl V) v₀ t) := by
  rw [permutedDist_succ, permutePMF_refl]

/-- **Theorem 1.3** (`thm:moreCenterWithT`, L158–161) in $\gamma$-lazy generality (`\gamma \ge
\frac{1}{d+1}`): for every $t \ge 0$, $p_t$ is greedily arranged and majorizes $q_t$. -/
theorem thm_moreCenterWithT_gamma {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {γ : ℝ} (hγ_lo : 1 / ((d : ℝ) + 1) ≤ γ) (hγ1 : γ ≤ 1) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (π : ℕ → Equiv.Perm V) (t : ℕ) :
    IsGreedilyArranged vseq
        (permutedDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1) (fun _ ↦ Equiv.refl V) v₀ t) ∧
      Majorizes
        (permutedDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1) (fun _ ↦ Equiv.refl V) v₀ t)
        (permutedDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1) π v₀ t) := by
  induction t with
  | zero =>
    rw [permutedDist_zero, permutedDist_zero]
    exact ⟨isGreedilyArranged_pure T hTree hv, Majorizes.refl _⟩
  | succ t ih =>
    rw [permutedDist_id_gammaLazyStep, permutedDist_succ]
    obtain ⟨hgp, hmaj⟩ := thm_moreCenterWithT2_gamma T hTree hd hReg hγ_lo hγ1 hv ih.1 ih.2
    exact ⟨hgp, majorizes_permutePMF hmaj (π (t + 1))⟩

/-- **Theorem 1.3** (`thm:moreCenterWithT`, L158–161): for every $t \ge 0$, the standard lazy walk
distribution $p_t$ is greedily arranged and majorizes the permuted lazy walk distribution $q_t$. -/
theorem thm_moreCenterWithT {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    (π : ℕ → Equiv.Perm V) (t : ℕ) :
    IsGreedilyArranged vseq (permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t) ∧
      Majorizes (permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t)
        (permutedDist (lazyStep T) π v₀ t) := by
  induction t with
  | zero =>
    rw [permutedDist_zero, permutedDist_zero]
    exact ⟨isGreedilyArranged_pure T hTree hv, Majorizes.refl _⟩
  | succ t ih =>
    rw [permutedDist_id_lazyStep, permutedDist_succ]
    obtain ⟨hgp, hmaj⟩ := thm_moreCenterWithT2 T hTree hd hReg hv ih.1 ih.2
    exact ⟨hgp, majorizes_permutePMF hmaj (π (t + 1))⟩

/-- **Quasi-ball inequality** (`\eqref{eq:pt_qt}`, L196–198) for $\gamma$-lazy walks: for any
$t \ge 0$ and any finite $J \subset V$, $q_t(J) \le p_t(B)$ where $B$ is the quasi-ball of size
$|J|$. -/
theorem eq_pt_qt_gamma {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) {γ : ℝ}
    (hγ_lo : 1 / ((d : ℝ) + 1) ≤ γ) (hγ1 : γ ≤ 1) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (π : ℕ → Equiv.Perm V) (t : ℕ)
    (J : Finset V) :
    ∑ v ∈ J, (permutedDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1) π v₀ t v).toReal ≤
      ∑ v ∈ quasiBall vseq J.card,
        (permutedDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1) (fun _ ↦ Equiv.refl V) v₀ t v).toReal := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ_lo
  have : Infinite V := Infinite.of_injective vseq vseq.injective
  obtain ⟨hg, hmaj⟩ := thm_moreCenterWithT_gamma T hTree hd hReg hγ_lo hγ1 hv π t
  have h1 := sum_toReal_le_topMass (permutedDist (gammaLazyStep T hdeg γ hγ0 hγ1) π v₀ t) J
  have h2 := (majorizes_def _ _).mp hmaj J.card
  have h3 := topMass_quasiBall_eq_of_isGreedilyArranged hg (isQuasiBall_quasiBall vseq J.card)
  rw [card_quasiBall] at h3
  exact (h1.trans h2).trans_eq h3.symm

/-- **Quasi-ball inequality** (`\eqref{eq:pt_qt}`, L196–198): for any $t \ge 0$ and any finite
$J \subset V$, $q_t(J) \le p_t(B)$ where $B$ is the quasi-ball of size $|J|$. -/
theorem eq_pt_qt {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    (π : ℕ → Equiv.Perm V) (t : ℕ) (J : Finset V) :
    ∑ v ∈ J, (permutedDist (lazyStep T) π v₀ t v).toReal ≤
      ∑ v ∈ quasiBall vseq J.card,
        (permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t v).toReal := by
  have : Infinite V := Infinite.of_injective vseq vseq.injective
  obtain ⟨hg, hmaj⟩ := thm_moreCenterWithT T hTree hd hReg hv π t
  have h1 := sum_toReal_le_topMass (permutedDist (lazyStep T) π v₀ t) J
  have h2 := (majorizes_def _ _).mp hmaj J.card
  have h3 := topMass_quasiBall_eq_of_isGreedilyArranged hg (isQuasiBall_quasiBall vseq J.card)
  rw [card_quasiBall] at h3
  exact (h1.trans h2).trans_eq h3.symm

end InductionAndQuasiBall

section FiniteSupportAndExpectation

/-- Every `t`-step iterated distribution `permutedDist K π v₀ t` has finite support whenever each
step distribution `K v` has finite support. -/
theorem exists_finset_support_permutedDist {V : Type*} {K : V → PMF V}
    (hfin : ∀ v : V, ∃ S : Finset V, ∀ w : V, w ∉ S → K v w = 0)
    (π : ℕ → Equiv.Perm V) (v₀ : V) (t : ℕ) :
    ∃ S : Finset V, ∀ v : V, v ∉ S → permutedDist K π v₀ t v = 0 := by
  classical
  induction t with
  | zero =>
    refine ⟨{v₀}, fun v hv ↦ ?_⟩
    rw [permutedDist_zero, PMF.pure_apply]
    simp [Finset.mem_singleton.not.mp hv]
  | succ t ih =>
    obtain ⟨S₀, hS₀⟩ := ih
    choose F hF using hfin
    refine ⟨(S₀.biUnion F).image (π (t + 1)), fun v hv ↦ ?_⟩
    rw [permutedDist_succ, permutePMF_apply, stepDist_apply]
    refine tsum_eq_zero_iff.mpr fun u ↦ ?_
    by_cases hu : u ∈ S₀
    · have hmem : (π (t + 1)).symm v ∉ F u := fun hmem ↦ hv <|
        Finset.mem_image.mpr ⟨(π (t + 1)).symm v, Finset.mem_biUnion.mpr ⟨u, hu, hmem⟩,
          Equiv.apply_symm_apply _ _⟩
      rw [hF u _ hmem, mul_zero]
    · rw [hS₀ u hu, zero_mul]

/-- Any `d`-regular graph with `1 ≤ d` on a connected tree has infinite vertex set. -/
theorem infinite_of_isTree_regular {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    Infinite V := by
  have hne : ∀ n : ℕ, (hTree.levelFinset v₀ n).Nonempty := fun n ↦ by
    rw [← Finset.card_pos]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [SimpleGraph.card_treeSphere T hTree hReg v₀ n]
    split_ifs <;> [omega; exact mul_pos (Nat.succ_pos q) (pow_pos (by omega) _)]
  refine Infinite.of_injective (fun n : ℕ ↦ (hne n).choose) fun m n hmn ↦ ?_
  have hm := hTree.mem_levelFinset_iff.mp (hne m).choose_spec
  have hn := hTree.mem_levelFinset_iff.mp (hne n).choose_spec
  exact hm.symm.trans ((congrArg (T.dist v₀) hmn).trans hn)

/-- Upper-tail dominance `∀ n : ℕ, ν {k | n ≤ k} ≤ μ {k | n ≤ k}` between probability measures
on `ℕ` implies `ProbabilityTheory.IsStochasticallyDominated ν μ`. -/
theorem isStochasticallyDominated_nat_of_tail_le {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htail : ∀ n : ℕ, ν {k : ℕ | n ≤ k} ≤ μ {k : ℕ | n ≤ k}) :
    ProbabilityTheory.IsStochasticallyDominated ν μ := by
  rw [ProbabilityTheory.isStochasticallyDominated_iff]
  refine ⟨by simp, fun U _ hU ↦ ?_⟩
  by_cases hne : U.Nonempty
  · classical
    let n₀ : ℕ := Nat.find hne
    have hn₀ : n₀ ∈ U := Nat.find_spec hne
    have hU_eq : U = {k : ℕ | n₀ ≤ k} := by
      ext k
      refine ⟨fun hk ↦ Nat.find_min' hne hk, fun hk ↦ hU hk hn₀⟩
    rw [hU_eq]
    exact htail n₀
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le

theorem integrable_dist_of_finite_support {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) (v₀ : V) (p : PMF V)
    (hfin : ∃ S : Finset V, ∀ v : V, v ∉ S → p v = 0) :
    Integrable (fun v : V ↦ (T.dist v₀ v : ℝ)) p.toMeasure := by
  obtain ⟨S, hS⟩ := hfin
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs, Nat.abs_cast, ENNReal.ofReal_natCast]
  have hlint : ∫⁻ v : V, (T.dist v₀ v : ℝ≥0∞) ∂p.toMeasure =
      ∑ v ∈ S, p v * (T.dist v₀ v : ℝ≥0∞) := by
    rw [lintegral_countable']
    simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _), mul_comm]
    exact tsum_eq_sum fun v hv ↦ by rw [hS v hv, mul_zero]
  rw [hlint]
  exact (ENNReal.sum_lt_top.mpr fun v _ ↦
    ENNReal.mul_lt_top (p.apply_lt_top v) (ENNReal.natCast_lt_top (T.dist v₀ v)))

end FiniteSupportAndExpectation

section LazyWalkMainTheorems

private lemma gammaLazyWalkMeasure_dist_lt_real {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {γ : ℝ} (hγ_lo : 1 / ((d : ℝ) + 1) ≤ γ) (hγ1 : γ ≤ 1) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (π : ℕ → Equiv.Perm V) (t n : ℕ) :
    (permutedGammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1 π v₀).real
        {y : ℕ → V | T.dist v₀ (y t) < n} ≤
      (gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1 v₀).real
        {x : ℕ → V | T.dist v₀ (x t) < n} := by
  classical
  have : Infinite V := infinite_of_isTree_regular T hTree hd hReg v₀
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ_lo
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let B : Finset V := hTree.ballFinset v₀ (n - 1)
    have hB_eq : {v : V | T.dist v₀ v < n} = (B : Set V) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, B, hTree.mem_ballFinset_iff, vertexLength_def]
      omega
    have hm_set : MeasurableSet (B : Set V) := MeasurableSet.of_discrete
    have hpre_eq : {x : ℕ → V | T.dist v₀ (x t) < n} = (fun x : ℕ → V ↦ x t) ⁻¹' (B : Set V) := by
      ext x; exact (congrArg (x t ∈ ·) hB_eq).to_iff
    have hB_qb : B = quasiBall vseq B.card := ballFinset_eq_quasiBall T hTree hv (n - 1)
    have hLHS : (permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀).real
        {y : ℕ → V | T.dist v₀ (y t) < n} =
        ∑ v ∈ B, (permutedDist (gammaLazyStep T hdeg γ hγ0 hγ1) π v₀ t v).toReal := by
      rw [hpre_eq, ← map_measureReal_apply (measurable_pi_apply t) hm_set,
        map_eval_permutedGammaLazyWalkMeasure, measureReal_def, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ v]
    have hRHS : (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).real
        {x : ℕ → V | T.dist v₀ (x t) < n} =
        ∑ v ∈ B, (permutedDist (gammaLazyStep T hdeg γ hγ0 hγ1)
          (fun _ ↦ Equiv.refl V) v₀ t v).toReal := by
      rw [hpre_eq, ← map_measureReal_apply (measurable_pi_apply t) hm_set,
        map_eval_gammaLazyWalkMeasure, measureReal_def, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ v]
    rw [hLHS, hRHS]
    conv_rhs => rw [hB_qb]
    exact eq_pt_qt_gamma T hTree hd hReg hγ_lo hγ1 hv π t B

private lemma gammaLazyWalkMeasure_dist_ge_real {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {γ : ℝ} (hγ_lo : 1 / ((d : ℝ) + 1) ≤ γ) (hγ1 : γ ≤ 1) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (π : ℕ → Equiv.Perm V) (t n : ℕ) :
    (gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1 v₀).real
        {x : ℕ → V | n ≤ T.dist v₀ (x t)} ≤
      (permutedGammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1 π v₀).real
        {y : ℕ → V | n ≤ T.dist v₀ (y t)} := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ_lo
  have : IsProbabilityMeasure (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀) := by
    rw [gammaLazyWalkMeasure_def]; infer_instance
  have : IsProbabilityMeasure (permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀) := by
    rw [permutedGammaLazyWalkMeasure_def]; infer_instance
  have hc : ∀ μ : Measure (ℕ → V), IsProbabilityMeasure μ →
      μ.real {x : ℕ → V | n ≤ T.dist v₀ (x t)} =
        1 - μ.real {x : ℕ → V | T.dist v₀ (x t) < n} := fun μ _ ↦ by
    have hcomp : {x : ℕ → V | n ≤ T.dist v₀ (x t)} = {x : ℕ → V | T.dist v₀ (x t) < n}ᶜ := by
      ext x; simp [not_lt]
    have hm : MeasurableSet {x : ℕ → V | T.dist v₀ (x t) < n} :=
      measurableSet_lt
        ((Measurable.of_discrete (f := fun v : V ↦ T.dist v₀ v)).comp (measurable_pi_apply t))
        measurable_const
    rw [hcomp, measureReal_compl hm, probReal_univ]
  rw [hc _ inferInstance, hc _ inferInstance]
  linarith [gammaLazyWalkMeasure_dist_lt_real T hTree hd hReg hγ_lo hγ1 hv π t n]

/-- **Theorem 1.1 ($\gamma$-lazy version)** (`thm:lazy`, Section 1.1 & Section 3 remarks): for any
$d \ge 2$, laziness $\gamma \in [\frac{1}{d+1}, 1]$, sequence of permutations $\pi$, and time
$t \ge 0$, $|Y_t|$ stochastically dominates $|X_t|$, $\mathbb{E}|Y_t| \ge \mathbb{E}|X_t|$, and
almost surely $\liminf_{t \to \infty} t^{-1}|Y_t| \ge \frac{(1 - \gamma)(d - 2)}{d}$. -/
theorem thm_lazy_gamma {V : Type*} [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {γ : ℝ} (hγ_lo : 1 / ((d : ℝ) + 1) ≤ γ) (hγ1 : γ ≤ 1)
    (π : ℕ → Equiv.Perm V) (v₀ : V) :
    (∀ t : ℕ, ProbabilityTheory.IsStochasticallyDominated
      ((gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1 v₀).map (fun x ↦ T.dist v₀ (x t)))
      ((permutedGammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1 π v₀).map (fun y ↦ T.dist v₀ (y t)))) ∧
    (∀ t n : ℕ,
      (gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1 v₀).real
          {x : ℕ → V | n ≤ T.dist v₀ (x t)} ≤
        (permutedGammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
            (le_trans (by positivity) hγ_lo) hγ1 π v₀).real
          {y : ℕ → V | n ≤ T.dist v₀ (y t)}) ∧
    (∀ t : ℕ,
      ∫ x, (T.dist v₀ (x t) : ℝ)
          ∂gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
            (le_trans (by positivity) hγ_lo) hγ1 v₀ ≤
        ∫ y, (T.dist v₀ (y t) : ℝ)
          ∂permutedGammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
            (le_trans (by positivity) hγ_lo) hγ1 π v₀) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᵐ y ∂permutedGammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1 π v₀,
        ∀ᶠ t : ℕ in atTop,
          (1 - γ) * ((d : ℝ) - 2) / d - ε ≤ (T.dist v₀ (y t) : ℝ) / t) ∧
    (∀ᵐ y ∂permutedGammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1 π v₀,
      (((1 - γ) * ((d : ℝ) - 2) / d : ℝ) : EReal) ≤
        liminf (fun t : ℕ ↦ ((((T.dist v₀ (y t) : ℝ) / t : ℝ) : EReal))) atTop) := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ_lo
  obtain ⟨vseq, hv⟩ := exists_childrenPreservingOrder T hd hTree hReg v₀
  have : IsProbabilityMeasure (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀) := by
    rw [gammaLazyWalkMeasure_def]; infer_instance
  have : IsProbabilityMeasure (permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀) := by
    rw [permutedGammaLazyWalkMeasure_def]; infer_instance
  have hreal : ∀ t n : ℕ,
      (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).real {x : ℕ → V | n ≤ T.dist v₀ (x t)} ≤
        (permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀).real
          {y : ℕ → V | n ≤ T.dist v₀ (y t)} :=
    fun t n ↦ gammaLazyWalkMeasure_dist_ge_real T hTree hd hReg hγ_lo hγ1 hv π t n
  have hstoch : ∀ t : ℕ, ProbabilityTheory.IsStochasticallyDominated
      ((gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).map (fun x ↦ T.dist v₀ (x t)))
      ((permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀).map (fun y ↦ T.dist v₀ (y t))) :=
    fun t ↦ by
      have hm : Measurable (fun x : ℕ → V ↦ T.dist v₀ (x t)) :=
        (Measurable.of_discrete (α := V) (f := fun v ↦ T.dist v₀ v)).comp (measurable_pi_apply t)
      have : IsProbabilityMeasure
          ((gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).map (fun x ↦ T.dist v₀ (x t))) :=
        ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure
          ((permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀).map (fun y ↦ T.dist v₀ (y t))) :=
        ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      refine isStochasticallyDominated_nat_of_tail_le fun n ↦ ?_
      have hms : MeasurableSet {k : ℕ | n ≤ k} := MeasurableSet.of_discrete
      rw [Measure.map_apply hm hms, Measure.map_apply hm hms, ← ofReal_measureReal,
        ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hreal t n)
  have hexp : ∀ t : ℕ,
      ∫ x, (T.dist v₀ (x t) : ℝ) ∂gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀ ≤
        ∫ y, (T.dist v₀ (y t) : ℝ) ∂permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀ := fun t ↦ by
    have hfin : ∀ v : V, ∃ S : Finset V,
        ∀ w : V, w ∉ S → gammaLazyStep T hdeg γ hγ0 hγ1 v w = 0 := fun v ↦ by
      refine ⟨closedNhd T v, fun w hw ↦ ?_⟩
      rw [gammaLazyStep_apply]
      have h1 : w ≠ v := fun h ↦ hw (h ▸ self_mem_closedNhd T v)
      have h2 : w ∉ openNhd T v := fun h ↦ hw (by
        rw [mem_closedNhd_iff]; rw [mem_openNhd_iff] at h; exact Or.inr h)
      simp [h1, h2]
    have hsupp_X := exists_finset_support_permutedDist hfin (fun _ ↦ Equiv.refl V) v₀ t
    have hsupp_Y := exists_finset_support_permutedDist hfin π v₀ t
    have hm : Measurable (fun x : ℕ → V ↦ T.dist v₀ (x t)) :=
      (Measurable.of_discrete (α := V) (f := fun v ↦ T.dist v₀ v)).comp (measurable_pi_apply t)
    have hint_X : Integrable (fun k : ℕ ↦ (k : ℝ))
        ((gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).map (fun x ↦ T.dist v₀ (x t))) := by
      rw [show (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).map (fun x ↦ T.dist v₀ (x t)) =
          ((gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).map (fun x ↦ x t)).map (T.dist v₀) from
        (Measure.map_map (Measurable.of_discrete (α := V) (f := T.dist v₀))
          (measurable_pi_apply t)).symm,
        map_eval_gammaLazyWalkMeasure]
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable).mpr
        (integrable_dist_of_finite_support T v₀ _ hsupp_X)
    have hint_Y : Integrable (fun k : ℕ ↦ (k : ℝ))
        ((permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀).map (fun y ↦ T.dist v₀ (y t))) := by
      rw [show (permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀).map (fun y ↦ T.dist v₀ (y t)) =
          ((permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀).map (fun y ↦ y t)).map
            (T.dist v₀) from
        (Measure.map_map (Measurable.of_discrete (α := V) (f := T.dist v₀))
          (measurable_pi_apply t)).symm,
        map_eval_permutedGammaLazyWalkMeasure]
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable).mpr
        (integrable_dist_of_finite_support T v₀ _ hsupp_Y)
    have : IsFiniteMeasure
        ((gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).map (fun x ↦ T.dist v₀ (x t))) :=
      ⟨by
        rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
        exact ENNReal.one_lt_top⟩
    have hle := (hstoch t).integral_le_of_monotone Nat.mono_cast Measurable.of_discrete
      hint_X hint_Y
    rwa [integral_map hm.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      integral_map hm.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at hle
  have hae_eps : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ y ∂permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀,
        ∀ᶠ t : ℕ in atTop,
          (1 - γ) * ((d : ℝ) - 2) / d - ε ≤ (T.dist v₀ (y t) : ℝ) / t := fun ε hε ↦ by
    by_cases hzero : d = 2 ∨ γ = 1
    · filter_upwards with y
      refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
      have hspd : (1 - γ) * ((d : ℝ) - 2) / d = 0 := by
        rcases hzero with rfl | rfl <;> simp
      rw [hspd]; linarith [show (0 : ℝ) ≤ (T.dist v₀ (y t) : ℝ) / t by positivity]
    · push Not at hzero
      obtain ⟨c₀, hc0_pos, hc0_lt, htail⟩ := gammaLazyWalkMeasure_dist_lt_exp_tail T hTree
        (by omega : 3 ≤ d) hReg hγ0 (lt_of_le_of_ne hγ1 hzero.2) v₀ hε
      let a : ℝ := (1 - γ) * ((d : ℝ) - 2) / d - ε
      let E : ℕ → Set (ℕ → V) := fun t ↦ {y : ℕ → V | (T.dist v₀ (y t) : ℝ) < a * (t : ℝ)}
      have hsum : ∑' t : ℕ, permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀ (E t) ≠ ∞ := by
        have hle : ∀ t : ℕ, permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀ (E t) ≤
            ENNReal.ofReal (c₀ ^ t) := fun t ↦ by
          rw [← ofReal_measureReal]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hat : 0 < a * (t : ℝ)
          · have hEq_E : ∀ μ : Measure (ℕ → V),
                μ.real (E t) = μ.real {y : ℕ → V | T.dist v₀ (y t) < ⌈a * (t : ℝ)⌉₊} := fun μ ↦ by
              congr 1; ext y; simp [E, Nat.lt_ceil]
            have hcmp := gammaLazyWalkMeasure_dist_lt_real T hTree hd hReg hγ_lo hγ1 hv
              π t ⌈a * (t : ℝ)⌉₊
            rw [← hEq_E _, ← hEq_E _] at hcmp
            exact hcmp.trans (htail t)
          · have hE_em : E t = ∅ := by
              ext y; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
              exact le_trans (not_lt.mp hat) (Nat.cast_nonneg _)
            rw [hE_em, measureReal_empty]
            exact pow_nonneg hc0_pos.le t
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' t : ℕ, c₀ ^ t))
          ((tsum_le_tsum hle).trans ?_)
        rw [tsum_eq_iSup_sum]
        exact iSup_le fun s ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg hc0_pos.le _]
          exact ENNReal.ofReal_le_ofReal
            ((summable_geometric_of_lt_one hc0_pos.le hc0_lt).sum_le_tsum s
              fun _ _ ↦ pow_nonneg hc0_pos.le _)
      filter_upwards [ae_eventually_notMem hsum] with y hy
      refine (hy.and (eventually_ge_atTop 1)).mono fun t ⟨hnt, ht1⟩ ↦ ?_
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
      simp only [E, Set.mem_ofPred_eq, not_lt] at hnt
      exact (le_div_iff₀ ht_pos).mpr hnt
  have hliminf : ∀ᵐ y ∂permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀,
      (((1 - γ) * ((d : ℝ) - 2) / d : ℝ) : EReal) ≤
        liminf (fun t : ℕ ↦ ((((T.dist v₀ (y t) : ℝ) / t : ℝ) : EReal))) atTop := by
    have hall : ∀ᵐ y ∂permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀,
        ∀ k : ℕ, ∀ᶠ t : ℕ in atTop,
          (1 - γ) * ((d : ℝ) - 2) / d - 1 / ((k : ℝ) + 1) ≤ (T.dist v₀ (y t) : ℝ) / t :=
      ae_all_iff.mpr fun k ↦ hae_eps (1 / ((k : ℝ) + 1)) (by positivity)
    filter_upwards [hall] with y hy
    have hle : ∀ k : ℕ, ((((1 - γ) * ((d : ℝ) - 2) / d - 1 / ((k : ℝ) + 1) : ℝ) : EReal)) ≤
        liminf (fun t : ℕ ↦ ((((T.dist v₀ (y t) : ℝ) / t : ℝ) : EReal))) atTop := fun k ↦
      le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ ((hy k).mono fun t ht ↦ EReal.coe_le_coe_iff.mpr ht)
    by_contra hlt
    obtain ⟨r, hr_eq, hr_lt⟩ : ∃ r : ℝ,
        (liminf (fun t : ℕ ↦ ((((T.dist v₀ (y t) : ℝ) / t : ℝ) : EReal))) atTop) < (r : EReal) ∧
        r < (1 - γ) * ((d : ℝ) - 2) / d := by
      let L := liminf (fun t : ℕ ↦ ((((T.dist v₀ (y t) : ℝ) / t : ℝ) : EReal))) atTop
      have htop : L < (((1 - γ) * ((d : ℝ) - 2) / d : ℝ) : EReal) := not_le.mp hlt
      by_cases hbot : L = ⊥
      · refine ⟨(1 - γ) * ((d : ℝ) - 2) / d - 1, ?_, by linarith⟩
        have hL_bot :
            liminf (fun t : ℕ ↦ ((((T.dist v₀ (y t) : ℝ) / t : ℝ) : EReal))) atTop = ⊥ := hbot
        rw [hL_bot]; exact EReal.bot_lt_coe _
      · have hne_top : L ≠ ⊤ := fun ht ↦ by rw [ht] at htop; exact not_top_lt htop
        have hL_coe : (L.toReal : EReal) = L := EReal.coe_toReal hne_top hbot
        have hlt_r : L.toReal < (1 - γ) * ((d : ℝ) - 2) / d := by
          rw [← EReal.coe_lt_coe_iff, hL_coe]; exact htop
        refine ⟨(L.toReal + (1 - γ) * ((d : ℝ) - 2) / d) / 2, ?_, by linarith⟩
        calc liminf (fun t : ℕ ↦ ((((T.dist v₀ (y t) : ℝ) / t : ℝ) : EReal))) atTop
            = (L.toReal : EReal) := hL_coe.symm
          _ < (((L.toReal + (1 - γ) * ((d : ℝ) - 2) / d) / 2 : ℝ) : EReal) :=
              EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hr_lt)
    have h1 := hle k
    have h2 : (r : EReal) ≤
        ((((1 - γ) * ((d : ℝ) - 2) / d - 1 / ((k : ℝ) + 1) : ℝ) : EReal)) :=
      EReal.coe_le_coe_iff.mpr (by linarith [hk])
    exact (h2.trans h1).not_gt hr_eq
  exact ⟨hstoch, hreal, hexp, hae_eps, hliminf⟩

/-- **Theorem 1.1** (`thm:lazy`, L126–134): for every $d \ge 2$, every permutation sequence $\pi$,
and every time $t \ge 0$, the depth $|Y_t|$ of the permuted lazy walk stochastically dominates
$|X_t|$, satisfies $\mathbb{E}|Y_t| \ge \mathbb{E}|X_t|$, and satisfies
$\liminf_{t \to \infty} t^{-1}|Y_t| \ge \frac{d - 2}{d + 1}$ almost surely. -/
theorem thm_lazy {V : Type*} [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) (π : ℕ → Equiv.Perm V) (v₀ : V) :
    (∀ t : ℕ, ProbabilityTheory.IsStochasticallyDominated
      ((lazyWalkMeasure T v₀).map (fun x ↦ T.dist v₀ (x t)))
      ((permutedLazyWalkMeasure T π v₀).map (fun y ↦ T.dist v₀ (y t)))) ∧
    (∀ t n : ℕ,
      (lazyWalkMeasure T v₀).real {x : ℕ → V | n ≤ T.dist v₀ (x t)} ≤
        (permutedLazyWalkMeasure T π v₀).real {y : ℕ → V | n ≤ T.dist v₀ (y t)}) ∧
    (∀ t : ℕ,
      ∫ x, (T.dist v₀ (x t) : ℝ) ∂lazyWalkMeasure T v₀ ≤
        ∫ y, (T.dist v₀ (y t) : ℝ) ∂permutedLazyWalkMeasure T π v₀) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᵐ y ∂permutedLazyWalkMeasure T π v₀,
        ∀ᶠ t : ℕ in atTop, ((d : ℝ) - 2) / ((d : ℝ) + 1) - ε ≤ (T.dist v₀ (y t) : ℝ) / t) ∧
    (∀ᵐ y ∂permutedLazyWalkMeasure T π v₀,
      ((((d : ℝ) - 2) / ((d : ℝ) + 1) : ℝ) : EReal) ≤
        liminf (fun t : ℕ ↦ ((((T.dist v₀ (y t) : ℝ) / t : ℝ) : EReal))) atTop) := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  let γ : ℝ := 1 / ((d : ℝ) + 1)
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := div_le_one_of_le₀ (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd])
    (by positivity)
  have hmain := thm_lazy_gamma T hTree hd hReg le_rfl hγ1 π v₀
  have hL : gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀ = lazyWalkMeasure T v₀ :=
    gammaLazyWalkMeasure_inv_succ_eq_lazyWalkMeasure T (by omega) hReg v₀
  have hR : permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀ = permutedLazyWalkMeasure T π v₀ :=
    permutedGammaLazyWalkMeasure_inv_succ_eq_permutedLazyWalkMeasure T (by omega) hReg π v₀
  have hspd : (1 - γ) * ((d : ℝ) - 2) / d = ((d : ℝ) - 2) / ((d : ℝ) + 1) := by
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [γ]; field_simp [hd_ne, hd1_ne]; ring
  rw [hL, hR, hspd] at hmain
  exact hmain

end LazyWalkMainTheorems

section EntropyAndSinglePermutationRemarks

private lemma topMass_eq_prefixSum_decSort {V : Type*} {p : PMF V} {S : Finset V}
    (hS : ∀ v : V, v ∉ S → p v = 0) {n : ℕ} (e : Fin n ≃ S) {k : ℕ} (hkn : k ≤ n) :
    let vec : Fin n → ℝ := fun i ↦ (p (e i).1).toReal
    topMass p k = TauCeti.prefixSum k (TauCeti.decSort vec) := by
  classical
  intro vec
  have hle : topMass p k ≤ TauCeti.prefixSum k (TauCeti.decSort vec) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hne : {r : ℝ | ∃ J : Finset V, J.card = k ∧
          r = ∑ v ∈ J, (p v).toReal}.Nonempty := by
        let J : Finset V := ((Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hkn)).image
          (fun i ↦ (e i).1)
        have hJc : J.card = k := by
          rw [Finset.card_image_of_injective _ (fun a b hab ↦ e.injective (Subtype.ext hab)),
            Finset.card_map, Finset.card_fin]
        exact ⟨∑ v ∈ J, (p v).toReal, J, hJc, rfl⟩
      rw [topMass_def]
      refine csSup_le hne ?_
      rintro _ ⟨J, hJc, rfl⟩
      have hsplit : ∑ v ∈ J, (p v).toReal = ∑ v ∈ J ∩ S, (p v).toReal := by
        have hpart : ∑ v ∈ J, (p v).toReal =
            ∑ v ∈ J \ S, (p v).toReal + ∑ v ∈ J ∩ S, (p v).toReal := by
          rw [← Finset.sum_union (disjoint_sdiff_inter J S), Finset.sdiff_union_inter]
        have hdiff : ∑ v ∈ J \ S, (p v).toReal = 0 := Finset.sum_eq_zero fun v hv ↦ by
          rw [hS v (Finset.mem_sdiff.mp hv).2, ENNReal.toReal_zero]
        linarith
      let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (e i).1 ∈ J ∩ S
      have hIc : I.card = (J ∩ S).card := Finset.card_bij (fun i _ ↦ (e i).1)
        (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ hab ↦ e.injective (Subtype.ext hab))
        (fun v hv ↦ ⟨e.symm ⟨v, (Finset.mem_inter.mp hv).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩)
      have hsum_I : ∑ v ∈ J ∩ S, (p v).toReal = ∑ i ∈ I, vec i := (Finset.sum_bij
        (fun i _ ↦ (e i).1)
        (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ hab ↦ e.injective (Subtype.ext hab))
        (fun v hv ↦ ⟨e.symm ⟨v, (Finset.mem_inter.mp hv).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩)
        (fun _ _ ↦ rfl)).symm
      have h1 := TauCeti.sum_le_prefixSum_decSort vec I
      rw [hIc] at h1
      have h2 : TauCeti.prefixSum (J ∩ S).card (TauCeti.decSort vec) ≤
          TauCeti.prefixSum k (TauCeti.decSort vec) := by
        rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hle_k : (J ∩ S).card ≤ k :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq hJc
          omega
        · rw [TauCeti.decSort_eq_comp_sortDesc]; exact ENNReal.toReal_nonneg
      linarith
  have hge : TauCeti.prefixSum k (TauCeti.decSort vec) ≤ topMass p k := by
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
    have hA_bij : A = Finset.univ.map (Fin.castLEEmb hkn) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    have hAc : A.card = k := by rw [hA_bij, Finset.card_map, Finset.card_fin]
    let I : Finset (Fin n) := A.map (Tuple.sortDesc vec).toEmbedding
    have hIc : I.card = k := by rw [Finset.card_map, hAc]
    have hIsum : TauCeti.prefixSum k (TauCeti.decSort vec) = ∑ i ∈ I, vec i := by
      rw [TauCeti.prefixSum_def, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
    let J : Finset V := I.image fun i ↦ (e i).1
    have hJc : J.card = k :=
      (Finset.card_image_of_injective I fun a b hab ↦ e.injective (Subtype.ext hab)).trans hIc
    have hJsum : ∑ v ∈ J, (p v).toReal = ∑ i ∈ I, vec i :=
      Finset.sum_image fun a _ b _ hab ↦ e.injective (Subtype.ext hab)
    rw [hIsum, ← hJsum, ← hJc]
    exact sum_toReal_le_topMass p J
  exact le_antisymm hle hge

private lemma finVec_majorizedBy_of_majorizes {V : Type*} {p q : PMF V} {S : Finset V}
    (hpS : ∀ v : V, v ∉ S → p v = 0) (hqS : ∀ v : V, v ∉ S → q v = 0)
    (hmaj : Majorizes p q) {n : ℕ} (e : Fin n ≃ S) :
    TauCeti.MajorizedBy (fun i : Fin n ↦ (q (e i).1).toReal)
      (fun i : Fin n ↦ (p (e i).1).toReal) := by
  let p_vec : Fin n → ℝ := fun i ↦ (p (e i).1).toReal
  let q_vec : Fin n → ℝ := fun i ↦ (q (e i).1).toReal
  have hsum_eq_one : ∀ (r : PMF V) (hrS : ∀ v, v ∉ S → r v = 0),
      ∑ i : Fin n, (r (e i).1).toReal = 1 := fun r hrS ↦ by
    have he1 : ∑ i : Fin n, (r (e i).1).toReal = ∑ u ∈ S, (r u).toReal := by
      rw [← Finset.sum_attach S (fun u ↦ (r u).toReal)]
      exact Fintype.sum_equiv e _ (fun u ↦ (r u.1).toReal) fun _ ↦ rfl
    have hts : ∑' v : V, (r v).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq r.apply_ne_top, r.tsum_coe, ENNReal.toReal_one]
    have hfin_eq : ∑' v : V, (r v).toReal = ∑ u ∈ S, (r u).toReal :=
      tsum_eq_sum fun v hv ↦ by rw [hrS v hv, ENNReal.toReal_zero]
    rw [he1, ← hfin_eq, hts]
  have hsum_eq : ∑ i : Fin n, q_vec i = ∑ i : Fin n, p_vec i :=
    (hsum_eq_one q hqS).trans (hsum_eq_one p hpS).symm
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum_eq⟩
  by_cases hkn : k ≤ n
  · rw [← topMass_eq_prefixSum_decSort hqS e hkn, ← topMass_eq_prefixSum_decSort hpS e hkn]
    exact (majorizes_def p q).mp hmaj k
  · have hnk : n ≤ k := by omega
    rw [TauCeti.prefixSum_of_le hnk, TauCeti.prefixSum_of_le hnk, TauCeti.sum_decSort,
      TauCeti.sum_decSort, hsum_eq]

/-- If `p` majorizes `q` and both have finite support, then `H(p) ≤ H(q)` in `[0, ∞]`. -/
theorem shannonEntropy_le_of_majorizes_of_finite_support {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {p q : PMF V} (hpS : ∃ S : Finset V, ∀ v : V, v ∉ S → p v = 0)
    (hqS : ∃ S : Finset V, ∀ v : V, v ∉ S → q v = 0) (hmaj : Majorizes p q) :
    InformationTheory.shannonEntropy p.toMeasure ≤
      InformationTheory.shannonEntropy q.toMeasure := by
  classical
  obtain ⟨Sp, hSp⟩ := hpS
  obtain ⟨Sq, hSq⟩ := hqS
  let S : Finset V := Sp ∪ Sq
  have hpS' : ∀ v, v ∉ S → p v = 0 := fun v hv ↦ hSp v fun h ↦ hv (Finset.mem_union_left _ h)
  have hqS' : ∀ v, v ∉ S → q v = 0 := fun v hv ↦ hSq v fun h ↦ hv (Finset.mem_union_right _ h)
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  have hdom := finVec_majorizedBy_of_majorizes hpS' hqS' hmaj e
  have hconc := thm_conc Real.concaveOn_negMulLog
    (fun _ ↦ Set.mem_Ici.mpr ENNReal.toReal_nonneg) hdom
  rw [InformationTheory.shannonEntropy_def, InformationTheory.shannonEntropy_def]
  have hts_eq : ∀ (r : PMF V) (hrS : ∀ v, v ∉ S → r v = 0),
      ∑' v : V, ENNReal.ofReal (Real.negMulLog (r.toMeasure.real {v})) =
        ENNReal.ofReal (∑ i : Fin S.card, Real.negMulLog (r (e i).1).toReal) := fun r hrS ↦ by
    have hr_sing : ∀ v : V, r.toMeasure.real {v} = (r v).toReal := fun v ↦ by
      rw [Measure.real, r.toMeasure_apply_singleton v (measurableSet_singleton v)]
    simp_rw [hr_sing]
    rw [tsum_eq_sum (s := S) fun v hv ↦ by simp [hrS v hv]]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one.symm ▸ r.coe_le_one v)))]
    congr 1
    rw [← Finset.sum_attach S fun v ↦ Real.negMulLog (r v).toReal]
    exact (Fintype.sum_equiv e (fun i ↦ Real.negMulLog (r (e i).1).toReal)
      (fun u ↦ Real.negMulLog (r u.1).toReal) fun _ ↦ rfl).symm
  rw [hts_eq p hpS', hts_eq q hqS']
  exact ENNReal.ofReal_le_ofReal hconc

/-- **Section 1.1 Shannon Entropy Monotonicity Remark** (`permuted-RW-20.tex`, lines 163–166,
repaired direction): because $p_t$ majorizes $q_t$ and Shannon entropy is Schur-concave,
$H(X_t) \le H(Y_t)$ for every $d \ge 2$, every $\pi$, and every $t \ge 0$. -/
theorem shannonEntropy_lazy_le_permutedLazy {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    (π : ℕ → Equiv.Perm V) (v₀ : V) (t : ℕ) :
    InformationTheory.shannonEntropy ((lazyWalkMeasure T v₀).map (fun x ↦ x t)) ≤
      InformationTheory.shannonEntropy ((permutedLazyWalkMeasure T π v₀).map (fun y ↦ y t)) := by
  have : Infinite V := infinite_of_isTree_regular T hTree hd hReg v₀
  obtain ⟨vseq, hv⟩ := exists_childrenPreservingOrder T hd hTree hReg v₀
  have hmaj := (thm_moreCenterWithT T hTree hd hReg hv π t).2
  have hfin : ∀ v : V, ∃ S : Finset V, ∀ w : V, w ∉ S → lazyStep T v w = 0 := fun v ↦
    ⟨closedNhd T v, fun w hw ↦ by rw [lazyStep_apply]; simp [hw]⟩
  rw [map_eval_lazyWalkMeasure, map_eval_permutedLazyWalkMeasure]
  exact shannonEntropy_le_of_majorizes_of_finite_support
    (exists_finset_support_permutedDist hfin _ v₀ t)
    (exists_finset_support_permutedDist hfin π v₀ t) hmaj

private lemma robinHood_chain_perm_pmf {n : ℕ} {u₀ : Fin n → ℝ}
    (m : ℕ) (u : Fin (m + 1) → Fin n → ℝ)
    (hu0 : u 0 = u₀) (hstep : ∀ k : Fin m, TauCeti.IsAntitoneRobinHoodStep (u k.castSucc)
      (u k.succ)) :
    ∃ r : PMF (Equiv.Perm (Fin n)), ∀ l : Fin n,
      u (Fin.last m) l = ∑ σ : Equiv.Perm (Fin n), (r σ).toReal * u₀ (σ.symm l) := by
  suffices h : ∀ k : ℕ, (hk : k ≤ m) →
      ∃ r : PMF (Equiv.Perm (Fin n)), ∀ l : Fin n,
        u ⟨k, Nat.lt_succ_of_le hk⟩ l =
          ∑ σ : Equiv.Perm (Fin n), (r σ).toReal * u₀ (σ.symm l) from h m le_rfl
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨PMF.pure 1, fun l ↦ ?_⟩
    rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0 from rfl, hu0,
      Finset.sum_eq_single (1 : Equiv.Perm (Fin n))
        (fun σ _ hσ ↦ by simp [PMF.pure_apply, hσ])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
    rw [show (1 : Equiv.Perm (Fin n)).symm = 1 from inv_one]
    rfl
  | succ k ih =>
    intro hk
    obtain ⟨r, hr⟩ := ih (Nat.le_of_succ_le hk)
    let kf : Fin m := ⟨k, hk⟩
    obtain ⟨i, j, t, ht, hcvx⟩ := (hstep kf).exists_convex_swap
    let a : NNReal := ⟨t, ht.1⟩
    let b : NNReal := ⟨1 - t, sub_nonneg.mpr ht.2⟩
    have hab : a + b = 1 := NNReal.eq (by change t + (1 - t) = 1; ring)
    let sw := Equiv.swap i j
    refine ⟨r.mix hab (r.map (fun σ ↦ sw * σ)), fun l ↦ ?_⟩
    have hlhs : u ⟨k + 1, Nat.lt_succ_of_le hk⟩ l =
        t * u ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ l +
          (1 - t) * u ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ (sw l) := by
      have h1 : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = kf.succ := rfl
      have h2 : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (m + 1)) = kf.castSucc := rfl
      rw [h1, h2, hcvx]
      rfl
    have hmap : ∑ σ : Equiv.Perm (Fin n), ((r.map (fun τ ↦ sw * τ)) σ).toReal * u₀ (σ.symm l) =
        ∑ τ : Equiv.Perm (Fin n), (r τ).toReal * u₀ (τ.symm (sw l)) := by
      have hterm : ∀ σ : Equiv.Perm (Fin n), ((r.map (fun τ ↦ sw * τ)) σ).toReal =
          ∑ τ : Equiv.Perm (Fin n), if σ = sw * τ then (r τ).toReal else 0 := fun σ ↦ by
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun τ _ ↦ by
            split_ifs <;> [exact r.apply_ne_top τ; exact ENNReal.zero_ne_top]]
        refine Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> simp
      simp_rw [hterm, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single (sw * τ) (fun σ _ hσ ↦ by simp [hσ])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      have hsym : (sw * τ).symm l = τ.symm (sw l) := by
        change ((sw * τ)⁻¹) l = _
        rw [mul_inv_rev]
        change τ⁻¹ (sw⁻¹ l) = τ.symm (sw l)
        simp [sw]
      rw [hsym]
    have hmix_sum : ∀ σ : Equiv.Perm (Fin n),
        ((r.mix hab (r.map (fun τ ↦ sw * τ))) σ).toReal * u₀ (σ.symm l) =
          t * ((r σ).toReal * u₀ (σ.symm l)) +
            (1 - t) * (((r.map (fun τ ↦ sw * τ)) σ).toReal * u₀ (σ.symm l)) := fun σ ↦ by
      rw [PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (r.apply_ne_top _))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ((r.map _).apply_ne_top _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
      rw [show (a : ℝ) = t from rfl, show (b : ℝ) = 1 - t from rfl]
      ring
    simp_rw [hmix_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmap, ← hr l, ← hr (sw l), ← hlhs]

/-- **Single-permutation coupling for majorization** (`permuted-RW-20.tex`, lines 168–173): if `p`
majorizes `q` and both have finite support, then there exists a distribution
`r : PMF (Equiv.Perm V)` such that applying an `r`-distributed random permutation to `p` gives
`q`. -/
theorem exists_perm_coupling_of_majorizes_of_finite_support {V : Type*}
    {p q : PMF V} (hpS : ∃ S : Finset V, ∀ v : V, v ∉ S → p v = 0)
    (hqS : ∃ S : Finset V, ∀ v : V, v ∉ S → q v = 0) (hmaj : Majorizes p q) :
    ∃ r : PMF (Equiv.Perm V), r.bind (fun σ ↦ permutePMF σ p) = q := by
  classical
  obtain ⟨Sp, hSp⟩ := hpS
  obtain ⟨Sq, hSq⟩ := hqS
  let S : Finset V := Sp ∪ Sq
  have hpS' : ∀ v, v ∉ S → p v = 0 := fun v hv ↦ hSp v fun h ↦ hv (Finset.mem_union_left _ h)
  have hqS' : ∀ v, v ∉ S → q v = 0 := fun v hv ↦ hSq v fun h ↦ hv (Finset.mem_union_right _ h)
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let p_vec : Fin S.card → ℝ := fun i ↦ (p (e i).1).toReal
  let q_vec : Fin S.card → ℝ := fun i ↦ (q (e i).1).toReal
  have hdom : TauCeti.MajorizedBy q_vec p_vec := finVec_majorizedBy_of_majorizes hpS' hqS' hmaj e
  let σp := Tuple.sortDesc p_vec
  let σq := Tuple.sortDesc q_vec
  have hdom' : TauCeti.MajorizedBy (TauCeti.decSort q_vec) (TauCeti.decSort p_vec) := by
    rw [TauCeti.decSort_eq_comp_sortDesc q_vec, TauCeti.decSort_eq_comp_sortDesc p_vec]
    exact (hdom.comp_perm_left σq).comp_perm_right σp
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (TauCeti.decSort_antitone q_vec) (TauCeti.decSort_antitone p_vec) hdom'
  obtain ⟨r0, hr0⟩ := robinHood_chain_perm_pmf m u hu0 hustep
  let liftPerm : Equiv.Perm (Fin S.card) → Equiv.Perm V := fun τ ↦
    Equiv.Perm.extendDomain (σq * τ * σp⁻¹) e
  refine ⟨r0.map liftPerm, ?_⟩
  ext v
  have hbind : ((r0.map liftPerm).bind fun σ ↦ permutePMF σ p) v =
      ∑ τ : Equiv.Perm (Fin S.card), r0 τ * p ((liftPerm τ).symm v) := by
    rw [PMF.bind_apply]
    have hts : ∀ τ : Equiv.Perm (Fin S.card),
        r0 τ * p ((liftPerm τ).symm v) =
          ∑' σ : Equiv.Perm V, if σ = liftPerm τ then r0 τ * permutePMF σ p v else 0 := fun τ ↦ by
      rw [tsum_eq_single (liftPerm τ) fun σ hσ ↦ by simp [hσ]]
      simp [permutePMF_apply]
    have hswap : (∑' σ : Equiv.Perm V, (r0.map liftPerm) σ * permutePMF σ p v) =
        ∑' σ : Equiv.Perm V, ∑' τ : Equiv.Perm (Fin S.card),
          if σ = liftPerm τ then r0 τ * permutePMF σ p v else 0 := by
      refine tsum_congr fun σ ↦ ?_
      rw [PMF.map_apply, tsum_fintype, Finset.sum_mul, tsum_fintype]
      refine Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> simp
    rw [hswap, tsum_comm]
    simp_rw [tsum_fintype, ← hts]
  rw [hbind]
  by_cases hv : v ∈ S
  · let l : Fin S.card := e.symm ⟨v, hv⟩
    have hvl : (e l).1 = v := by simp [l]
    have hlhs_perm : ∀ τ : Equiv.Perm (Fin S.card),
        p ((liftPerm τ).symm v) =
          ENNReal.ofReal (TauCeti.decSort p_vec (τ.symm (σq.symm l))) := fun τ ↦ by
      have happ : (liftPerm τ).symm v = (e ((σq * τ * σp⁻¹).symm l)).1 := by
        apply (liftPerm τ).injective
        rw [Equiv.apply_symm_apply, ← hvl]
        have hext := Equiv.Perm.extendDomain_apply_image
          (σq * τ * σp⁻¹) e ((σq * τ * σp⁻¹).symm l)
        rw [Equiv.apply_symm_apply] at hext
        exact hext.symm
      rw [happ]
      have hinv : (σq * τ * σp⁻¹).symm l = σp (τ.symm (σq.symm l)) := by
        change ((σq * τ * σp⁻¹)⁻¹) l = _
        simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
        rfl
      have hdec_p : p_vec (σp (τ.symm (σq.symm l))) =
          TauCeti.decSort p_vec (τ.symm (σq.symm l)) := by
        rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
      rw [hinv, ← hdec_p]
      exact (ENNReal.ofReal_toReal (p.apply_ne_top _)).symm
    have hsum_real : ∑ τ : Equiv.Perm (Fin S.card),
        (r0 τ).toReal * TauCeti.decSort p_vec (τ.symm (σq.symm l)) = (q v).toReal := by
      rw [← hr0 (σq.symm l), hulast, TauCeti.decSort_eq_comp_sortDesc q_vec]
      dsimp only [Function.comp_def, q_vec, σq]
      rw [Equiv.apply_symm_apply, hvl]
    have hsum_enn : (∑ τ : Equiv.Perm (Fin S.card),
        r0 τ * ENNReal.ofReal (TauCeti.decSort p_vec (τ.symm (σq.symm l)))) =
        ENNReal.ofReal (q v).toReal := by
      rw [← hsum_real, ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (by
          rw [TauCeti.decSort_eq_comp_sortDesc]; exact ENNReal.toReal_nonneg))]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (r0.apply_ne_top τ)]
    simp_rw [hlhs_perm]
    rw [hsum_enn, ENNReal.ofReal_toReal (q.apply_ne_top v)]
  · have hnv : ∀ τ : Equiv.Perm (Fin S.card), (liftPerm τ).symm v = v := fun τ ↦ by
      apply (liftPerm τ).injective
      rw [Equiv.apply_symm_apply]
      exact (Equiv.Perm.extendDomain_apply_not_subtype _ e hv).symm
    simp_rw [hnv, hpS' v hv, mul_zero, Finset.sum_const_zero, hqS' v hv]

/-- **Section 1.1 Single-Permutation Coupling Remark** (`permuted-RW-20.tex`, lines 168–173):
for every $d \ge 2$, every permutation sequence $\pi$, and every time $t \ge 0$, there exists a
probability space $(\Omega, P)$ carrying a copy $X_t$ of the lazy walk position at time $t$ and
an independent random permutation $\sigma_t$ on $V$ (distributed according to $r_t$) such that
$\sigma_t(X_t)$ has the same law as $Y_t$. -/
theorem exists_single_perm_coupling_lazy.{u} {V : Type u} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    (π : ℕ → Equiv.Perm V) (v₀ : V) (t : ℕ) :
    let _ : MeasurableSpace (Equiv.Perm V) := ⊤
    ∃ (r_t : PMF (Equiv.Perm V)) (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X_t : Ω → V) (σ_t : Ω → Equiv.Perm V),
      IsProbabilityMeasure P ∧
      Measurable X_t ∧ Measurable σ_t ∧
      IndepFun X_t σ_t P ∧
      P.map X_t = (lazyWalkMeasure T v₀).map (fun x ↦ x t) ∧
      P.map σ_t = r_t.toMeasure ∧
      P.map (fun ω ↦ σ_t ω (X_t ω)) = (permutedLazyWalkMeasure T π v₀).map (fun y ↦ y t) := by
  dsimp only
  let : MeasurableSpace (Equiv.Perm V) := ⊤
  have : DiscreteMeasurableSpace (Equiv.Perm V) := ⟨fun _ ↦ trivial⟩
  have : Infinite V := infinite_of_isTree_regular T hTree hd hReg v₀
  obtain ⟨vseq, hv⟩ := exists_childrenPreservingOrder T hd hTree hReg v₀
  let p_t := permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t
  let q_t := permutedDist (lazyStep T) π v₀ t
  have hmaj : Majorizes p_t q_t := (thm_moreCenterWithT T hTree hd hReg hv π t).2
  have hfin : ∀ v : V, ∃ S : Finset V, ∀ w : V, w ∉ S → lazyStep T v w = 0 := fun v ↦
    ⟨closedNhd T v, fun w hw ↦ by rw [lazyStep_apply]; simp [hw]⟩
  obtain ⟨Sp, hSp⟩ := exists_finset_support_permutedDist hfin (fun _ ↦ Equiv.refl V) v₀ t
  obtain ⟨Sq, hSq⟩ := exists_finset_support_permutedDist hfin π v₀ t
  classical
  let S : Finset V := Sp ∪ Sq
  have hpS : ∀ v, v ∉ S → p_t v = 0 := fun v hv' ↦ hSp v fun h ↦ hv' (Finset.mem_union_left _ h)
  have hqS : ∀ v, v ∉ S → q_t v = 0 := fun v hv' ↦ hSq v fun h ↦ hv' (Finset.mem_union_right _ h)
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let p_vec : Fin S.card → ℝ := fun i ↦ (p_t (e i).1).toReal
  let q_vec : Fin S.card → ℝ := fun i ↦ (q_t (e i).1).toReal
  have hdom : TauCeti.MajorizedBy q_vec p_vec := finVec_majorizedBy_of_majorizes hpS hqS hmaj e
  let σp := Tuple.sortDesc p_vec
  let σq := Tuple.sortDesc q_vec
  have hdom' : TauCeti.MajorizedBy (TauCeti.decSort q_vec) (TauCeti.decSort p_vec) := by
    rw [TauCeti.decSort_eq_comp_sortDesc q_vec, TauCeti.decSort_eq_comp_sortDesc p_vec]
    exact (hdom.comp_perm_left σq).comp_perm_right σp
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (TauCeti.decSort_antitone q_vec) (TauCeti.decSort_antitone p_vec) hdom'
  obtain ⟨r0, hr0⟩ := robinHood_chain_perm_pmf m u hu0 hustep
  let liftPerm : Equiv.Perm (Fin S.card) → Equiv.Perm V := fun τ ↦
    Equiv.Perm.extendDomain (σq * τ * σp⁻¹) e
  have hbind_eq : (r0.map liftPerm).bind (fun σ ↦ permutePMF σ p_t) = q_t := by
    ext v
    have hbind : ((r0.map liftPerm).bind fun σ ↦ permutePMF σ p_t) v =
        ∑ τ : Equiv.Perm (Fin S.card), r0 τ * p_t ((liftPerm τ).symm v) := by
      rw [PMF.bind_apply]
      have hts : ∀ τ : Equiv.Perm (Fin S.card),
          r0 τ * p_t ((liftPerm τ).symm v) =
            ∑' σ : Equiv.Perm V, if σ = liftPerm τ then r0 τ * permutePMF σ p_t v else 0 :=
        fun τ ↦ by
          rw [tsum_eq_single (liftPerm τ) fun σ hσ ↦ by simp [hσ]]
          simp [permutePMF_apply]
      have hswap : (∑' σ : Equiv.Perm V, (r0.map liftPerm) σ * permutePMF σ p_t v) =
          ∑' σ : Equiv.Perm V, ∑' τ : Equiv.Perm (Fin S.card),
            if σ = liftPerm τ then r0 τ * permutePMF σ p_t v else 0 := by
        refine tsum_congr fun σ ↦ ?_
        rw [PMF.map_apply, tsum_fintype, Finset.sum_mul, tsum_fintype]
        refine Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> simp
      rw [hswap, tsum_comm]
      simp_rw [tsum_fintype, ← hts]
    rw [hbind]
    by_cases hvS : v ∈ S
    · let l : Fin S.card := e.symm ⟨v, hvS⟩
      have hvl : (e l).1 = v := by simp [l]
      have hlhs_perm : ∀ τ : Equiv.Perm (Fin S.card),
          p_t ((liftPerm τ).symm v) =
            ENNReal.ofReal (TauCeti.decSort p_vec (τ.symm (σq.symm l))) := fun τ ↦ by
        have happ : (liftPerm τ).symm v = (e ((σq * τ * σp⁻¹).symm l)).1 := by
          apply (liftPerm τ).injective
          rw [Equiv.apply_symm_apply, ← hvl]
          have hext := Equiv.Perm.extendDomain_apply_image
            (σq * τ * σp⁻¹) e ((σq * τ * σp⁻¹).symm l)
          rw [Equiv.apply_symm_apply] at hext
          exact hext.symm
        rw [happ]
        have hinv : (σq * τ * σp⁻¹).symm l = σp (τ.symm (σq.symm l)) := by
          change ((σq * τ * σp⁻¹)⁻¹) l = _
          simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
          rfl
        have hdec_p : p_vec (σp (τ.symm (σq.symm l))) =
            TauCeti.decSort p_vec (τ.symm (σq.symm l)) := by
          rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
        rw [hinv, ← hdec_p]
        exact (ENNReal.ofReal_toReal (p_t.apply_ne_top _)).symm
      have hsum_real : ∑ τ : Equiv.Perm (Fin S.card),
          (r0 τ).toReal * TauCeti.decSort p_vec (τ.symm (σq.symm l)) = (q_t v).toReal := by
        rw [← hr0 (σq.symm l), hulast, TauCeti.decSort_eq_comp_sortDesc q_vec]
        dsimp only [Function.comp_def, q_vec, σq]
        rw [Equiv.apply_symm_apply, hvl]
      have hsum_enn : (∑ τ : Equiv.Perm (Fin S.card),
          r0 τ * ENNReal.ofReal (TauCeti.decSort p_vec (τ.symm (σq.symm l)))) =
          ENNReal.ofReal (q_t v).toReal := by
        rw [← hsum_real, ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (by
            rw [TauCeti.decSort_eq_comp_sortDesc]; exact ENNReal.toReal_nonneg))]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (r0.apply_ne_top τ)]
      simp_rw [hlhs_perm]
      rw [hsum_enn, ENNReal.ofReal_toReal (q_t.apply_ne_top v)]
    · have hnv : ∀ τ : Equiv.Perm (Fin S.card), (liftPerm τ).symm v = v := fun τ ↦ by
        apply (liftPerm τ).injective
        rw [Equiv.apply_symm_apply]
        exact (Equiv.Perm.extendDomain_apply_not_subtype _ e hvS).symm
      simp_rw [hnv, hpS v hvS, mul_zero, Finset.sum_const_zero, hqS v hvS]
  let r_t : PMF (Equiv.Perm V) := r0.map liftPerm
  let Ω := V × Equiv.Perm (Fin S.card)
  let : MeasurableSpace (Equiv.Perm (Fin S.card)) := ⊤
  have : DiscreteMeasurableSpace (Equiv.Perm (Fin S.card)) := ⟨fun _ ↦ trivial⟩
  let P : Measure Ω := p_t.toMeasure.prod r0.toMeasure
  let X_rv : Ω → V := Prod.fst
  let σ_rv : Ω → Equiv.Perm V := fun ω ↦ liftPerm ω.2
  have hX_m : Measurable X_rv := measurable_fst
  have hσ_m : Measurable σ_rv := (measurable_of_countable liftPerm).comp measurable_snd
  have hind : IndepFun X_rv σ_rv P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    have hinter : X_rv ⁻¹' A ∩ σ_rv ⁻¹' B = A ×ˢ (liftPerm ⁻¹' B) := by
      ext p; exact Iff.rfl
    have hA' : X_rv ⁻¹' A = A ×ˢ Set.univ := by
      ext p; exact ⟨fun h ↦ ⟨h, Set.mem_univ _⟩, fun h ↦ h.1⟩
    have hB' : σ_rv ⁻¹' B = Set.univ ×ˢ (liftPerm ⁻¹' B) := by
      ext p; exact ⟨fun h ↦ ⟨Set.mem_univ _, h⟩, fun h ↦ h.2⟩
    rw [hinter, hA', hB']
    dsimp only [P]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      mul_one, one_mul]
  have hmap_X : P.map X_rv = (lazyWalkMeasure T v₀).map (fun x ↦ x t) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul, map_eval_lazyWalkMeasure]
  have hmap_σ : P.map σ_rv = r_t.toMeasure := by
    have hcomp : P.map σ_rv = (P.map Prod.snd).map liftPerm :=
      (Measure.map_map (measurable_of_countable liftPerm) measurable_snd).symm
    rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul,
      PMF.toMeasure_map liftPerm r0 (measurable_of_countable liftPerm)]
  have hmap_Y : P.map (fun ω ↦ σ_rv ω (X_rv ω)) =
      (permutedLazyWalkMeasure T π v₀).map (fun y ↦ y t) := by
    have hperm_map : ∀ σ : Equiv.Perm V, permutePMF σ p_t = p_t.map σ := fun σ ↦ by
      ext v
      rw [permutePMF_apply, PMF.map_apply,
        tsum_eq_single (σ.symm v) fun u hu ↦ by
          simp [show v ≠ σ u from fun h ↦ hu (σ.symm_apply_eq.mpr h).symm]]
      simp
    have hbind_r0 : r0.bind (fun τ ↦ p_t.map (liftPerm τ)) = q_t := by
      rw [← hbind_eq]
      simp_rw [hperm_map]
      exact (PMF.bind_map r0 liftPerm (fun σ ↦ p_t.map σ)).symm
    rw [map_eval_permutedLazyWalkMeasure,
      show permutedDist (lazyStep T) π v₀ t = r0.bind (fun τ ↦ p_t.map (liftPerm τ)) from
        hbind_r0.symm,
      PMF.toMeasure_bind]
    ext s hs
    have hm_app : Measurable (fun ω : Ω ↦ σ_rv ω (X_rv ω)) := measurable_of_countable _
    rw [Measure.map_apply hm_app hs, Measure.prod_apply_symm (hs.preimage hm_app),
      Measure.bind_apply hs (Measurable.of_discrete.aemeasurable)]
    refine lintegral_congr fun τ ↦ ?_
    rw [ProbabilityTheory.Kernel.ofPMF_apply,
      ← PMF.toMeasure_map (liftPerm τ) p_t Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete hs]
    rfl
  exact ⟨r_t, Ω, inferInstance, P, X_rv, σ_rv, inferInstance, hX_m, hσ_m, hind, hmap_X, hmap_σ,
    hmap_Y⟩

end EntropyAndSinglePermutationRemarks

section NonLazyCounterexampleRemark

private lemma exists_dist_eq_of_regular {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ : V) (n : ℕ) :
    ∃ u : V, T.dist v₀ u = n := by
  have hne : (hTree.levelFinset v₀ n).Nonempty := by
    rw [← Finset.card_pos]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [SimpleGraph.card_treeSphere T hTree hReg v₀ n]
    split_ifs <;> [omega; exact mul_pos (Nat.succ_pos q) (pow_pos (by omega) _)]
  obtain ⟨u, hu⟩ := hne
  exact ⟨u, hTree.mem_levelFinset_iff.mp hu⟩

private lemma permutedDist_id_simpleStep_dist_mod_two {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [T.LocallyFinite] (hTree : T.IsTree) (hdeg : ∀ v, 0 < T.degree v)
    (v₀ : V) (t : ℕ) :
    ∀ v : V, permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ t v ≠ 0 →
      T.dist v₀ v % 2 = t % 2 := by
  induction t with
  | zero =>
    intro v hv
    rw [permutedDist_zero, PMF.pure_apply] at hv
    have : v = v₀ := by by_contra h; exact hv (by simp [h])
    subst this; simp
  | succ t ih =>
    intro v hv
    rw [permutedDist_succ, permutePMF_refl, stepDist_apply] at hv
    obtain ⟨u, hu_ne⟩ : ∃ u : V,
        permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ t u *
          simpleStep T hdeg u v ≠ 0 := by
      by_contra h; push Not at h; exact hv (tsum_eq_zero_iff.mpr h)
    have hpu : permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ t u ≠ 0 := fun h ↦
      hu_ne (by simp [h])
    have huv : simpleStep T hdeg u v ≠ 0 := fun h ↦ hu_ne (by simp [h])
    rw [simpleStep_apply] at huv
    have hadj : T.Adj u v := by
      by_contra hna
      have hnv : v ∉ openNhd T u := fun hmem ↦ hna ((mem_openNhd_iff T).mp hmem)
      exact huv (by simp [hnv])
    have hmod := ih u hpu
    rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj with hc | hp
    · rw [(hTree.isChild_iff_adj_and_dist_eq.mp hc).2]; omega
    · rw [(hTree.isChild_iff_adj_and_dist_eq.mp hp).2] at hmod; omega

private lemma permutedDist_id_simpleStep_pos_of_dist_eq {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ}
    (hReg : T.IsRegularOfDegree d) (hdeg : ∀ v, 0 < T.degree v) (v₀ : V) (t : ℕ) :
    ∀ u : V, T.dist v₀ u = t →
      0 < permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ t u := by
  induction t with
  | zero =>
    intro u hu
    obtain rfl : u = v₀ := (hTree.connected.dist_eq_zero_iff.mp hu).symm
    simp [permutedDist_zero, PMF.pure_apply]
  | succ t ih =>
    intro u hu
    have hne : u ≠ v₀ := fun h ↦ by rw [h, T.dist_self] at hu; omega
    let p := hTree.treeParent v₀ u
    have hp_dist : T.dist v₀ p = t := by
      have h1 := hTree.vertexLength_treeParent_add_one hne
      dsimp only [p]; rw [vertexLength_def, vertexLength_def] at h1; omega
    have hp_pos := ih p hp_dist
    have hadj : T.Adj p u := (hTree.isChild_treeParent hne).adj
    have hstep_pos : 0 < simpleStep T hdeg p u := by
      have huo : u ∈ openNhd T p := (mem_openNhd_iff T).mpr hadj
      rw [simpleStep_apply, ite_eq_left_iff.mpr (fun h ↦ absurd huo h), hReg p]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top d)
    rw [permutedDist_succ, permutePMF_refl, stepDist_apply]
    exact lt_of_lt_of_le (ENNReal.mul_pos hp_pos.ne' hstep_pos.ne')
      (le_tsum (fun x ↦ permutedDist (simpleStep T hdeg)
        (fun _ ↦ Equiv.refl V) v₀ t x * simpleStep T hdeg x u) p)

/-- **Section 1.1 Non-Lazy Counterexample Remark** (`permuted-RW-20.tex`, lines 144–145):
laziness is essential in `thm_lazy`; for the non-lazy (simple) random walk on any $d$-regular
tree ($d \ge 2$) and every time $t \ge 1$, there exists a permutation sequence $\pi$ such that
$\mathbb{E}|Z_t| < \mathbb{E}|S_t|$. -/
theorem exists_permutedSimpleWalk_expected_dist_lt {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ : V) {t : ℕ}
    (ht : 1 ≤ t) :
    ∃ π : ℕ → Equiv.Perm V,
      ∫ z, (T.dist v₀ (z t) : ℝ)
          ∂permutedSimpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) π v₀ <
        ∫ s, (T.dist v₀ (s t) : ℝ)
          ∂simpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) v₀ := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  obtain ⟨u, hu⟩ := exists_dist_eq_of_regular T hTree hd hReg v₀ t
  obtain ⟨w, hw⟩ := exists_dist_eq_of_regular T hTree hd hReg v₀ (if t % 2 = 1 then 0 else 1)
  have hwu_lt : T.dist v₀ w < T.dist v₀ u := by
    rw [hu, hw]; split_ifs with hm <;> omega
  have hw_mod : T.dist v₀ w % 2 ≠ t % 2 := by
    rw [hw]; split_ifs with hm <;> omega
  let π : ℕ → Equiv.Perm V := fun s ↦ if s = t then Equiv.swap u w else Equiv.refl V
  let p_t := permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ t
  let q_t := permutedDist (simpleStep T hdeg) π v₀ t
  have hprefix : ∀ s < t, permutedDist (simpleStep T hdeg) π v₀ s =
      permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ s := fun s hs ↦ by
    induction s with
    | zero => simp [permutedDist_zero]
    | succ s ih =>
      rw [permutedDist_succ, permutedDist_succ, ih (by omega)]
      simp [π, show s + 1 ≠ t by omega]
  have hqt_eq : q_t = permutePMF (Equiv.swap u w) p_t := by
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    dsimp only [q_t, p_t]
    subst ht'
    rw [permutedDist_succ, permutedDist_succ, hprefix t' (by omega), permutePMF_refl]
    simp [π]
  have hfin : ∀ v : V, ∃ S : Finset V, ∀ x : V, x ∉ S → simpleStep T hdeg v x = 0 := fun v ↦
    ⟨openNhd T v, fun x hx ↦ by rw [simpleStep_apply]; simp [hx]⟩
  obtain ⟨S₀, hS₀⟩ := exists_finset_support_permutedDist hfin (fun _ ↦ Equiv.refl V) v₀ t
  let S : Finset V := insert u (insert w S₀)
  have hpS : ∀ v, v ∉ S → p_t v = 0 := fun v hv ↦ hS₀ v fun h ↦
    hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hqS : ∀ v, v ∉ S → q_t v = 0 := fun v hv ↦ by
    rw [hqt_eq, permutePMF_apply]
    have hsw : (Equiv.swap u w).symm v = v := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hv (h ▸ Finset.mem_insert_self u _))
        (fun h ↦ hv (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w _)))
    rw [hsw]
    exact hpS v hv
  have hint_eq : ∀ (μ : Measure (ℕ → V)) (r : PMF V),
      μ.map (fun x : ℕ → V ↦ x t) = r.toMeasure →
      (∀ v, v ∉ S → r v = 0) →
      ∫ x, (T.dist v₀ (x t) : ℝ) ∂μ = ∑ v ∈ S, (r v).toReal * (T.dist v₀ v : ℝ) :=
    fun μ r hlaw hrS ↦ by
      have hm : Measurable (fun x : ℕ → V ↦ x t) := measurable_pi_apply t
      have hf : Measurable (fun v : V ↦ (T.dist v₀ v : ℝ)) := Measurable.of_discrete
      have hint := integrable_dist_of_finite_support T v₀ r ⟨S, hrS⟩
      rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, hlaw,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
          hf.aestronglyMeasurable,
        lintegral_countable']
      simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        ENNReal.ofReal_natCast]
      rw [tsum_eq_sum (s := S) fun v hv ↦ by simp [hrS v hv],
        ENNReal.toReal_sum fun v _ ↦
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top (T.dist v₀ v)) (r.apply_ne_top v)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
  have hp_w : p_t w = 0 := by
    by_contra hne
    exact hw_mod (permutedDist_id_simpleStep_dist_mod_two T hTree hdeg v₀ t w hne)
  have hp_u_pos : 0 < (p_t u).toReal :=
    ENNReal.toReal_pos
      (permutedDist_id_simpleStep_pos_of_dist_eq T hTree hReg hdeg v₀ t u hu).ne'
      (p_t.apply_ne_top u)
  have hsum_q : ∑ v ∈ S, (q_t v).toReal * (T.dist v₀ v : ℝ) =
      ∑ v ∈ S, (p_t v).toReal * (T.dist v₀ (Equiv.swap u w v) : ℝ) := by
    have hsw_mem : ∀ v, v ∈ S ↔ Equiv.swap u w v ∈ S := fun v ↦ by
      by_cases h1 : v = u
      · subst h1; simp [S]
      · by_cases h2 : v = w
        · subst h2; simp [S]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine Finset.sum_bij (fun v _ ↦ Equiv.swap u w v) (fun v hv ↦ (hsw_mem v).mp hv)
      (fun a _ b _ hab ↦ (Equiv.swap u w).injective hab)
      (fun b hb ↦ ⟨Equiv.swap u w b, (hsw_mem b).mp hb, by
        rw [← Equiv.Perm.mul_apply, Equiv.swap_mul_self]; rfl⟩)
      fun v _ ↦ ?_
    rw [hqt_eq, permutePMF_apply]; simp
  refine ⟨π, ?_⟩
  rw [hint_eq (permutedSimpleWalkMeasure T hdeg π v₀) q_t
      (map_eval_permutedSimpleWalkMeasure T hdeg π v₀ t) hqS,
    hint_eq (simpleWalkMeasure T hdeg v₀) p_t (map_eval_simpleWalkMeasure T hdeg v₀ t) hpS,
    hsum_q]
  have hune : u ≠ w := fun h ↦ by rw [h] at hwu_lt; exact lt_irrefl _ hwu_lt
  have huS : u ∈ S := Finset.mem_insert_self u _
  have hwS : w ∈ S.erase u := Finset.mem_erase.mpr
    ⟨hune.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self w _)⟩
  have hrest : ∑ v ∈ (S.erase u).erase w, (p_t v).toReal * (T.dist v₀ (Equiv.swap u w v) : ℝ) =
      ∑ v ∈ (S.erase u).erase w, (p_t v).toReal * (T.dist v₀ v : ℝ) :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
      have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hvu hvw]
  rw [← Finset.add_sum_erase S (fun v ↦ (p_t v).toReal * (T.dist v₀ (Equiv.swap u w v) : ℝ)) huS,
    ← Finset.add_sum_erase (S.erase u)
      (fun v ↦ (p_t v).toReal * (T.dist v₀ (Equiv.swap u w v) : ℝ)) hwS,
    ← Finset.add_sum_erase S (fun v ↦ (p_t v).toReal * (T.dist v₀ v : ℝ)) huS,
    ← Finset.add_sum_erase (S.erase u)
      (fun v ↦ (p_t v).toReal * (T.dist v₀ v : ℝ)) hwS,
    hrest, Equiv.swap_apply_left, Equiv.swap_apply_right, hp_w]
  simp only [ENNReal.toReal_zero, zero_mul, zero_add]
  nlinarith [show (T.dist v₀ w : ℝ) < (T.dist v₀ u : ℝ) from by exact_mod_cast hwu_lt]

end NonLazyCounterexampleRemark

end Papers.arxiv_2302_00760

