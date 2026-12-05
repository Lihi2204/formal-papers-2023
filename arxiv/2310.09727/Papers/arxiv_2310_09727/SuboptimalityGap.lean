module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, Ruida Zhou, P. R.
   Kumar, Shahin Shahrampour, "Provably Fast Convergence of Independent Natural Policy Gradient
   for Markov Potential Games", arXiv:2310.09727 (v1), https://arxiv.org/abs/2310.09727v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2310_09727.MarkovPotentialGames

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asymptotic Suboptimality-Gap Relaxation and Nash Convergence of Independent NPG

This module formalizes the asymptotic policy convergence, optimal-action probability mass
behavior, suboptimality-gap relaxation, and explicit $O(1 / \varepsilon)$ iteration complexity of
independent natural policy gradient in Markov potential games for `arXiv:2310.09727v1`, under
standard Lean axioms:

* Lipschitz continuity of value functions
  (`StochasticGame.abs_evalValueFn_sub_le_norm_policyToReal`) and continuity of value functions,
  marginalized advantage functions, and independent NPG steps with respect to real
  action-probability coordinates (`policyToReal`), together with closedness and compactness of
  the decentralized policy simplex (`isClosed_range_policyToReal`, `isCompact_range_policyToReal`).
* Ostrowski's $\omega$-limit connectedness theorem
  (`isPreconnected_omegaLimitSet_of_tendsto_dist_zero`) and full sequence convergence when all
  $\omega$-limit points are isolated (`exists_tendsto_of_isolated_omegaLimitSet`).
* Unconditional asymptotic convergence of `StochasticGame.mpgNpgTrajectory` to a Nash equilibrium
  policy under uniform exploration, isolated stationary policies, and interior initialization
  (`StochasticGame.exists_nash_tendsto_mpgNpgTrajectory`).
* Asymptotic convergence $c^k \to 1$ of the optimal-action probability mass along the NPG
  trajectory and automatic positivity $c = \inf_{k \ge 0} c^k > 0$ under positive asymptotic
  suboptimality gap (`StochasticGame.tendsto_mpgBestActionMass_one_and_mpgInfBestActionMass_pos`).
* Asymptotically relaxed $O(1 / K)$ ergodic Nash-equilibrium gap convergence bounds
  (`StochasticGame.npg_thm_lim`, `StochasticGame.npg_thm_lim_of_isolated`) and explicit
  $O(1 / \varepsilon)$ iteration complexity for reaching an $\varepsilon$-Nash equilibrium policy
  (`StochasticGame.exists_isEpsNashPolicy_of_npg_thm_lim`).
-/

public section

namespace Papers.arxiv_2310_09727

open Filter
open scoped BigOperators Topology

/-! ## Section 1: Compactness of the Policy Simplex and Lipschitz Continuity -/

/-- Coordinatewise simplex characterization of the image of `policyToReal`. -/
theorem mem_range_policyToReal_iff {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {w : ∀ i : ι, S → A i → ℝ} :
    w ∈ Set.range (@policyToReal ι S A) ↔
      ∀ (i : ι) (s : S), (∀ a : A i, 0 ≤ w i s a) ∧ ∑ a : A i, w i s a = 1 := by
  constructor
  · rintro ⟨π, rfl⟩ i s
    simp_rw [policyToReal_apply]
    exact ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one (π i s)⟩
  · intro hw
    refine ⟨fun i s ↦ PMF.ofFintype (fun a ↦ ENNReal.ofReal (w i s a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (hw i s).1 a, (hw i s).2,
        ENNReal.ofReal_one]), ?_⟩
    funext i s a
    rw [policyToReal_apply, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((hw i s).1 a)]

/-- Closedness of the real probability simplex image `Set.range policyToReal`. -/
theorem isClosed_range_policyToReal {ι S : Type*} {A : ι → Type*} [∀ i, Finite (A i)] :
    IsClosed (Set.range (@policyToReal ι S A)) := by
  let _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  have heq : Set.range (@policyToReal ι S A) =
      ⋂ (i : ι) (s : S),
        (⋂ a : A i, {w : ∀ j : ι, S → A j → ℝ | 0 ≤ w i s a}) ∩
          {w : ∀ j : ι, S → A j → ℝ | ∑ a : A i, w i s a = 1} := by
    ext w
    rw [Set.mem_iInter]
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact mem_range_policyToReal_iff
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun s ↦ IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun a ↦ isClosed_le continuous_const
      ((continuous_apply a).comp ((continuous_apply s).comp (continuous_apply i)))
  · exact isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦
      (continuous_apply a).comp ((continuous_apply s).comp (continuous_apply i))) continuous_const

/-- Compactness of the decentralized policy simplex image `Set.range policyToReal`. -/
theorem isCompact_range_policyToReal {ι S : Type*} {A : ι → Type*} [∀ i, Finite (A i)] :
    IsCompact (Set.range (@policyToReal ι S A)) := by
  let _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  let box : Set (∀ i : ι, S → A i → ℝ) :=
    Set.univ.pi fun i ↦ Set.univ.pi fun _s ↦ Set.univ.pi fun _a : A i ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_range_policyToReal fun w hw ↦ ?_
  rw [mem_range_policyToReal_iff] at hw
  intro i _ s _ a _
  exact ⟨(hw i s).1 a, (Finset.single_le_sum (fun b _ ↦ (hw i s).1 b)
    (Finset.mem_univ a)).trans_eq (hw i s).2⟩

private lemma abs_policyToReal_sub_le_norm {ι S : Type*} [Fintype ι] [Fintype S]
    {A : ι → Type*} [∀ i, Fintype (A i)] (π₁ π₂ : DecentralizedPolicy ι S A)
    (i : ι) (s : S) (a : A i) :
    |(π₁ i s a).toReal - (π₂ i s a).toReal| ≤ ‖policyToReal π₁ - policyToReal π₂‖ := by
  have h1 := norm_le_pi_norm ((policyToReal π₁ - policyToReal π₂) i s) a
  have h2 := norm_le_pi_norm ((policyToReal π₁ - policyToReal π₂) i) s
  have h3 := norm_le_pi_norm (policyToReal π₁ - policyToReal π₂) i
  simpa only [Pi.sub_apply, policyToReal_apply, Real.norm_eq_abs] using h1.trans (h2.trans h3)

private lemma pmfL1Dist_pi_update_eq {J : Type*} [Fintype J] [DecidableEq J] {B : J → Type*}
    [∀ j, Fintype (B j)] (r : ∀ j, PMF (B j)) (j₀ : J) (q : PMF (B j₀)) :
    pmfL1Dist (PMF.pi (Function.update r j₀ q)) (PMF.pi r) = pmfL1Dist q (r j₀) := by
  rw [pmfL1Dist_def, ← Equiv.sum_comp (jointActionEquiv B j₀).symm, Fintype.sum_prod_type]
  simp_rw [jointActionEquiv_symm_apply, toReal_pi_insertAction, Function.update_self,
    otherPMF_update_self, ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, ← pmfL1Dist_def]

private lemma pmfL1Dist_pi_le_sum {J : Type*} [Fintype J] [DecidableEq J] {B : J → Type*}
    [∀ j, Fintype (B j)] (p₁ p₂ : ∀ j, PMF (B j)) :
    pmfL1Dist (PMF.pi p₁) (PMF.pi p₂) ≤ ∑ j : J, pmfL1Dist (p₁ j) (p₂ j) := by
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let hyb : ℕ → ∀ j, PMF (B j) := fun m j ↦ if (e.symm j).1 < m then p₁ j else p₂ j
  have h0 : hyb 0 = p₂ := by funext j; simp [hyb]
  have hn : hyb (Fintype.card J) = p₁ := by funext j; simp [hyb, (e.symm j).isLt]
  have hsucc : ∀ k : Fin (Fintype.card J),
      hyb (k.1 + 1) = Function.update (hyb k.1) (e k) (p₁ (e k)) := fun k ↦ by
    funext j
    by_cases hj : j = e k
    · subst hj; simp [hyb]
    · rw [Function.update_of_ne hj]
      have hne : (e.symm j).1 ≠ k.1 := fun hval ↦ hj (by simpa using congrArg e (Fin.ext hval))
      have hiff : ((e.symm j).1 < k.1 + 1) ↔ ((e.symm j).1 < k.1) := by omega
      simp only [hyb, hiff]
  have hpt : ∀ a : JointAction B,
      |(PMF.pi p₁ a).toReal - (PMF.pi p₂ a).toReal| ≤
        ∑ k : Fin (Fintype.card J),
          |(PMF.pi (hyb (k.1 + 1)) a).toReal - (PMF.pi (hyb k.1) a).toReal| := fun a ↦ by
    have htel : (PMF.pi p₁ a).toReal - (PMF.pi p₂ a).toReal =
        ∑ k : Fin (Fintype.card J),
          ((PMF.pi (hyb (k.1 + 1)) a).toReal - (PMF.pi (hyb k.1) a).toReal) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ (PMF.pi (hyb (m + 1)) a).toReal - (PMF.pi (hyb m) a).toReal) (Fintype.card J),
        Finset.sum_range_sub (fun m ↦ (PMF.pi (hyb m) a).toReal) (Fintype.card J), hn, h0]
    rw [htel]
    exact Finset.abs_sum_le_sum_abs _ _
  calc pmfL1Dist (PMF.pi p₁) (PMF.pi p₂)
      = ∑ a : JointAction B, |(PMF.pi p₁ a).toReal - (PMF.pi p₂ a).toReal| := pmfL1Dist_def _ _
    _ ≤ ∑ a : JointAction B, ∑ k : Fin (Fintype.card J),
          |(PMF.pi (hyb (k.1 + 1)) a).toReal - (PMF.pi (hyb k.1) a).toReal| :=
        Finset.sum_le_sum fun a _ ↦ hpt a
    _ = ∑ k : Fin (Fintype.card J), pmfL1Dist (PMF.pi (hyb (k.1 + 1))) (PMF.pi (hyb k.1)) := by
        rw [Finset.sum_comm]; simp_rw [pmfL1Dist_def]
    _ = ∑ k : Fin (Fintype.card J), pmfL1Dist (p₁ (e k)) (p₂ (e k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : hyb k.1 (e k) = p₂ (e k) := by simp [hyb]
        rw [hsucc k, pmfL1Dist_pi_update_eq, hk]
    _ = ∑ j : J, pmfL1Dist (p₁ j) (p₂ j) :=
        Equiv.sum_comp e (fun j ↦ pmfL1Dist (p₁ j) (p₂ j))

/-! ## Section 2: Ostrowski's Connectedness Theorem for $\omega$-Limit Sets -/

/-- The $\omega$-limit set $\{y \mid \mathrm{MapClusterPt}\;y\;\mathrm{atTop}\;x\}$ of a sequence
$x : \mathbb{N} \to E$. -/
def omegaLimitSet {E : Type*} [TopologicalSpace E] (x : ℕ → E) : Set E :=
  {y : E | MapClusterPt y Filter.atTop x}

/-- Definitional unfolding of `omegaLimitSet`. -/
theorem omegaLimitSet_def {E : Type*} [TopologicalSpace E] (x : ℕ → E) :
    omegaLimitSet x = {y : E | MapClusterPt y Filter.atTop x} := (rfl)

/-- Membership characterization of `omegaLimitSet`. -/
@[simp] theorem mem_omegaLimitSet_iff {E : Type*} [TopologicalSpace E] {x : ℕ → E} {y : E} :
    y ∈ omegaLimitSet x ↔ MapClusterPt y Filter.atTop x := Iff.rfl

/-- Every $\omega$-limit set in a metric space is closed. -/
theorem isClosed_omegaLimitSet {E : Type*} [MetricSpace E] (x : ℕ → E) :
    IsClosed (omegaLimitSet x) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  rw [mem_omegaLimitSet_iff, Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  have hfreq := (Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mp hz) (ε / 2) (half_pos hε)
  refine hfreq.mono fun k hk ↦ ?_
  rw [Metric.mem_ball] at hk ⊢
  calc dist (x k) y
      ≤ dist (x k) z + dist z y := dist_triangle (x k) z y
    _ = dist (x k) z + dist y z := by rw [dist_comm z y]
    _ < ε / 2 + ε / 2 := add_lt_add hk hyz
    _ = ε := add_halves ε

/-- If a sequence $x : \mathbb{N} \to E$ lies in a compact set $K$, its $\omega$-limit set is
contained in $K$, nonempty, and compact. -/
theorem isCompact_and_nonempty_omegaLimitSet {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) {x : ℕ → E} (hxK : ∀ k, x k ∈ K) :
    omegaLimitSet x ⊆ K ∧ (omegaLimitSet x).Nonempty ∧ IsCompact (omegaLimitSet x) := by
  have hsub : omegaLimitSet x ⊆ K := fun y hy ↦ by
    by_contra hyK
    have hfreq := mapClusterPt_iff_frequently.mp hy Kᶜ (hK.isClosed.isOpen_compl.mem_nhds hyK)
    exact hfreq.exists.elim fun k hk ↦ hk (hxK k)
  have hmap : Filter.map x Filter.atTop ≤ Filter.principal K :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hxK)
  obtain ⟨y, _, hy⟩ := hK.exists_clusterPt hmap
  exact ⟨hsub, ⟨y, mapClusterPt_def.mpr hy⟩, hK.of_isClosed_subset (isClosed_omegaLimitSet x) hsub⟩

/-- **Ostrowski's theorem**: for any sequence $x : \mathbb{N} \to E$ in a metric space contained
in a compact set $K$ with $\mathrm{dist}(x_{k+1}, x_k) \to 0$, the $\omega$-limit set
`omegaLimitSet x` is nonempty, compact, and preconnected. -/
theorem isPreconnected_omegaLimitSet_of_tendsto_dist_zero {E : Type*} [MetricSpace E]
    {K : Set E} (hK : IsCompact K) {x : ℕ → E} (hxK : ∀ k, x k ∈ K)
    (hstep : Filter.Tendsto (fun k ↦ dist (x (k + 1)) (x k)) Filter.atTop (nhds 0)) :
    (omegaLimitSet x).Nonempty ∧ IsCompact (omegaLimitSet x) ∧
      IsPreconnected (omegaLimitSet x) := by
  obtain ⟨_, hne, hcomp⟩ := isCompact_and_nonempty_omegaLimitSet hK hxK
  refine ⟨hne, hcomp, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_omegaLimitSet x)]
  intro u v hu hv huv hdisj
  by_contra! hnot
  rcases hnot with ⟨hnot_u, hnot_v⟩
  set A := omegaLimitSet x ∩ u
  set B := omegaLimitSet x ∩ v
  have hA_comp : IsCompact A := hcomp.inter_right hu
  have hB_comp : IsCompact B := hcomp.inter_right hv
  have hA_ne : A.Nonempty := by
    obtain ⟨a, haΩ, hau⟩ := Set.not_subset.mp hnot_v
    exact ⟨a, haΩ, (huv haΩ).resolve_right hau⟩
  have hB_ne : B.Nonempty := by
    obtain ⟨b, hbΩ, hbu⟩ := Set.not_subset.mp hnot_u
    exact ⟨b, hbΩ, (huv hbΩ).resolve_left hbu⟩
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := (hA_comp.prod hB_comp).exists_isMinOn
    (hA_ne.prod hB_ne) continuous_dist.continuousOn
  have ha₀_ne_b₀ : a₀ ≠ b₀ := fun heq ↦
    Set.disjoint_left.mp hdisj ha₀.2 (heq ▸ hb₀.2)
  have hd_pos : 0 < dist a₀ b₀ := dist_pos.mpr ha₀_ne_b₀
  set r := dist a₀ b₀ / 4
  have hr_pos : 0 < r := by positivity
  have hsep : ∀ a ∈ A, ∀ b ∈ B, 3 * r < dist a b := fun a ha b hb ↦ by
    have hle : dist a₀ b₀ ≤ dist a b := isMinOn_iff.mp hmin (a, b) ⟨ha, hb⟩
    dsimp [r]; linarith
  let U_A : Set E := ⋃ a ∈ A, Metric.ball a r
  let U_B : Set E := ⋃ b ∈ B, Metric.ball b r
  have hopen_U : IsOpen (U_A ∪ U_B) :=
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).union
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hΩ_sub_U : omegaLimitSet x ⊆ U_A ∪ U_B := fun z hz ↦ by
    rcases huv hz with hzu | hzv
    · exact Or.inl (Set.mem_biUnion ⟨hz, hzu⟩ (Metric.mem_ball_self hr_pos))
    · exact Or.inr (Set.mem_biUnion ⟨hz, hzv⟩ (Metric.mem_ball_self hr_pos))
  have hev_U : ∀ᶠ k in Filter.atTop, x k ∈ U_A ∪ U_B := by
    by_contra hnot_ev
    have hfreq : ∃ᶠ k in Filter.atTop, x k ∉ U_A ∪ U_B := Filter.not_eventually.mp hnot_ev
    have hfreq_map : ∃ᶠ y in Filter.map x Filter.atTop, y ∈ K \ (U_A ∪ U_B) := by
      rw [Filter.frequently_map]
      exact hfreq.mono fun k hk ↦ ⟨hxK k, hk⟩
    obtain ⟨z, hzC, hz_cl⟩ := (hK.diff hopen_U).exists_clusterPt_of_frequently hfreq_map
    exact hzC.2 (hΩ_sub_U (mapClusterPt_def.mpr hz_cl))
  have hev_step : ∀ᶠ k in Filter.atTop, dist (x (k + 1)) (x k) < r :=
    hstep.eventually (Iio_mem_nhds hr_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_U.and hev_step)
  have hstay : ∀ {k : ℕ}, N ≤ k → x k ∈ U_A → x (k + 1) ∈ U_A := by
    intro k hk hxk
    rcases (hN (k + 1) (by omega)).1 with hA' | hB'
    · exact hA'
    · exfalso
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hxk
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hB'
      rw [Metric.mem_ball] at hxa hxb
      have htri : dist a b ≤ dist a (x k) + dist (x k) (x (k + 1)) + dist (x (k + 1)) b :=
        calc dist a b ≤ dist a (x k) + dist (x k) b := dist_triangle a (x k) b
          _ ≤ dist a (x k) + (dist (x k) (x (k + 1)) + dist (x (k + 1)) b) :=
              add_le_add le_rfl (dist_triangle (x k) (x (k + 1)) b)
          _ = dist a (x k) + dist (x k) (x (k + 1)) + dist (x (k + 1)) b := by ring
      rw [dist_comm a (x k), dist_comm (x k) (x (k + 1))] at htri
      linarith [hsep a ha b hb, (hN k hk).2]
  obtain ⟨a₁, ha₁⟩ := hA_ne
  obtain ⟨b₁, hb₁⟩ := hB_ne
  have hfreq_a₁ := (Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mp ha₁.1) r hr_pos
  obtain ⟨k₀, hk₀_ge, hk₀_ball⟩ := (Filter.frequently_atTop.mp hfreq_a₁) N
  have hk₀_UA : x k₀ ∈ U_A := Set.mem_biUnion ha₁ hk₀_ball
  have hall_UA : ∀ k ≥ k₀, x k ∈ U_A := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hk₀_UA
    | succ m hm ih => exact hstay (le_trans hk₀_ge hm) ih
  have hfreq_b₁ := (Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mp hb₁.1) r hr_pos
  obtain ⟨k₁, hk₁_ge, hk₁_ball⟩ := (Filter.frequently_atTop.mp hfreq_b₁) k₀
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hall_UA k₁ hk₁_ge)
  rw [Metric.mem_ball] at hxa hk₁_ball
  have htri : dist a b₁ ≤ dist a (x k₁) + dist (x k₁) b₁ := dist_triangle a (x k₁) b₁
  rw [dist_comm a (x k₁)] at htri
  linarith [hsep a ha b₁ hb₁]

/-- If $x : \mathbb{N} \to E$ lies in a compact set $K$, satisfies
$\mathrm{dist}(x_{k+1}, x_k) \to 0$, and every point of `omegaLimitSet x` is isolated in
`omegaLimitSet x`, then $x_k$ converges to a unique limit $y \in K$. -/
theorem exists_tendsto_of_isolated_omegaLimitSet {E : Type*} [MetricSpace E]
    {K : Set E} (hK : IsCompact K) {x : ℕ → E} (hxK : ∀ k, x k ∈ K)
    (hstep : Filter.Tendsto (fun k ↦ dist (x (k + 1)) (x k)) Filter.atTop (nhds 0))
    (hIso : ∀ y ∈ omegaLimitSet x, ∃ ε > 0, ∀ z ∈ omegaLimitSet x, dist z y < ε → z = y) :
    ∃ y ∈ K, Filter.Tendsto x Filter.atTop (nhds y) := by
  classical
  obtain ⟨hsub, hne, _⟩ := isCompact_and_nonempty_omegaLimitSet hK hxK
  obtain ⟨_, _, hpreconn⟩ := isPreconnected_omegaLimitSet_of_tendsto_dist_zero hK hxK hstep
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨ε₀, hε₀, hy₀_iso⟩ := hIso y₀ hy₀
  let u : Set E := Metric.ball y₀ ε₀
  let rFn : E → ℝ := fun z ↦ if hz : z ∈ omegaLimitSet x then (hIso z hz).choose else 1
  let v : Set E := ⋃ z ∈ {z ∈ omegaLimitSet x | z ≠ y₀}, Metric.ball z (rFn z)
  have hrFn_pos : ∀ z (hz : z ∈ omegaLimitSet x), 0 < rFn z := fun z hz ↦ by
    simp only [rFn, hz, ↓reduceDIte]; exact (hIso z hz).choose_spec.1
  have hrFn_iso : ∀ z (hz : z ∈ omegaLimitSet x) w, w ∈ omegaLimitSet x →
      dist w z < rFn z → w = z := fun z hz w hw hdist ↦ by
    simp only [rFn, hz, ↓reduceDIte] at hdist
    exact (hIso z hz).choose_spec.2 w hw hdist
  have hcov : omegaLimitSet x ⊆ u ∪ v := fun z hz ↦ by
    by_cases hzy : z = y₀
    · subst hzy; exact Or.inl (Metric.mem_ball_self hε₀)
    · refine Or.inr (Set.mem_biUnion (s := {z ∈ omegaLimitSet x | z ≠ y₀}) ⟨hz, hzy⟩ ?_)
      exact Metric.mem_ball_self (hrFn_pos z hz)
  have hdisj : omegaLimitSet x ∩ (u ∩ v) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hwΩ, hwu, hwv⟩ ↦ ?_
    have hwy₀ : w = y₀ := hy₀_iso w hwΩ (Metric.mem_ball.mp hwu)
    obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp hwv
    have hwz_eq : w = z := hrFn_iso z hz.1 w hwΩ (Metric.mem_ball.mp hwz)
    exact hz.2 (hwz_eq.symm.trans hwy₀)
  have hv_open : IsOpen v :=
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hor := isPreconnected_iff_subset_of_disjoint.mp hpreconn u v
    Metric.isOpen_ball hv_open hcov hdisj
  have hnot_v : ¬ omegaLimitSet x ⊆ v := fun hsub_v ↦ by
    obtain ⟨z, hz, hy₀z⟩ := Set.mem_iUnion₂.mp (hsub_v hy₀)
    exact hz.2 (hrFn_iso z hz.1 y₀ hy₀ (Metric.mem_ball.mp hy₀z)).symm
  have hsub_u : omegaLimitSet x ⊆ u := hor.resolve_right hnot_v
  have huniq : ∀ z ∈ K, ClusterPt z (Filter.map x Filter.atTop) → z = y₀ := fun z _ hz ↦
    have hzΩ : z ∈ omegaLimitSet x := mapClusterPt_def.mpr hz
    hy₀_iso z hzΩ (Metric.mem_ball.mp (hsub_u hzΩ))
  refine ⟨y₀, hsub hy₀, ?_⟩
  exact hK.le_nhds_of_unique_clusterPt (Filter.eventually_map.mpr (Filter.Eventually.of_forall hxK))
    huniq

namespace StochasticGame

variable {ι S : Type*} {A : ι → Type*} [Fintype S]

/-! ## Section 3: Lipschitz Continuity of Value/Advantage Functions and Continuity of NPG Step -/

private theorem abs_evalValueFn_le_of_abs_le [Fintype ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) {g : S → JointAction A → ℝ} {B : ℝ}
    (hg : ∀ s a, |g s a| ≤ B) (π : DecentralizedPolicy ι S A) (s : S) :
    |M.evalValueFn g π s| ≤ B / (1 - M.γ) := by
  have hzero : M.evalValueFn (fun _ _ ↦ 0) π s = 0 := by
    refine le_antisymm ?_ (M.evalValueFn_nonneg (fun _ _ ↦ le_rfl) π s)
    simpa only [zero_div] using M.evalValueFn_le (B := 0) (fun _ _ ↦ le_rfl) π s
  have hneg_eq : -M.evalValueFn g π s = M.evalValueFn (fun s' a ↦ 0 - g s' a) π s := by
    rw [M.evalValueFn_sub, hzero, zero_sub]
  rw [abs_le]
  refine ⟨?_, M.evalValueFn_le (fun s' a ↦ (abs_le.mp (hg s' a)).2) π s⟩
  linarith [hneg_eq,
    M.evalValueFn_le (g := fun s' a ↦ 0 - g s' a) (B := B)
      (fun s' a ↦ by linarith [(abs_le.mp (hg s' a)).1]) π s]

private theorem abs_evalQFn_le_of_abs_le [Fintype ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) {g : S → JointAction A → ℝ} {B : ℝ}
    (hg : ∀ s a, |g s a| ≤ B) (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    |M.evalQFn g π s a| ≤ B / (1 - M.γ) := by
  have hsum : |∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s'| ≤ B / (1 - M.γ) := by
    calc |∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s'|
        ≤ ∑ s' : S, |(M.P s a s').toReal * M.evalValueFn g π s'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, (M.P s a s').toReal * (B / (1 - M.γ)) := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (M.abs_evalValueFn_le_of_abs_le hg π s')
            ENNReal.toReal_nonneg
      _ = B / (1 - M.γ) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [evalQFn_apply]
  have htri : |g s a + M.γ * ∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s'| ≤
      |g s a| + M.γ * |∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos M.hγ_pos]
  have hid : B + M.γ * (B / (1 - M.γ)) = B / (1 - M.γ) := by
    have := M.one_sub_γ_ne_zero; field_simp; ring
  linarith [hg s a, mul_le_mul_of_nonneg_left hsum M.hγ_pos.le]

/-- Explicit Lipschitz bound on `evalValueFn` with respect to `‖policyToReal π₁ - policyToReal π₂‖`
for any bounded reward function $|g(s, \boldsymbol{a})| \le B$. -/
theorem abs_evalValueFn_sub_le_norm_policyToReal [Fintype ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) {g : S → JointAction A → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ s a, |g s a| ≤ B)
    (π₁ π₂ : DecentralizedPolicy ι S A) (s : S) :
    |M.evalValueFn g π₁ s - M.evalValueFn g π₂ s| ≤
      (B / (1 - M.γ) ^ 2) * (∑ i : ι, (Fintype.card (A i) : ℝ)) *
        ‖policyToReal π₁ - policyToReal π₂‖ := by
  classical
  set v₁ := M.evalValueFn g π₁
  set v₂ := M.evalValueFn g π₂
  set A_sum : ℝ := ∑ i : ι, (Fintype.card (A i) : ℝ)
  set D : ℝ := ‖policyToReal π₁ - policyToReal π₂‖
  have hγ_pos := M.one_sub_γ_pos
  have hA_nn : 0 ≤ A_sum := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hD_nn : 0 ≤ D := norm_nonneg _
  have hv₁_fix :
      ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₁ = v₁ := by
    dsimp only [v₁]; rw [M.evalValueFn_def g π₁]
    exact ProbabilityTheory.randPolicyBellmanOp_randPolicyValue M.P g M.hγ_pos.le M.hγ_lt_one _
  have hv₂_fix :
      ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₂) v₂ = v₂ := by
    dsimp only [v₂]; rw [M.evalValueFn_def g π₂]
    exact ProbabilityTheory.randPolicyBellmanOp_randPolicyValue M.P g M.hγ_pos.le M.hγ_lt_one _
  have hT_diff : ‖ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₂ -
      ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₂) v₂‖ ≤
      (B / (1 - M.γ)) * A_sum * D := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro s'
    rw [Pi.sub_apply, Real.norm_eq_abs, ProbabilityTheory.randPolicyBellmanOp_apply,
      ProbabilityTheory.randPolicyBellmanOp_apply, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    have hl1 : pmfL1Dist (jointPolicy π₁ s') (jointPolicy π₂ s') ≤ A_sum * D := by
      rw [jointPolicy_def, jointPolicy_def]
      refine (pmfL1Dist_pi_le_sum (fun i ↦ π₁ i s') (fun i ↦ π₂ i s')).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc pmfL1Dist (π₁ i s') (π₂ i s')
          = ∑ ai : A i, |(π₁ i s' ai).toReal - (π₂ i s' ai).toReal| := pmfL1Dist_def _ _
        _ ≤ ∑ _ai : A i, D :=
            Finset.sum_le_sum fun ai _ ↦ abs_policyToReal_sub_le_norm π₁ π₂ i s' ai
        _ = (Fintype.card (A i) : ℝ) * D := by simp
    calc |∑ a : JointAction A,
            ((jointPolicy π₁ s' a).toReal - (jointPolicy π₂ s' a).toReal) *
              ProbabilityTheory.bellmanActionVal M.P g M.γ v₂ s' a|
        ≤ ∑ a : JointAction A,
            |((jointPolicy π₁ s' a).toReal - (jointPolicy π₂ s' a).toReal) *
              ProbabilityTheory.bellmanActionVal M.P g M.γ v₂ s' a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : JointAction A,
            |(jointPolicy π₁ s' a).toReal - (jointPolicy π₂ s' a).toReal| * (B / (1 - M.γ)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul, ← M.evalQFn_def g π₂]
          exact mul_le_mul_of_nonneg_left (M.abs_evalQFn_le_of_abs_le hg π₂ s' a) (abs_nonneg _)
      _ = pmfL1Dist (jointPolicy π₁ s') (jointPolicy π₂ s') * (B / (1 - M.γ)) := by
          rw [← Finset.sum_mul, pmfL1Dist_def]
      _ ≤ (A_sum * D) * (B / (1 - M.γ)) :=
          mul_le_mul_of_nonneg_right hl1 (div_nonneg hB hγ_pos.le)
      _ = (B / (1 - M.γ)) * A_sum * D := by ring
  have hcontr : ‖ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₁ -
      ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₂‖ ≤
      M.γ * ‖v₁ - v₂‖ :=
    ProbabilityTheory.norm_randPolicyBellmanOp_sub_le M.P g M.hγ_pos.le (jointPolicy π₁) v₁ v₂
  have hnorm_sub : ‖v₁ - v₂‖ ≤
      ‖ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₁ -
        ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₂‖ +
      ‖ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₂ -
        ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₂) v₂‖ := by
    calc ‖v₁ - v₂‖
        = ‖ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₁ -
            ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₂) v₂‖ := by
          rw [hv₁_fix, hv₂_fix]
      _ = ‖(ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₁ -
              ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₂) +
            (ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₁) v₂ -
              ProbabilityTheory.randPolicyBellmanOp M.P g M.γ (jointPolicy π₂) v₂)‖ := by
          abel_nf
      _ ≤ _ := norm_add_le _ _
  have hmul : (1 - M.γ) * ‖v₁ - v₂‖ ≤ (B / (1 - M.γ)) * A_sum * D := by linarith
  have hnorm_le : ‖v₁ - v₂‖ ≤ (B / (1 - M.γ) ^ 2) * A_sum * D := by
    rw [← le_div_iff₀' hγ_pos] at hmul
    refine hmul.trans_eq ?_
    have := M.one_sub_γ_ne_zero; field_simp
  have hpt : |v₁ s - v₂ s| ≤ ‖v₁ - v₂‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v₁ - v₂) s
  exact hpt.trans hnorm_le

/-- Continuity of `evalValueFn` along any filter under convergence of `policyToReal`. -/
theorem continuous_evalValueFn_of_tendsto {α : Type*} [Fintype ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (g : S → JointAction A → ℝ) {l : Filter α}
    {π : α → DecentralizedPolicy ι S A} {π_inf : DecentralizedPolicy ι S A}
    (h : Filter.Tendsto (fun x ↦ policyToReal (π x)) l (nhds (policyToReal π_inf))) (s : S) :
    Filter.Tendsto (fun x ↦ M.evalValueFn g (π x) s) l (nhds (M.evalValueFn g π_inf s)) := by
  classical
  let B : ℝ := ∑ s' : S, ∑ a : JointAction A, |g s' a|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hg : ∀ s' a, |g s' a| ≤ B := fun s' a ↦
    (Finset.single_le_sum (f := fun a' : JointAction A ↦ |g s' a'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun t : S ↦ ∑ a' : JointAction A, |g t a'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s'))
  set L : ℝ := (B / (1 - M.γ) ^ 2) * ∑ i : ι, (Fintype.card (A i) : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by simpa using h.const_mul L)
  simpa only [Real.norm_eq_abs] using M.abs_evalValueFn_sub_le_norm_policyToReal hB hg (π x) π_inf s

/-- Continuity of `marginalAdvFn` along any filter under convergence of `policyToReal`. -/
theorem tendsto_marginalAdvFn_of_tendsto_policyToReal {α : Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] (M : StochasticGame ι S A) (i : ι) {l : Filter α}
    {π : α → DecentralizedPolicy ι S A} {π_inf : DecentralizedPolicy ι S A}
    (h : Filter.Tendsto (fun x ↦ policyToReal (π x)) l (nhds (policyToReal π_inf)))
    (s : S) (ai : A i) :
    Filter.Tendsto (fun x ↦ M.marginalAdvFn i (π x) s ai) l
      (nhds (M.marginalAdvFn i π_inf s ai)) := by
  have hcoord : ∀ (j : ι) (s' : S) (aj : A j),
      Filter.Tendsto (fun x ↦ (π x j s' aj).toReal) l (nhds (π_inf j s' aj).toReal) :=
    fun j s' aj ↦ by
      have ht1 := ((continuous_apply j).tendsto (policyToReal π_inf)).comp h
      have ht2 := ((continuous_apply s').tendsto (policyToReal π_inf j)).comp ht1
      have ht3 := ((continuous_apply aj).tendsto (policyToReal π_inf j s')).comp ht2
      simpa only [Function.comp_def, policyToReal_apply] using ht3
  have hval : ∀ s' : S,
      Filter.Tendsto (fun x ↦ M.evalValueFn (M.r i) (π x) s') l
        (nhds (M.evalValueFn (M.r i) π_inf s')) :=
    fun s' ↦ M.continuous_evalValueFn_of_tendsto (M.r i) h s'
  have hadv : ∀ a : JointAction A,
      Filter.Tendsto (fun x ↦ M.evalAdvFn (M.r i) (π x) s a) l
        (nhds (M.evalAdvFn (M.r i) π_inf s a)) := fun a ↦ by
    simp only [evalAdvFn_apply, evalQFn_apply]
    exact (tendsto_const_nhds.add ((tendsto_finsetSum Finset.univ fun s' _ ↦
      tendsto_const_nhds.mul (hval s')).const_mul M.γ)).sub (hval s)
  have hother : ∀ a_neg : OtherAction A i,
      Filter.Tendsto (fun x ↦ (otherPMF (fun j ↦ π x j s) i a_neg).toReal) l
        (nhds (otherPMF (fun j ↦ π_inf j s) i a_neg).toReal) := fun a_neg ↦ by
    simp_rw [otherPMF_apply, ENNReal.toReal_prod]
    exact tendsto_finsetProd Finset.univ fun j _ ↦ hcoord j.1 s (a_neg j)
  simp_rw [marginalAdvFn_def, evalMarginalAdvFn_def]
  exact tendsto_finsetSum Finset.univ fun a_neg _ ↦
    (hother a_neg).mul (hadv (insertAction ai a_neg))

/-- Continuity of `mpgNpgStep` in `policyToReal` coordinates along any filter. -/
theorem tendsto_mpgNpgStep_of_tendsto_policyToReal {α : Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] (M : StochasticGame ι S A) (η : ℝ) {l : Filter α}
    {π : α → DecentralizedPolicy ι S A} {π_inf : DecentralizedPolicy ι S A}
    (h : Filter.Tendsto (fun x ↦ policyToReal (π x)) l (nhds (policyToReal π_inf))) :
    Filter.Tendsto (fun x ↦ policyToReal (M.mpgNpgStep η (π x))) l
      (nhds (policyToReal (M.mpgNpgStep η π_inf))) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun s ↦ tendsto_pi_nhds.mpr fun ai ↦ ?_
  have hcoord : ∀ a : A i,
      Filter.Tendsto (fun x ↦ (π x i s a).toReal) l (nhds (π_inf i s a).toReal) := fun a ↦ by
    have ht1 := ((continuous_apply i).tendsto (policyToReal π_inf)).comp h
    have ht2 := ((continuous_apply s).tendsto (policyToReal π_inf i)).comp ht1
    have ht3 := ((continuous_apply a).tendsto (policyToReal π_inf i s)).comp ht2
    simpa only [Function.comp_def, policyToReal_apply] using ht3
  have hnum : ∀ a : A i,
      Filter.Tendsto
        (fun x ↦ (π x i s a).toReal * Real.exp ((η / (1 - M.γ)) * M.marginalAdvFn i (π x) s a)) l
        (nhds ((π_inf i s a).toReal * Real.exp ((η / (1 - M.γ)) * M.marginalAdvFn i π_inf s a))) :=
    fun a ↦ (hcoord a).mul (Real.continuous_exp.tendsto _ |>.comp
      (tendsto_const_nhds.mul (M.tendsto_marginalAdvFn_of_tendsto_policyToReal i h s a)))
  have hden : Filter.Tendsto
      (fun x ↦ expTiltNorm (π x i s) (M.marginalAdvFn i (π x) s) (η / (1 - M.γ))) l
      (nhds (expTiltNorm (π_inf i s) (M.marginalAdvFn i π_inf s) (η / (1 - M.γ)))) := by
    simp_rw [expTiltNorm_def]
    exact tendsto_finsetSum Finset.univ fun a _ ↦ hnum a
  simp_rw [policyToReal_apply, mpgNpgStep_apply, toReal_expTiltPMF_apply, expTiltWeight_def]
  exact (hnum ai).div hden (expTiltNorm_pos _ _ _).ne'

/-! ## Section 4: Unconditional Asymptotic Nash Convergence of Independent NPG -/

private theorem IsNashPolicy.marginalAdvFn_nonpos [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {M : StochasticGame ι S A} {π : DecentralizedPolicy ι S A}
    (hExplor : M.HasExploration) (hNash : M.IsNashPolicy π) (i : ι) (s₀ : S) (a₀ : A i) :
    M.marginalAdvFn i π s₀ a₀ ≤ 0 := by
  classical
  rw [hasExploration_def] at hExplor
  let π'_i : S → PMF (A i) := fun s ↦ if s = s₀ then PMF.pure a₀ else π i s
  have hdiff_le : M.expectedValueFn i (Function.update π i π'_i) - M.expectedValueFn i π ≤ 0 :=
    sub_nonpos.mpr (isNashPolicy_iff.mp hNash i π'_i)
  have hpdl := M.expectedEvalValueFn_update_sub_eq (M.r i) M.ρ i π π'_i
  rw [← expectedValueFn_def, ← expectedValueFn_def] at hpdl
  have hsum_eq : ∑ s : S, M.stateVisitationFrom M.ρ (Function.update π i π'_i) s *
        ∑ ai : A i, ((π'_i s ai).toReal - (π i s ai).toReal) *
          M.evalMarginalAdvFn (M.r i) i π s ai =
      M.stateVisitationFrom M.ρ (Function.update π i π'_i) s₀ *
        M.marginalAdvFn i π s₀ a₀ := by
    rw [Finset.sum_eq_single s₀]
    · congr 1
      simp only [π'_i, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ← marginalAdvFn_def,
        M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero]
      simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    · intro s _ hs; simp [π'_i, hs]
    · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
  rw [hpdl, hsum_eq] at hdiff_le
  have hpos : 0 < 1 / (1 - M.γ) * M.stateVisitationFrom M.ρ (Function.update π i π'_i) s₀ :=
    mul_pos (div_pos zero_lt_one M.one_sub_γ_pos)
      (hExplor.stateVisitationFrom_pos (Function.update π i π'_i) s₀)
  by_contra hgt
  push Not at hgt
  linarith [mul_pos hpos hgt]

/-- Unconditional asymptotic convergence of `mpgNpgTrajectory` to a Nash equilibrium policy in a
Markov potential game under uniform exploration, isolated stationary policies, interior
initialization, and learning rate $0 < \eta \le (1 - \gamma)^2 / (2 \sqrt{n} \phi_{\max})$. -/
theorem exists_nash_tendsto_mpgNpgTrajectory [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hMPG : M.IsMarkovPotentialGame φ)
    (hφ_nonneg : ∀ s a, 0 ≤ φ s a) (hφ_le : ∀ s a, φ s a ≤ φ_max)
    (hφ_max : 0 < φ_max) (hExplor : M.HasExploration)
    (hIso : M.HasIsolatedStationaryPolicies)
    {π₀ : DecentralizedPolicy ι S A} (hπ₀ : IsInteriorPolicy π₀) {η : ℝ}
    (hη_pos : 0 < η)
    (hη_le : η ≤ (1 - M.γ) ^ 2 / (2 * Real.sqrt (Fintype.card ι : ℝ) * φ_max)) :
    ∃ π_inf : DecentralizedPolicy ι S A,
      M.IsNashPolicy π_inf ∧
        Filter.Tendsto (fun k : ℕ ↦ policyToReal (M.mpgNpgTrajectory π₀ η k))
          Filter.atTop (nhds (policyToReal π_inf)) := by
  set π_seq : ℕ → DecentralizedPolicy ι S A := M.mpgNpgTrajectory π₀ η
  set x : ℕ → ∀ i : ι, S → A i → ℝ := fun k ↦ policyToReal (π_seq k)
  set sqn : ℝ := Real.sqrt (Fintype.card ι : ℝ)
  have hγ_pos := M.one_sub_γ_pos
  have hγ_ne := M.one_sub_γ_ne_zero
  have hsqn_pos : 0 < sqn := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hm_pos : 0 < M.mismatchCoeff := M.mismatchCoeff_pos hExplor
  -- Step 1: Potential ascent, convergence of expected potential, and vanishing advantage inner
  -- products along the trajectory.
  have hη_prod_le : sqn * φ_max * η ≤ (1 - M.γ) ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hη_le (mul_nonneg hsqn_pos.le hφ_max.le)
    have hrhs : sqn * φ_max * ((1 - M.γ) ^ 2 / (2 * sqn * φ_max)) = (1 - M.γ) ^ 2 / 2 := by
      field_simp [hsqn_pos.ne', hφ_max.ne']
    linarith
  have hpref_ge : 1 / (2 * (1 - M.γ)) ≤
      1 / (1 - M.γ) - sqn * φ_max * η / (1 - M.γ) ^ 3 := by
    have hdiv : sqn * φ_max * η / (1 - M.γ) ^ 3 ≤ ((1 - M.γ) ^ 2 / 2) / (1 - M.γ) ^ 3 :=
      div_le_div_of_nonneg_right hη_prod_le (pow_nonneg hγ_pos.le 3)
    have hid : 1 / (1 - M.γ) - ((1 - M.γ) ^ 2 / 2) / (1 - M.γ) ^ 3 = 1 / (2 * (1 - M.γ)) := by
      field_simp [hγ_ne]; ring
    linarith
  let imp : ℕ → ι → S → ℝ := fun k i s ↦
    ∑ ai : A i, (π_seq (k + 1) i s ai).toReal * M.marginalAdvFn i (π_seq k) s ai
  have himp_nn : ∀ k i s, 0 ≤ imp k i s := fun k i s ↦ by
    dsimp only [imp, π_seq]; rw [mpgNpgTrajectory_succ]
    exact M.sum_mpgNpgStep_mul_marginalAdvFn_nonneg (π_seq k) hη_pos.le i s
  have hpot_step : ∀ k : ℕ, ∀ (i : ι) (s : S),
      imp k i s ≤
        (2 * (1 - M.γ) * M.mismatchCoeff) *
          (M.expectedPotential φ (π_seq (k + 1)) - M.expectedPotential φ (π_seq k)) := by
    intro k i s
    have hasc := M.expectedPotential_mpgNpgStep_sub_ge hMPG hφ_nonneg hφ_le (π_seq k) hη_pos.le
    have hasc_imp : (1 / (1 - M.γ) - sqn * φ_max * η / (1 - M.γ) ^ 3) *
        (∑ s' : S, M.stateVisitation (π_seq (k + 1)) s' * ∑ j : ι, imp k j s') ≤
        M.expectedPotential φ (π_seq (k + 1)) - M.expectedPotential φ (π_seq k) := by
      simpa only [π_seq, mpgNpgTrajectory_succ, imp] using hasc
    have hsum_nn : 0 ≤ ∑ s' : S, M.stateVisitation (π_seq (k + 1)) s' * ∑ j : ι, imp k j s' :=
      Finset.sum_nonneg fun s' _ ↦ mul_nonneg (M.stateVisitation_nonneg _ s')
        (Finset.sum_nonneg fun j _ ↦ himp_nn k j s')
    have hasc' : (1 / (2 * (1 - M.γ))) *
        (∑ s' : S, M.stateVisitation (π_seq (k + 1)) s' * ∑ j : ι, imp k j s') ≤
        M.expectedPotential φ (π_seq (k + 1)) - M.expectedPotential φ (π_seq k) :=
      (mul_le_mul_of_nonneg_right hpref_ge hsum_nn).trans hasc_imp
    have hvis_ge : (1 / M.mismatchCoeff) * imp k i s ≤
        ∑ s' : S, M.stateVisitation (π_seq (k + 1)) s' * ∑ j : ι, imp k j s' := by
      have hsingle_i : imp k i s ≤ ∑ j : ι, imp k j s :=
        Finset.single_le_sum (fun j _ ↦ himp_nn k j s) (Finset.mem_univ i)
      have hsingle_s : M.stateVisitation (π_seq (k + 1)) s * ∑ j : ι, imp k j s ≤
          ∑ s' : S, M.stateVisitation (π_seq (k + 1)) s' * ∑ j : ι, imp k j s' :=
        Finset.single_le_sum (fun s' _ ↦ mul_nonneg (M.stateVisitation_nonneg _ s')
          (Finset.sum_nonneg fun j _ ↦ himp_nn k j s')) (Finset.mem_univ s)
      have hd_lb : 1 / M.mismatchCoeff ≤ M.stateVisitation (π_seq (k + 1)) s :=
        (div_le_iff₀' hm_pos).mpr
          (M.one_le_mismatchCoeff_mul_stateVisitation hExplor (π_seq (k + 1)) s)
      exact (mul_le_mul hd_lb hsingle_i (himp_nn k i s)
        (M.stateVisitation_nonneg _ s)).trans hsingle_s
    have hcomb : (1 / (2 * (1 - M.γ) * M.mismatchCoeff)) * imp k i s ≤
        M.expectedPotential φ (π_seq (k + 1)) - M.expectedPotential φ (π_seq k) := by
      have hmul := mul_le_mul_of_nonneg_left hvis_ge (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 - M.γ)))
      have hid : (1 / (2 * (1 - M.γ))) * ((1 / M.mismatchCoeff) * imp k i s) =
          (1 / (2 * (1 - M.γ) * M.mismatchCoeff)) * imp k i s := by
        field_simp [hγ_ne, hm_pos.ne']
      exact (hid ▸ hmul).trans hasc'
    have hmul2 := mul_le_mul_of_nonneg_left hcomb
      (by positivity : 0 ≤ 2 * (1 - M.γ) * M.mismatchCoeff)
    have hcancel : (2 * (1 - M.γ) * M.mismatchCoeff) *
        ((1 / (2 * (1 - M.γ) * M.mismatchCoeff)) * imp k i s) = imp k i s := by
      field_simp [hγ_ne, hm_pos.ne']
    rwa [hcancel] at hmul2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hpot_mono : Monotone (fun k ↦ M.expectedPotential φ (π_seq k)) :=
    monotone_nat_of_le_succ fun k ↦ by
      have h0 : 0 ≤ (2 * (1 - M.γ) * M.mismatchCoeff) *
          (M.expectedPotential φ (π_seq (k + 1)) - M.expectedPotential φ (π_seq k)) :=
        (himp_nn k i₀ s₀).trans (hpot_step k i₀ s₀)
      have hpos_c : 0 < 2 * (1 - M.γ) * M.mismatchCoeff := by positivity
      nlinarith
  have hpot_bdd : BddAbove (Set.range fun k ↦ M.expectedPotential φ (π_seq k)) :=
    ⟨φ_max / (1 - M.γ), by rintro _ ⟨k, rfl⟩; exact M.expectedPotential_le hφ_le (π_seq k)⟩
  have hpot_tend : Filter.Tendsto (fun k ↦ M.expectedPotential φ (π_seq k)) Filter.atTop
      (nhds (⨆ k, M.expectedPotential φ (π_seq k))) :=
    tendsto_atTop_ciSup hpot_mono hpot_bdd
  have hpot_diff_zero : Filter.Tendsto
      (fun k ↦ M.expectedPotential φ (π_seq (k + 1)) - M.expectedPotential φ (π_seq k))
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hpot_tend).sub hpot_tend
  have himp_zero : ∀ i s, Filter.Tendsto (fun k ↦ imp k i s) Filter.atTop (nhds 0) :=
    fun i s ↦ squeeze_zero (fun k ↦ himp_nn k i s) (fun k ↦ hpot_step k i s)
      (by simpa using hpot_diff_zero.const_mul (2 * (1 - M.γ) * M.mismatchCoeff))
  -- Step 2: Consecutive policy iterates satisfy dist(x_{k+1}, x_k) → 0.
  have hstep_dist : Filter.Tendsto (fun k ↦ dist (x (k + 1)) (x k)) Filter.atTop (nhds 0) := by
    have hcoord_diff : Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun s ↦
        tendsto_pi_nhds.mpr fun ai ↦ ?_
      rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ k : ℕ, ‖(x (k + 1) - x k) i s ai - 0‖ ≤
          Real.sqrt ((η / (1 - M.γ)) * imp k i s) := fun k ↦ by
        simp only [sub_zero, Pi.sub_apply, x, policyToReal_apply, Real.norm_eq_abs]
        have h1 : |(π_seq (k + 1) i s ai).toReal - (π_seq k i s ai).toReal| ≤
            pmfL1Dist (π_seq (k + 1) i s) (π_seq k i s) := by
          rw [pmfL1Dist_def]
          exact Finset.single_le_sum
            (f := fun a : A i ↦ |(π_seq (k + 1) i s a).toReal - (π_seq k i s a).toReal|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ai)
        have h2 : pmfL1Dist (π_seq (k + 1) i s) (π_seq k i s) ^ 2 ≤
            (η / (1 - M.γ)) * imp k i s := by
          have hp := pmfL1Dist_expTiltPMF_sq_le (π_seq k i s)
            (M.marginalAdvFn i (π_seq k) s) (η / (1 - M.γ))
          simpa only [π_seq, mpgNpgTrajectory_succ, mpgNpgStep_apply, sub_mul,
            Finset.sum_sub_distrib, M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero, imp] using hp
        exact h1.trans (Real.le_sqrt_of_sq_le h2)
      have hsqrt_zero : Filter.Tendsto (fun k ↦ Real.sqrt ((η / (1 - M.γ)) * imp k i s))
          Filter.atTop (nhds 0) := by
        have hmul_zero : Filter.Tendsto (fun k ↦ (η / (1 - M.γ)) * imp k i s)
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using (himp_zero i s).const_mul (η / (1 - M.γ))
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp hmul_zero
        simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsqrt_zero
    have hnorm_zero : Filter.Tendsto (fun k ↦ ‖x (k + 1) - x k‖) Filter.atTop (nhds 0) := by
      have hcomp := (continuous_norm.tendsto (0 : ∀ i : ι, S → A i → ℝ)).comp hcoord_diff
      simpa only [Function.comp_def, norm_zero] using hcomp
    simpa only [dist_eq_norm] using hnorm_zero
  -- Step 3: Every ω-limit point corresponds to a stationary policy, hence is isolated in Ω,
  -- so the whole trajectory converges to a stationary policy π_inf.
  let K_simp : Set (∀ i : ι, S → A i → ℝ) := Set.range (@policyToReal ι S A)
  have hxK : ∀ k : ℕ, x k ∈ K_simp := fun k ↦ ⟨π_seq k, rfl⟩
  have hK_comp : IsCompact K_simp := isCompact_range_policyToReal
  have hΩ_sub : omegaLimitSet x ⊆ K_simp :=
    (isCompact_and_nonempty_omegaLimitSet hK_comp hxK).1
  have hΩ_stat : ∀ y ∈ omegaLimitSet x,
      ∃ π_star : DecentralizedPolicy ι S A,
        policyToReal π_star = y ∧ M.IsStationaryPolicy π_star := by
    intro y hy
    obtain ⟨π_star, rfl⟩ := hΩ_sub hy
    obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hy.tendsto_subseq
    have hstep_sub : Filter.Tendsto (fun m ↦ dist (x (ψ m + 1)) (x (ψ m)))
        Filter.atTop (nhds 0) := hstep_dist.comp hψ_mono.tendsto_atTop
    have hnext_tend1 : Filter.Tendsto (fun m ↦ x (ψ m + 1)) Filter.atTop
        (nhds (policyToReal π_star)) := by
      rw [tendsto_iff_dist_tendsto_zero] at hψ_tend ⊢
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun m ↦ dist_triangle (x (ψ m + 1)) (x (ψ m)) (policyToReal π_star)) ?_
      simpa using hstep_sub.add hψ_tend
    have hnext_tend2 : Filter.Tendsto (fun m ↦ x (ψ m + 1)) Filter.atTop
        (nhds (policyToReal (M.mpgNpgStep η π_star))) := by
      simpa only [x, π_seq, mpgNpgTrajectory_succ] using
        M.tendsto_mpgNpgStep_of_tendsto_policyToReal η hψ_tend
    have heq_real : policyToReal (M.mpgNpgStep η π_star) = policyToReal π_star :=
      tendsto_nhds_unique hnext_tend2 hnext_tend1
    exact ⟨π_star, rfl, (M.isStationaryPolicy_iff_mpgNpgStep_eq_self π_star hη_pos.ne').mpr
      (policyToReal_injective heq_real)⟩
  have hΩ_iso : ∀ y ∈ omegaLimitSet x,
      ∃ ε > 0, ∀ z ∈ omegaLimitSet x, dist z y < ε → z = y := by
    intro y hy
    obtain ⟨π_y, rfl, hstat_y⟩ := hΩ_stat y hy
    obtain ⟨ε, hε, hiso_y⟩ := hasIsolatedStationaryPolicies_iff.mp hIso π_y hstat_y
    refine ⟨ε, hε, fun z hz hdist ↦ ?_⟩
    obtain ⟨π_z, rfl, hstat_z⟩ := hΩ_stat z hz
    congr 1
    refine hiso_y π_z hstat_z fun i s a ↦ ?_
    refine (abs_policyToReal_sub_le_norm π_z π_y i s a).trans_lt ?_
    rwa [← dist_eq_norm]
  obtain ⟨y_inf, hy_inf_K, hTendsto⟩ :=
    exists_tendsto_of_isolated_omegaLimitSet hK_comp hxK hstep_dist hΩ_iso
  obtain ⟨π_inf, rfl⟩ := hy_inf_K
  have hStat_inf : M.IsStationaryPolicy π_inf := by
    have hnext1 : Filter.Tendsto (fun k ↦ x (k + 1)) Filter.atTop (nhds (policyToReal π_inf)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hTendsto
    have hnext2 : Filter.Tendsto (fun k ↦ x (k + 1)) Filter.atTop
        (nhds (policyToReal (M.mpgNpgStep η π_inf))) := by
      simpa only [x, π_seq, mpgNpgTrajectory_succ] using
        M.tendsto_mpgNpgStep_of_tendsto_policyToReal η hTendsto
    exact (M.isStationaryPolicy_iff_mpgNpgStep_eq_self π_inf hη_pos.ne').mpr
      (policyToReal_injective (tendsto_nhds_unique hnext2 hnext1))
  -- Step 4: Nash optimality of π_inf via exponential amplification of any positive advantage.
  refine ⟨π_inf, ?_, hTendsto⟩
  by_contra hNotNash
  have hneGap_pos : 0 < M.neGap π_inf := lt_of_le_of_ne (M.neGap_nonneg π_inf)
    (Ne.symm (mt (M.isNashPolicy_iff_neGap_eq_zero π_inf).mpr hNotNash))
  have hex_pos_adv : ∃ (i : ι) (s : S) (a_star : A i), 0 < M.marginalAdvFn i π_inf s a_star := by
    by_contra! hall_le
    have hle := M.neGap_le_sum_max_marginalAdvFn π_inf
    have hsum_np : ∑ i : ι, ∑ s : S,
        M.stateVisitation (Function.update π_inf i (M.bestResponsePolicy i π_inf)) s *
          Finset.univ.sup' Finset.univ_nonempty (M.marginalAdvFn i π_inf s) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun s _ ↦
        mul_nonpos_of_nonneg_of_nonpos (M.stateVisitation_nonneg _ s)
          ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun a _ ↦ hall_le i s a)
    have hrhs_np : 1 / (1 - M.γ) * ∑ i : ι, ∑ s : S,
        M.stateVisitation (Function.update π_inf i (M.bestResponsePolicy i π_inf)) s *
          Finset.univ.sup' Finset.univ_nonempty (M.marginalAdvFn i π_inf s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hγ_pos.le) hsum_np
    linarith
  obtain ⟨i, s, a_star, ha_star_pos⟩ := hex_pos_adv
  set ε : ℝ := M.marginalAdvFn i π_inf s a_star / 2
  have hε_pos : 0 < ε := half_pos ha_star_pos
  set α : ℝ := η / (1 - M.γ)
  have hα_pos : 0 < α := div_pos hη_pos hγ_pos
  have hev_adv : ∀ᶠ k in Filter.atTop, ε ≤ M.marginalAdvFn i (π_seq k) s a_star := by
    have ht := M.tendsto_marginalAdvFn_of_tendsto_policyToReal i hTendsto s a_star
    exact (ht.eventually (Ioi_mem_nhds (half_lt_self ha_star_pos))).mono fun _ hk ↦ hk.le
  have hZ_lim : Filter.Tendsto
      (fun k ↦ expTiltNorm (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α)
      Filter.atTop (nhds 1) := by
    have hterm_lim : ∀ a : A i,
        (π_inf i s a).toReal * Real.exp (α * M.marginalAdvFn i π_inf s a) =
          (π_inf i s a).toReal := fun a ↦ by
      rcases mul_eq_zero.mp (isStationaryPolicy_iff.mp hStat_inf i s a) with hpa | hqa
      · simp [hpa]
      · simp [hqa]
    have hsum1 : ∑ a : A i,
        (π_inf i s a).toReal * Real.exp (α * M.marginalAdvFn i π_inf s a) = 1 := by
      simp_rw [hterm_lim]; exact PMF.sum_toReal_eq_one (π_inf i s)
    rw [← hsum1]
    simp_rw [expTiltNorm_def]
    refine tendsto_finsetSum Finset.univ fun a _ ↦ ?_
    have hp_a : Filter.Tendsto (fun k ↦ (π_seq k i s a).toReal) Filter.atTop
        (nhds (π_inf i s a).toReal) := by
      have ht1 := ((continuous_apply i).tendsto (policyToReal π_inf)).comp hTendsto
      have ht2 := ((continuous_apply s).tendsto (policyToReal π_inf i)).comp ht1
      have ht3 := ((continuous_apply a).tendsto (policyToReal π_inf i s)).comp ht2
      simpa only [Function.comp_def, x, policyToReal_apply] using ht3
    exact hp_a.mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul (M.tendsto_marginalAdvFn_of_tendsto_policyToReal i hTendsto s a)))
  set r : ℝ := Real.exp (α * (ε / 2))
  have hr_gt_one : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  have hev_Z : ∀ᶠ k in Filter.atTop,
      expTiltNorm (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α ≤ r :=
    (hZ_lim.eventually (Iio_mem_nhds hr_gt_one)).mono fun _ hk ↦ hk.le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_adv.and hev_Z)
  have hratio_step : ∀ k ≥ N,
      (π_seq k i s a_star).toReal * r ≤ (π_seq (k + 1) i s a_star).toReal := by
    intro k hk
    obtain ⟨hadv_k, hZ_k⟩ := hN k hk
    have hZ_pos := expTiltNorm_pos (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α
    have hexp_ge : r * r ≤ Real.exp (α * M.marginalAdvFn i (π_seq k) s a_star) := by
      have hrr : r * r = Real.exp (α * ε) := by
        dsimp [r]; rw [← Real.exp_add]; congr 1; ring
      rw [hrr]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hadv_k hα_pos.le)
    have hstep_eq : (π_seq (k + 1) i s a_star).toReal =
        (π_seq k i s a_star).toReal *
          Real.exp (α * M.marginalAdvFn i (π_seq k) s a_star) /
          expTiltNorm (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α := by
      dsimp only [π_seq, α]
      rw [mpgNpgTrajectory_succ, mpgNpgStep_apply, toReal_expTiltPMF_apply, expTiltWeight_def]
    rw [hstep_eq, le_div_iff₀ hZ_pos]
    have h1 : (π_seq k i s a_star).toReal * r *
        expTiltNorm (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α ≤
        (π_seq k i s a_star).toReal * r * r :=
      mul_le_mul_of_nonneg_left hZ_k (mul_nonneg ENNReal.toReal_nonneg (by positivity))
    have h2 : (π_seq k i s a_star).toReal * (r * r) ≤
        (π_seq k i s a_star).toReal * Real.exp (α * M.marginalAdvFn i (π_seq k) s a_star) :=
      mul_le_mul_of_nonneg_left hexp_ge ENNReal.toReal_nonneg
    linarith
  have hpow_ge : ∀ m : ℕ,
      (π_seq N i s a_star).toReal * r ^ m ≤ (π_seq (N + m) i s a_star).toReal := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (π_seq N i s a_star).toReal * r ^ (m + 1)
          = ((π_seq N i s a_star).toReal * r ^ m) * r := by rw [pow_succ, mul_assoc]
        _ ≤ (π_seq (N + m) i s a_star).toReal * r :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ (π_seq (N + (m + 1)) i s a_star).toReal := by
            simpa only [Nat.add_assoc] using hratio_step (N + m) (Nat.le_add_right N m)
  have hpN_pos : 0 < (π_seq N i s a_star).toReal :=
    isInteriorPolicy_iff.mp (M.isInteriorPolicy_mpgNpgTrajectory hπ₀ η N) i s a_star
  have hgrow : Filter.Tendsto (fun m : ℕ ↦ (π_seq N i s a_star).toReal * r ^ m)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hpN_pos (tendsto_pow_atTop_atTop_of_one_lt hr_gt_one)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hgrow.eventually_gt_atTop 1)
  have hgt1 : 1 < (π_seq (N + m) i s a_star).toReal := (hm m le_rfl).trans_le (hpow_ge m)
  have hle1 : (π_seq (N + m) i s a_star).toReal ≤ 1 :=
    (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a_star)).trans_eq
      (PMF.sum_toReal_eq_one (π_seq (N + m) i s))
  linarith

/-! ## Section 5: Asymptotic Behavior of $c^k$ ($c^k \to 1$ and $c > 0$) -/

/-- Under uniform exploration, interior initialization, convergence of the NPG trajectory to a
Nash equilibrium $\pi^\infty$, and `HasAsymptoticSuboptGap`, the optimal-action probability mass
satisfies $c^k \to 1$ and $c = \inf_{k \ge 0} c^k > 0$. -/
theorem tendsto_mpgBestActionMass_one_and_mpgInfBestActionMass_pos [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Nonempty S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {M : StochasticGame ι S A} (hExplor : M.HasExploration)
    {π₀ π_inf : DecentralizedPolicy ι S A} (hπ₀ : IsInteriorPolicy π₀)
    (hNash : M.IsNashPolicy π_inf) {η δ_star : ℝ}
    (hTendsto : Filter.Tendsto (fun k : ℕ ↦ policyToReal (M.mpgNpgTrajectory π₀ η k))
      Filter.atTop (nhds (policyToReal π_inf)))
    (hLim : M.HasAsymptoticSuboptGap π₀ η δ_star) :
    Filter.Tendsto (fun k : ℕ ↦ M.mpgBestActionMass (M.mpgNpgTrajectory π₀ η k))
        Filter.atTop (nhds 1) ∧
      0 < M.mpgInfBestActionMass π₀ η := by
  set π_seq : ℕ → DecentralizedPolicy ι S A := M.mpgNpgTrajectory π₀ η
  have hδ_pos : 0 < δ_star := (hasAsymptoticSuboptGap_iff.mp hLim).1
  obtain ⟨K', hK'⟩ := hLim.exists_threshold_ge_half
  have hStat_inf : M.IsStationaryPolicy π_inf := hNash.isStationaryPolicy hExplor
  have hloc_tend : ∀ (i : ι) (s : S),
      Filter.Tendsto
        (fun k ↦ bestActionMass (π_seq k i s) (M.marginalAdvFn i (π_seq k) s))
        Filter.atTop (nhds 1) := by
    intro i s
    set q_inf := M.marginalAdvFn i π_inf s
    set B := argmaxActions q_inf
    have hq_nonpos : ∀ a : A i, q_inf a ≤ 0 := fun a ↦ hNash.marginalAdvFn_nonpos hExplor i s a
    have hmax_zero : maxActionVal q_inf = 0 := by
      refine le_antisymm (maxActionVal_le_iff.mpr hq_nonpos) ?_
      have h := sum_pmf_mul_le_maxActionVal (π_inf i s) q_inf
      rwa [M.sum_policy_mul_marginalAdvFn_eq_zero] at h
    have hsum_B : ∑ a ∈ B, (π_inf i s a).toReal = 1 := by
      rw [← PMF.sum_toReal_eq_one (π_inf i s)]
      refine Finset.sum_subset (Finset.subset_univ B) fun a _ ha ↦ ?_
      have hne : q_inf a ≠ 0 := by
        intro h0
        exact ha (mem_argmaxActions_iff.mpr (h0.trans hmax_zero.symm))
      exact (mul_eq_zero.mp (isStationaryPolicy_iff.mp hStat_inf i s a)).resolve_right hne
    have hev_adv : ∀ᶠ k in Filter.atTop,
        ∀ a : A i, |M.marginalAdvFn i (π_seq k) s a - q_inf a| < δ_star / 4 := by
      rw [Filter.eventually_all]
      intro a
      have ht := M.tendsto_marginalAdvFn_of_tendsto_policyToReal i hTendsto s a
      rw [Metric.tendsto_nhds] at ht
      exact ht (δ_star / 4) (by positivity)
    have hev_sub : ∀ᶠ k in Filter.atTop,
        B ⊆ argmaxActions (M.marginalAdvFn i (π_seq k) s) := by
      filter_upwards [Filter.eventually_ge_atTop K', hev_adv] with k hk hclose b hb
      set q_k := M.marginalAdvFn i (π_seq k) s
      have hgap_ge : δ_star / 2 ≤ actionSuboptGap q_k :=
        (hK' k hk).trans (M.mpgSuboptGap_le_actionSuboptGap (π_seq k) i s)
      obtain ⟨a_max, ha_max⟩ := exists_eq_maxActionVal q_k
      have hmax_lt : maxActionVal q_k < δ_star / 4 := by
        have h1 := (abs_lt.mp (hclose a_max)).2
        have h2 := hq_nonpos a_max
        linarith
      have hqb_zero : q_inf b = 0 := (mem_argmaxActions_iff.mp hb).trans hmax_zero
      have hqb_gt : -δ_star / 4 < q_k b := by
        have h1 := (abs_lt.mp (hclose b)).1
        linarith
      by_contra hb_not
      have hle := actionSuboptGap_le_sub_of_notMem hb_not
      linarith
    have hlb : ∀ᶠ k in Filter.atTop,
        ∑ a ∈ B, (π_seq k i s a).toReal ≤
          bestActionMass (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) :=
      hev_sub.mono fun k hsub ↦ by
        rw [bestActionMass_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hub : ∀ᶠ k in Filter.atTop,
        bestActionMass (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) ≤ 1 :=
      Filter.Eventually.of_forall fun k ↦ bestActionMass_le_one _ _
    have hsum_tend : Filter.Tendsto (fun k ↦ ∑ a ∈ B, (π_seq k i s a).toReal)
        Filter.atTop (nhds 1) := by
      rw [← hsum_B]
      refine tendsto_finsetSum B fun a _ ↦ ?_
      have ht1 := ((continuous_apply i).tendsto (policyToReal π_inf)).comp hTendsto
      have ht2 := ((continuous_apply s).tendsto (policyToReal π_inf i)).comp ht1
      have ht3 := ((continuous_apply a).tendsto (policyToReal π_inf i s)).comp ht2
      simpa only [Function.comp_def, π_seq, policyToReal_apply] using ht3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_tend tendsto_const_nhds hlb hub
  have hbest_tend : Filter.Tendsto (fun k ↦ M.mpgBestActionMass (π_seq k))
      Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hall : ∀ᶠ k in Filter.atTop,
        ∀ p : ι × S, 1 - ε < bestActionMass (π_seq k p.1 p.2) (M.marginalAdvFn p.1 (π_seq k) p.2) :=
      Filter.eventually_all.mpr fun p ↦
        (hloc_tend p.1 p.2).eventually (Ioi_mem_nhds (by linarith))
    refine hall.mono fun k hk ↦ ?_
    have hgt : 1 - ε < M.mpgBestActionMass (π_seq k) := by
      rw [mpgBestActionMass_def, Finset.lt_inf'_iff Finset.univ_nonempty]
      exact fun p _ ↦ hk p
    have hle1 : M.mpgBestActionMass (π_seq k) ≤ 1 := M.mpgBestActionMass_le_one (π_seq k)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hbest_tend, ?_⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (hbest_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  rw [mpgInfBestActionMass_def]
  by_cases hK₀_zero : K₀ = 0
  · subst hK₀_zero
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨k, rfl⟩
    exact (hK₀ k (Nat.zero_le k)).le
  · have hK₀_pos : 0 < K₀ := Nat.pos_of_ne_zero hK₀_zero
    have hne_range : (Finset.range K₀).Nonempty :=
      Finset.nonempty_range_iff.mpr hK₀_zero
    let m₀ : ℝ := (Finset.range K₀).inf' hne_range (fun k ↦ M.mpgBestActionMass (π_seq k))
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hne_range).mpr fun k _ ↦
      M.mpgBestActionMass_pos_of_isInteriorPolicy
        (M.isInteriorPolicy_mpgNpgTrajectory hπ₀ η k)
    refine lt_of_lt_of_le (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hm₀_pos)
      (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < K₀
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hk))
    · exact (min_le_left _ _).trans (hK₀ k (Nat.le_of_not_lt hk)).le

/-! ## Section 6: Asymptotically Relaxed $O(1/K)$ Rate and $O(1/\varepsilon)$ Complexity -/

/-- Asymptotically relaxed $O(1 / K)$ ergodic Nash-equilibrium gap convergence bound under
`HasAsymptoticSuboptGap`, replacing the finite-horizon minimum $\delta_K$ by the positive
asymptotic gap $\delta^* > 0$ after a finite burn-in threshold $K'$. -/
theorem npg_thm_lim [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hMPG : M.IsMarkovPotentialGame φ)
    (hφ_nonneg : ∀ s a, 0 ≤ φ s a) (hφ_le : ∀ s a, φ s a ≤ φ_max)
    (hφ_max : 0 < φ_max) (hExplor : M.HasExploration)
    {π₀ : DecentralizedPolicy ι S A} {η δ_star : ℝ}
    (hη : η = (1 - M.γ) ^ 2 / (2 * Real.sqrt (Fintype.card ι : ℝ) * φ_max))
    (hc : 0 < M.mpgInfBestActionMass π₀ η)
    (hLim : M.HasAsymptoticSuboptGap π₀ η δ_star) :
    ∃ K' : ℕ, ∀ {K : ℕ}, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
        (2 * M.mismatchCoeff * φ_max / ((K : ℝ) * (1 - M.γ))) *
          (1 + 4 * Real.sqrt (Fintype.card ι : ℝ) * φ_max /
            (M.mpgInfBestActionMass π₀ η * δ_star * (1 - M.γ)) +
            (K' : ℝ) / (2 * M.mismatchCoeff)) := by
  have hδ_star : 0 < δ_star := (hasAsymptoticSuboptGap_iff.mp hLim).1
  obtain ⟨K', hK'⟩ := hLim.exists_threshold_ge_half
  refine ⟨K', ?_⟩
  intro K hK
  set π_seq : ℕ → DecentralizedPolicy ι S A := M.mpgNpgTrajectory π₀ η
  set c : ℝ := M.mpgInfBestActionMass π₀ η
  set sqn : ℝ := Real.sqrt (Fintype.card ι : ℝ)
  set C : ℝ := 2 * M.mismatchCoeff * (1 + 4 * sqn * φ_max / (c * δ_star * (1 - M.γ)))
  have hγ_pos := M.one_sub_γ_pos
  have hγ_ne := M.one_sub_γ_ne_zero
  have hsqn_pos : 0 < sqn := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hm_pos : 0 < M.mismatchCoeff := M.mismatchCoeff_pos hExplor
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hη_le : sqn * φ_max * η ≤ (1 - M.γ) ^ 2 := by
    rw [hη]
    have h1 : sqn * φ_max * ((1 - M.γ) ^ 2 / (2 * sqn * φ_max)) = (1 - M.γ) ^ 2 / 2 := by
      field_simp [hsqn_pos.ne', hφ_max.ne']
    rw [h1]; linarith [sq_nonneg (1 - M.γ)]
  have hC_nn : 0 ≤ C := by positivity
  have hsum_bound : ∑ k ∈ Finset.range K, M.neGap (π_seq k) ≤
      (φ_max / (1 - M.γ)) * C + (K' : ℝ) * (φ_max / (1 - M.γ)) := by
    by_cases hKK' : K ≤ K'
    · have h1 : ∑ k ∈ Finset.range K, M.neGap (π_seq k) ≤
          (K : ℝ) * (φ_max / (1 - M.γ)) := by
        calc ∑ k ∈ Finset.range K, M.neGap (π_seq k)
            ≤ ∑ _k ∈ Finset.range K, (φ_max / (1 - M.γ)) :=
              Finset.sum_le_sum fun k _ ↦
                M.neGap_le_potential_bound hMPG hφ_nonneg hφ_le (π_seq k)
          _ = (K : ℝ) * (φ_max / (1 - M.γ)) := by simp
      have h2 : (K : ℝ) * (φ_max / (1 - M.γ)) ≤ (K' : ℝ) * (φ_max / (1 - M.γ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKK') (div_nonneg hφ_max.le hγ_pos.le)
      have h3 : 0 ≤ (φ_max / (1 - M.γ)) * C :=
        mul_nonneg (div_nonneg hφ_max.le hγ_pos.le) hC_nn
      linarith
    · have hK'_le : K' ≤ K := Nat.le_of_not_le hKK'
      have hsplit : K = K' + (K - K') := (Nat.add_sub_of_le hK'_le).symm
      rw [hsplit, Finset.sum_range_add]
      have hhead : ∑ k ∈ Finset.range K', M.neGap (π_seq k) ≤
          (K' : ℝ) * (φ_max / (1 - M.γ)) := by
        calc ∑ k ∈ Finset.range K', M.neGap (π_seq k)
            ≤ ∑ _k ∈ Finset.range K', (φ_max / (1 - M.γ)) :=
              Finset.sum_le_sum fun k _ ↦
                M.neGap_le_potential_bound hMPG hφ_nonneg hφ_le (π_seq k)
          _ = (K' : ℝ) * (φ_max / (1 - M.γ)) := by simp
      have htail_term : ∀ m ∈ Finset.range (K - K'),
          M.neGap (π_seq (K' + m)) ≤
            (M.expectedPotential φ (π_seq (K' + m + 1)) -
              M.expectedPotential φ (π_seq (K' + m))) * C := by
        intro m _
        set k := K' + m
        have hk_ge : K' ≤ k := Nat.le_add_right K' m
        have hδ_half : δ_star / 2 ≤ M.mpgSuboptGap (π_seq k) := hK' k hk_ge
        have hδ_k_pos : 0 < M.mpgSuboptGap (π_seq k) :=
          lt_of_lt_of_le (half_pos hδ_star) hδ_half
        have hstep := M.neGap_mpgNpgTrajectory_le_potential_diff hMPG hφ_nonneg hφ_le hφ_max
          hExplor π₀ hη hc hδ_k_pos
        have hpot_nn : 0 ≤ M.expectedPotential φ (π_seq (k + 1)) -
            M.expectedPotential φ (π_seq k) := by
          dsimp only [π_seq]; rw [mpgNpgTrajectory_succ]
          exact sub_nonneg.mpr (M.expectedPotential_mpgNpgStep_ge hMPG hφ_nonneg hφ_le
            (π_seq k) hη_pos.le hη_le)
        have hfrac_le : 2 * sqn * φ_max / (c * M.mpgSuboptGap (π_seq k) * (1 - M.γ)) ≤
            4 * sqn * φ_max / (c * δ_star * (1 - M.γ)) := by
          have h1 : 2 * sqn * φ_max / (c * M.mpgSuboptGap (π_seq k) * (1 - M.γ)) ≤
              2 * sqn * φ_max / (c * (δ_star / 2) * (1 - M.γ)) := by
            refine div_le_div_of_nonneg_left (by positivity)
              (mul_pos (mul_pos hc (half_pos hδ_star)) hγ_pos) ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ_half hc.le) hγ_pos.le
          refine h1.trans_eq ?_
          field_simp [hc.ne', hδ_star.ne', hγ_ne]; ring
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hpot_nn)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have htail : ∑ m ∈ Finset.range (K - K'), M.neGap (π_seq (K' + m)) ≤
          (φ_max / (1 - M.γ)) * C := by
        have hassoc : (∑ m ∈ Finset.range (K - K'),
              (M.expectedPotential φ (π_seq (K' + m + 1)) -
                M.expectedPotential φ (π_seq (K' + m)))) =
            M.expectedPotential φ (π_seq (K' + (K - K'))) - M.expectedPotential φ (π_seq K') := by
          have hcongr : (∑ m ∈ Finset.range (K - K'),
                (M.expectedPotential φ (π_seq (K' + m + 1)) -
                  M.expectedPotential φ (π_seq (K' + m)))) =
              ∑ m ∈ Finset.range (K - K'),
                (M.expectedPotential φ (π_seq (K' + (m + 1))) -
                  M.expectedPotential φ (π_seq (K' + m))) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_assoc]
          rw [hcongr, Finset.sum_range_sub (fun m ↦ M.expectedPotential φ (π_seq (K' + m)))
            (K - K'), Nat.add_zero]
        calc ∑ m ∈ Finset.range (K - K'), M.neGap (π_seq (K' + m))
            ≤ ∑ m ∈ Finset.range (K - K'),
                (M.expectedPotential φ (π_seq (K' + m + 1)) -
                  M.expectedPotential φ (π_seq (K' + m))) * C :=
              Finset.sum_le_sum htail_term
          _ = (∑ m ∈ Finset.range (K - K'),
                (M.expectedPotential φ (π_seq (K' + m + 1)) -
                  M.expectedPotential φ (π_seq (K' + m)))) * C :=
              (Finset.sum_mul _ _ _).symm
          _ = (M.expectedPotential φ (π_seq (K' + (K - K'))) -
                M.expectedPotential φ (π_seq K')) * C := by rw [hassoc]
          _ ≤ (φ_max / (1 - M.γ)) * C := by
              refine mul_le_mul_of_nonneg_right ?_ hC_nn
              linarith [M.expectedPotential_le hφ_le (π_seq (K' + (K - K'))),
                M.expectedPotential_nonneg hφ_nonneg (π_seq K')]
      linarith
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (π_seq k)
      ≤ (1 / (K : ℝ)) * ((φ_max / (1 - M.γ)) * C + (K' : ℝ) * (φ_max / (1 - M.γ))) :=
        mul_le_mul_of_nonneg_left hsum_bound (div_nonneg zero_le_one hK_pos.le)
    _ = (2 * M.mismatchCoeff * φ_max / ((K : ℝ) * (1 - M.γ))) *
          (1 + 4 * sqn * φ_max / (c * δ_star * (1 - M.γ)) +
            (K' : ℝ) / (2 * M.mismatchCoeff)) := by
        dsimp only [C]
        field_simp [hK_pos.ne', hγ_ne, hm_pos.ne']

/-- Self-contained version of `npg_thm_lim` under isolated stationary policies and interior
initialization, proving $c = \inf_{k \ge 0} c^k > 0$ automatically without assuming it as a
hypothesis. -/
theorem npg_thm_lim_of_isolated [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hMPG : M.IsMarkovPotentialGame φ)
    (hφ_nonneg : ∀ s a, 0 ≤ φ s a) (hφ_le : ∀ s a, φ s a ≤ φ_max)
    (hφ_max : 0 < φ_max) (hExplor : M.HasExploration)
    (hIso : M.HasIsolatedStationaryPolicies)
    {π₀ : DecentralizedPolicy ι S A} (hπ₀ : IsInteriorPolicy π₀) {η δ_star : ℝ}
    (hη : η = (1 - M.γ) ^ 2 / (2 * Real.sqrt (Fintype.card ι : ℝ) * φ_max))
    (hLim : M.HasAsymptoticSuboptGap π₀ η δ_star) :
    0 < M.mpgInfBestActionMass π₀ η ∧
      ∃ K' : ℕ, ∀ {K : ℕ}, 1 ≤ K →
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
          (2 * M.mismatchCoeff * φ_max / ((K : ℝ) * (1 - M.γ))) *
            (1 + 4 * Real.sqrt (Fintype.card ι : ℝ) * φ_max /
              (M.mpgInfBestActionMass π₀ η * δ_star * (1 - M.γ)) +
              (K' : ℝ) / (2 * M.mismatchCoeff)) := by
  have hsqn_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hη_pos : 0 < η := by rw [hη]; have := M.one_sub_γ_pos; positivity
  obtain ⟨π_inf, hNash, hTendsto⟩ := M.exists_nash_tendsto_mpgNpgTrajectory
    hMPG hφ_nonneg hφ_le hφ_max hExplor hIso hπ₀ hη_pos hη.le
  have hc := (M.tendsto_mpgBestActionMass_one_and_mpgInfBestActionMass_pos
    hExplor hπ₀ hNash hTendsto hLim).2
  exact ⟨hc, M.npg_thm_lim hMPG hφ_nonneg hφ_le hφ_max hExplor hη hc hLim⟩

/-- Explicit $O(1 / \varepsilon)$ iteration-complexity guarantee: there exists a finite threshold
$K'$ such that for any accuracy $\varepsilon > 0$ and any horizon $K$ exceeding the explicit
$O(1 / \varepsilon)$ bound, both the ergodic average NE-gap is at most $\varepsilon$ and at least
one iterate $\pi^k$ ($k < K$) is an $\varepsilon$-Nash equilibrium policy. -/
theorem exists_isEpsNashPolicy_of_npg_thm_lim [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hMPG : M.IsMarkovPotentialGame φ)
    (hφ_nonneg : ∀ s a, 0 ≤ φ s a) (hφ_le : ∀ s a, φ s a ≤ φ_max)
    (hφ_max : 0 < φ_max) (hExplor : M.HasExploration)
    {π₀ : DecentralizedPolicy ι S A} {η δ_star : ℝ}
    (hη : η = (1 - M.γ) ^ 2 / (2 * Real.sqrt (Fintype.card ι : ℝ) * φ_max))
    (hc : 0 < M.mpgInfBestActionMass π₀ η)
    (hLim : M.HasAsymptoticSuboptGap π₀ η δ_star) :
    ∃ K' : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ {K : ℕ},
      (2 * M.mismatchCoeff * φ_max / ((1 - M.γ) * ε)) *
          (1 + 4 * Real.sqrt (Fintype.card ι : ℝ) * φ_max /
            (M.mpgInfBestActionMass π₀ η * δ_star * (1 - M.γ)) +
            (K' : ℝ) / (2 * M.mismatchCoeff)) ≤ (K : ℝ) →
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤ ε ∧
          ∃ k < K, M.IsEpsNashPolicy ε (M.mpgNpgTrajectory π₀ η k) := by
  obtain ⟨K', hK'⟩ := M.npg_thm_lim hMPG hφ_nonneg hφ_le hφ_max hExplor hη hc hLim
  refine ⟨K', ?_⟩
  intro ε hε K hK_ge
  have hγ_pos := M.one_sub_γ_pos
  have hm_pos : 0 < M.mismatchCoeff := M.mismatchCoeff_pos hExplor
  have hδ_star : 0 < δ_star := (hasAsymptoticSuboptGap_iff.mp hLim).1
  set fac : ℝ := 1 + 4 * Real.sqrt (Fintype.card ι : ℝ) * φ_max /
      (M.mpgInfBestActionMass π₀ η * δ_star * (1 - M.γ)) +
      (K' : ℝ) / (2 * M.mismatchCoeff)
  have hfac_pos : 0 < fac := by positivity
  have hlhs_pos : 0 < (2 * M.mismatchCoeff * φ_max / ((1 - M.γ) * ε)) * fac := by positivity
  have hK_real_pos : 0 < (K : ℝ) := hlhs_pos.trans_le hK_ge
  have hK_one : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hK_real_pos)
  have herg_le : (1 / (K : ℝ)) *
      ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤ ε := by
    refine (hK' hK_one).trans ?_
    have hmul := mul_le_mul_of_nonneg_right hK_ge hε.le
    rw [← div_le_iff₀' hK_real_pos] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    field_simp [hK_real_pos.ne', M.one_sub_γ_ne_zero, hε.ne']
  refine ⟨herg_le, ?_⟩
  by_contra! hall
  simp_rw [isEpsNashPolicy_iff] at hall
  have hne_range : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum_gt : ∑ _k ∈ Finset.range K, ε <
      ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) :=
    Finset.sum_lt_sum_of_nonempty hne_range fun k hk ↦
      lt_of_not_ge (hall k (Finset.mem_range.mp hk))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
  have hmul := mul_le_mul_of_nonneg_left herg_le hK_real_pos.le
  have hcancel : (K : ℝ) * ((1 / (K : ℝ)) *
      ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k)) =
      ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) := by
    field_simp [hK_real_pos.ne']
  rw [hcancel] at hmul
  linarith

end StochasticGame

end Papers.arxiv_2310_09727
