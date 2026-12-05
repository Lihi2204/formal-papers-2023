module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sovit Bhandari, Thang X. Vu, Symeon
   Chatzinotas, "User-centric Flexible Resource Management Framework for LEO Satellites with
   Fully Regenerative Payload", arXiv:2312.11127 (v1), https://arxiv.org/abs/2312.11127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11127.SystemModel

/-!
# Successive Convex Approximation (SCA) Optimization for Content Delivery ($\mathcal{P}_2$)

Formalization of the decoupled short-term bandwidth and precoding subproblem $\mathcal{P}_2$,
its exact slack-variable reformulation $\mathcal{P}_2'$, auxiliary rate splitting, difference-of-
convex (DC) quadratic representations, quadratic-over-linear perspective SCA surrogates (including
the imperfect-CSI extension), the convex subproblem $\mathcal{P}_2''$, and the inner-approximation
and monotone descent properties of Algorithm 2 under standard Lean axioms.

## Main declarations

- `IsP2Feasible`, `isMainProblemFeasible_iff_isP2Feasible_and_area`, `IsP2Feasible.rate_pos`,
  `IsP2Feasible.groupMinSinr_pos`: short-term subproblem $\mathcal{P}_2$ and decoupling from spot
  beam coverage.
- `P2PrimeVars`, `IsP2PrimeFeasible`, `p2PrimeObjective`, `IsP2PrimeFeasible.toIsP2Feasible`,
  `IsP2PrimeFeasible.latency_le_objective`, `liftToP2PrimeVars`,
  `IsP2Feasible.toIsP2PrimeFeasible`, `IsP2Feasible.objective_eq_latency`: exact slack-variable
  reformulation $\mathcal{P}_2'$ and two-way equivalence with $\mathcal{P}_2$.
- `rate_ge_iff_exists_aux`, `mul_ge_iff_dc_sq`, `sq_add_sub_linearization_eq`,
  `sca_bilinear_sound`, `sca_bilinear_tight`: auxiliary rate splitting and first-order DC
  linearization soundness for bilinear bandwidth-spectral-efficiency constraints.
- `rankOneChannelOp`, `inner_rankOneChannelOp_eq`, `inner_rankOneChannelOp_self`,
  `sinr_perspective_sub_linearization_eq`, `sinr_perspective_linearization_le`,
  `sca_sinr_surrogate_implies_sinr`, `sca_imperfectCsi_sinr_surrogate_implies_sinr`: exact
  quadratic-over-linear perspective SCA surrogate identities and inner-approximation soundness
  under both perfect and imperfect CSI.
- `P2DoublePrimeVars`, `IsP2DoublePrimeFeasible`, `p2DoublePrimeObjective`,
  `IsP2DoublePrimeFeasible.toIsP2PrimeFeasible`, `IsP2DoublePrimeFeasible.toIsP2Feasible`,
  `IsP2DoublePrimeFeasible.latency_le_objective`, `IsP2PrimeVars.self_feasible_p2DoublePrime`,
  `alg2_monotone_descent`, `exists_nontrivial_p2DoublePrimeFeasible`: convex subproblem
  $\mathcal{P}_2''$, Algorithm 2 inner-approximation soundness and monotone objective descent,
  and a multi-beam multi-AUG non-vacuity witness.

## Source correspondence

Corresponds to `Final_version_Dec17.tex` (arXiv:2312.11127v1):
- Section III-B-2 (Eqs. 11a--11b): `IsP2Feasible`,
  `isMainProblemFeasible_iff_isP2Feasible_and_area`.
- Section III-B-2 (Eqs. 12a--12d): `P2PrimeVars`, `IsP2PrimeFeasible`, `p2PrimeObjective`.
- Section III-B-2 (Eqs. 13--16): `rate_ge_iff_exists_aux`, `mul_ge_iff_dc_sq`,
  `sq_add_sub_linearization_eq`, `sca_bilinear_sound`.
- Section III-B-2 (Eqs. 17--18) & Section VI-F (line 1117): `rankOneChannelOp`,
  `sinr_perspective_sub_linearization_eq`, `sinr_perspective_linearization_le`,
  `sca_sinr_surrogate_implies_sinr`, `sca_imperfectCsi_sinr_surrogate_implies_sinr`.
- Section III-B-2 (Eqs. 19a--19b) & Algorithm 2: `P2DoublePrimeVars`, `IsP2DoublePrimeFeasible`,
  `p2DoublePrimeObjective`, `IsP2PrimeFeasible.self_feasible_p2DoublePrime`,
  `alg2_monotone_descent`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2312_11127

/-! ### Short-Term Subproblem $\mathcal{P}_2$ and Decoupling from Coverage -/

section SubproblemP2

/-- Feasibility of precoding vectors and AUG bandwidths for the short-term content delivery
subproblem $\mathcal{P}_2$. -/
def IsP2Feasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (w : β → α → κ → EuclideanSpace ℂ (Fin N)) (b : β → α → ℝ) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < b m a) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      ∃ hu : (cfg.groupUsers m a k).Nonempty,
        link.minRateReq ≤ groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
          (link.channel m a k) (w m a) link.phi (link.iAgg m) (b m a)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖w m a k‖ ^ 2) ≤
        link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, b m a) ≤ link.totalBandwidth)

/-- Characterization of `IsP2Feasible`. -/
@[simp, grind =] lemma isP2Feasible_iff {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (w : β → α → κ → EuclideanSpace ℂ (Fin N)) (b : β → α → ℝ) :
    IsP2Feasible cfg link w b ↔
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < b m a) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        ∃ hu : (cfg.groupUsers m a k).Nonempty,
          link.minRateReq ≤ groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
            (link.channel m a k) (w m a) link.phi (link.iAgg m) (b m a)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖w m a k‖ ^ 2) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, b m a) ≤ link.totalBandwidth) := Iff.rfl

/-- Joint feasibility of $\mathcal{P}$ decomposes into feasibility of $\mathcal{P}_2$ together
with positive spot beam radii covering at least the total service area $A_{\sum}$. -/
theorem isMainProblemFeasible_iff_isP2Feasible_and_area {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alloc : ResourceAllocation β α κ N) :
    IsMainProblemFeasible cfg link alloc ↔
      IsP2Feasible cfg link alloc.precoder alloc.bandwidth ∧
        (∀ m ∈ cfg.beams, 0 < alloc.beamRadius m) ∧
        link.totalArea ≤ ∑ m ∈ cfg.beams, Real.pi * alloc.beamRadius m ^ 2 := by
  rw [isMainProblemFeasible_iff, isP2Feasible_iff]
  tauto

/-- Projection from a feasible allocation of $\mathcal{P}$ to a feasible point of
$\mathcal{P}_2$. -/
lemma IsMainProblemFeasible.toIsP2Feasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {alloc : ResourceAllocation β α κ N} (hFeas : IsMainProblemFeasible cfg link alloc) :
    IsP2Feasible cfg link alloc.precoder alloc.bandwidth :=
  ((isMainProblemFeasible_iff_isP2Feasible_and_area cfg link alloc).mp hFeas).1

/-- Lifting a feasible solution of $\mathcal{P}_2$ and a valid spot beam radius assignment to a
feasible allocation of $\mathcal{P}$. -/
lemma IsP2Feasible.toIsMainProblemFeasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {w : β → α → κ → EuclideanSpace ℂ (Fin N)} {b : β → α → ℝ}
    (hFeas : IsP2Feasible cfg link w b) {r : β → ℝ} (hrPos : ∀ m ∈ cfg.beams, 0 < r m)
    (hrArea : link.totalArea ≤ ∑ m ∈ cfg.beams, Real.pi * r m ^ 2) :
    IsMainProblemFeasible cfg link { precoder := w, bandwidth := b, beamRadius := r } :=
  (isMainProblemFeasible_iff_isP2Feasible_and_area cfg link
    { precoder := w, bandwidth := b, beamRadius := r }).mpr ⟨hFeas, hrPos, hrArea⟩

/-- Every active multicast group in a regular feasible point of $\mathcal{P}_2$ attains strictly
positive effective rate. -/
theorem IsP2Feasible.rate_pos {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {w : β → α → κ → EuclideanSpace ℂ (Fin N)} {b : β → α → ℝ}
    (hLink : IsRegularLinkConfig cfg link) (hFeas : IsP2Feasible cfg link w b)
    {m : β} (hm : m ∈ cfg.beams) {a : α} (ha : a ∈ cfg.augs m) {k : κ} (hk : k ∈ cfg.augGroups m a)
    (hu : (cfg.groupUsers m a k).Nonempty) :
    0 < groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (w m a) link.phi (link.iAgg m) (b m a) := by
  obtain ⟨_, hRate⟩ := hFeas.2.1 m hm a ha k hk
  exact lt_of_lt_of_le hLink.2.2.2.2.2.2 hRate

/-- Every active multicast group in a regular feasible point of $\mathcal{P}_2$ attains strictly
positive bottleneck SINR $\min_u \gamma_{u,k,a,m} > 0$. -/
theorem IsP2Feasible.groupMinSinr_pos {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {w : β → α → κ → EuclideanSpace ℂ (Fin N)} {b : β → α → ℝ}
    (hLink : IsRegularLinkConfig cfg link) (hFeas : IsP2Feasible cfg link w b)
    {m : β} (hm : m ∈ cfg.beams) {a : α} (ha : a ∈ cfg.augs m) {k : κ} (hk : k ∈ cfg.augGroups m a)
    (hu : (cfg.groupUsers m a k).Nonempty) :
    0 < groupMinSinr (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (w m a) (link.iAgg m) (b m a) := by
  have hRpos := hFeas.rate_pos hLink hm ha hk hu
  have hnonneg := groupMinSinr_nonneg (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
    (link.channel m a k) (w m a) (hLink.1 m hm).le (hFeas.1 m hm a ha).le
  by_contra hle
  have hzero : groupMinSinr (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (w m a) (link.iAgg m) (b m a) = 0 :=
    le_antisymm (not_lt.mp hle) hnonneg
  rw [groupEffectiveRate_def, hzero, add_zero, Real.logb_one, mul_zero] at hRpos
  exact lt_irrefl 0 hRpos

end SubproblemP2

/-! ### Slack-Variable Reformulation $\mathcal{P}_2'$ and Equivalence with $\mathcal{P}_2$ -/

section ReformulationP2Prime

/-- Decision variables $(\boldsymbol{w}, \boldsymbol{b}, \boldsymbol{\gamma}, \boldsymbol{z})$
of the slack-variable reformulation $\mathcal{P}_2'$. -/
structure P2PrimeVars (β α κ : Type*) (N : ℕ) where
  /-- Multicast precoding vector $\boldsymbol{w}_{k,a,m} \in \mathbb{C}^N$. -/
  precoder : β → α → κ → EuclideanSpace ℂ (Fin N)
  /-- Frequency bandwidth $b_{a,m}$ allocated to AUG $a$ in spot beam $m$. -/
  bandwidth : β → α → ℝ
  /-- Auxiliary SINR lower-bound variable $\gamma_{k,a,m}$. -/
  sinrAux : β → α → κ → ℝ
  /-- Auxiliary effective rate lower-bound variable $z_{k,a,m}$. -/
  rateAux : β → α → κ → ℝ

/-- Feasibility predicate for the slack-variable reformulation $\mathcal{P}_2'$. -/
def IsP2PrimeFeasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (vars : P2PrimeVars β α κ N) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < vars.bandwidth m a) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      0 < vars.sinrAux m a k ∧ 0 < vars.rateAux m a k) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      vars.rateAux m a k ≤
        vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, ∀ u ∈ cfg.groupUsers m a k,
      vars.sinrAux m a k ≤ userSinr (cfg.augGroups m a) k (link.channel m a k u)
        (vars.precoder m a) (link.iAgg m) (vars.bandwidth m a)) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      link.minRateReq ≤
        vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖vars.precoder m a k‖ ^ 2) ≤
        link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, vars.bandwidth m a) ≤ link.totalBandwidth)

/-- Characterization of `IsP2PrimeFeasible`. -/
@[simp, grind =] lemma isP2PrimeFeasible_iff {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (vars : P2PrimeVars β α κ N) :
    IsP2PrimeFeasible cfg link vars ↔
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < vars.bandwidth m a) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        0 < vars.sinrAux m a k ∧ 0 < vars.rateAux m a k) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        vars.rateAux m a k ≤
          vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, ∀ u ∈ cfg.groupUsers m a k,
        vars.sinrAux m a k ≤ userSinr (cfg.augGroups m a) k (link.channel m a k u)
          (vars.precoder m a) (link.iAgg m) (vars.bandwidth m a)) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        link.minRateReq ≤
          vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖vars.precoder m a k‖ ^ 2) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, vars.bandwidth m a) ≤ link.totalBandwidth) := Iff.rfl

/-- Surrogate delivery latency $\max(q_k / z_{k,a,m} + D_k / c, \Pi_k)$ for an active
`(m, a, k)` group triple in $\mathcal{P}_2'$. -/
noncomputable def p2PrimeTripleLatency {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (bh : BackhaulConfig κ ι)
    (vars : P2PrimeVars β α κ N) (m : β) (a : α) (k : κ)
    (hu : (cfg.groupUsers m a k).Nonempty) : ℝ :=
  groupDeliveryLatency (bh.fileSize k) (vars.rateAux m a k)
    (groupSlantDistance (cfg.groupUsers m a k) hu bh.userSlantDist) bh.speedOfLight
    (backhaulDelay (bh.cacheFraction k) (bh.fileSize k)
      bh.backhaulRate bh.gwSlantDist bh.speedOfLight)

/-- Definitional unfolding of `p2PrimeTripleLatency`. -/
@[simp, grind =] lemma p2PrimeTripleLatency_def {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (bh : BackhaulConfig κ ι)
    (vars : P2PrimeVars β α κ N) (m : β) (a : α) (k : κ)
    (hu : (cfg.groupUsers m a k).Nonempty) :
    p2PrimeTripleLatency cfg bh vars m a k hu =
      groupDeliveryLatency (bh.fileSize k) (vars.rateAux m a k)
        (groupSlantDistance (cfg.groupUsers m a k) hu bh.userSlantDist) bh.speedOfLight
        (backhaulDelay (bh.cacheFraction k) (bh.fileSize k)
          bh.backhaulRate bh.gwSlantDist bh.speedOfLight) := rfl

/-- Worst-case surrogate objective $\max_{k,a,m} \max(q_k / z_{k,a,m} + D_k / c, \Pi_k)$ of
$\mathcal{P}_2'$ via `Finset.sup'`. -/
noncomputable def p2PrimeObjective {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (bh : BackhaulConfig κ ι)
    (vars : P2PrimeVars β α κ N) (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty) : ℝ :=
  (activeGroupTriples cfg).sup' hActive fun x ↦
    if hmem : x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 then
      p2PrimeTripleLatency cfg bh vars x.1 x.2.1 x.2.2
        (hUsers x.1 hmem.1 x.2.1 hmem.2.1 x.2.2 hmem.2.2) else 0

/-- For every active group in a feasible point of $\mathcal{P}_2'$, the slack rate $z_{k,a,m}$
never exceeds the true effective multicast rate $R_{k,a,m}$. -/
theorem IsP2PrimeFeasible.rateAux_le_groupEffectiveRate {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {vars : P2PrimeVars β α κ N} (hLink : IsRegularLinkConfig cfg link)
    (hFeas : IsP2PrimeFeasible cfg link vars) {m : β} (hm : m ∈ cfg.beams)
    {a : α} (ha : a ∈ cfg.augs m) {k : κ} (hk : k ∈ cfg.augGroups m a)
    (hu : (cfg.groupUsers m a k).Nonempty) :
    vars.rateAux m a k ≤ groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (vars.precoder m a) link.phi (link.iAgg m) (vars.bandwidth m a) := by
  have hγLe : vars.sinrAux m a k ≤ groupMinSinr (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (vars.precoder m a) (link.iAgg m) (vars.bandwidth m a) :=
    (le_groupMinSinr_iff hu (cfg.augGroups m a) k (link.channel m a k) (vars.precoder m a)
      (link.iAgg m) (vars.bandwidth m a) (vars.sinrAux m a k)).mpr
      (hFeas.2.2.2.1 m hm a ha k hk)
  have hMono := rate_mono_sinr hLink.2.1.le (hFeas.1 m hm a ha).le
    (hFeas.2.1 m hm a ha k hk).1.le hγLe
  calc vars.rateAux m a k
      ≤ vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k) :=
        hFeas.2.2.1 m hm a ha k hk
    _ = link.phi * vars.bandwidth m a * Real.logb 2 (1 + vars.sinrAux m a k) := by ring
    _ ≤ groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
          (link.channel m a k) (vars.precoder m a) link.phi (link.iAgg m) (vars.bandwidth m a) := by
        rw [groupEffectiveRate_def]; exact hMono

/-- Forward projection: every feasible point of $\mathcal{P}_2'$ yields a feasible solution
$(\boldsymbol{w}, \boldsymbol{b})$ of $\mathcal{P}_2$. -/
theorem IsP2PrimeFeasible.toIsP2Feasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {vars : P2PrimeVars β α κ N} (hLink : IsRegularLinkConfig cfg link)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hFeas : IsP2PrimeFeasible cfg link vars) :
    IsP2Feasible cfg link vars.precoder vars.bandwidth := by
  refine ⟨hFeas.1, fun m hm a ha k hk ↦ ?_, hFeas.2.2.2.2.2.1, hFeas.2.2.2.2.2.2⟩
  let hu := hUsers m hm a ha k hk
  refine ⟨hu, ?_⟩
  have hγLe : vars.sinrAux m a k ≤ groupMinSinr (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (vars.precoder m a) (link.iAgg m) (vars.bandwidth m a) :=
    (le_groupMinSinr_iff hu (cfg.augGroups m a) k (link.channel m a k) (vars.precoder m a)
      (link.iAgg m) (vars.bandwidth m a) (vars.sinrAux m a k)).mpr
      (hFeas.2.2.2.1 m hm a ha k hk)
  have hMono := rate_mono_sinr hLink.2.1.le (hFeas.1 m hm a ha).le
    (hFeas.2.1 m hm a ha k hk).1.le hγLe
  calc link.minRateReq
      ≤ vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k) :=
        hFeas.2.2.2.2.1 m hm a ha k hk
    _ = link.phi * vars.bandwidth m a * Real.logb 2 (1 + vars.sinrAux m a k) := by ring
    _ ≤ groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
          (link.channel m a k) (vars.precoder m a) link.phi (link.iAgg m) (vars.bandwidth m a) := by
        rw [groupEffectiveRate_def]; exact hMono

/-- Forward objective bound: the true worst-case delivery latency never exceeds the
$\mathcal{P}_2'$ objective at any feasible point. -/
theorem IsP2PrimeFeasible.latency_le_objective {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {bh : BackhaulConfig κ ι} {vars : P2PrimeVars β α κ N}
    {alloc : ResourceAllocation β α κ N}
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hLink : IsRegularLinkConfig cfg link) (hBh : IsRegularBackhaulConfig cfg bh)
    (hFeas : IsP2PrimeFeasible cfg link vars)
    (hw : alloc.precoder = vars.precoder) (hb : alloc.bandwidth = vars.bandwidth) :
    worstCaseDeliveryLatency cfg link bh alloc hActive hUsers ≤
      p2PrimeObjective cfg bh vars hActive hUsers := by
  refine worstCaseDeliveryLatency_le_of_forall cfg link bh alloc hActive hUsers
    fun m hm a ha k hk ↦ ?_
  let hu := hUsers m hm a ha k hk
  have hzPos : 0 < vars.rateAux m a k := (hFeas.2.1 m hm a ha k hk).2
  have hzLe := hFeas.rateAux_le_groupEffectiveRate hLink hm ha hk hu
  have hLatLe : activeTripleLatency cfg link bh alloc m a k hu ≤
      p2PrimeTripleLatency cfg bh vars m a k hu := by
    rw [p2PrimeTripleLatency_def]
    exact groupDeliveryLatency_antitone_rate (hBh.1 m hm a ha k hk).le hzPos
      (by simpa only [hw, hb] using hzLe)
  refine le_trans hLatLe ?_
  rw [p2PrimeObjective]
  have hsup := Finset.le_sup' (f := fun x ↦
    if hmem : x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 then
      p2PrimeTripleLatency cfg bh vars x.1 x.2.1 x.2.2
        (hUsers x.1 hmem.1 x.2.1 hmem.2.1 x.2.2 hmem.2.2) else 0)
    ((mem_activeGroupTriples_iff cfg (m, a, k)).mpr ⟨hm, ha, hk⟩)
  dsimp only at hsup
  split_ifs at hsup with hmem'
  · exact hsup
  · exact absurd ⟨hm, ha, hk⟩ hmem'

/-- Canonical lifting of a feasible $\mathcal{P}_2$ solution $(\boldsymbol{w}, \boldsymbol{b})$
to $\mathcal{P}_2'$ by setting $\gamma_{k,a,m} = \min_u \gamma_{u,k,a,m}$ and
$z_{k,a,m} = R_{k,a,m}$. -/
noncomputable def liftToP2PrimeVars {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (w : β → α → κ → EuclideanSpace ℂ (Fin N)) (b : β → α → ℝ)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty) :
    P2PrimeVars β α κ N where
  precoder := w
  bandwidth := b
  sinrAux := fun m a k ↦ by
    classical
    exact if hmem : m ∈ cfg.beams ∧ a ∈ cfg.augs m ∧ k ∈ cfg.augGroups m a then
      groupMinSinr (cfg.groupUsers m a k) (hUsers m hmem.1 a hmem.2.1 k hmem.2.2)
        (cfg.augGroups m a) k (link.channel m a k) (w m a) (link.iAgg m) (b m a)
    else 0
  rateAux := fun m a k ↦ by
    classical
    exact if hmem : m ∈ cfg.beams ∧ a ∈ cfg.augs m ∧ k ∈ cfg.augGroups m a then
      groupEffectiveRate (cfg.groupUsers m a k) (hUsers m hmem.1 a hmem.2.1 k hmem.2.2)
        (cfg.augGroups m a) k (link.channel m a k) (w m a) link.phi (link.iAgg m) (b m a)
    else 0

/-- Converse lifting: every regular feasible solution of $\mathcal{P}_2$ lifts via
`liftToP2PrimeVars` to a feasible point of $\mathcal{P}_2'$. -/
theorem IsP2Feasible.toIsP2PrimeFeasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {w : β → α → κ → EuclideanSpace ℂ (Fin N)} {b : β → α → ℝ}
    (hLink : IsRegularLinkConfig cfg link)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hFeas : IsP2Feasible cfg link w b) :
    IsP2PrimeFeasible cfg link (liftToP2PrimeVars cfg link w b hUsers) := by
  refine ⟨hFeas.1, ?_, ?_, ?_, ?_, hFeas.2.2.1, hFeas.2.2.2⟩
  · intro m hm a ha k hk
    dsimp only [liftToP2PrimeVars]
    split_ifs with hmem
    · exact ⟨hFeas.groupMinSinr_pos hLink hm ha hk _, hFeas.rate_pos hLink hm ha hk _⟩
    · exact absurd ⟨hm, ha, hk⟩ hmem
  · intro m hm a ha k hk
    dsimp only [liftToP2PrimeVars]
    split_ifs with hmem
    · rw [groupEffectiveRate_def]
      exact le_of_eq (by ring)
    · exact absurd ⟨hm, ha, hk⟩ hmem
  · intro m hm a ha k hk u huMem
    dsimp only [liftToP2PrimeVars]
    split_ifs with hmem
    · exact groupMinSinr_le _ (cfg.augGroups m a) k (link.channel m a k) (w m a)
        (link.iAgg m) (b m a) huMem
    · exact absurd ⟨hm, ha, hk⟩ hmem
  · intro m hm a ha k hk
    dsimp only [liftToP2PrimeVars]
    split_ifs with hmem
    · obtain ⟨_, hRate⟩ := hFeas.2.1 m hm a ha k hk
      rw [groupEffectiveRate_def] at hRate
      calc link.minRateReq
          ≤ link.phi * b m a * Real.logb 2 (1 + groupMinSinr (cfg.groupUsers m a k)
              (hUsers m hm a ha k hk) (cfg.augGroups m a) k (link.channel m a k) (w m a)
              (link.iAgg m) (b m a)) := hRate
        _ = b m a * link.phi * Real.logb 2 (1 + groupMinSinr (cfg.groupUsers m a k)
              (hUsers m hm a ha k hk) (cfg.augGroups m a) k (link.channel m a k) (w m a)
              (link.iAgg m) (b m a)) := by ring
    · exact absurd ⟨hm, ha, hk⟩ hmem

/-- Exact objective equivalence: at the lifted point `liftToP2PrimeVars`, the $\mathcal{P}_2'$
objective equals `worstCaseDeliveryLatency`. -/
theorem IsP2Feasible.objective_eq_latency {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (bh : BackhaulConfig κ ι) (w : β → α → κ → EuclideanSpace ℂ (Fin N)) (b : β → α → ℝ)
    (alloc : ResourceAllocation β α κ N) (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hw : alloc.precoder = w) (hb : alloc.bandwidth = b) :
    p2PrimeObjective cfg bh (liftToP2PrimeVars cfg link w b hUsers) hActive hUsers =
      worstCaseDeliveryLatency cfg link bh alloc hActive hUsers := by
  refine le_antisymm ?_ ?_
  · rw [p2PrimeObjective, Finset.sup'_le_iff]
    rintro ⟨m, a, k⟩ hmak
    have hmem := (mem_activeGroupTriples_iff cfg (m, a, k)).mp hmak
    dsimp only
    split_ifs with hmem'
    · refine le_trans ?_ (groupDeliveryLatency_le_worstCaseDeliveryLatency cfg link bh alloc
        hActive hUsers hmem.1 hmem.2.1 hmem.2.2)
      rw [p2PrimeTripleLatency_def]
      dsimp only [liftToP2PrimeVars]
      cases hw; cases hb
      split_ifs
      exact le_of_eq rfl
    · exact absurd hmem hmem'
  · refine worstCaseDeliveryLatency_le_of_forall cfg link bh alloc hActive hUsers
      fun m hm a ha k hk ↦ ?_
    rw [p2PrimeObjective]
    have hsup := Finset.le_sup' (f := fun x ↦
      if hmem : x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 then
        p2PrimeTripleLatency cfg bh (liftToP2PrimeVars cfg link w b hUsers) x.1 x.2.1 x.2.2
          (hUsers x.1 hmem.1 x.2.1 hmem.2.1 x.2.2 hmem.2.2) else 0)
      ((mem_activeGroupTriples_iff cfg (m, a, k)).mpr ⟨hm, ha, hk⟩)
    dsimp only at hsup
    split_ifs at hsup with hmem'
    · refine le_trans ?_ hsup
      rw [p2PrimeTripleLatency_def]
      dsimp only [liftToP2PrimeVars]
      cases hw; cases hb
      split_ifs
      exact le_of_eq rfl
    · exact absurd ⟨hm, ha, hk⟩ hmem'

end ReformulationP2Prime

/-! ### Auxiliary Rate Splitting, DC Representation, and Bilinear SCA Surrogate -/

section BilinearDcSca

/-- Exact auxiliary splitting equivalence for $b \Phi \log_2(1 + \gamma) \ge z$ when $b > 0$. -/
theorem rate_ge_iff_exists_aux {b phi gamma z : ℝ} (hb : 0 < b) :
    b * (phi * Real.logb 2 (1 + gamma)) ≥ z ↔
      ∃ x, phi * Real.logb 2 (1 + gamma) ≥ x ∧ b * x ≥ z := by
  refine ⟨fun h ↦ ⟨phi * Real.logb 2 (1 + gamma), le_refl _, h⟩, fun ⟨x, hx, hbx⟩ ↦ ?_⟩
  calc z ≤ b * x := hbx
    _ ≤ b * (phi * Real.logb 2 (1 + gamma)) := mul_le_mul_of_nonneg_left hx hb.le

/-- Exact difference-of-convex (DC) quadratic equivalence $b x \ge z \iff (b + x)^2 \ge
2 z + b^2 + x^2$. -/
theorem mul_ge_iff_dc_sq (b x z : ℝ) :
    b * x ≥ z ↔ (b + x) ^ 2 ≥ 2 * z + b ^ 2 + x ^ 2 := by
  have hid : (b + x) ^ 2 - (2 * z + b ^ 2 + x ^ 2) = 2 * (b * x - z) := by ring
  constructor <;> intro h <;> linarith

/-- Exact quadratic remainder identity for the first-order Taylor linearization of $(b + x)^2$
around $(\bar{b}, \bar{x})$. -/
theorem sq_add_sub_linearization_eq (b x bBar xBar : ℝ) :
    (b + x) ^ 2 - (2 * (b + x) * (bBar + xBar) - (bBar + xBar) ^ 2) =
      ((b + x) - (bBar + xBar)) ^ 2 := by
  ring

/-- Global lower-bound inequality for the first-order tangent of $(b + x)^2$. -/
theorem sq_add_linearization_le (b x bBar xBar : ℝ) :
    2 * (b + x) * (bBar + xBar) - (bBar + xBar) ^ 2 ≤ (b + x) ^ 2 := by
  have hsq : 0 ≤ ((b + x) - (bBar + xBar)) ^ 2 := sq_nonneg _
  linarith [sq_add_sub_linearization_eq b x bBar xBar]

/-- Soundness of the bilinear SCA surrogate: any $(b, x, z)$ satisfying the linearized DC
inequality automatically satisfies $b x \ge z$. -/
theorem sca_bilinear_sound {b x z bBar xBar : ℝ}
    (hSca : 2 * (b + x) * (bBar + xBar) - (bBar + xBar) ^ 2 ≥ 2 * z + b ^ 2 + x ^ 2) :
    b * x ≥ z := by
  rw [mul_ge_iff_dc_sq]
  exact le_trans hSca (sq_add_linearization_le b x bBar xBar)

/-- Tightness at the expansion point: when $(\bar{b}, \bar{x}) = (b, x)$, the linearized DC
constraint holds if and only if $b x \ge z$. -/
theorem sca_bilinear_tight (b x z : ℝ) :
    2 * (b + x) * (b + x) - (b + x) ^ 2 ≥ 2 * z + b ^ 2 + x ^ 2 ↔ b * x ≥ z := by
  rw [mul_ge_iff_dc_sq]
  have hid : 2 * (b + x) * (b + x) - (b + x) ^ 2 = (b + x) ^ 2 := by ring
  rw [hid]

end BilinearDcSca

/-! ### Quadratic-over-Linear Perspective SCA Surrogate and Imperfect-CSI Extension -/

section PerspectiveSinrSca

/-- Rank-one channel matrix action $\boldsymbol{H} \boldsymbol{w} = (\boldsymbol{h}
\boldsymbol{h}^H) \boldsymbol{w} = \langle \boldsymbol{h}, \boldsymbol{w} \rangle
\boldsymbol{h}$. -/
noncomputable def rankOneChannelOp {N : ℕ} (h : EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  ⟪h, w⟫_ℂ • h

/-- Definitional unfolding of `rankOneChannelOp`. -/
@[simp, grind =] lemma rankOneChannelOp_def {N : ℕ} (h : EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) :
    rankOneChannelOp h w = ⟪h, w⟫_ℂ • h := rfl

/-- Hermitian bilinear form $\boldsymbol{w}_1^H \boldsymbol{H} \boldsymbol{w}_2 =
\overline{\langle \boldsymbol{h}, \boldsymbol{w}_1 \rangle}
\langle \boldsymbol{h}, \boldsymbol{w}_2 \rangle$. -/
theorem inner_rankOneChannelOp_eq {N : ℕ}
    (h w₁ w₂ : EuclideanSpace ℂ (Fin N)) :
    ⟪w₁, rankOneChannelOp h w₂⟫_ℂ = star ⟪h, w₁⟫_ℂ * ⟪h, w₂⟫_ℂ := by
  rw [rankOneChannelOp_def, inner_smul_right, mul_comm]
  congr 1
  exact (inner_conj_symm _ _).symm

/-- Quadratic form identity $\mathrm{Re}(\boldsymbol{w}^H \boldsymbol{H} \boldsymbol{w}) =
\|\langle \boldsymbol{h}, \boldsymbol{w} \rangle\|^2$. -/
theorem inner_rankOneChannelOp_self {N : ℕ}
    (h w : EuclideanSpace ℂ (Fin N)) :
    (⟪w, rankOneChannelOp h w⟫_ℂ).re = ‖⟪h, w⟫_ℂ‖ ^ 2 := by
  rw [inner_rankOneChannelOp_eq, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Exact perspective-quadratic remainder identity for the first-order linearization of
$\|\langle \boldsymbol{h}, \boldsymbol{w} \rangle\|^2 / \gamma$ around
$(\bar{\boldsymbol{w}}, \bar{\gamma})$. -/
theorem sinr_perspective_sub_linearization_eq {N : ℕ}
    (h w wBar : EuclideanSpace ℂ (Fin N)) {gamma gammaBar : ℝ}
    (hγ : gamma ≠ 0) (hγBar : gammaBar ≠ 0) :
    ‖⟪h, w⟫_ℂ‖ ^ 2 / gamma -
        (2 * (⟪w, rankOneChannelOp h wBar⟫_ℂ).re / gammaBar -
          gamma * (⟪wBar, rankOneChannelOp h wBar⟫_ℂ).re / gammaBar ^ 2) =
      ‖(gammaBar : ℂ) * ⟪h, w⟫_ℂ - (gamma : ℂ) * ⟪h, wBar⟫_ℂ‖ ^ 2 / (gamma * gammaBar ^ 2) := by
  set a : ℂ := ⟪h, w⟫_ℂ
  set b : ℂ := ⟪h, wBar⟫_ℂ
  have hCross : (⟪w, rankOneChannelOp h wBar⟫_ℂ).re = a.re * b.re + a.im * b.im := by
    rw [inner_rankOneChannelOp_eq, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    dsimp only [a, b]
    ring
  have hSelf : (⟪wBar, rankOneChannelOp h wBar⟫_ℂ).re = b.re ^ 2 + b.im ^ 2 := by
    rw [inner_rankOneChannelOp_self, Complex.sq_norm, Complex.normSq_apply]
    simp [b, sq]
  have hNormA : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hDiffRe : ((gammaBar : ℂ) * a - (gamma : ℂ) * b).re = gammaBar * a.re - gamma * b.re := by
    simp
  have hDiffIm : ((gammaBar : ℂ) * a - (gamma : ℂ) * b).im = gammaBar * a.im - gamma * b.im := by
    simp
  have hNormDiff : ‖(gammaBar : ℂ) * a - (gamma : ℂ) * b‖ ^ 2 =
      (gammaBar * a.re - gamma * b.re) ^ 2 + (gammaBar * a.im - gamma * b.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hDiffRe, hDiffIm]; simp [sq]
  rw [hCross, hSelf, hNormA, hNormDiff]
  have hγBar2 : gammaBar ^ 2 ≠ 0 := pow_ne_zero 2 hγBar
  field_simp [hγ, hγBar, hγBar2]
  ring

/-- Global minorization of the perspective quadratic $\|\langle \boldsymbol{h}, \boldsymbol{w}
\rangle\|^2 / \gamma$ by its first-order Taylor surrogate for $\gamma, \bar{\gamma} > 0$. -/
theorem sinr_perspective_linearization_le {N : ℕ}
    (h w wBar : EuclideanSpace ℂ (Fin N)) {gamma gammaBar : ℝ}
    (hγ : 0 < gamma) (hγBar : 0 < gammaBar) :
    2 * (⟪w, rankOneChannelOp h wBar⟫_ℂ).re / gammaBar -
        gamma * (⟪wBar, rankOneChannelOp h wBar⟫_ℂ).re / gammaBar ^ 2 ≤
      ‖⟪h, w⟫_ℂ‖ ^ 2 / gamma := by
  have hNonneg : 0 ≤
      ‖(gammaBar : ℂ) * ⟪h, w⟫_ℂ - (gamma : ℂ) * ⟪h, wBar⟫_ℂ‖ ^ 2 / (gamma * gammaBar ^ 2) := by
    positivity
  linarith [sinr_perspective_sub_linearization_eq h w wBar hγ.ne' hγBar.ne']

/-- Exactness of the perspective quadratic surrogate at the expansion point
$(\bar{\boldsymbol{w}}, \bar{\gamma}) = (\boldsymbol{w}, \gamma)$ when $\gamma \ne 0$. -/
theorem sinr_perspective_linearization_self {N : ℕ}
    (h w : EuclideanSpace ℂ (Fin N)) {gamma : ℝ} (hγ : gamma ≠ 0) :
    2 * (⟪w, rankOneChannelOp h w⟫_ℂ).re / gamma -
        gamma * (⟪w, rankOneChannelOp h w⟫_ℂ).re / gamma ^ 2 =
      ‖⟪h, w⟫_ℂ‖ ^ 2 / gamma := by
  have hRem := sinr_perspective_sub_linearization_eq h w w hγ hγ
  have hZero : (gamma : ℂ) * ⟪h, w⟫_ℂ - (gamma : ℂ) * ⟪h, w⟫_ℂ = 0 := sub_self _
  rw [hZero, norm_zero, zero_pow two_ne_zero, zero_div] at hRem
  linarith

/-- Soundness of the perfect-CSI SINR SCA surrogate: satisfying the linearized perspective
inequality implies $\gamma \le \gamma_{u,k,a,m}$. -/
theorem sca_sinr_surrogate_implies_sinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (wBar : EuclideanSpace ℂ (Fin N))
    {iAgg b gamma gammaBar : ℝ} (hi : 0 < iAgg) (hb : 0 < b)
    (hγ : 0 < gamma) (hγBar : 0 < gammaBar)
    (hSurr : (∑ k' ∈ groups.erase k, (⟪w k', rankOneChannelOp h (w k')⟫_ℂ).re) + iAgg * b ≤
      2 * (⟪w k, rankOneChannelOp h wBar⟫_ℂ).re / gammaBar -
        gamma * (⟪wBar, rankOneChannelOp h wBar⟫_ℂ).re / gammaBar ^ 2) :
    gamma ≤ userSinr groups k h w iAgg b := by
  have hsum : (∑ k' ∈ groups.erase k, (⟪w k', rankOneChannelOp h (w k')⟫_ℂ).re) =
      intraBeamInterferencePower groups k h w := by
    rw [intraBeamInterferencePower_def]
    exact Finset.sum_congr rfl fun k' _ ↦ inner_rankOneChannelOp_self h (w k')
  rw [hsum] at hSurr
  have hPersp := le_trans hSurr (sinr_perspective_linearization_le h (w k) wBar hγ hγBar)
  have hintra := intraBeamInterferencePower_nonneg groups k h w
  have hden : 0 < intraBeamInterferencePower groups k h w + iAgg * b := by positivity
  rw [userSinr_def, le_div_iff₀ hden]
  have hmul := (le_div_iff₀ hγ).mp hPersp
  linarith

/-- Soundness of the imperfect-CSI SINR SCA surrogate with estimation error variance
$\sigma_e^2 \ge 0$: adding $\sum_{k'} \sigma_e^2 \|\boldsymbol{w}_{k',a,m}\|^2$ to the
surrogate right-hand side guarantees $\gamma \le \gamma_{u,k,a,m}^{\mathrm{imp}}$. -/
theorem sca_imperfectCsi_sinr_surrogate_implies_sinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (wBar : EuclideanSpace ℂ (Fin N))
    {sigmaESq iAgg b gamma gammaBar : ℝ} (hσ : 0 ≤ sigmaESq) (hi : 0 < iAgg) (hb : 0 < b)
    (hγ : 0 < gamma) (hγBar : 0 < gammaBar)
    (hSurr : (∑ k' ∈ groups.erase k, (⟪w k', rankOneChannelOp h (w k')⟫_ℂ).re) +
        csiErrorInterferencePower groups w sigmaESq + iAgg * b ≤
      2 * (⟪w k, rankOneChannelOp h wBar⟫_ℂ).re / gammaBar -
        gamma * (⟪wBar, rankOneChannelOp h wBar⟫_ℂ).re / gammaBar ^ 2) :
    gamma ≤ imperfectCsiSinr groups k h w sigmaESq iAgg b := by
  have hsum : (∑ k' ∈ groups.erase k, (⟪w k', rankOneChannelOp h (w k')⟫_ℂ).re) =
      intraBeamInterferencePower groups k h w := by
    rw [intraBeamInterferencePower_def]
    exact Finset.sum_congr rfl fun k' _ ↦ inner_rankOneChannelOp_self h (w k')
  rw [hsum] at hSurr
  have hPersp := le_trans hSurr (sinr_perspective_linearization_le h (w k) wBar hγ hγBar)
  have hintra := intraBeamInterferencePower_nonneg groups k h w
  have herr := csiErrorInterferencePower_nonneg groups w hσ
  have hden : 0 < intraBeamInterferencePower groups k h w +
      csiErrorInterferencePower groups w sigmaESq + iAgg * b := by positivity
  rw [imperfectCsiSinr_def, le_div_iff₀ hden]
  have hmul := (le_div_iff₀ hγ).mp hPersp
  linarith

end PerspectiveSinrSca

/-! ### Approximated Convex Subproblem $\mathcal{P}_2''$ and Algorithm 2 Monotone Descent -/

section SubproblemP2DoublePrime

/-- Decision variables $(\boldsymbol{w}, \boldsymbol{b}, \boldsymbol{x}, \boldsymbol{\gamma},
\boldsymbol{z})$ of the convex SCA subproblem $\mathcal{P}_2''$. -/
structure P2DoublePrimeVars (β α κ : Type*) (N : ℕ) where
  /-- Multicast precoding vector $\boldsymbol{w}_{k,a,m} \in \mathbb{C}^N$. -/
  precoder : β → α → κ → EuclideanSpace ℂ (Fin N)
  /-- Frequency bandwidth $b_{a,m}$ allocated to AUG $a$ in spot beam $m$. -/
  bandwidth : β → α → ℝ
  /-- Auxiliary spectral-efficiency variable $x_{k,a,m}$. -/
  specEffAux : β → α → κ → ℝ
  /-- Auxiliary SINR lower-bound variable $\gamma_{k,a,m}$. -/
  sinrAux : β → α → κ → ℝ
  /-- Auxiliary effective rate lower-bound variable $z_{k,a,m}$. -/
  rateAux : β → α → κ → ℝ

/-- Projection of $\mathcal{P}_2''$ variables onto $\mathcal{P}_2'$ variables by forgetting
$\boldsymbol{x}$. -/
def P2DoublePrimeVars.toP2PrimeVars {β α κ : Type*} {N : ℕ}
    (vars : P2DoublePrimeVars β α κ N) : P2PrimeVars β α κ N where
  precoder := vars.precoder
  bandwidth := vars.bandwidth
  sinrAux := vars.sinrAux
  rateAux := vars.rateAux

/-- Feasibility predicate for the approximated convex subproblem $\mathcal{P}_2''$ expanded
around $(\bar{\boldsymbol{w}}, \bar{\boldsymbol{b}}, \bar{\boldsymbol{x}},
\bar{\boldsymbol{\gamma}})$. -/
def IsP2DoublePrimeFeasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (wBar : β → α → κ → EuclideanSpace ℂ (Fin N)) (bBar : β → α → ℝ)
    (xBar : β → α → κ → ℝ) (gammaBar : β → α → κ → ℝ)
    (vars : P2DoublePrimeVars β α κ N) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < vars.bandwidth m a) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      0 < vars.sinrAux m a k ∧ 0 < vars.rateAux m a k) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      vars.specEffAux m a k ≤ link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      2 * vars.rateAux m a k + vars.bandwidth m a ^ 2 + vars.specEffAux m a k ^ 2 ≤
        2 * (vars.bandwidth m a + vars.specEffAux m a k) * (bBar m a + xBar m a k) -
          (bBar m a + xBar m a k) ^ 2) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, ∀ u ∈ cfg.groupUsers m a k,
      (∑ k' ∈ (cfg.augGroups m a).erase k,
        (⟪vars.precoder m a k', rankOneChannelOp (link.channel m a k u)
          (vars.precoder m a k')⟫_ℂ).re) + link.iAgg m * vars.bandwidth m a ≤
        2 * (⟪vars.precoder m a k, rankOneChannelOp (link.channel m a k u)
          (wBar m a k)⟫_ℂ).re / gammaBar m a k -
          vars.sinrAux m a k * (⟪wBar m a k, rankOneChannelOp (link.channel m a k u)
            (wBar m a k)⟫_ℂ).re / gammaBar m a k ^ 2) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      link.minRateReq / vars.bandwidth m a ≤ link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖vars.precoder m a k‖ ^ 2) ≤
        link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, vars.bandwidth m a) ≤ link.totalBandwidth)

/-- Characterization of `IsP2DoublePrimeFeasible`. -/
@[simp, grind =] lemma isP2DoublePrimeFeasible_iff {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (wBar : β → α → κ → EuclideanSpace ℂ (Fin N)) (bBar : β → α → ℝ)
    (xBar : β → α → κ → ℝ) (gammaBar : β → α → κ → ℝ)
    (vars : P2DoublePrimeVars β α κ N) :
    IsP2DoublePrimeFeasible cfg link wBar bBar xBar gammaBar vars ↔
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < vars.bandwidth m a) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        0 < vars.sinrAux m a k ∧ 0 < vars.rateAux m a k) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        vars.specEffAux m a k ≤ link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        2 * vars.rateAux m a k + vars.bandwidth m a ^ 2 + vars.specEffAux m a k ^ 2 ≤
          2 * (vars.bandwidth m a + vars.specEffAux m a k) * (bBar m a + xBar m a k) -
            (bBar m a + xBar m a k) ^ 2) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, ∀ u ∈ cfg.groupUsers m a k,
        (∑ k' ∈ (cfg.augGroups m a).erase k,
          (⟪vars.precoder m a k', rankOneChannelOp (link.channel m a k u)
            (vars.precoder m a k')⟫_ℂ).re) + link.iAgg m * vars.bandwidth m a ≤
          2 * (⟪vars.precoder m a k, rankOneChannelOp (link.channel m a k u)
            (wBar m a k)⟫_ℂ).re / gammaBar m a k -
            vars.sinrAux m a k * (⟪wBar m a k, rankOneChannelOp (link.channel m a k u)
              (wBar m a k)⟫_ℂ).re / gammaBar m a k ^ 2) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        link.minRateReq / vars.bandwidth m a ≤ link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖vars.precoder m a k‖ ^ 2) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, vars.bandwidth m a) ≤ link.totalBandwidth) := Iff.rfl

/-- Surrogate worst-case delivery latency objective of $\mathcal{P}_2''$. -/
noncomputable def p2DoublePrimeObjective {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (bh : BackhaulConfig κ ι)
    (vars : P2DoublePrimeVars β α κ N) (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty) : ℝ :=
  p2PrimeObjective cfg bh vars.toP2PrimeVars hActive hUsers

/-- Definitional unfolding of `p2DoublePrimeObjective`. -/
@[simp, grind =] lemma p2DoublePrimeObjective_def {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι)
    (bh : BackhaulConfig κ ι) (vars : P2DoublePrimeVars β α κ N)
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty) :
    p2DoublePrimeObjective cfg bh vars hActive hUsers =
      p2PrimeObjective cfg bh vars.toP2PrimeVars hActive hUsers := rfl

/-- Inner-approximation soundness: every feasible point of $\mathcal{P}_2''$ (expanded around
positive $\bar{\gamma}_{k,a,m} > 0$) projects to a feasible point of $\mathcal{P}_2'$. -/
theorem IsP2DoublePrimeFeasible.toIsP2PrimeFeasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {wBar : β → α → κ → EuclideanSpace ℂ (Fin N)} {bBar : β → α → ℝ}
    {xBar : β → α → κ → ℝ} {gammaBar : β → α → κ → ℝ}
    {vars : P2DoublePrimeVars β α κ N} (hLink : IsRegularLinkConfig cfg link)
    (hγBar : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, 0 < gammaBar m a k)
    (hFeas : IsP2DoublePrimeFeasible cfg link wBar bBar xBar gammaBar vars) :
    IsP2PrimeFeasible cfg link vars.toP2PrimeVars := by
  refine ⟨hFeas.1, hFeas.2.1, ?_, ?_, ?_, hFeas.2.2.2.2.2.2.1, hFeas.2.2.2.2.2.2.2⟩
  · intro m hm a ha k hk
    have hbPos := hFeas.1 m hm a ha
    have hbx := sca_bilinear_sound (hFeas.2.2.2.1 m hm a ha k hk)
    have hxLe := hFeas.2.2.1 m hm a ha k hk
    dsimp only [P2DoublePrimeVars.toP2PrimeVars]
    calc vars.rateAux m a k
        ≤ vars.bandwidth m a * vars.specEffAux m a k := hbx
      _ ≤ vars.bandwidth m a * (link.phi * Real.logb 2 (1 + vars.sinrAux m a k)) :=
          mul_le_mul_of_nonneg_left hxLe hbPos.le
      _ = vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k) := by ring
  · intro m hm a ha k hk u huMem
    dsimp only [P2DoublePrimeVars.toP2PrimeVars]
    exact sca_sinr_surrogate_implies_sinr (cfg.augGroups m a) k (link.channel m a k u)
      (vars.precoder m a) (wBar m a k) (hLink.1 m hm) (hFeas.1 m hm a ha)
      (hFeas.2.1 m hm a ha k hk).1 (hγBar m hm a ha k hk)
      (hFeas.2.2.2.2.1 m hm a ha k hk u huMem)
  · intro m hm a ha k hk
    have hbPos := hFeas.1 m hm a ha
    dsimp only [P2DoublePrimeVars.toP2PrimeVars]
    have hmul := (div_le_iff₀ hbPos).mp (hFeas.2.2.2.2.2.1 m hm a ha k hk)
    calc link.minRateReq
        ≤ link.phi * Real.logb 2 (1 + vars.sinrAux m a k) * vars.bandwidth m a := hmul
      _ = vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k) := by ring

/-- Every feasible point of $\mathcal{P}_2''$ yields a feasible solution
$(\boldsymbol{w}, \boldsymbol{b})$ of $\mathcal{P}_2$. -/
theorem IsP2DoublePrimeFeasible.toIsP2Feasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {wBar : β → α → κ → EuclideanSpace ℂ (Fin N)} {bBar : β → α → ℝ}
    {xBar : β → α → κ → ℝ} {gammaBar : β → α → κ → ℝ}
    {vars : P2DoublePrimeVars β α κ N} (hLink : IsRegularLinkConfig cfg link)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hγBar : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, 0 < gammaBar m a k)
    (hFeas : IsP2DoublePrimeFeasible cfg link wBar bBar xBar gammaBar vars) :
    IsP2Feasible cfg link vars.precoder vars.bandwidth :=
  (hFeas.toIsP2PrimeFeasible hLink hγBar).toIsP2Feasible hLink hUsers

/-- True worst-case delivery latency never exceeds the $\mathcal{P}_2''$ surrogate objective at
any feasible point of $\mathcal{P}_2''$. -/
theorem IsP2DoublePrimeFeasible.latency_le_objective {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] {N : ℕ} {cfg : AugAssignment β α κ ι}
    {link : LinkConfig β α κ ι N} {bh : BackhaulConfig κ ι}
    {wBar : β → α → κ → EuclideanSpace ℂ (Fin N)} {bBar : β → α → ℝ}
    {xBar : β → α → κ → ℝ} {gammaBar : β → α → κ → ℝ}
    {vars : P2DoublePrimeVars β α κ N} {alloc : ResourceAllocation β α κ N}
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hLink : IsRegularLinkConfig cfg link) (hBh : IsRegularBackhaulConfig cfg bh)
    (hγBar : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, 0 < gammaBar m a k)
    (hFeas : IsP2DoublePrimeFeasible cfg link wBar bBar xBar gammaBar vars)
    (hw : alloc.precoder = vars.precoder) (hb : alloc.bandwidth = vars.bandwidth) :
    worstCaseDeliveryLatency cfg link bh alloc hActive hUsers ≤
      p2DoublePrimeObjective cfg bh vars hActive hUsers :=
  (hFeas.toIsP2PrimeFeasible hLink hγBar).latency_le_objective hActive hUsers hLink hBh hw hb

/-- Canonical augmentation of $\mathcal{P}_2'$ variables with spectral-efficiency variables
$x_{k,a,m} = z_{k,a,m} / b_{a,m}$. -/
noncomputable def P2PrimeVars.toP2DoublePrimeVars {β α κ : Type*} {N : ℕ}
    (vars : P2PrimeVars β α κ N) : P2DoublePrimeVars β α κ N where
  precoder := vars.precoder
  bandwidth := vars.bandwidth
  specEffAux := fun m a k ↦ vars.rateAux m a k / vars.bandwidth m a
  sinrAux := vars.sinrAux
  rateAux := vars.rateAux

/-- Self-feasibility: any feasible point of $\mathcal{P}_2'$ augmented with
$x_{k,a,m} = z_{k,a,m} / b_{a,m}$ is feasible for the convex subproblem $\mathcal{P}_2''$
expanded around itself. -/
theorem IsP2PrimeFeasible.self_feasible_p2DoublePrime {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {vars : P2PrimeVars β α κ N} (hFeas : IsP2PrimeFeasible cfg link vars) :
    IsP2DoublePrimeFeasible cfg link vars.precoder vars.bandwidth
      vars.toP2DoublePrimeVars.specEffAux vars.sinrAux vars.toP2DoublePrimeVars := by
  refine ⟨hFeas.1, hFeas.2.1, ?_, ?_, ?_, ?_, hFeas.2.2.2.2.2.1, hFeas.2.2.2.2.2.2⟩
  · intro m hm a ha k hk
    have hbPos := hFeas.1 m hm a ha
    dsimp only [P2PrimeVars.toP2DoublePrimeVars]
    rw [div_le_iff₀ hbPos]
    calc vars.rateAux m a k
        ≤ vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k) :=
          hFeas.2.2.1 m hm a ha k hk
      _ = link.phi * Real.logb 2 (1 + vars.sinrAux m a k) * vars.bandwidth m a := by ring
  · intro m hm a ha k hk
    have hbPos := hFeas.1 m hm a ha
    dsimp only [P2PrimeVars.toP2DoublePrimeVars]
    change 2 * vars.rateAux m a k + vars.bandwidth m a ^ 2 +
        (vars.rateAux m a k / vars.bandwidth m a) ^ 2 ≤
      2 * (vars.bandwidth m a + vars.rateAux m a k / vars.bandwidth m a) *
          (vars.bandwidth m a + vars.rateAux m a k / vars.bandwidth m a) -
        (vars.bandwidth m a + vars.rateAux m a k / vars.bandwidth m a) ^ 2
    rw [ge_iff_le.symm, sca_bilinear_tight, ge_iff_le, mul_div_cancel₀ _ hbPos.ne']
  · intro m hm a ha k hk u huMem
    have hγPos := (hFeas.2.1 m hm a ha k hk).1
    have hSinr := hFeas.2.2.2.1 m hm a ha k hk u huMem
    dsimp only [P2PrimeVars.toP2DoublePrimeVars]
    rw [sinr_perspective_linearization_self _ _ hγPos.ne']
    simp_rw [inner_rankOneChannelOp_self]
    rw [← intraBeamInterferencePower_def]
    rw [userSinr_def] at hSinr
    have hintra := intraBeamInterferencePower_nonneg (cfg.augGroups m a) k
      (link.channel m a k u) (vars.precoder m a)
    have hden : 0 < intraBeamInterferencePower (cfg.augGroups m a) k
        (link.channel m a k u) (vars.precoder m a) + link.iAgg m * vars.bandwidth m a := by
      by_contra hle
      have hdenLe : intraBeamInterferencePower (cfg.augGroups m a) k
          (link.channel m a k u) (vars.precoder m a) + link.iAgg m * vars.bandwidth m a ≤ 0 :=
        not_lt.mp hle
      have hdivNonpos : ‖⟪link.channel m a k u, vars.precoder m a k⟫_ℂ‖ ^ 2 /
          (intraBeamInterferencePower (cfg.augGroups m a) k (link.channel m a k u)
            (vars.precoder m a) + link.iAgg m * vars.bandwidth m a) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdenLe
      linarith
    rw [le_div_iff₀ hden] at hSinr
    rw [le_div_iff₀ hγPos]
    linarith
  · intro m hm a ha k hk
    have hbPos := hFeas.1 m hm a ha
    dsimp only [P2PrimeVars.toP2DoublePrimeVars]
    rw [div_le_iff₀ hbPos]
    calc link.minRateReq
        ≤ vars.bandwidth m a * link.phi * Real.logb 2 (1 + vars.sinrAux m a k) :=
          hFeas.2.2.2.2.1 m hm a ha k hk
      _ = link.phi * Real.logb 2 (1 + vars.sinrAux m a k) * vars.bandwidth m a := by ring

/-- Monotone descent and inner-approximation soundness of Algorithm 2: starting from any
feasible $\mathcal{P}_2'$ iterate `prev`, any feasible solution `curr` of $\mathcal{P}_2''$
expanded at `prev` whose objective does not exceed that of `prev.toP2DoublePrimeVars` is
feasible for $\mathcal{P}_2$ and satisfies $t^{(i)} \le t^{(i-1)}$. -/
theorem alg2_monotone_descent {β α κ ι : Type*} [DecidableEq β] [DecidableEq α] [DecidableEq κ]
    {N : ℕ} {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {bh : BackhaulConfig κ ι} {prev : P2PrimeVars β α κ N}
    {curr : P2DoublePrimeVars β α κ N} {alloc : ResourceAllocation β α κ N}
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hLink : IsRegularLinkConfig cfg link) (hBh : IsRegularBackhaulConfig cfg bh)
    (hPrev : IsP2PrimeFeasible cfg link prev)
    (hCurr : IsP2DoublePrimeFeasible cfg link prev.precoder prev.bandwidth
      prev.toP2DoublePrimeVars.specEffAux prev.sinrAux curr)
    (hOpt : p2DoublePrimeObjective cfg bh curr hActive hUsers ≤
      p2DoublePrimeObjective cfg bh prev.toP2DoublePrimeVars hActive hUsers)
    (hw : alloc.precoder = curr.precoder) (hb : alloc.bandwidth = curr.bandwidth) :
    IsP2Feasible cfg link curr.precoder curr.bandwidth ∧
      worstCaseDeliveryLatency cfg link bh alloc hActive hUsers ≤
        p2DoublePrimeObjective cfg bh curr hActive hUsers ∧
      p2DoublePrimeObjective cfg bh curr hActive hUsers ≤
        p2PrimeObjective cfg bh prev hActive hUsers := by
  have hγBar : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      0 < prev.sinrAux m a k := fun m hm a ha k hk ↦ (hPrev.2.1 m hm a ha k hk).1
  refine ⟨hCurr.toIsP2Feasible hLink hUsers hγBar,
    hCurr.latency_le_objective hActive hUsers hLink hBh hγBar hw hb, ?_⟩
  simpa [p2DoublePrimeObjective_def, P2PrimeVars.toP2DoublePrimeVars,
    P2DoublePrimeVars.toP2PrimeVars] using hOpt

/-- Non-vacuity witness: an explicit 2-beam, 2-stream, 5-group, 3-AUG configuration jointly
satisfying `IsAugAssignment`, `IsRegularLinkConfig`, `IsRegularBackhaulConfig`,
`IsP2PrimeFeasible`, `IsP2DoublePrimeFeasible`, and `IsP2Feasible`. -/
theorem exists_nontrivial_p2DoublePrimeFeasible :
    ∃ (cfg : AugAssignment (Fin 2) (Fin 2) (Fin 5) (Fin 6))
      (link : LinkConfig (Fin 2) (Fin 2) (Fin 5) (Fin 6) 2)
      (bh : BackhaulConfig (Fin 5) (Fin 6))
      (prev : P2PrimeVars (Fin 2) (Fin 2) (Fin 5) 2),
      IsAugAssignment 2 cfg ∧ IsRegularLinkConfig cfg link ∧
      IsRegularBackhaulConfig cfg bh ∧ IsP2PrimeFeasible cfg link prev ∧
      IsP2DoublePrimeFeasible cfg link prev.precoder prev.bandwidth
        prev.toP2DoublePrimeVars.specEffAux prev.sinrAux prev.toP2DoublePrimeVars ∧
      IsP2Feasible cfg link prev.precoder prev.bandwidth := by
  let cfg : AugAssignment (Fin 2) (Fin 2) (Fin 5) (Fin 6) :=
    { beams := Finset.univ, beamGroups := fun m ↦ if m = 0 then {0, 1} else {2, 3, 4},
      augs := fun m ↦ if m = 0 then {0} else Finset.univ,
      augGroups := fun m a ↦ if m = 0 then {0, 1} else if a = 0 then {2, 3} else {4},
      groupUsers := fun _ _ k ↦ if k = 0 then {0, 1} else {⟨k.val + 1, by omega⟩} }
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let chVec : Fin 5 → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k.val % 2 = 0 then b 0 else b 1
  let link : LinkConfig (Fin 2) (Fin 2) (Fin 5) (Fin 6) 2 :=
    { channel := fun _ _ k _ ↦ chVec k, iAgg := fun _ ↦ 1, phi := 1,
      totalBandwidth := 4, totalPower := 10, totalArea := 100, minRateReq := 1 / 2 }
  let bh : BackhaulConfig (Fin 5) (Fin 6) :=
    { fileSize := fun _ ↦ 10, cacheFraction := fun k ↦ if k = 0 then 1 else 1 / 2,
      userSlantDist := fun _ ↦ 600, gwSlantDist := 700, backhaulRate := 5, speedOfLight := 300 }
  have hAssign : IsAugAssignment 2 cfg := by
    refine ⟨by decide, Finset.univ_nonempty, ⟨0, Finset.mem_univ 0, ⟨0, by decide⟩⟩, ?_, ?_⟩
    · intro m _; fin_cases m
      · refine ⟨by ext k; simp [cfg], ?_, fun a ha ↦ ?_⟩
        · intro a₁ ha₁ a₂ ha₂ hne
          have h1 : a₁ = 0 := by simpa [cfg] using ha₁
          have h2 : a₂ = 0 := by simpa [cfg] using ha₂
          exact absurd (h1.trans h2.symm) hne
        · have ha0 : a = 0 := by simpa [cfg] using ha
          subst ha0; simp [cfg]
      · refine ⟨by ext k; fin_cases k <;> simp [cfg], ?_, fun a _ ↦ ?_⟩
        · intro a₁ _ a₂ _ hne; fin_cases a₁ <;> fin_cases a₂ <;>
            first | exact absurd rfl hne | (dsimp only [cfg]; decide)
        · fin_cases a <;> simp [cfg]
    · intro m _ a _ k _; fin_cases k <;> simp [cfg]
  have hRegLink : IsRegularLinkConfig cfg link := by
    refine ⟨fun _ _ ↦ by norm_num [link], by norm_num [link], by norm_num [link],
      by norm_num [link], by norm_num [link], by norm_num [link], by norm_num [link]⟩
  have hRegBh : IsRegularBackhaulConfig cfg bh := by
    refine ⟨fun _ _ _ _ _ _ ↦ by norm_num [bh], fun _ _ _ _ k _ ↦ ?_,
      fun _ _ _ _ _ _ _ _ ↦ by norm_num [bh], by norm_num [bh], by norm_num [bh],
      by norm_num [bh]⟩
    fin_cases k <;> simp [bh] <;> norm_num
  have hb_orth := orthonormal_iff_ite.mp b.orthonormal
  have hch_norm : ∀ k : Fin 5, ‖chVec k‖ ^ 2 = 1 := fun k ↦ by
    by_cases hk : k.val % 2 = 0 <;> simp [chVec, hk, b.orthonormal.1]
  have hch_inner : ∀ k : Fin 5, ‖⟪chVec k, chVec k⟫_ℂ‖ ^ 2 = 1 := fun k ↦ by
    by_cases hk : k.val % 2 = 0 <;> simp [chVec, hk]
  have hch_orth : ∀ k₁ k₂ : Fin 5, k₁.val % 2 ≠ k₂.val % 2 →
      ‖⟪chVec k₁, chVec k₂⟫_ℂ‖ ^ 2 = 0 := by
    intro k₁ k₂ hmod; by_cases h1 : k₁.val % 2 = 0 <;> by_cases h2 : k₂.val % 2 = 0
    · exact absurd (h1.trans h2.symm) hmod
    · simp [chVec, h1, h2, hb_orth]
    · simp [chVec, h1, h2, hb_orth]
    · omega
  have hAugMod : ∀ m a k k', k ∈ cfg.augGroups m a → k' ∈ cfg.augGroups m a → k' ≠ k →
      k.val % 2 ≠ k'.val % 2 := by dsimp only [cfg]; decide
  have hP2 : IsP2Feasible cfg link (fun _ _ k ↦ chVec k) (fun _ _ ↦ 1) := by
    refine ⟨fun _ _ _ _ ↦ by norm_num, ?_, ?_, ?_⟩
    · intro m hm a ha k hk
      refine ⟨hAssign.2.2.2.2 m hm a ha k hk, ?_⟩
      have hsinr : ∀ u, userSinr (cfg.augGroups m a) k (link.channel m a k u)
          chVec (link.iAgg m) 1 = 1 := by
        intro u; rw [userSinr_def]
        have hintra : intraBeamInterferencePower (cfg.augGroups m a) k
            (link.channel m a k u) chVec = 0 := by
          rw [intraBeamInterferencePower_def]; refine Finset.sum_eq_zero fun k' hk' ↦ hch_orth k k'
            (hAugMod m a k k' hk (Finset.mem_of_mem_erase hk') (Finset.ne_of_mem_erase hk'))
        rw [hch_inner k, hintra]; norm_num [link]
      have hmin : groupMinSinr (cfg.groupUsers m a k)
          (hAssign.2.2.2.2 m hm a ha k hk) (cfg.augGroups m a) k
          (link.channel m a k) chVec (link.iAgg m) 1 = 1 := by
        rw [groupMinSinr_def]
        have hfn : (fun u ↦ userSinr (cfg.augGroups m a) k (link.channel m a k u)
            chVec (link.iAgg m) 1) = fun _ ↦ 1 := by ext u; exact hsinr u
        rw [hfn]; exact Finset.inf'_const _ _
      rw [groupEffectiveRate_def, hmin]; norm_num [link]
    · intro m _; fin_cases m
      · rw [totalBeamGroupCount_def]; simp [cfg, hch_norm]; norm_num [link]
      · rw [totalBeamGroupCount_def]; simp [cfg, hch_norm, Fin.sum_univ_two]; norm_num [link]
    · intro m _; fin_cases m <;> simp [cfg] <;> norm_num [link]
  let prev := liftToP2PrimeVars cfg link (fun _ _ k ↦ chVec k) (fun _ _ ↦ 1) hAssign.2.2.2.2
  have hPrev : IsP2PrimeFeasible cfg link prev := hP2.toIsP2PrimeFeasible hRegLink hAssign.2.2.2.2
  exact ⟨cfg, link, bh, prev, hAssign, hRegLink, hRegBh, hPrev,
    hPrev.self_feasible_p2DoublePrime, hP2⟩

end SubproblemP2DoublePrime

end Papers.arxiv_2312_11127
