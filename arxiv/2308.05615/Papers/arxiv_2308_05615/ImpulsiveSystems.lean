module

public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

import TauCeti.Analysis.Semigroups.GrowthBound

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Averaged Dwell-Time Schedules and Infinite-Dimensional Linear Impulsive Systems

Formalizes the impulsive-system and dwell-time setup from Sections 2 and 4 of
Bivziuk–Dashkovskiy–Slynko (`arXiv:2308.05615`):
- Averaged dwell-time schedules `ADT` (`\eqref{ADT}`) and `ADT⁺`.
- Classical impulsive trajectories (`tvImpulsivePostJump`, `tvImpulsiveSol`, `impulsivePostJump`,
  `impulsiveSol`) for `\eqref{DEq-1}` and general time-varying impulsive systems (`\eqref{CS}`,
  `\eqref{CSbis}`, `\eqref{CS-1}`).
- Lyapunov stability (`IsImpulsiveLyapStable`), attractivity (`IsImpulsiveAttractive`), and
  asymptotic stability (`IsImpulsiveAsympStable`), plus compact-interval semigroup bounds.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter Set Topology TauCeti.Semigroups

/-! ### Averaged Dwell-Time Conditions (`\eqref{ADT}` and `ADT⁺`) -/

section ADTSchedule

/-- Averaged dwell-time (`ADT`) condition (`\eqref{ADT}`, `revision.tex:152-157`): `τ : ℕ → ℝ` is
strictly increasing with $\theta > 0$, $\chi_{\max} \in [0, \theta)$, and
$|\tau_k - \tau_0 - k\theta| \le \chi_{\max}$ for all $k \in \mathbb{Z}_+$. -/
def IsADTSchedule (τ : ℕ → ℝ) (θ χmax : ℝ) : Prop :=
  0 < θ ∧ 0 ≤ χmax ∧ χmax < θ ∧ StrictMono τ ∧
    ∀ k : ℕ, |τ k - τ 0 - (k : ℝ) * θ| ≤ χmax

/-- One-sided averaged dwell-time (`ADT⁺`) condition (`revision.tex:465-470`): `τ : ℕ → ℝ` is
strictly increasing with $\theta > 0$, $\chi_{\max} \ge 0$, and
$k\theta \le \tau_k - \tau_0 \le k\theta + \chi_{\max}$ for all $k \in \mathbb{Z}_+$. -/
def IsADTPlusSchedule (τ : ℕ → ℝ) (θ χmax : ℝ) : Prop :=
  0 < θ ∧ 0 ≤ χmax ∧ StrictMono τ ∧
    ∀ k : ℕ, (k : ℝ) * θ ≤ τ k - τ 0 ∧ τ k - τ 0 ≤ (k : ℝ) * θ + χmax

/-- Time deviation sequence $\chi_k := \tau_k - \tau_0 - k\theta$ (`revision.tex:375`). -/
def chiSeq (τ : ℕ → ℝ) (θ : ℝ) (k : ℕ) : ℝ := τ k - τ 0 - (k : ℝ) * θ

lemma isADTSchedule_iff (τ : ℕ → ℝ) (θ χmax : ℝ) :
    IsADTSchedule τ θ χmax ↔
      0 < θ ∧ 0 ≤ χmax ∧ χmax < θ ∧ StrictMono τ ∧
        ∀ k : ℕ, |τ k - τ 0 - (k : ℝ) * θ| ≤ χmax := by rfl

lemma isADTPlusSchedule_iff (τ : ℕ → ℝ) (θ χmax : ℝ) :
    IsADTPlusSchedule τ θ χmax ↔
      0 < θ ∧ 0 ≤ χmax ∧ StrictMono τ ∧
        ∀ k : ℕ, (k : ℝ) * θ ≤ τ k - τ 0 ∧ τ k - τ 0 ≤ (k : ℝ) * θ + χmax := by rfl

lemma chiSeq_def (τ : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    chiSeq τ θ k = τ k - τ 0 - (k : ℝ) * θ := by rfl

@[simp]
lemma chiSeq_zero (τ : ℕ → ℝ) (θ : ℝ) : chiSeq τ θ 0 = 0 := by simp [chiSeq]

namespace IsADTSchedule

variable {τ : ℕ → ℝ} {θ χmax : ℝ}

lemma theta_pos (h : IsADTSchedule τ θ χmax) : 0 < θ := h.1
lemma chiMax_nonneg (h : IsADTSchedule τ θ χmax) : 0 ≤ χmax := h.2.1
lemma chiMax_lt (h : IsADTSchedule τ θ χmax) : χmax < θ := h.2.2.1
lemma strictMono (h : IsADTSchedule τ θ χmax) : StrictMono τ := h.2.2.2.1
lemma abs_chiSeq_le (h : IsADTSchedule τ θ χmax) (k : ℕ) : |chiSeq τ θ k| ≤ χmax := h.2.2.2.2 k

lemma step_pos (h : IsADTSchedule τ θ χmax) (k : ℕ) : 0 < τ (k + 1) - τ k :=
  sub_pos.mpr (h.strictMono (Nat.lt_succ_self k))

lemma step_le (h : IsADTSchedule τ θ χmax) (k : ℕ) : τ (k + 1) - τ k ≤ θ + 2 * χmax := by
  have hk := abs_le.mp (h.abs_chiSeq_le k)
  have hk1 := abs_le.mp (h.abs_chiSeq_le (k + 1))
  simp only [chiSeq_def, Nat.cast_add, Nat.cast_one] at hk hk1
  linarith

lemma tendsto_atTop (h : IsADTSchedule τ θ χmax) : Tendsto τ atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - (τ 0 - χmax)) / θ)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := (abs_le.mp (h.abs_chiSeq_le k)).1
  rw [chiSeq_def] at h1
  have hk' : b - (τ 0 - χmax) < (k : ℝ) * θ :=
    (div_lt_iff₀ h.theta_pos).mp (hN.trans_le (Nat.cast_le.mpr hk))
  linarith

end IsADTSchedule

namespace IsADTPlusSchedule

variable {τ : ℕ → ℝ} {θ χmax : ℝ}

lemma theta_pos (h : IsADTPlusSchedule τ θ χmax) : 0 < θ := h.1
lemma chiMax_nonneg (h : IsADTPlusSchedule τ θ χmax) : 0 ≤ χmax := h.2.1
lemma strictMono (h : IsADTPlusSchedule τ θ χmax) : StrictMono τ := h.2.2.1

lemma chiSeq_nonneg (h : IsADTPlusSchedule τ θ χmax) (k : ℕ) : 0 ≤ chiSeq τ θ k := by
  rw [chiSeq_def]; linarith [(h.2.2.2 k).1]

lemma chiSeq_le (h : IsADTPlusSchedule τ θ χmax) (k : ℕ) : chiSeq τ θ k ≤ χmax := by
  rw [chiSeq_def]; linarith [(h.2.2.2 k).2]

lemma step_pos (h : IsADTPlusSchedule τ θ χmax) (k : ℕ) : 0 < τ (k + 1) - τ k :=
  sub_pos.mpr (h.strictMono (Nat.lt_succ_self k))

lemma step_le (h : IsADTPlusSchedule τ θ χmax) (k : ℕ) : τ (k + 1) - τ k ≤ θ + χmax := by
  have h1 := h.chiSeq_nonneg k
  have h2 := h.chiSeq_le (k + 1)
  simp only [chiSeq_def, Nat.cast_add, Nat.cast_one] at h1 h2
  linarith

lemma tendsto_atTop (h : IsADTPlusSchedule τ θ χmax) : Tendsto τ atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - τ 0) / θ)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := (h.2.2.2 k).1
  have hk' : b - τ 0 < (k : ℝ) * θ :=
    (div_lt_iff₀ h.theta_pos).mp (hN.trans_le (Nat.cast_le.mpr hk))
  linarith

end IsADTPlusSchedule

end ADTSchedule

/-! ### Impulsive Trajectories and Stability (`\eqref{DEq-1}`, `\eqref{CS}`) -/

section ImpulsiveSystems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Domain-preservation hypothesis for a jump operator sequence `J : ℕ → X →ₗ.[ℝ] X` relative
to a semigroup `S`. -/
def JumpPreservesDomain (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X) : Prop :=
  ∀ k : ℕ, ∀ x ∈ S.domain, ∃ hx : x ∈ (J k).domain, J k ⟨x, hx⟩ ∈ S.domain

lemma jumpPreservesDomain_iff (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X) :
    JumpPreservesDomain S J ↔
      ∀ k : ℕ, ∀ x ∈ S.domain, ∃ hx : x ∈ (J k).domain, J k ⟨x, hx⟩ ∈ S.domain := by rfl

lemma JumpPreservesDomain.apply {S : StronglyContinuousSemigroup X} {J : ℕ → X →ₗ.[ℝ] X}
    (hJ : JumpPreservesDomain S J) (k : ℕ) {x : X} (hx : x ∈ S.domain) :
    ∃ h : x ∈ (J k).domain, J k ⟨x, h⟩ ∈ S.domain :=
  hJ k x hx

lemma jumpPreservesDomain_const {S : StronglyContinuousSemigroup X} {B : X →ₗ.[ℝ] X}
    (hB : ∀ x ∈ S.domain, ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ ∈ S.domain) :
    JumpPreservesDomain S (fun _ ↦ B) := fun _ ↦ hB

lemma exists_le_tau_succ {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop) (t : ℝ) :
    ∃ k : ℕ, t ≤ τ (k + 1) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hτ_top t).exists_forall_of_atTop
  exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩

/-- Unique interval index `k` with `τ k < t ≤ τ (k + 1)` when `τ 0 < t`. -/
def impulseIdx {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop) (t : ℝ) : ℕ :=
  @Nat.find (fun k : ℕ ↦ t ≤ τ (k + 1)) (Classical.decPred _) (exists_le_tau_succ hτ_top t)

lemma le_tau_impulseIdx_succ {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop) (t : ℝ) :
    t ≤ τ (impulseIdx hτ_top t + 1) :=
  @Nat.find_spec (fun k : ℕ ↦ t ≤ τ (k + 1)) (Classical.decPred _) (exists_le_tau_succ hτ_top t)

lemma tau_impulseIdx_lt {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop) {t : ℝ} (ht : τ 0 < t) :
    τ (impulseIdx hτ_top t) < t := by
  by_cases h0 : impulseIdx hτ_top t = 0
  · rwa [h0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hm]
    have hlt : m < impulseIdx hτ_top t := hm ▸ Nat.lt_succ_self m
    have hnot : ¬ t ≤ τ (m + 1) :=
      @Nat.find_min (fun k : ℕ ↦ t ≤ τ (k + 1)) (Classical.decPred _)
        (exists_le_tau_succ hτ_top t) m hlt
    exact lt_of_not_ge hnot

lemma impulseIdx_eq_of_mem_Ioc {τ : ℕ → ℝ} (hτ : StrictMono τ) (hτ_top : Tendsto τ atTop atTop)
    {k : ℕ} {t : ℝ} (hlt : τ k < t) (hle : t ≤ τ (k + 1)) : impulseIdx hτ_top t = k := by
  have hle_k : impulseIdx hτ_top t ≤ k :=
    @Nat.find_min' (fun m : ℕ ↦ t ≤ τ (m + 1)) (Classical.decPred _)
      (exists_le_tau_succ hτ_top t) k hle
  by_contra hne
  have hlt_k : impulseIdx hτ_top t < k := lt_of_le_of_ne hle_k hne
  have hτ_le : τ (impulseIdx hτ_top t + 1) ≤ τ k := hτ.monotone (Nat.succ_le_of_lt hlt_k)
  exact absurd (le_tau_impulseIdx_succ hτ_top t) (not_le_of_gt (lt_of_le_of_lt hτ_le hlt))

/-- Post-jump state sequence $x(\tau_k^+)$ in $D(A)$ for a time-varying impulsive system with
semigroup `S`, jump operators `J`, and impulse times `τ`. -/
def tvImpulsivePostJump (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (x₀ : S.domain) : ℕ → S.domain
  | 0 => x₀
  | k + 1 =>
    let pre : X := S.realOperator (τ (k + 1) - τ k) (tvImpulsivePostJump S J hJ τ x₀ k : X)
    have hpre : pre ∈ S.domain :=
      S.realOperator_mem_domain (tvImpulsivePostJump S J hJ τ x₀ k).2
    ⟨J k ⟨pre, (hJ.apply k hpre).1⟩, (hJ.apply k hpre).2⟩

@[simp]
lemma tvImpulsivePostJump_zero (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (x₀ : S.domain) :
    tvImpulsivePostJump S J hJ τ x₀ 0 = x₀ := by rfl

lemma tvImpulsivePostJump_succ (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (x₀ : S.domain) (k : ℕ) :
    (tvImpulsivePostJump S J hJ τ x₀ (k + 1) : X) =
      J k ⟨S.realOperator (τ (k + 1) - τ k) (tvImpulsivePostJump S J hJ τ x₀ k : X),
        (hJ.apply k (S.realOperator_mem_domain (tvImpulsivePostJump S J hJ τ x₀ k).2)).1⟩ := by
  rfl

/-- Classical trajectory $x(t)$ for a time-varying impulsive system `\eqref{CS}` / `\eqref{DEq-1}`
starting from $x(\tau_0^+) = x_0 \in D(A)$, left-continuous on $(\tau_0, \infty)$ with
$x(t) = T_{t - \tau_k} x(\tau_k^+)$ for $t \in (\tau_k, \tau_{k+1}]$. -/
def tvImpulsiveSol (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop)
    (x₀ : S.domain) (t : ℝ) : X :=
  if t ≤ τ 0 then (x₀ : X)
  else S.realOperator (t - τ (impulseIdx hτ_top t))
    (tvImpulsivePostJump S J hJ τ x₀ (impulseIdx hτ_top t) : X)

lemma tvImpulsiveSol_apply_tau_zero (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop)
    (x₀ : S.domain) : tvImpulsiveSol S J hJ τ hτ_top x₀ (τ 0) = x₀ := by
  simp [tvImpulsiveSol]

lemma tvImpulsiveSol_apply_Ioc (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) {τ : ℕ → ℝ} (hτ : StrictMono τ)
    (hτ_top : Tendsto τ atTop atTop) (x₀ : S.domain) {k : ℕ} {t : ℝ}
    (hlt : τ k < t) (hle : t ≤ τ (k + 1)) :
    tvImpulsiveSol S J hJ τ hτ_top x₀ t =
      S.realOperator (t - τ k) (tvImpulsivePostJump S J hJ τ x₀ k : X) := by
  have ht0 : ¬ t ≤ τ 0 := not_le_of_gt (lt_of_le_of_lt (hτ.monotone (Nat.zero_le k)) hlt)
  simp only [tvImpulsiveSol, ht0, ↓reduceIte, impulseIdx_eq_of_mem_Ioc hτ hτ_top hlt hle]

lemma tvImpulsiveSol_mem_domain (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop)
    (x₀ : S.domain) (t : ℝ) : tvImpulsiveSol S J hJ τ hτ_top x₀ t ∈ S.domain := by
  by_cases ht : t ≤ τ 0
  · simp [tvImpulsiveSol, ht, x₀.2]
  · simp only [tvImpulsiveSol, ht, ↓reduceIte]
    exact S.realOperator_mem_domain (tvImpulsivePostJump S J hJ τ x₀ (impulseIdx hτ_top t)).2

theorem tvImpulsiveSol_hasDerivAt_Ioo [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) {τ : ℕ → ℝ} (hτ : StrictMono τ)
    (hτ_top : Tendsto τ atTop atTop) (x₀ : S.domain) {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo (τ k) (τ (k + 1))) :
    HasDerivAt (tvImpulsiveSol S J hJ τ hτ_top x₀)
      (S.generator ⟨tvImpulsiveSol S J hJ τ hτ_top x₀ t, by
        rw [S.generator_domain]
        exact tvImpulsiveSol_mem_domain S J hJ τ hτ_top x₀ t⟩) t := by
  set xk := tvImpulsivePostJump S J hJ τ x₀ k
  have hcl := S.isClassicalSolution_realOperator xk
  have hu : 0 < t - τ k := sub_pos.mpr ht.1
  have hdv := hcl.hasDerivWithinAt hu.le
  have h_open : Set.Ioi (0 : ℝ) ∈ 𝓝 (t - τ k) := isOpen_Ioi.mem_nhds hu
  have hdv_at : HasDerivAt (fun s : ℝ ↦ S.realOperator s (xk : X))
      (S.generator ⟨S.realOperator (t - τ k) (xk : X), by
        rw [S.generator_domain]; exact S.realOperator_mem_domain xk.2⟩) (t - τ k) :=
    hdv.hasDerivAt (Filter.mem_of_superset h_open Set.Ioi_subset_Ici_self)
  have hcomp : HasDerivAt (fun s : ℝ ↦ S.realOperator (s - τ k) (xk : X))
      (S.generator ⟨S.realOperator (t - τ k) (xk : X), by
        rw [S.generator_domain]; exact S.realOperator_mem_domain xk.2⟩) t := by
    simpa [Function.comp_def] using hdv_at.scomp t ((hasDerivAt_id t).sub_const (τ k))
  have hev : tvImpulsiveSol S J hJ τ hτ_top x₀ =ᶠ[𝓝 t]
      fun s : ℝ ↦ S.realOperator (s - τ k) (xk : X) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact tvImpulsiveSol_apply_Ioc S J hJ hτ hτ_top x₀ hs.1 hs.2.le
  have heq_t := tvImpulsiveSol_apply_Ioc S J hJ hτ hτ_top x₀ ht.1 ht.2.le
  have hcongr := hcomp.congr_of_eventuallyEq hev
  convert hcongr using 1
  congr 1; exact Subtype.ext heq_t

theorem tvImpulsiveSol_tendsto_right_zero [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) {τ : ℕ → ℝ} (hτ : StrictMono τ)
    (hτ_top : Tendsto τ atTop atTop) (x₀ : S.domain) :
    Tendsto (tvImpulsiveSol S J hJ τ hτ_top x₀) (𝓝[>] (τ 0)) (𝓝 (x₀ : X)) := by
  have hcont : Tendsto (fun s : ℝ ↦ S.realOperator (s - τ 0) (x₀ : X)) (𝓝[>] (τ 0))
      (𝓝 (x₀ : X)) := by
    have h0 : S.realOperator 0 (x₀ : X) = (x₀ : X) := S.realOperator_zero_apply x₀
    have hsub0 : Tendsto (fun s : ℝ ↦ s - τ 0) (𝓝 (τ 0)) (𝓝 0) := by
      simpa [sub_self] using (continuous_sub_right (τ 0)).tendsto (τ 0)
    have ht0 : Tendsto (fun s : ℝ ↦ s - τ 0) (𝓝[>] (τ 0)) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ ↦ s - τ 0)
        (hsub0.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s (hs : τ 0 < s) ↦ sub_nonneg.mpr hs.le)
    have htend := (S.realOperator_continuousOn_Ici x₀ 0 Set.self_mem_Ici).tendsto.comp ht0
    rwa [h0] at htend
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (hτ (Nat.zero_lt_succ 0))] with s hs
  exact (tvImpulsiveSol_apply_Ioc S J hJ hτ hτ_top x₀ hs.1 hs.2.le).symm

theorem tvImpulsiveSol_tendsto_right_succ [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) {τ : ℕ → ℝ} (hτ : StrictMono τ)
    (hτ_top : Tendsto τ atTop atTop) (x₀ : S.domain) (k : ℕ) :
    Tendsto (tvImpulsiveSol S J hJ τ hτ_top x₀) (𝓝[>] (τ (k + 1)))
      (𝓝 (tvImpulsivePostJump S J hJ τ x₀ (k + 1) : X)) := by
  set xk1 := tvImpulsivePostJump S J hJ τ x₀ (k + 1)
  have hcont : Tendsto (fun s : ℝ ↦ S.realOperator (s - τ (k + 1)) (xk1 : X))
      (𝓝[>] (τ (k + 1))) (𝓝 (xk1 : X)) := by
    have h0 : S.realOperator 0 (xk1 : X) = (xk1 : X) := S.realOperator_zero_apply xk1
    have hsubk : Tendsto (fun s : ℝ ↦ s - τ (k + 1)) (𝓝 (τ (k + 1))) (𝓝 0) := by
      simpa [sub_self] using (continuous_sub_right (τ (k + 1))).tendsto (τ (k + 1))
    have htk1 : Tendsto (fun s : ℝ ↦ s - τ (k + 1)) (𝓝[>] (τ (k + 1))) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ ↦ s - τ (k + 1))
        (hsubk.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s (hs : τ (k + 1) < s) ↦ sub_nonneg.mpr hs.le)
    have htend := (S.realOperator_continuousOn_Ici xk1 0 Set.self_mem_Ici).tendsto.comp htk1
    rwa [h0] at htend
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (hτ (Nat.lt_succ_self (k + 1)))] with s hs
  exact (tvImpulsiveSol_apply_Ioc S J hJ hτ hτ_top x₀ hs.1 hs.2.le).symm

/-- Constant-jump impulsive trajectory (`\eqref{DEq-1}`) with semigroup `S`, jump operator `B`,
and impulse times `τ`. -/
def impulsivePostJump (S : StronglyContinuousSemigroup X) (B : X →ₗ.[ℝ] X)
    (hB : ∀ x ∈ S.domain, ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ ∈ S.domain)
    (τ : ℕ → ℝ) (x₀ : S.domain) : ℕ → S.domain :=
  tvImpulsivePostJump S (fun _ ↦ B) (jumpPreservesDomain_const hB) τ x₀

/-- Classical solution of the original impulsive system `\eqref{DEq-1}` starting at
$x(\tau_0^+) = x_0 \in D(A)$. -/
def impulsiveSol (S : StronglyContinuousSemigroup X) (B : X →ₗ.[ℝ] X)
    (hB : ∀ x ∈ S.domain, ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ ∈ S.domain)
    (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop) (x₀ : S.domain) (t : ℝ) : X :=
  tvImpulsiveSol S (fun _ ↦ B) (jumpPreservesDomain_const hB) τ hτ_top x₀ t

lemma impulsivePostJump_def (S : StronglyContinuousSemigroup X) (B : X →ₗ.[ℝ] X)
    (hB : ∀ x ∈ S.domain, ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ ∈ S.domain)
    (τ : ℕ → ℝ) (x₀ : S.domain) :
    impulsivePostJump S B hB τ x₀ =
      tvImpulsivePostJump S (fun _ ↦ B) (jumpPreservesDomain_const hB) τ x₀ := by rfl

lemma impulsiveSol_def (S : StronglyContinuousSemigroup X) (B : X →ₗ.[ℝ] X)
    (hB : ∀ x ∈ S.domain, ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ ∈ S.domain)
    (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop) (x₀ : S.domain) :
    impulsiveSol S B hB τ hτ_top x₀ =
      tvImpulsiveSol S (fun _ ↦ B) (jumpPreservesDomain_const hB) τ hτ_top x₀ := by rfl

/-- Lyapunov stability for the impulsive system `(S, J, τ)` on initial data $x_0 \in D(A)$. -/
def IsImpulsiveLyapStable (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₀ : S.domain, ‖(x₀ : X)‖ < δ →
    ∀ t : ℝ, τ 0 ≤ t → ‖tvImpulsiveSol S J hJ τ hτ_top x₀ t‖ < ε

/-- Attractivity for the impulsive system `(S, J, τ)` on initial data $x_0 \in D(A)$. -/
def IsImpulsiveAttractive (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop) : Prop :=
  ∀ x₀ : S.domain, Tendsto (tvImpulsiveSol S J hJ τ hτ_top x₀) atTop (𝓝 0)

/-- Asymptotic stability for the impulsive system `(S, J, τ)` on $D(A)$ (Lyapunov stability
together with attractivity). -/
def IsImpulsiveAsympStable (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop) : Prop :=
  IsImpulsiveLyapStable S J hJ τ hτ_top ∧ IsImpulsiveAttractive S J hJ τ hτ_top

lemma isImpulsiveAsympStable_iff (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop) :
    IsImpulsiveAsympStable S J hJ τ hτ_top ↔
      IsImpulsiveLyapStable S J hJ τ hτ_top ∧ IsImpulsiveAttractive S J hJ τ hτ_top := by rfl

lemma isImpulsiveLyapStable_iff (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop) :
    IsImpulsiveLyapStable S J hJ τ hτ_top ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ : S.domain, ‖(x₀ : X)‖ < δ →
        ∀ t : ℝ, τ 0 ≤ t → ‖tvImpulsiveSol S J hJ τ hτ_top x₀ t‖ < ε := by rfl

lemma isImpulsiveAttractive_iff (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop) :
    IsImpulsiveAttractive S J hJ τ hτ_top ↔
      ∀ x₀ : S.domain, Tendsto (tvImpulsiveSol S J hJ τ hτ_top x₀) atTop (𝓝 0) := by rfl

theorem norm_postJump_le_of_forall_lt [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (J : ℕ → X →ₗ.[ℝ] X)
    (hJ : JumpPreservesDomain S J) {τ : ℕ → ℝ} (hτ : StrictMono τ)
    (hτ_top : Tendsto τ atTop atTop) (x₀ : S.domain) {ε : ℝ}
    (hε : ∀ t : ℝ, τ 0 ≤ t → ‖tvImpulsiveSol S J hJ τ hτ_top x₀ t‖ ≤ ε) (k : ℕ) :
    ‖(tvImpulsivePostJump S J hJ τ x₀ k : X)‖ ≤ ε := by
  cases k with
  | zero =>
    simpa [tvImpulsiveSol_apply_tau_zero] using hε (τ 0) le_rfl
  | succ k =>
    have htend := (tvImpulsiveSol_tendsto_right_succ S J hJ hτ hτ_top x₀ k).norm
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : τ (k + 1) < s)
    exact hε s ((hτ.monotone (Nat.zero_le (k + 1))).trans hs.le)

theorem norm_postJump_eventually_lt_of_attractive [CompleteSpace X]
    (S : StronglyContinuousSemigroup X)
    (J : ℕ → X →ₗ.[ℝ] X) (hJ : JumpPreservesDomain S J) {τ : ℕ → ℝ} (hτ : StrictMono τ)
    (hτ_top : Tendsto τ atTop atTop) (x₀ : S.domain)
    (hatt : Tendsto (tvImpulsiveSol S J hJ τ hτ_top x₀) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ‖(tvImpulsivePostJump S J hJ τ x₀ k : X)‖ < η := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hatt) (η / 2) (half_pos hη)
  obtain ⟨k₀, hk₀⟩ := (tendsto_atTop.mp hτ_top T).exists_forall_of_atTop
  refine ⟨k₀ + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hTm : T ≤ τ (m + 1) := hk₀ (m + 1) (by omega)
  have htend := (tvImpulsiveSol_tendsto_right_succ S J hJ hτ hτ_top x₀ m).norm
  have hle : ‖(tvImpulsivePostJump S J hJ τ x₀ (m + 1) : X)‖ ≤ η / 2 := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : τ (m + 1) < s)
    simpa [dist_zero_right] using (hT s (hTm.trans hs.le)).le
  linarith

/-- Uniform operator-norm bound $\sup_{t \in [0, T]} \|T_t\| < \infty$ on compact time intervals
for any $C_0$-semigroup (`revision.tex:441`). -/
theorem exists_norm_realOperator_le_on_Icc [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ‖S.realOperator t‖ ≤ M := by
  obtain ⟨ω, M₀, hb⟩ := S.existsGrowthBound
  refine ⟨M₀ * Real.exp (max ω 0 * T), ?_, fun t ht ↦ ?_⟩
  · have h1 := hb.one_le
    have h2 : 1 ≤ Real.exp (max ω 0 * T) :=
      Real.one_le_exp (mul_nonneg (le_max_right ω 0) hT)
    nlinarith
  · exact hb.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2

end ImpulsiveSystems

end Papers.arxiv_2308_05615
end
