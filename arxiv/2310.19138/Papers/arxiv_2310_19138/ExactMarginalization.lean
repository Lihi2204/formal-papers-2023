module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouman Khan, Kangle Mu, Mehrdad Moharrami,
   Vijay Subramanian, "Backward and Forward Inference in Interacting Independent-Cascade
   Processes: A Scalable and Convergent Message-Passing Approach", arXiv:2310.19138 (v1),
   https://arxiv.org/abs/2310.19138v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2310_19138.FactorKernels

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Exact Marginalization, Within-Factor Optimization, and Support Reduction

This module formalizes Section III and Appendix B of the interacting two-process
independent-cascade inference framework: mutual independence and marginals of `(X^(0), W, D)`,
simple-path witnesses and worst-case / acyclic diameter bounds for infection times, uniqueness
of the infection-time consistency fixed point, within-factor optimization via relative-timing
signs, algebraic elimination of `D` (Claim 1 and Appendix B), and exact `W`-support reduction
to the finite domains of `globalGamma` and `globalGammaPrime`, proved under standard Lean axioms.

## Source correspondence

* Section `sec:map`: `eq:px0wd`, `eq:px0`, `eq:pw`, `eq:pd`, `eq:pt`, `eq:po`, `eq:px0_1`,
  `eq:fti2`, `eq:siji`, `eq:px0_2`, `claim:getridofd` (`eq:px0_3`), `eq:gammai:largerws`,
  `eq:px0_4`.
* Appendix `app:getridofd`: `sum_activationProb_eq_psiDirProc` (`eqr:claim1:psi`),
  `sum_edgeActivationKernel_eq_psiDir`, `sum_fullActivationKernel_eq_prod_psiUndirEdge`.
* Section `sec:inference_1`: `eq:posteriorbeliefs` (`globalGamma` network, node, and
  infection-time posteriors).
* Section `sec:inference_2`: `eq:p'xi0` and `eq:posteriorbeliefs_2` (`globalGammaPrime` joint
  and resampled posteriors).
* Section `sec:disc`: `infectionTime_le_component_card_sub_one` and
  `infectionTime_le_component_diam_of_isAcyclic`.
-/

namespace Papers.arxiv_2310_19138

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

public section

/-! ### 1. Basic Random-Variable Marginals and Mutual Independence -/

private def sampleEquiv (V : Type*) (G : SimpleGraph V) :
    DiffusionSample V G ≃ (V → Finset CascadeProcess) × ℕ ×
      (G.Dart → CascadeProcess → Bool → TransferDuration) × (V → Finset CascadeProcess) :=
  ⟨fun ω ↦ (ω.init, ω.obsTime, ω.delays, ω.snapshot), fun q ↦ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩,
    fun ω ↦ by cases ω; rfl, fun q ↦ by rcases q with ⟨_, _, _, _⟩; rfl⟩

section BasicRVs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (P_X0 : PMF (V → Finset CascadeProcess))
  (P_W : PMF ℕ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
  (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
  (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))

private theorem diffusionMeasure_setOf_init_obsTime_delays
    (pX : (V → Finset CascadeProcess) → Prop) [DecidablePred pX]
    (pW : ℕ → Prop) [DecidablePred pW]
    (pD : (G.Dart → CascadeProcess → Bool → TransferDuration) → Prop) [DecidablePred pD] :
    diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | pX ω.init ∧ pW ω.obsTime ∧ pD ω.delays} =
      (∑' x0, if pX x0 then P_X0 x0 else 0) * (∑' w, if pW w then P_W w else 0) *
        (∑' d, if pD d then activationPMF G lam hlam d else 0) := by
  let E : Set (DiffusionSample V G) := {ω | pX ω.init ∧ pW ω.obsTime ∧ pD ω.delays}
  rw [diffusionMeasure_apply, ← (sampleEquiv V G).symm.tsum_eq, tsum_prod']
  have hstep (x0 w d) : (∑' xTilde, E.indicator (diffusionPMF G P_X0 P_W lam hlam P_obs)
        ((sampleEquiv V G).symm (x0, w, d, xTilde))) =
      ((if pX x0 then P_X0 x0 else 0) * (if pW w then P_W w else 0)) *
        (if pD d then activationPMF G lam hlam d else 0) := by
    rw [show (fun xTilde ↦ E.indicator (diffusionPMF G P_X0 P_W lam hlam P_obs)
          ((sampleEquiv V G).symm (x0, w, d, xTilde))) =
        fun xTilde ↦ (((if pX x0 then P_X0 x0 else 0) * (if pW w then P_W w else 0)) *
          (if pD d then activationPMF G lam hlam d else 0)) *
          obsSnapshotPMF P_obs (icState G x0 d w) xTilde from funext fun xTilde ↦ by
        by_cases hx : pX x0 <;> by_cases hw' : pW w <;> by_cases hd' : pD d <;>
          simp [E, sampleEquiv, Set.indicator, hx, hw', hd', mul_assoc],
      ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hw (x0 w) : (∑' q, E.indicator (diffusionPMF G P_X0 P_W lam hlam P_obs)
        ((sampleEquiv V G).symm (x0, w, q))) =
      ((if pX x0 then P_X0 x0 else 0) * (if pW w then P_W w else 0)) *
        ∑' d, if pD d then activationPMF G lam hlam d else 0 := by
    rw [tsum_prod']; simp_rw [hstep, ENNReal.tsum_mul_left]
  rw [show (fun x0 ↦ ∑' q, E.indicator (diffusionPMF G P_X0 P_W lam hlam P_obs)
        ((sampleEquiv V G).symm (x0, q))) = fun x0 ↦ (if pX x0 then P_X0 x0 else 0) *
      ((∑' w, if pW w then P_W w else 0) * ∑' d, if pD d then activationPMF G lam hlam d else 0)
    from funext fun x0 ↦ by rw [tsum_prod']; simp_rw [hw, mul_assoc, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right], ENNReal.tsum_mul_right, mul_assoc]
/-- Exact `ℝ≥0∞` measure of `{ω | ω.init = x0 ∧ ω.obsTime = w ∧ ω.delays = d}`. -/
theorem diffusionMeasure_init_obsTime_delays (x0 : V → Finset CascadeProcess) (w : ℕ)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.init = x0 ∧ ω.obsTime = w ∧ ω.delays = d} =
      P_X0 x0 * P_W w * activationPMF G lam hlam d := by
  classical
  rw [diffusionMeasure_setOf_init_obsTime_delays G P_X0 P_W lam hlam P_obs
    (· = x0) (· = w) (· = d), tsum_ite_eq, tsum_ite_eq, tsum_ite_eq]
/-- Exact real-valued joint probability of `(X^(0), W, D) = (x0, w, d)`. -/
theorem toReal_diffusionMeasure_init_obsTime_delays (x0 : V → Finset CascadeProcess) (w : ℕ)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        {ω | ω.init = x0 ∧ ω.obsTime = w ∧ ω.delays = d}).toReal =
      (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d := by
  rw [diffusionMeasure_init_obsTime_delays, ENNReal.toReal_mul, ENNReal.toReal_mul,
    toReal_activationPMF_apply]
/-- Exact `ℝ≥0∞` marginal of the initial state `X^(0) = x0` under `diffusionMeasure`. -/
theorem diffusionMeasure_init (x0 : V → Finset CascadeProcess) :
    diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.init = x0} = P_X0 x0 := by
  classical
  simpa only [ite_true, tsum_ite_eq, PMF.tsum_coe, mul_one, and_true] using
    diffusionMeasure_setOf_init_obsTime_delays G P_X0 P_W lam hlam P_obs (· = x0) (fun _ ↦ True)
      (fun _ ↦ True)
/-- Exact real-valued marginal probability `ℙ(X^(0) = x0)`. -/
theorem toReal_diffusionMeasure_init (x0 : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.init = x0}).toReal = (P_X0 x0).toReal :=
  congrArg ENNReal.toReal (diffusionMeasure_init G P_X0 P_W lam hlam P_obs x0)
/-- Exact `ℝ≥0∞` marginal of the observation time `W = w` under `diffusionMeasure`. -/
theorem diffusionMeasure_obsTime (w : ℕ) :
    diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.obsTime = w} = P_W w := by
  classical
  simpa only [ite_true, tsum_ite_eq, PMF.tsum_coe, one_mul, mul_one, true_and, and_true] using
    diffusionMeasure_setOf_init_obsTime_delays G P_X0 P_W lam hlam P_obs (fun _ ↦ True) (· = w)
      (fun _ ↦ True)
/-- Exact real-valued marginal probability `ℙ(W = w)`. -/
theorem toReal_diffusionMeasure_obsTime (w : ℕ) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.obsTime = w}).toReal = (P_W w).toReal :=
  congrArg ENNReal.toReal (diffusionMeasure_obsTime G P_X0 P_W lam hlam P_obs w)
/-- Exact `ℝ≥0∞` marginal of the activation durations `D = d` under `diffusionMeasure`. -/
theorem diffusionMeasure_delays (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.delays = d} =
      activationPMF G lam hlam d := by
  classical
  simpa only [ite_true, tsum_ite_eq, PMF.tsum_coe, mul_one, one_mul, true_and] using
    diffusionMeasure_setOf_init_obsTime_delays G P_X0 P_W lam hlam P_obs (fun _ ↦ True)
      (fun _ ↦ True) (· = d)
/-- Exact real-valued marginal probability `ℙ(D = d)`. -/
theorem toReal_diffusionMeasure_delays (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.delays = d}).toReal =
      fullActivationKernel lam d := by
  rw [diffusionMeasure_delays, toReal_activationPMF_apply]
/-- Mutual independence of `X^(0)`, `W`, and `D` under `diffusionMeasure` (`eq:px0wd`). -/
theorem toReal_diffusionMeasure_init_obsTime_delays_eq_mul
    (x0 : V → Finset CascadeProcess) (w : ℕ)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        {ω | ω.init = x0 ∧ ω.obsTime = w ∧ ω.delays = d}).toReal =
      (diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.init = x0}).toReal *
        (diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.obsTime = w}).toReal *
        (diffusionMeasure G P_X0 P_W lam hlam P_obs {ω | ω.delays = d}).toReal := by
  rw [toReal_diffusionMeasure_init_obsTime_delays, toReal_diffusionMeasure_init,
    toReal_diffusionMeasure_obsTime, toReal_diffusionMeasure_delays]
end BasicRVs

/-! ### 2. Infection-Time Path Witnesses and Support Bounds -/

/-- Every finite infection time `infectionTime G x0 d i I = n` is witnessed by a simple path
`p` in `G` of length `n` from an initially infected source `u` (`I ∈ x0 u`) to `i`, with
`infectionTime ≤ n` along `p.support`. -/
theorem exists_isPath_of_infectionTime_eq_coe {V : Type*} {G : SimpleGraph V}
    {x0 : V → Finset CascadeProcess} {d : G.Dart → CascadeProcess → Bool → TransferDuration}
    {i : V} {I : CascadeProcess} {n : ℕ} (h : infectionTime G x0 d i I = (n : ℕ∞)) :
    ∃ (u : V) (p : G.Walk u i), p.IsPath ∧ p.length = n ∧ I ∈ x0 u ∧
      ∀ v ∈ p.support, infectionTime G x0 d v I ≤ (n : ℕ∞) := by
  induction n generalizing i with
  | zero =>
    refine ⟨i, Walk.nil, Walk.IsPath.nil, rfl, infectionTime_eq_zero_iff.mp h, fun v hv ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
    exact h.le
  | succ s ih =>
    obtain ⟨hmem, hprev⟩ := infectionTime_eq_coe_iff.mp h
    rcases mem_icState_succ_iff.mp hmem with hs_mem | ⟨k, hki, hk_new, _⟩
    · exact absurd hs_mem (hprev s (Nat.lt_succ_self s))
    · obtain ⟨u, p, hp_path, hp_len, hu_x0, hp_le⟩ := ih (infectionTime_eq_coe_iff.mpr hk_new)
      have hi_notMem : i ∉ p.support := fun hi_mem ↦
        absurd (Nat.cast_le.mp (h ▸ hp_le i hi_mem)) (by omega)
      refine ⟨u, p.concat hki, hp_path.concat hi_notMem hki, by simp [hp_len], hu_x0,
        fun v hv ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      exact hv.elim (fun hv_p ↦ (hp_le v hv_p).trans (Nat.cast_le.mpr (Nat.le_succ s)))
        (fun heq ↦ heq ▸ h.le)

private def liftWalkToComponent {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ C) (hv : v ∈ C),
      {q : C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩ //
        q.length = p.length ∧ q.support.map Subtype.val = p.support}
  | _, _, .nil, hu, _ => ⟨.nil, rfl, rfl⟩
  | _, _, @Walk.cons _ _ _ w _ hadj p', hu, hv =>
    have hw : w ∈ C := (ConnectedComponent.mem_supp_iff _ _).mpr <|
      (ConnectedComponent.eq.mpr hadj.symm.reachable).trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hu)
    let ⟨q', hlen, hsup⟩ := liftWalkToComponent C p' hw hv
    ⟨.cons ((C.toSimpleGraph_adj hu hw).mpr hadj) q', by simp [hlen], by simp [hsup]⟩

private theorem exists_component_path_of_lt_top {V : Type*} {G : SimpleGraph V}
    {x0 : V → Finset CascadeProcess} {d : G.Dart → CascadeProcess → Bool → TransferDuration}
    {i : V} {I : CascadeProcess} (hlt : infectionTime G x0 d i I < ⊤) :
    ∃ (n : ℕ), infectionTime G x0 d i I = (n : ℕ∞) ∧ ∃ (u : V)
      (hu : u ∈ G.connectedComponentMk i)
      (q : (G.connectedComponentMk i).toSimpleGraph.Walk ⟨u, hu⟩
        ⟨i, ConnectedComponent.mem_supp_iff _ i |>.mpr rfl⟩),
      q.IsPath ∧ q.length = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  obtain ⟨u, p, hp, hlen, -, -⟩ := exists_isPath_of_infectionTime_eq_coe hn.symm
  let C := G.connectedComponentMk i
  have hi : i ∈ C := ConnectedComponent.mem_supp_iff C i |>.mpr rfl
  have hu : u ∈ C :=
    ConnectedComponent.mem_supp_iff C u |>.mpr (ConnectedComponent.eq.mpr p.reachable)
  obtain ⟨q, hq_len, hq_sup⟩ := liftWalkToComponent C p hu hi
  exact ⟨n, hn.symm, u, hu, q,
    Walk.IsPath.mk' (List.Nodup.of_map Subtype.val (hq_sup.symm ▸ hp.support_nodup)),
    hq_len.trans hlen⟩

/-- Any finite infection time of vertex `i` is bounded by `|V_C| - 1`, where `C` is the connected
component of `i`. -/
theorem infectionTime_le_component_card_sub_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) (I : CascadeProcess) :
    infectionTime G x0 d i I ≤ ((Nat.card (G.connectedComponentMk i).supp - 1 : ℕ) : ℕ∞) ∨
      infectionTime G x0 d i I = ⊤ := by
  rcases eq_top_or_lt_top (infectionTime G x0 d i I) with htop | hlt
  · exact Or.inr htop
  · left; obtain ⟨n, hn, _, _, q, hq, hq_len⟩ := exists_component_path_of_lt_top hlt; classical
    let _ := Fintype.ofFinite (G.connectedComponentMk i).supp
    have hcard_le : q.support.length ≤ Nat.card (G.connectedComponentMk i).supp := by
      rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hq.support_nodup]
      exact Finset.card_le_univ _
    have hq_slen : q.support.length = n + 1 := by rw [Walk.length_support, hq_len]
    rw [hn]; exact Nat.cast_le.mpr (by omega)

/-- Every finite infection time in a finite network is at most `Fintype.card V - 1`. -/
theorem infectionTime_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) (I : CascadeProcess) :
    infectionTime G x0 d i I ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) ∨
      infectionTime G x0 d i I = ⊤ :=
  (infectionTime_le_component_card_sub_one G x0 d i I).imp (fun hle ↦ by
    classical
    refine hle.trans (Nat.cast_le.mpr (Nat.sub_le_sub_right ?_ 1))
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _) id

/-- Choosing `T_max = Fintype.card V - 1` covers all sample paths without truncation loss. -/
@[simp] theorem tmaxEvent_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    tmaxEvent G (Fintype.card V - 1) = Set.univ := by
  ext ω; simp only [mem_tmaxEvent_iff, Set.mem_univ, iff_true]
  exact fun i I ↦ infectionTime_le_card_sub_one G ω.init ω.delays i I

/-- On an acyclic graph `G`, every finite infection time of vertex `i` is bounded by the diameter
of its connected component. -/
theorem infectionTime_le_component_diam_of_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) (I : CascadeProcess) :
    infectionTime G x0 d i I ≤ ((G.connectedComponentMk i).toSimpleGraph.diam : ℕ∞) ∨
      infectionTime G x0 d i I = ⊤ := by
  rcases eq_top_or_lt_top (infectionTime G x0 d i I) with htop | hlt
  · exact Or.inr htop
  · left; obtain ⟨n, hn, u, hu, q, hq_path, hq_len⟩ := exists_component_path_of_lt_top hlt
    let C := G.connectedComponentMk i
    have hi : i ∈ C := ConnectedComponent.mem_supp_iff C i |>.mpr rfl
    have hTree : C.toSimpleGraph.IsTree := hAcyc.isTree_connectedComponent C
    obtain ⟨r, hr_len⟩ := hTree.connected.exists_walk_length_eq_dist ⟨u, hu⟩ ⟨i, hi⟩
    have hqr : q = r := Subtype.ext_iff.mp
      ((isAcyclic_iff_subsingleton_path.mp hTree.isAcyclic ⟨u, hu⟩ ⟨i, hi⟩).elim
        ⟨q, hq_path⟩ ⟨r, Walk.isPath_of_length_eq_dist r hr_len⟩)
    have : Nonempty C := ⟨⟨i, hi⟩⟩
    rw [hn, show n = C.toSimpleGraph.dist ⟨u, hu⟩ ⟨i, hi⟩ by rw [← hq_len, hqr, hr_len]]
    exact Nat.cast_le.mpr (dist_le_diam (connected_iff_ediam_ne_top.mp hTree.connected))

private theorem infectionTime_lt_card_or_eq_top {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) (I : CascadeProcess) :
    infectionTime G x0 d i I < (Fintype.card V : ℕ∞) ∨ infectionTime G x0 d i I = ⊤ :=
  (infectionTime_le_card_sub_one G x0 d i I).imp (fun hle ↦ lt_of_le_of_lt hle
    (Nat.cast_lt.mpr (Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨i⟩) Nat.one_pos))) id

/-- Canonical `SmallTime V`-valued infection-time vector `{0, 1, ..., |V| - 1, ∞}`. -/
noncomputable def smallInfectionTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) (I : CascadeProcess) : SmallTime V :=
  if htop : infectionTime G x0 d i I = ⊤ then none
  else some ⟨(infectionTime G x0 d i I).toNat, by
    rcases infectionTime_lt_card_or_eq_top G x0 d i I with hlt | h
    · rw [← ENat.natCast_toNat htop] at hlt; exact Nat.cast_lt.mp hlt
    · exact absurd h htop⟩

/-- Unapplied definitional equality for `smallInfectionTime`. -/
theorem smallInfectionTime_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    smallInfectionTime G x0 d = fun i I ↦
      if htop : infectionTime G x0 d i I = ⊤ then none
      else some ⟨(infectionTime G x0 d i I).toNat, by
        rcases infectionTime_lt_card_or_eq_top G x0 d i I with hlt | h
        · rw [← ENat.natCast_toNat htop] at hlt; exact Nat.cast_lt.mp hlt
        · exact absurd h htop⟩ := by
  ext i I; dsimp only [smallInfectionTime]; split_ifs <;> rfl

/-- Embedding `smallInfectionTime` into `ℕ∞` recovers `infectionTime` identically. -/
@[simp] theorem toENat_smallInfectionTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) (I : CascadeProcess) :
    BoundedTime.toENat (smallInfectionTime G x0 d i I) = infectionTime G x0 d i I := by
  dsimp only [smallInfectionTime]
  split_ifs with htop <;> simp [BoundedTime.toENat_none, BoundedTime.toENat_some, htop]

/-! ### 3. Infection-Time Consistency Check and Initial Joint Probability -/

private theorem rhsInfectionTime_eq_zero_iff_mem {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0i : Finset CascadeProcess) (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) (I : CascadeProcess) :
    rhsInfectionTime G x0i t d i I = 0 ↔ I ∈ x0i := by
  rw [rhsInfectionTime_eq_ite_iInf]; split_ifs with hI
  · simp [hI]
  · simp only [hI, iff_false]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_iInf₂ fun e _ ↦ one_le_propTime t d e I))

private theorem fixedPoint_step_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    {u v : V → CascadeProcess → ℕ∞}
    (hu : ∀ i I, u i I = rhsInfectionTime G (x0 i) u d i I)
    (hv : ∀ i I, v i I = rhsInfectionTime G (x0 i) v d i I)
    {s : ℕ} (hprev : ∀ m ≤ s, ∀ j J, u j J = (m : ℕ∞) ↔ v j J = (m : ℕ∞))
    {i : V} {I : CascadeProcess} (hus : u i I = ((s + 1 : ℕ) : ℕ∞)) :
    v i I = ((s + 1 : ℕ) : ℕ∞) := by
  classical
  have hle_iff (j J) : u j J ≤ (s : ℕ∞) ↔ v j J ≤ (s : ℕ∞) := by
    constructor <;> intro hle <;>
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top s)).ne
    · exact ((hprev m (Nat.cast_le.mp (hm ▸ hle)) j J).mp hm.symm) ▸ hm ▸ hle
    · exact ((hprev m (Nat.cast_le.mp (hm ▸ hle)) j J).mpr hm.symm) ▸ hm ▸ hle
  have hnot_x0 : I ∉ x0 i := fun hm ↦ by
    have hz := hu i I; rw [rhsInfectionTime_of_mem G u d i hm, hus] at hz
    exact absurd hz (by norm_cast)
  have hv_ge : ((s + 1 : ℕ) : ℕ∞) ≤ v i I := by
    have hv_gt : ¬ v i I ≤ (s : ℕ∞) := fun hv_le ↦ by
      have hu_le := (hle_iff i I).mpr hv_le; rw [hus] at hu_le
      exact absurd (Nat.cast_le.mp hu_le) (by omega)
    rcases eq_top_or_lt_top (v i I) with htop | hlt
    · simp [htop]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      rw [← hm, Nat.cast_le] at hv_gt; rw [← hm]; exact Nat.cast_le.mpr (by omega)
  let S_in := Finset.univ.filter (fun e : G.Dart ↦ e.snd = i)
  have hu_inf : S_in.inf (fun e ↦ propTime u d e I) = ((s + 1 : ℕ) : ℕ∞) := by
    have h := hu i I; rw [rhsInfectionTime_of_notMem G u d i hnot_x0] at h; exact h.symm.trans hus
  have hS_ne : S_in.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.inf_empty] at hu_inf
    exact ENat.natCast_ne_top (s + 1) hu_inf.symm
  obtain ⟨e, he_mem, he_eq⟩ := Finset.exists_mem_eq_inf S_in hS_ne (fun e ↦ propTime u d e I)
  have hprop_u : propTime u d e I = ((s + 1 : ℕ) : ℕ∞) := he_eq.symm.trans hu_inf
  have hu_fst_lt : u e.fst I < ⊤ := by
    by_contra ht; rw [not_lt_top_iff] at ht; rw [propTime_apply, ht, top_add] at hprop_u
    exact ENat.natCast_ne_top (s + 1) hprop_u.symm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hu_fst_lt.ne
  have hdel_one : (if u e.fst I < u e.snd I.other then (d e I false).toENat
      else (d e I true).toENat) = 1 := by
    have hcases : (if u e.fst I < u e.snd I.other then (d e I false).toENat
        else (d e I true).toENat) = 1 ∨ (if u e.fst I < u e.snd I.other
        then (d e I false).toENat else (d e I true).toENat) = ⊤ := by
      split_ifs <;> [cases d e I false; cases d e I true] <;> simp
    refine hcases.resolve_right fun htop ↦ ?_
    rw [propTime_apply, htop, add_top] at hprop_u; exact ENat.natCast_ne_top (s + 1) hprop_u.symm
  have hks : k = s := by
    rw [propTime_apply, hdel_one, ← hk] at hprop_u
    exact Nat.add_right_cancel (Nat.cast_injective hprop_u)
  subst hks; have hv_fst : v e.fst I = (k : ℕ∞) := (hprev k le_rfl e.fst I).mp hk.symm
  have hlt_iff : (u e.fst I < u e.snd I.other) ↔ (v e.fst I < v e.snd I.other) := by
    rw [← hk, hv_fst, ← not_le, ← not_le, hle_iff]
  have hprop_v : propTime v d e I = ((k + 1 : ℕ) : ℕ∞) := by
    rw [propTime_apply]; simp only [← hlt_iff]; rw [hv_fst, hdel_one]; norm_cast
  exact le_antisymm (by
    rw [hv i I, rhsInfectionTime_of_notMem G v d i hnot_x0]
    exact (Finset.inf_le he_mem).trans hprop_v.le) hv_ge

/-- The product of `fTiKernel` across all nodes equals `1[t = infectionTime]` (`eq:pt`). -/
theorem prod_fTiKernel_eq_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (t : V → CascadeProcess → ℕ∞) :
    (∏ i : V, fTiKernel G (t i) (x0 i) t d i) = if t = infectionTime G x0 d then 1 else 0 := by
  by_cases heq : t = infectionTime G x0 d
  · subst heq; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [fTiKernel_apply]; exact Finset.prod_eq_one fun I _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (infectionTime_eq_rhsInfectionTime G x0 d i I) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]; by_contra hprod_ne
    have hfp (i I) : t i I = rhsInfectionTime G (x0 i) t d i I := by
      by_contra hne; apply hprod_ne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; rw [fTiKernel_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ I) (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    let T := infectionTime G x0 d; have hT := infectionTime_eq_rhsInfectionTime G x0 d
    have h_nat (n : ℕ) : ∀ i I, t i I = (n : ℕ∞) ↔ T i I = (n : ℕ∞) := by
      induction n using Nat.strong_induction_on with
      | _ n ih => cases n with
        | zero => intro i I; rw [Nat.cast_zero, hfp i I, rhsInfectionTime_eq_zero_iff_mem,
            infectionTime_eq_zero_iff]
        | succ s =>
          have hprev : ∀ m ≤ s, ∀ j J, t j J = (m : ℕ∞) ↔ T j J = (m : ℕ∞) :=
            fun m hm j J ↦ ih m (Nat.lt_succ_of_le hm) j J
          exact fun i I ↦ ⟨fixedPoint_step_eq G x0 d hfp hT hprev,
            fixedPoint_step_eq G x0 d hT hfp fun m hm j J ↦ (hprev m hm j J).symm⟩
    apply heq; ext i I; rcases eq_top_or_lt_top (t i I) with ht_top | ht_lt
    · rcases eq_top_or_lt_top (T i I) with hT_top | hT_lt
      · exact ht_top.trans hT_top.symm
      · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hT_lt.ne
        have ht_n := (h_nat n i I).mpr hn.symm; rw [ht_top] at ht_n
        exact absurd ht_n.symm (ENat.natCast_ne_top n)
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht_lt.ne
      exact hn.symm.trans ((h_nat n i I).mp hn.symm).symm

/-- Distributive-law factorization of conditional observation snapshot probability (`eq:po`). -/
theorem sum_obsSnapshotKernel_mul_prod_gammaPerf {V : Type*} [Fintype V] [DecidableEq V]
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (w : ℕ) (t : V → CascadeProcess → ℕ∞) (xTilde : V → Finset CascadeProcess) :
    ∑ x : V → Finset CascadeProcess,
        obsSnapshotKernel fObs xTilde x * (∏ i : V, gammaPerf w (t i) (x i)) =
      ∏ i : V, gammaObs fObs i w (t i) (xTilde i) := by
  simp_rw [obsSnapshotKernel_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i xi ↦ fObs i (xTilde i) xi * gammaPerf w (t i) xi)]
  simp_rw [gammaObs_sum_eq]

private theorem boundedTime_fTiKernel_sum_eq_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (M : ℕ) (Q : (V → CascadeProcess → ℕ∞) → Prop) [DecidablePred Q]
    (x0 : V → Finset CascadeProcess) (w : ℕ)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (xTilde : V → Finset CascadeProcess) :
    (if (∀ i I, infectionTime G x0 d i I < (M : ℕ∞) ∨ infectionTime G x0 d i I = ⊤) ∧
          Q (infectionTime G x0 d) then obsSnapshotKernel fObs xTilde (icState G x0 d w) else 0) =
      ∑ t : V → CascadeProcess → BoundedTime M, if Q (fun i I ↦ (t i I).toENat) then
        (∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i) (fun j I ↦ (t j I).toENat) d i) *
          (∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i)) else 0 := by
  classical
  by_cases hM : ∀ i I, infectionTime G x0 d i I < (M : ℕ∞) ∨ infectionTime G x0 d i I = ⊤
  · let t₀ : V → CascadeProcess → BoundedTime M := fun i I ↦
      if htop : infectionTime G x0 d i I = ⊤ then none
      else some ⟨(infectionTime G x0 d i I).toNat, by
        rcases hM i I with hlt | h
        · rw [← ENat.natCast_toNat htop] at hlt; exact Nat.cast_lt.mp hlt
        · exact absurd h htop⟩
    have ht₀ : (fun i I ↦ (t₀ i I).toENat) = infectionTime G x0 d := funext fun i ↦ funext fun I ↦
      by dsimp only [t₀]; split_ifs with htop <;>
        simp [BoundedTime.toENat_none, BoundedTime.toENat_some, htop]
    rw [Finset.sum_eq_single t₀]
    · rw [prod_fTiKernel_eq_ite, ht₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
      by_cases hQ : Q (infectionTime G x0 d)
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hM, hQ⟩ hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hQ hc, obsSnapshotKernel_apply]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [gammaObs_eq, congrFun ht₀ i, stateFromTimes_infectionTime]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 hQ,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hQ]
    · intro t _ hne
      have hne_e : (fun i I ↦ (t i I).toENat) ≠ infectionTime G x0 d := fun heq ↦ hne <|
        funext fun i ↦ funext fun I ↦ BoundedTime.toENat_injective M
          ((congrFun (congrFun heq i) I).trans (congrFun (congrFun ht₀ i) I).symm)
      rw [prod_fTiKernel_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hne_e, zero_mul, ite_self]
    · exact fun habs ↦ absurd (Finset.mem_univ t₀) habs
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hM]; symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hne_e : (fun i I ↦ (t i I).toENat) ≠ infectionTime G x0 d := fun heq ↦ hM fun i I ↦ by
      rw [← congrFun (congrFun heq i) I]; rcases t i I with _ | k
      · exact Or.inr (BoundedTime.toENat_none (N := M))
      · rw [BoundedTime.toENat_some]; exact Or.inl (Nat.cast_lt.mpr k.isLt)
    rw [prod_fTiKernel_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hne_e, zero_mul, ite_self]

private theorem toReal_diffusionMeasure_event_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x0 xTilde : V → Finset CascadeProcess)
    (R : (G.Dart → CascadeProcess → Bool → TransferDuration) → Prop) [DecidablePred R] :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧ R ω.delays}).toReal =
      ∑' w : ℕ, ∑ d : G.Dart → CascadeProcess → Bool → TransferDuration, if R d then
        (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
          obsSnapshotKernel (fun i y x ↦ (P_obs i x y).toReal) xTilde (icState G x0 d w)
      else 0 := by
  classical
  let E : Set (DiffusionSample V G) := {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧ R ω.delays}
  have henn : diffusionMeasure G P_X0 P_W lam hlam P_obs E =
      ∑' w : ℕ, ∑ d : G.Dart → CascadeProcess → Bool → TransferDuration, if R d then
        P_X0 x0 * P_W w * activationPMF G lam hlam d *
          obsSnapshotPMF P_obs (icState G x0 d w) xTilde else 0 := by
    rw [diffusionMeasure_apply, ← (sampleEquiv V G).symm.tsum_eq, tsum_prod', tsum_eq_single x0]
    · rw [tsum_prod']; refine tsum_congr fun w ↦ ?_
      rw [tsum_prod', tsum_fintype (L := .unconditional _)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [tsum_eq_single xTilde]
      · by_cases hR : R d <;> simp [E, sampleEquiv, Set.indicator, hR]
      · intro xTilde' hxt; simp [E, sampleEquiv, Set.indicator, hxt]
    · intro x0' hx; exact tsum_eq_zero_iff.mpr fun q ↦ by simp [E, sampleEquiv, Set.indicator, hx]
  have hfin (w : ℕ) (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
      (if R d then P_X0 x0 * P_W w * activationPMF G lam hlam d *
        obsSnapshotPMF P_obs (icState G x0 d w) xTilde else 0) ≠ ⊤ := by
    split_ifs <;> [exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _))
      (PMF.apply_ne_top _ _); exact ENNReal.zero_ne_top]
  rw [henn, ENNReal.tsum_toReal_eq fun w ↦ ENNReal.sum_ne_top.mpr fun d _ ↦ hfin w d]
  refine tsum_congr fun w ↦ ?_; rw [ENNReal.toReal_sum fun d _ ↦ hfin w d]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_activationPMF_apply,
      toReal_obsSnapshotPMF_apply]
  · simp

private theorem toReal_init_obs_fTiKernel_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (M : ℕ) (R : (G.Dart → CascadeProcess → Bool → TransferDuration) → Prop)
    (x0 xTilde : V → Finset CascadeProcess)
    (hR : ∀ d, R d ↔
      (∀ i I, infectionTime G x0 d i I < (M : ℕ∞) ∨ infectionTime G x0 d i I = ⊤)) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧ R ω.delays}).toReal =
      ∑' w : ℕ, ∑ d : G.Dart → CascadeProcess → Bool → TransferDuration,
        ∑ t : V → CascadeProcess → BoundedTime M,
          (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
            (∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
                (fun j I ↦ (t j I).toENat) d i) *
            (∏ i : V, gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w
                (fun I ↦ (t i I).toENat) (xTilde i)) := by
  classical
  rw [toReal_diffusionMeasure_event_eq_tsum G P_X0 P_W lam hlam P_obs x0 xTilde R]
  refine tsum_congr fun w ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hker := boundedTime_fTiKernel_sum_eq_ite G (fun i y x ↦ (P_obs i x y).toReal)
    M (fun _ ↦ True) x0 w d xTilde
  simp only [and_true, ite_true] at hker
  rw [show (if R d then (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
        obsSnapshotKernel (fun i y x ↦ (P_obs i x y).toReal) xTilde (icState G x0 d w) else 0) =
      (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
        (if (∀ i I, infectionTime G x0 d i I < (M : ℕ∞) ∨ infectionTime G x0 d i I = ⊤) then
          obsSnapshotKernel (fun i y x ↦ (P_obs i x y).toReal) xTilde (icState G x0 d w) else 0)
    from by simp only [hR]; split_ifs <;> ring, hker, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Joint probability `ℙ(X^(0) = x0, 𝒪_n)` expanded over `(w, d, t)` with `t` in `SmallTime V`. -/
theorem toReal_diffusionMeasure_init_inter_obsEvent_eq_tsum_fTiKernel
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x0 xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs ({ω | ω.init = x0} ∩ obsEvent xTilde)).toReal =
      ∑' w : ℕ, ∑ d : G.Dart → CascadeProcess → Bool → TransferDuration,
        ∑ t : V → CascadeProcess → SmallTime V,
          (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
            (∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
                (fun j I ↦ (t j I).toENat) d i) *
            (∏ i : V, gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w
                (fun I ↦ (t i I).toENat) (xTilde i)) := by
  rw [show ({ω : DiffusionSample V G | ω.init = x0} ∩ obsEvent xTilde) =
      {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧ True} from Set.ext fun _ ↦ by simp]
  exact toReal_init_obs_fTiKernel_eq G P_X0 P_W lam hlam P_obs (Fintype.card V) (fun _ ↦ True)
    x0 xTilde fun d ↦ ⟨fun _ ↦ infectionTime_lt_card_or_eq_top G x0 d, fun _ ↦ trivial⟩

private theorem enat_lt_succ_iff_le (N : ℕ) (a : ℕ∞) :
    a < ((N + 1 : ℕ) : ℕ∞) ↔ a ≤ (N : ℕ∞) := by
  rcases eq_top_or_lt_top a with rfl | ha
  · simp
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ha.ne; rw [← hm]; norm_cast; omega

/-- Joint probability `ℙ(X^(0) = x0, 𝒪_n, tmaxEvent G N)` expanded over `(w, d, t)` with `t` in
`BoundedTime (N + 1)`. -/
theorem toReal_diffusionMeasure_init_inter_obsEvent_inter_tmaxEvent_eq_tsum_fTiKernel
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (N : ℕ) (x0 xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0} ∩ obsEvent xTilde ∩ tmaxEvent G N)).toReal =
      ∑' w : ℕ, ∑ d : G.Dart → CascadeProcess → Bool → TransferDuration,
        ∑ t : V → CascadeProcess → BoundedTime (N + 1),
          (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
            (∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
                (fun j I ↦ (t j I).toENat) d i) *
            (∏ i : V, gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w
                (fun I ↦ (t i I).toENat) (xTilde i)) := by
  classical
  let R := fun d : G.Dart → CascadeProcess → Bool → TransferDuration ↦
    ∀ i I, infectionTime G x0 d i I < ((N + 1 : ℕ) : ℕ∞) ∨ infectionTime G x0 d i I = ⊤
  rw [show ({ω : DiffusionSample V G | ω.init = x0} ∩ obsEvent xTilde ∩ tmaxEvent G N) =
      {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧ R ω.delays} from Set.ext fun ω ↦ by
        simp only [Set.mem_inter_iff, mem_obsEvent_iff, mem_tmaxEvent_iff, R, enat_lt_succ_iff_le]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h1 ▸ h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h1.symm ▸ h3⟩⟩]
  exact toReal_init_obs_fTiKernel_eq G P_X0 P_W lam hlam P_obs (N + 1) R x0 xTilde fun _ ↦ Iff.rfl

/-! ### 4. Within-Factor Optimization via Relative-Timing Signs -/

/-- Propagation along any directed edge `e` cannot precede the target's actual infection time, so
`0 ≤ sigmaCmp (propTime ...) (infectionTime ...)`. -/
theorem sigmaCmp_propTime_infectionTime_nonneg {V : Type*} [Finite V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (e : G.Dart) (I : CascadeProcess) :
    0 ≤ sigmaCmp (propTime (infectionTime G x0 d) d e I) (infectionTime G x0 d e.snd I) := by
  let _ := Fintype.ofFinite V; rw [sigmaCmp_nonneg_iff]
  conv_lhs => rw [infectionTime_eq_rhsInfectionTime G x0 d e.snd I, rhsInfectionTime_eq_ite_iInf]
  split_ifs with h0
  · exact bot_le
  · exact iInf₂_le (f := fun (e' : G.Dart) (_ : e'.snd = e.snd) ↦
      propTime (infectionTime G x0 d) d e' I) e rfl

/-- Single-node within-factor decomposition of `fTiKernel` into `zetaNode` and `psiInProcFull`
when every connected component has at least two vertices (`eq:fti2`). -/
theorem fTiKernel_eq_zetaNode_mul_prod_psiInProcFull {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : HasNontrivialComponents G)
    (ti : CascadeProcess → ℕ∞) (x0i : Finset CascadeProcess) (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) :
    fTiKernel G ti x0i t d i =
      zetaNode x0i ti *
        ∏ I : CascadeProcess,
          psiInProcFull G i (ti I) (fun e ↦ sigmaCmp (propTime t d e I) (ti I)) := by
  classical
  rw [fTiKernel_apply, zetaNode_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun I _ ↦ ?_; obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i
  have hS_ne : (Finset.univ.filter (fun e : G.Dart ↦ e.snd = i)).Nonempty :=
    ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩⟩
  rw [psiInProcFull_apply]; by_cases hmem : I ∈ x0i <;> by_cases hti0 : ti I = 0
  · rw [rhsInfectionTime_of_mem G t d i hmem]; simp [hmem, hti0]
  · rw [rhsInfectionTime_of_mem G t d i hmem]; simp [hmem, hti0]
  · have hinf_ne : (Finset.univ.filter (fun e : G.Dart ↦ e.snd = i)).inf
        (fun e ↦ propTime t d e I) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (Finset.le_inf fun e _ ↦ one_le_propTime t d e I))
    rw [rhsInfectionTime_of_notMem G t d i hmem, hti0,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hinf_ne]; simp [hmem]
  · rw [rhsInfectionTime_of_notMem G t d i hmem,
      show (if (I ∈ x0i ↔ ti I = 0) then (1 : ℝ) else 0) = 1 by simp [hti0, hmem], one_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hti0, zero_add,
      ite_eq_left_iff.mpr fun h ↦ absurd (pos_iff_ne_zero.mpr hti0) h, one_mul]
    exact delta_inf_eq_prod_sigmaCmp hS_ne (ti I) (fun e ↦ propTime t d e I)

/-- Binary relative-timing variable expansion of `∏ i, fTiKernel` over `s : G.Dart → ... → Fin 2`
under `HasNontrivialComponents G`. -/
theorem prod_fTiKernel_eq_sum_psiIn_sigmaCmp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (t : V → CascadeProcess → ℕ∞) :
    (∏ i : V, fTiKernel G (t i) (x0 i) t d i) =
      ∑ s : G.Dart → CascadeProcess → Fin 2,
        (∏ i : V, zetaNode (x0 i) (t i) * psiIn G i (t i) s) *
          (∏ e : G.Dart, ∏ I : CascadeProcess,
            if ((s e I).val : ℤ) = sigmaCmp (propTime t d e I) (t e.snd I) then 1 else 0) := by
  by_cases hnonneg : ∀ (e : G.Dart) (I : CascadeProcess),
      0 ≤ sigmaCmp (propTime t d e I) (t e.snd I)
  · let s₀ : G.Dart → CascadeProcess → Fin 2 := fun e I ↦
      if sigmaCmp (propTime t d e I) (t e.snd I) = 0 then 0 else 1
    have hs₀ (e I) : ((s₀ e I).val : ℤ) = sigmaCmp (propTime t d e I) (t e.snd I) := by
      have hge := sigmaCmp_nonneg_iff.mp (hnonneg e I); dsimp only [s₀]
      by_cases heq : propTime t d e I = t e.snd I
      · rw [sigmaCmp_eq_zero_iff.mpr heq]; simp
      · rw [sigmaCmp_eq_one_iff.mpr (lt_of_le_of_ne hge (Ne.symm heq))]; simp
    rw [Finset.sum_eq_single s₀]
    · rw [Finset.prod_eq_one fun e _ ↦ Finset.prod_eq_one fun I _ ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (hs₀ e I) h, mul_one]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [fTiKernel_eq_zetaNode_mul_prod_psiInProcFull hG (t i) (x0 i) t d i, psiIn_apply]
      congr 1; refine Finset.prod_congr rfl fun I _ ↦ ?_
      rw [psiInProc_eq_psiInProcFull, psiInProcFull_apply, psiInProcFull_apply]
      congr 2; congr 1 <;> refine Finset.prod_congr rfl fun e he ↦ ?_ <;>
        rw [hs₀ e I, (Finset.mem_filter.mp he).2]
    · intro s _ hne
      obtain ⟨e₀, I₀, hne₀⟩ : ∃ e I,
          ((s e I).val : ℤ) ≠ sigmaCmp (propTime t d e I) (t e.snd I) := by
        by_contra hall; push Not at hall; apply hne; ext e I
        exact congrArg Fin.val (Fin.ext (Int.ofNat.inj ((hall e I).trans (hs₀ e I).symm)))
      rw [Finset.prod_eq_zero (Finset.mem_univ e₀) (Finset.prod_eq_zero (Finset.mem_univ I₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hne₀)), mul_zero]
    · exact fun habs ↦ absurd (Finset.mem_univ s₀) habs
  · push Not at hnonneg; obtain ⟨e₀, I₀, hlt₀⟩ := hnonneg
    have hne_T : t ≠ infectionTime G x0 d := fun heq ↦ by
      subst heq; exact not_le_of_gt hlt₀ (sigmaCmp_propTime_infectionTime_nonneg G x0 d e₀ I₀)
    rw [prod_fTiKernel_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hne_T]; symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne_val : ((s e₀ I₀).val : ℤ) ≠ sigmaCmp (propTime t d e₀ I₀) (t e₀.snd I₀) := by
      have : (0 : ℤ) ≤ ((s e₀ I₀).val : ℤ) := Nat.cast_nonneg _; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ e₀) (Finset.prod_eq_zero (Finset.mem_univ I₀)
      (ite_eq_right_iff.mpr fun h ↦ absurd h hne_val)), mul_zero]

/-- Joint probability `ℙ(X^(0) = x0, 𝒪_n)` after introducing binary relative-timing variables `S`
and pulling `D` into an inner sum (`eq:px0_2`). -/
theorem toReal_diffusionMeasure_init_inter_obsEvent_eq_tsum_psiIn
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x0 xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs ({ω | ω.init = x0} ∩ obsEvent xTilde)).toReal =
      ∑' w : ℕ, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          (P_X0 x0).toReal * (P_W w).toReal *
            (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
              gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w
                (fun I ↦ (t i I).toENat) (xTilde i) *
              psiIn G i (fun I ↦ (t i I).toENat) s) *
            (∑ d : G.Dart → CascadeProcess → Bool → TransferDuration,
              fullActivationKernel lam d *
                ∏ e : G.Dart, ∏ I : CascadeProcess,
                  if ((s e I).val : ℤ) =
                      sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
                        ((t e.snd I).toENat)
                    then 1 else 0) := by
  rw [toReal_diffusionMeasure_init_inter_obsEvent_eq_tsum_fTiKernel]
  refine tsum_congr fun w ↦ ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [prod_fTiKernel_eq_sum_psiIn_sigmaCmp hG x0 _ (fun j J ↦ (t j J).toENat),
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  let zP := ∏ i : V,
    zetaNode (x0 i) (fun I ↦ (t i I).toENat) * psiIn G i (fun I ↦ (t i I).toENat) s
  let gP := ∏ i : V,
    gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w (fun I ↦ (t i I).toENat) (xTilde i)
  have hprod : zP * gP = ∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
      gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w (fun I ↦ (t i I).toENat) (xTilde i) *
      psiIn G i (fun I ↦ (t i I).toENat) s := by
    dsimp only [zP, gP]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  change (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d * (zP * _) * gP = _
  rw [← hprod]; ring

/-! ### 5. Algebraic Elimination of Edge Activations `D` (Appendix B and Claim 1) -/

private theorem sum_activationProb_single (l : ℝ) (tiI : ℕ∞) (seI : Fin 2) (tjI : ℕ∞) :
    (∑ d : TransferDuration,
      activationProb l d *
        if (seI.val : ℤ) = sigmaCmp (tiI + d.toENat) tjI then 1 else 0) =
      if tjI < ⊤ ∧ seI = 1 then 1 - (if tiI < tjI then 1 else 0) * l
      else if tjI < ⊤ ∧ seI = 0 then (if tiI + 1 = tjI then 1 else 0) * l
      else if tjI = ⊤ ∧ seI = 0 then 1 - (if tiI < ⊤ then 1 else 0) * l
      else 0 := by
  rw [TransferDuration.sum_univ, activationProb_one, activationProb_top,
    TransferDuration.toENat_one, TransferDuration.toENat_top, add_top]
  rcases eq_top_or_lt_top tjI with rfl | htj
  · fin_cases seI
    · simp only [Fin.zero_eta, CharP.cast_eq_zero, lt_self_iff_false, false_and,
        ite_false, true_and, ite_true, sigmaCmp_top_self, mul_one]
      have htop_iff : (0 = sigmaCmp (tiI + 1) ⊤) ↔ tiI = ⊤ := by
        rw [eq_comm, sigmaCmp_eq_zero_iff]; rcases eq_top_or_lt_top tiI with rfl | hti
        · simp
        · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hti.ne; rw [← hk]; norm_cast; simp
      rcases eq_top_or_lt_top tiI with rfl | hti <;> simp [htop_iff]; simp [hti, hti.ne]
    · simp [sigmaCmp_top_self, show (1 : ℤ) ≠ sigmaCmp (tiI + 1) ⊤ from
        fun h ↦ not_top_lt (sigmaCmp_eq_one_iff.mp h.symm)]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htj.ne
    have hsigma_top : sigmaCmp ⊤ tjI = 1 := sigmaCmp_eq_one_iff.mpr htj
    fin_cases seI
    · simp only [Fin.zero_eta, CharP.cast_eq_zero, htj, true_and, hsigma_top,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (0 : ℤ) ≠ 1), mul_zero, add_zero,
        show (0 = sigmaCmp (tiI + 1) tjI) ↔ tiI + 1 = tjI by rw [eq_comm, sigmaCmp_eq_zero_iff]]
      simp [show (0 : Fin 2) ≠ 1 by decide, mul_comm]
    · have h1_iff : (1 = sigmaCmp (tiI + 1) tjI) ↔ ¬ tiI < tjI := by
        rw [eq_comm, sigmaCmp_eq_one_iff]; rcases eq_top_or_lt_top tiI with rfl | hti
        · simp [htj]
        · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hti.ne; rw [← hk, ← hm]; norm_cast; omega
      simp only [Fin.mk_one, Nat.cast_one, htj, true_and, ite_true, hsigma_top, mul_one, h1_iff]
      by_cases hlt : tiI < tjI <;> simp [hlt]

/-- Exact four-term marginalization of `(d_{i → j}^{I → ∅}, d_{i → j}^{I → {J}})` yielding
`psiDirProc` (Appendix B). -/
theorem sum_activationProb_eq_psiDirProc {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart) (I : CascadeProcess)
    (tiI : ℕ∞) (seI : Fin 2) (tjI tjJ : ℕ∞) :
    (∑ d0 : TransferDuration, ∑ d1 : TransferDuration,
      activationProb (lam e I false) d0 * activationProb (lam e I true) d1 *
        if (seI.val : ℤ) = sigmaCmp (tiI + if tiI < tjJ then d0.toENat else d1.toENat) tjI
          then 1 else 0) = psiDirProc lam e I tiI seI tjI tjJ := by
  rw [psiDirProc_apply]; by_cases hlt : tiI < tjJ
  · have hcol (d0 : TransferDuration) : (∑ d1 : TransferDuration,
        activationProb (lam e I false) d0 * activationProb (lam e I true) d1 *
          if (seI.val : ℤ) = sigmaCmp (tiI + if tiI < tjJ then d0.toENat else d1.toENat) tjI
            then 1 else 0) = activationProb (lam e I false) d0 *
        if (seI.val : ℤ) = sigmaCmp (tiI + d0.toENat) tjI then 1 else 0 := by
      rw [← mul_one (activationProb (lam e I false) d0 * _), ← sum_activationProb (lam e I true),
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; ring
    simp_rw [hcol, sum_activationProb_single]; simp [hlt, not_le_of_gt hlt]
  · rw [Finset.sum_comm]
    have hcol (d1 : TransferDuration) : (∑ d0 : TransferDuration,
        activationProb (lam e I false) d0 * activationProb (lam e I true) d1 *
          if (seI.val : ℤ) = sigmaCmp (tiI + if tiI < tjJ then d0.toENat else d1.toENat) tjI
            then 1 else 0) = activationProb (lam e I true) d1 *
        if (seI.val : ℤ) = sigmaCmp (tiI + d1.toENat) tjI then 1 else 0 := by
      rw [← mul_one (activationProb (lam e I true) d1 * _), ← sum_activationProb (lam e I false),
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; ring
    simp_rw [hcol, sum_activationProb_single]; simp [hlt, not_lt.mp hlt]

/-- Marginalization over all `16` per-dart activation configurations yields `psiDir`. -/
theorem sum_edgeActivationKernel_eq_psiDir {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart)
    (ti : CascadeProcess → ℕ∞) (se : CascadeProcess → Fin 2) (tj : CascadeProcess → ℕ∞) :
    (∑ de : CascadeProcess → Bool → TransferDuration,
      edgeActivationKernel lam e de * ∏ I : CascadeProcess, if ((se I).val : ℤ) =
          sigmaCmp (ti I + if ti I < tj I.other then (de I false).toENat
            else (de I true).toENat) (tj I) then 1 else 0) = psiDir lam e ti se tj := by
  simp_rw [edgeActivationKernel_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (I : CascadeProcess) (g : Bool → TransferDuration) ↦
    (∏ b : Bool, activationProb (lam e I b) (g b)) * if ((se I).val : ℤ) =
        sigmaCmp (ti I + if ti I < tj I.other then (g false).toENat else (g true).toENat) (tj I)
      then 1 else 0), psiDir_apply]
  refine Finset.prod_congr rfl fun I _ ↦ ?_
  let eqv : (Bool → TransferDuration) ≃ TransferDuration × TransferDuration :=
    ⟨fun g ↦ (g false, g true), fun p b ↦ if b then p.2 else p.1,
      fun g ↦ by ext b; cases b <;> rfl, fun p ↦ by cases p; rfl⟩
  rw [Fintype.sum_equiv eqv _ (fun p : TransferDuration × TransferDuration ↦
    (activationProb (lam e I false) p.1 * activationProb (lam e I true) p.2) *
      if ((se I).val : ℤ) =
          sigmaCmp (ti I + if ti I < tj I.other then p.1.toENat else p.2.toENat) (tj I)
        then 1 else 0) fun g ↦ by
      rw [Fintype.prod_bool]; simp [eqv, mul_comm (activationProb (lam e I true) (g true))],
    Fintype.sum_prod_type]
  exact sum_activationProb_eq_psiDirProc lam e I (ti I) (se I) (tj I) (tj I.other)

/-- Pairing opposite directed edges `e` and `e.symm` collapses `∏ e : G.Dart, psiDir` to
`∏ u : G.edgeSet, psiUndirEdge`. -/
theorem prod_dart_psiDir_eq_prod_edgeSet_psiUndirEdge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (t : V → CascadeProcess → ℕ∞) (s : G.Dart → CascadeProcess → Fin 2) :
    (∏ e : G.Dart, psiDir lam e (t e.fst) (s e) (t e.snd)) =
      ∏ u : G.edgeSet, psiUndirEdge G lam t s u := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := fun e : G.Dart ↦ (⟨e.edge, e.edge_mem⟩ : G.edgeSet)) (fun e _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun ⟨q, hq⟩ _ ↦ ?_; induction q using Sym2.ind with
  | _ i j =>
    have hij : G.Adj i j := G.mem_edgeSet.mp hq
    let e₁ : G.Dart := ⟨(i, j), hij⟩; let e₂ : G.Dart := ⟨(j, i), hij.symm⟩
    have hfilt : Finset.univ.filter
        (fun e : G.Dart ↦ (⟨e.edge, e.edge_mem⟩ : G.edgeSet) = ⟨s(i, j), hq⟩) = {e₁, e₂} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq,
        dart_edge_eq_mk'_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.imp (Dart.ext e e₁) (Dart.ext e e₂),
        fun h ↦ h.imp (congrArg Dart.toProd) (congrArg Dart.toProd)⟩
    rw [hfilt, Finset.prod_pair fun h ↦ G.ne_of_adj hij (Prod.mk.inj (congrArg Dart.toProd h)).1,
      show (⟨s(i, j), hq⟩ : G.edgeSet) = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ from rfl,
      psiUndirEdge_mk G lam t s hij]

/-- Exact marginalization over the entire network activation array `D` yielding the product of
undirected-edge factors `psiUndirEdge` (Appendix B). -/
theorem sum_fullActivationKernel_eq_prod_psiUndirEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (t : V → CascadeProcess → ℕ∞) (s : G.Dart → CascadeProcess → Fin 2) :
    (∑ d : G.Dart → CascadeProcess → Bool → TransferDuration, fullActivationKernel lam d *
        ∏ e : G.Dart, ∏ I : CascadeProcess,
          if ((s e I).val : ℤ) = sigmaCmp (propTime t d e I) (t e.snd I) then 1 else 0) =
      ∏ u : G.edgeSet, psiUndirEdge G lam t s u := by
  simp_rw [fullActivationKernel_apply, propTime_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (e : G.Dart) (de : CascadeProcess → Bool → TransferDuration) ↦
    edgeActivationKernel lam e de * ∏ I : CascadeProcess,
      if ((s e I).val : ℤ) = sigmaCmp (t e.fst I + if t e.fst I < t e.snd I.other
          then (de I false).toENat else (de I true).toENat) (t e.snd I) then 1 else 0)]
  simp_rw [sum_edgeActivationKernel_eq_psiDir, prod_dart_psiDir_eq_prod_edgeSet_psiUndirEdge]

/-- **Claim 1 (Joint Probability Form)**: Exact joint probability `ℙ(X^(0) = x0, 𝒪_n)` after
eliminating all activation variables `D`. -/
theorem toReal_diffusionMeasure_init_inter_obsEvent_eq_tsum_psiUndirEdge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x0 xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs ({ω | ω.init = x0} ∩ obsEvent xTilde)).toReal =
      ∑' w : ℕ, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2, (P_X0 x0).toReal * (P_W w).toReal *
          (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
            gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w
              (fun I ↦ (t i I).toENat) (xTilde i) * psiIn G i (fun I ↦ (t i I).toENat) s) *
          (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u) := by
  rw [toReal_diffusionMeasure_init_inter_obsEvent_eq_tsum_psiIn hG]
  simp_rw [sum_fullActivationKernel_eq_prod_psiUndirEdge]

private theorem toReal_cond_diffusionMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (xTilde : V → Finset CascadeProcess) (A : Set (DiffusionSample V G)) :
    (ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) A).toReal =
      (diffusionMeasure G P_X0 P_W lam hlam P_obs (A ∩ obsEvent xTilde)).toReal /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde)).toReal := by
  rw [ProbabilityTheory.cond_apply (s := obsEvent xTilde) trivial _ A, Set.inter_comm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

/-- **Claim 1 (Posterior Form)**: Exact conditional probability `ℙ(X^(0) = x0 | 𝒪_n)`. -/
theorem cond_diffusionMeasure_init_eq_div_tsum_psiUndirEdge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x0 xTilde : V → Finset CascadeProcess) :
    (ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | ω.init = x0}).toReal =
      (∑' w : ℕ, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2, (P_X0 x0).toReal * (P_W w).toReal *
          (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
            gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w
              (fun I ↦ (t i I).toENat) (xTilde i) * psiIn G i (fun I ↦ (t i I).toENat) s) *
          (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u)) /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde)).toReal := by
  rw [toReal_cond_diffusionMeasure,
    toReal_diffusionMeasure_init_inter_obsEvent_eq_tsum_psiUndirEdge hG]

/-! ### 6. Exact `W`-Support Reduction and Global Factorizations -/

/-- `truncGeomPMF` assigns zero mass outside `[wMin, wMax]`. -/
theorem truncGeomPMF_eq_zero_of_out_of_bounds (α : ℝ) (wMin : ℕ) (wMax : ℕ∞)
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) (w : ℕ)
    (hout : w < wMin ∨ wMax < (w : ℕ∞)) :
    truncGeomPMF α wMin wMax hα0 hα1 hw w = 0 := by
  rw [truncGeomPMF_apply]; rcases hout with h | h <;> simp [h]

/-- Parametric `W`-support reduction at threshold `N`: collapsing the infinite sum over `w : ℕ`
onto `ReducedObsTime wMin wMax N` (`eq:gammai:largerws`). -/
theorem tsum_obsTime_gammaObs_eq_sum_reducedObsTime {V : Type*} [Fintype V]
    (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (N : ℕ) (t : V → CascadeProcess → BoundedTime N) (xTilde : V → Finset CascadeProcess) :
    (∑' w : ℕ, (P_W w).toReal *
        ∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i)) =
      ∑ w : ReducedObsTime wMin wMax N,
        reducedObsPrior (fun u ↦ (P_W u).toReal) wMin wMax N w *
          ∏ i : V, reducedGamma fObs N i w (fun I ↦ (t i I).toENat) (xTilde i) := by
  let fW : ℕ → ℝ := fun u ↦ (P_W u).toReal
  let G_val : ℕ → ℝ := fun w ↦ ∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i)
  have hfW_sum : Summable fW := (ENNReal.hasSum_toReal P_W.tsum_coe_ne_top).summable
  have hG_add (k : ℕ) : fW (k + N) * G_val (k + N) = fW (k + N) * G_val N :=
    congrArg (fW (k + N) * ·) (Finset.prod_congr rfl fun i _ ↦ gammaObs_eq_of_ge fObs i
      (Nat.le_add_left N k) (fun I ↦ BoundedTime.toENat_le_or_eq_top (t i I)) (xTilde i))
  have hprod_sum : Summable (fun w ↦ fW w * G_val w) := by
    rw [← summable_nat_add_iff N]; simp_rw [hG_add]
    exact ((summable_nat_add_iff N).mpr hfW_sum).mul_right (G_val N)
  have hout_zero {w : ℕ} (h : ¬ (wMin ≤ w ∧ (w : ℕ∞) ≤ wMax)) : fW w = 0 := by
    have : w < wMin ∨ wMax < (w : ℕ∞) := by by_contra h'; push Not at h'; exact h h'
    simp [fW, hPW w this]
  let F_sub := (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)
  have hhead : ∑ w ∈ Finset.range N, fW w * G_val w =
      ∑ u : {w : ℕ // w ∈ F_sub}, reducedObsPrior fW wMin wMax N (some u) *
        ∏ i : V, reducedGamma fObs N i (some u) (fun I ↦ (t i I).toENat) (xTilde i) := by
    rw [← Finset.sum_subset (fun w hw ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).2)
      fun w hw_r hw_n ↦ by rw [hout_zero fun ⟨h1, h2⟩ ↦ hw_n (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨h1, Finset.mem_range.mp hw_r⟩, h2⟩), zero_mul],
      ← Finset.sum_coe_sort F_sub]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [reducedObsPrior_some]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (reducedGamma_some fObs N i u _ _).symm
  have htail : (∑' k : ℕ, fW (k + N) * G_val (k + N)) = reducedObsPrior fW wMin wMax N none *
      ∏ i : V, reducedGamma fObs N i (none : ReducedObsTime wMin wMax N)
        (fun I ↦ (t i I).toENat) (xTilde i) := by
    simp_rw [hG_add]; rw [tsum_mul_right, reducedObsPrior_none,
      show G_val N = ∏ i : V, reducedGamma fObs N i (none : ReducedObsTime wMin wMax N)
        (fun I ↦ (t i I).toENat) (xTilde i) from
        Finset.prod_congr rfl fun i _ ↦ (reducedGamma_none fObs wMin wMax N i _ _).symm]
    congr 1; let S_tail : Set ℕ := {w : ℕ | wMin ≤ w ∧ N ≤ w ∧ (w : ℕ∞) ≤ wMax}
    change (∑' k : ℕ, fW (k + N)) = ∑' w : ↑S_tail, fW w.1
    rw [tsum_subtype, ← (hfW_sum.indicator S_tail).sum_add_tsum_nat_add N,
      Finset.sum_eq_zero fun w hw ↦ Set.indicator_of_notMem
        (fun hm : w ∈ S_tail ↦ not_le_of_gt (Finset.mem_range.mp hw) hm.2.1) fW, zero_add]
    refine tsum_congr fun k ↦ ?_; by_cases hm : k + N ∈ S_tail
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, hout_zero fun ⟨h1, h2⟩ ↦ hm ⟨h1, Nat.le_add_left N k, h2⟩]
  change (∑' w, fW w * G_val w) = _
  rw [← hprod_sum.sum_add_tsum_nat_add N, hhead, htail, add_comm,
    (Fintype.sum_option fun w : ReducedObsTime wMin wMax N ↦ reducedObsPrior fW wMin wMax N w *
      ∏ i : V, reducedGamma fObs N i w (fun I ↦ (t i I).toENat) (xTilde i)).symm]

private theorem master_bounded_marginalization {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (N : ℕ) (Q : (V → CascadeProcess → ℕ∞) → Prop) [DecidablePred Q]
    (x0 xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧
          (∀ i I, infectionTime G x0 ω.delays i I < (N : ℕ∞) ∨
            infectionTime G x0 ω.delays i I = ⊤) ∧ Q (infectionTime G x0 ω.delays)}).toReal =
      ∑ w : ReducedObsTime wMin wMax N, ∑ t : V → CascadeProcess → BoundedTime N,
        ∑ s : G.Dart → CascadeProcess → Fin 2, if Q (fun i I ↦ (t i I).toENat) then
          reducedObsPrior (fun u ↦ (P_W u).toReal) wMin wMax N w * (P_X0 x0).toReal *
            (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
              reducedGamma (fun i y x ↦ (P_obs i x y).toReal) N i w
                (fun I ↦ (t i I).toENat) (xTilde i) *
              psiIn G i (fun I ↦ (t i I).toENat) s) *
            (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u) else 0 := by
  classical
  let fObs := fun i y x ↦ (P_obs i x y).toReal
  let R := fun d : G.Dart → CascadeProcess → Bool → TransferDuration ↦
    (∀ i I, infectionTime G x0 d i I < (N : ℕ∞) ∨ infectionTime G x0 d i I = ⊤) ∧
      Q (infectionTime G x0 d)
  let tsBase (t : V → CascadeProcess → BoundedTime N) (s : G.Dart → CascadeProcess → Fin 2) : ℝ :=
    (P_X0 x0).toReal *
      (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) * psiIn G i (fun I ↦ (t i I).toENat) s) *
      (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u)
  let wObs (w : ℕ) (t : V → CascadeProcess → BoundedTime N) : ℝ :=
    (P_W w).toReal * ∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i)
  rw [toReal_diffusionMeasure_event_eq_tsum G P_X0 P_W lam hlam P_obs x0 xTilde R]
  have step1 (w : ℕ) : (∑ d, if R d then (P_X0 x0).toReal * (P_W w).toReal *
        fullActivationKernel lam d * obsSnapshotKernel fObs xTilde (icState G x0 d w) else 0) =
      ∑ t : V → CascadeProcess → BoundedTime N, ∑ s : G.Dart → CascadeProcess → Fin 2,
        if Q (fun i I ↦ (t i I).toENat) then wObs w t * tsBase t s else 0 := by
    have hd_rw (d) : (if R d then (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
          obsSnapshotKernel fObs xTilde (icState G x0 d w) else 0) =
        ∑ t : V → CascadeProcess → BoundedTime N, if Q (fun i I ↦ (t i I).toENat) then
          (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
            ((∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
                (fun j I ↦ (t j I).toENat) d i) *
              (∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i))) else 0 := by
      rw [show (if R d then (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
            obsSnapshotKernel fObs xTilde (icState G x0 d w) else 0) =
          (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
            (if R d then obsSnapshotKernel fObs xTilde (icState G x0 d w) else 0) by
        split_ifs <;> ring, boundedTime_fTiKernel_sum_eq_ite G fObs N Q x0 w d xTilde,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    simp_rw [hd_rw]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hQ : Q (fun i I ↦ (t i I).toENat)
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hQ h,
        prod_fTiKernel_eq_sum_psiIn_sigmaCmp hG x0 _ (fun j J ↦ (t j J).toENat),
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [wObs, tsBase]
      rw [← sum_fullActivationKernel_eq_prod_psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s,
        Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
    · exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hQ).trans
        (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hQ).symm
  have hsum_w (t : V → CascadeProcess → BoundedTime N) (s : G.Dart → CascadeProcess → Fin 2) :
      Summable (fun w ↦ if Q (fun i I ↦ (t i I).toENat) then wObs w t * tsBase t s else 0) := by
    by_cases hQ : Q (fun i I ↦ (t i I).toENat)
    · simp only [hQ, ↓reduceIte]; rw [← summable_nat_add_iff N]
      have h_step (m : ℕ) : wObs (m + N) t * tsBase t s = (P_W (m + N)).toReal *
          ((∏ i : V, gammaObs fObs i N (fun I ↦ (t i I).toENat) (xTilde i)) * tsBase t s) := by
        dsimp only [wObs]; rw [mul_assoc]; congr 2
        exact Finset.prod_congr rfl fun i _ ↦ gammaObs_eq_of_ge fObs i (Nat.le_add_left N m)
          (fun I ↦ BoundedTime.toENat_le_or_eq_top (t i I)) (xTilde i)
      simp_rw [h_step]; exact ((summable_nat_add_iff N).mpr
        (ENNReal.hasSum_toReal P_W.tsum_coe_ne_top).summable).mul_right _
    · simp only [hQ, ↓reduceIte, summable_zero]
  have hsum_t : ∀ t ∈ Finset.univ, Summable fun w ↦ ∑ s : G.Dart → CascadeProcess → Fin 2,
      if Q (fun i I ↦ (t i I).toENat) then wObs w t * tsBase t s else 0 :=
    fun t _ ↦ summable_sum fun s _ ↦ hsum_w t s
  rw [tsum_congr step1, Summable.tsum_finsetSum hsum_t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases hQ : Q (fun i I ↦ (t i I).toENat)
  · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hQ h]
    rw [Summable.tsum_finsetSum fun s _ ↦ by simpa [hQ] using hsum_w t s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [tsum_mul_right, tsum_obsTime_gammaObs_eq_sum_reducedObsTime P_W hPW fObs N t xTilde,
      Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_; dsimp only [tsBase]
    rw [mul_assoc (reducedObsPrior _ _ _ _ w), ← mul_assoc (∏ i, _),
      mul_left_comm (∏ i, reducedGamma fObs N i w (fun I ↦ (t i I).toENat) (xTilde i)),
      ← Finset.prod_mul_distrib,
      show (∏ i, reducedGamma fObs N i w (fun I ↦ (t i I).toENat) (xTilde i) *
        (zetaNode (x0 i) (fun I ↦ (t i I).toENat) * psiIn G i (fun I ↦ (t i I).toENat) s)) =
        ∏ i, zetaNode (x0 i) (fun I ↦ (t i I).toENat) * reducedGamma fObs N i w
          (fun I ↦ (t i I).toENat) (xTilde i) * psiIn G i (fun I ↦ (t i I).toENat) s from
        Finset.prod_congr rfl fun _ _ ↦ by ring]; ring
  · simp only [hQ, ↓reduceIte, Finset.sum_const_zero, tsum_zero]

/-- Finite additivity of `.toReal` over fibers of `ω.init` on any event `S`. -/
theorem sum_init_toReal_diffusionMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (S : Set (DiffusionSample V G)) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs S).toReal =
      ∑ x0 : V → Finset CascadeProcess,
        (diffusionMeasure G P_X0 P_W lam hlam P_obs ({ω | ω.init = x0} ∩ S)).toReal := by
  let μ := diffusionMeasure G P_X0 P_W lam hlam P_obs
  have hmeas : μ S = ∑ x0 : V → Finset CascadeProcess, μ ({ω | ω.init = x0} ∩ S) := by
    conv_lhs => rw [← show (⋃ x0, ({ω : DiffusionSample V G | ω.init = x0} ∩ S)) = S from
      Set.ext fun _ ↦ by simp]
    rw [measure_iUnion (f := fun x0 ↦ {ω : DiffusionSample V G | ω.init = x0} ∩ S)
        (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1))
        fun _ ↦ trivial, tsum_fintype (L := .unconditional _)]
  rw [hmeas, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]

private theorem toReal_cond_resampledMeasure {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (T_max : ℕ) (xTilde : V → Finset CascadeProcess) (A : Set (DiffusionSample V G))
    (hobs : resampledMeasure G P_X0 P_W lam hlam P_obs T_max (obsEvent xTilde) ≠ 0) :
    (ProbabilityTheory.cond (resampledMeasure G P_X0 P_W lam hlam P_obs T_max)
        (obsEvent xTilde) A).toReal =
      (diffusionMeasure G P_X0 P_W lam hlam P_obs (A ∩ obsEvent xTilde ∩
          tmaxEvent G T_max)).toReal /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde ∩
          tmaxEvent G T_max)).toReal := by
  let μ := diffusionMeasure G P_X0 P_W lam hlam P_obs
  let μ' := resampledMeasure G P_X0 P_W lam hlam P_obs T_max
  have hμ'_eq (B) : μ' B = (μ (tmaxEvent G T_max))⁻¹ * μ (B ∩ tmaxEvent G T_max) := by
    dsimp only [μ']; rw [resampledMeasure_def,
      ProbabilityTheory.cond_apply (s := tmaxEvent G T_max) trivial μ B, Set.inter_comm]
  have hT_ne : μ (tmaxEvent G T_max) ≠ 0 := fun hz ↦ hobs <| by
    have hle := (measure_mono (μ := μ) Set.inter_subset_right :
      μ (obsEvent xTilde ∩ tmaxEvent G T_max) ≤ μ (tmaxEvent G T_max))
    rw [hz, nonpos_iff_eq_zero] at hle; rw [hμ'_eq, hle, mul_zero]
  rw [ProbabilityTheory.cond_apply (s := obsEvent xTilde) trivial μ' A, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← div_eq_inv_mul, hμ'_eq (obsEvent xTilde ∩ A), hμ'_eq (obsEvent xTilde),
    ENNReal.toReal_mul, ENNReal.toReal_mul, show obsEvent xTilde ∩ A ∩ tmaxEvent G T_max =
      A ∩ obsEvent xTilde ∩ tmaxEvent G T_max from Set.ext fun _ ↦ by simp [and_comm]]
  exact mul_div_mul_left _ _ <| by
    rw [ENNReal.toReal_inv]; exact inv_ne_zero (ENNReal.toReal_pos hT_ne (measure_ne_top μ _)).ne'

private theorem sum_init_nodeInit_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (E : Set (DiffusionSample V G)) (i : V) (x0i : Finset CascadeProcess)
    (g : (V → Finset CascadeProcess) → ℝ)
    (hg : ∀ x0,
      (diffusionMeasure G P_X0 P_W lam hlam P_obs ({ω | ω.init = x0} ∩ E)).toReal = g x0) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs ({ω | ω.init i = x0i} ∩ E)).toReal =
      ∑ x0 : V → Finset CascadeProcess, if x0 i = x0i then g x0 else 0 := by
  rw [sum_init_toReal_diffusionMeasure]; refine Finset.sum_congr rfl fun x0 _ ↦ ?_
  split_ifs with hx
  · rw [show ({ω : DiffusionSample V G | ω.init = x0} ∩ ({ω | ω.init i = x0i} ∩ E)) =
        ({ω | ω.init = x0} ∩ E) from Set.ext fun _ ↦
        ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, (congrFun h1 i).trans hx, h3⟩⟩, hg x0]
  · rw [show ({ω : DiffusionSample V G | ω.init = x0} ∩ ({ω | ω.init i = x0i} ∩ E)) = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2, _⟩ ↦ hx ((congrFun h1 i).symm.trans h2),
      measure_empty, ENNReal.toReal_zero]

private theorem sum_init_infTime_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (E : Set (DiffusionSample V G)) (i : V) (I : CascadeProcess) (tiENat : ℕ∞) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | infectionTime G ω.init ω.delays i I = tiENat} ∩ E)).toReal =
      ∑ x0 : V → Finset CascadeProcess, (diffusionMeasure G P_X0 P_W lam hlam P_obs
          ({ω | ω.init = x0 ∧ infectionTime G ω.init ω.delays i I = tiENat} ∩ E)).toReal := by
  rw [sum_init_toReal_diffusionMeasure]; exact Finset.sum_congr rfl fun x0 _ ↦ congrArg
    (fun S ↦ (diffusionMeasure G P_X0 P_W lam hlam P_obs S).toReal) (Set.ext fun _ ↦ by
      simp [and_assoc])

section GlobalFactorizations

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hG : HasNontrivialComponents G) (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
  {wMin : ℕ} {wMax : ℕ∞} (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
  (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
  (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))

include hG hPW in
private theorem bounded_globalGamma_sum_eq (N : ℕ) (E : Set (DiffusionSample V G))
    (Q : (V → CascadeProcess → ℕ∞) → Prop) (x0 xTilde : V → Finset CascadeProcess)
    (q : (V → CascadeProcess → BoundedTime N) → Prop) [DecidablePred q]
    (hq : ∀ t : V → CascadeProcess → BoundedTime N, q t ↔ Q (fun i I ↦ (t i I).toENat))
    (hE : ({ω : DiffusionSample V G | ω.init = x0 ∧ Q (infectionTime G ω.init ω.delays)} ∩ E) =
      {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧
        (∀ j J, infectionTime G x0 ω.delays j J < (N : ℕ∞) ∨
          infectionTime G x0 ω.delays j J = ⊤) ∧ Q (infectionTime G x0 ω.delays)})
    (c : ℝ) (fNode : V → Finset CascadeProcess → ℝ)
    (hfX0 : (P_X0 x0).toReal = c * ∏ i, fNode i (x0 i)) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0 ∧ Q (infectionTime G ω.init ω.delays)} ∩ E)).toReal =
      ∑ w : ReducedObsTime wMin wMax N, ∑ t : V → CascadeProcess → BoundedTime N,
        ∑ s : G.Dart → CascadeProcess → Fin 2, if q t then
          reducedObsPrior (fun u ↦ (P_W u).toReal) wMin wMax N w * c *
            (∏ i : V, fNode i (x0 i) * zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
              reducedGamma (fun j y x ↦ (P_obs j x y).toReal) N i w
                (fun I ↦ (t i I).toENat) (xTilde i) * psiIn G i (fun I ↦ (t i I).toENat) s) *
            (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u) else 0 := by
  classical
  rw [hE, master_bounded_marginalization hG P_X0 P_W hPW lam hlam P_obs N Q x0 xTilde]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_; by_cases ht : q t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hq t).mp ht) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht h, hfX0,
      ← mul_assoc (reducedObsPrior _ _ _ _ _), mul_assoc (reducedObsPrior _ _ _ _ _ * c)]
    congr 2; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hq t).mpr h) ht,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht]

include hG hPW in
private theorem small_globalGamma_sum_eq (Q : (V → CascadeProcess → ℕ∞) → Prop)
    (x0 xTilde : V → Finset CascadeProcess)
    (q : (V → CascadeProcess → SmallTime V) → Prop) [DecidablePred q]
    (hq : ∀ t : V → CascadeProcess → SmallTime V, q t ↔ Q (fun i I ↦ (t i I).toENat)) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0 ∧ Q (infectionTime G ω.init ω.delays)} ∩ obsEvent xTilde)).toReal =
      ∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2, if q t then
          globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
            lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0 := by
  have hE : ({ω : DiffusionSample V G | ω.init = x0 ∧ Q (infectionTime G ω.init ω.delays)} ∩
      obsEvent xTilde) = {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧
        (∀ j J, infectionTime G x0 ω.delays j J < (Fintype.card V : ℕ∞) ∨
          infectionTime G x0 ω.delays j J = ⊤) ∧ Q (infectionTime G x0 ω.delays)} :=
    Set.ext fun ω ↦ by
      simp only [Set.mem_inter_iff, mem_obsEvent_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦
          ⟨h1, h3, infectionTime_lt_card_or_eq_top G x0 ω.delays, h1 ▸ h2⟩,
        fun ⟨h1, h3, _, h2⟩ ↦ ⟨⟨h1, h1.symm ▸ h2⟩, h3⟩⟩
  rw [bounded_globalGamma_sum_eq hG P_X0 P_W hPW lam hlam P_obs (Fintype.card V) (obsEvent xTilde)
    Q x0 xTilde q hq hE (P_X0 x0).toReal (fun _ _ ↦ (1 : ℝ)) (by simp)]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_; by_cases ht : q t <;> simp only [ht, ↓reduceIte]
  rw [globalGamma_apply]; congr 2; exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [smallNodeFactor_apply, one_mul]
include hG hPW in
/-- Exact finite-domain marginalization of `globalGamma` recovering `ℙ(X^(0) = x0, 𝒪_n)`. -/
theorem toReal_diffusionMeasure_init_inter_obsEvent_eq_sum_globalGamma
    (x0 xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs ({ω | ω.init = x0} ∩ obsEvent xTilde)).toReal =
      ∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
            lam (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s := by
  simpa only [and_true, ite_true] using small_globalGamma_sum_eq hG P_X0 P_W hPW lam hlam P_obs
    (fun _ ↦ True) x0 xTilde (fun _ ↦ True) fun _ ↦ Iff.rfl
include hG hPW in
/-- Partition-function identity: `ℙ(𝒪_n)` equals the full finite sum of `globalGamma`. -/
theorem toReal_diffusionMeasure_obsEvent_eq_sum_globalGamma (xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde)).toReal =
      ∑ x0 : V → Finset CascadeProcess, ∑ w : SmallObsTime V wMin wMax,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
            lam (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s := by
  rw [sum_init_toReal_diffusionMeasure]; exact Finset.sum_congr rfl fun x0 _ ↦
    toReal_diffusionMeasure_init_inter_obsEvent_eq_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs
      x0 xTilde
include hG hPW in
/-- Exact posterior `ℙ(X^(0) = x0 | 𝒪_n)` expressed via `globalGamma`. -/
theorem cond_diffusionMeasure_init_eq_div_sum_globalGamma
    (x0 xTilde : V → Finset CascadeProcess) :
    (ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | ω.init = x0}).toReal =
      (∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
            lam (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s) /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde)).toReal := by
  rw [toReal_cond_diffusionMeasure, toReal_diffusionMeasure_init_inter_obsEvent_eq_sum_globalGamma
    hG P_X0 P_W hPW lam hlam P_obs]
include hG hPW in
/-- Single-node initial-state joint probability `ℙ(X_i^(0) = x0i, 𝒪_n)` via `globalGamma`. -/
theorem toReal_diffusionMeasure_nodeInit_inter_obsEvent_eq_sum_globalGamma
    (xTilde : V → Finset CascadeProcess) (i : V) (x0i : Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init i = x0i} ∩ obsEvent xTilde)).toReal =
      ∑ x0 : V → Finset CascadeProcess, if x0 i = x0i then
        ∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
          ∑ s : G.Dart → CascadeProcess → Fin 2,
            globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
              lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0 :=
  sum_init_nodeInit_filter P_X0 P_W lam hlam P_obs (obsEvent xTilde) i x0i _ fun x0 ↦
    toReal_diffusionMeasure_init_inter_obsEvent_eq_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs
      x0 xTilde
include hG hPW in
/-- Single-node initial-state posterior `ℙ(X_i^(0) = x0i | 𝒪_n)` via `globalGamma`. -/
theorem cond_diffusionMeasure_nodeInit_eq_div_sum_globalGamma
    (xTilde : V → Finset CascadeProcess) (i : V) (x0i : Finset CascadeProcess) :
    (ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | ω.init i = x0i}).toReal =
      (∑ x0 : V → Finset CascadeProcess, if x0 i = x0i then
        ∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
          ∑ s : G.Dart → CascadeProcess → Fin 2,
            globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
              lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0) /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde)).toReal := by
  rw [toReal_cond_diffusionMeasure,
    toReal_diffusionMeasure_nodeInit_inter_obsEvent_eq_sum_globalGamma
      hG P_X0 P_W hPW lam hlam P_obs]
include hG hPW in
/-- Exact joint probability `ℙ(X^(0) = x0, T_i^I = tiI, 𝒪_n)` via `globalGamma`. -/
theorem toReal_diffusionMeasure_init_infectionTime_inter_obsEvent_eq_sum_globalGamma
    (x0 xTilde : V → Finset CascadeProcess) (i : V) (I : CascadeProcess) (tiI : SmallTime V) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0 ∧ infectionTime G ω.init ω.delays i I = tiI.toENat} ∩
          obsEvent xTilde)).toReal =
      ∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2, if t i I = tiI then
          globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
            lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0 := by
  classical
  exact small_globalGamma_sum_eq hG P_X0 P_W hPW lam hlam P_obs (fun T ↦ T i I = tiI.toENat) x0
    xTilde (fun t ↦ t i I = tiI) fun t ↦
      ⟨fun h ↦ congrArg _ h, fun h ↦ BoundedTime.toENat_injective _ h⟩
include hG hPW in
/-- Marginal infection-time joint probability `ℙ(T_i^I = tiI, 𝒪_n)` via `globalGamma`. -/
theorem toReal_diffusionMeasure_infectionTime_inter_obsEvent_eq_sum_globalGamma
    (xTilde : V → Finset CascadeProcess) (i : V) (I : CascadeProcess) (tiI : SmallTime V) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | infectionTime G ω.init ω.delays i I = tiI.toENat} ∩ obsEvent xTilde)).toReal =
      ∑ x0 : V → Finset CascadeProcess, ∑ w : SmallObsTime V wMin wMax,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t i I = tiI then
            globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
              lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0 := by
  rw [sum_init_infTime_filter]; exact Finset.sum_congr rfl fun x0 _ ↦
    toReal_diffusionMeasure_init_infectionTime_inter_obsEvent_eq_sum_globalGamma hG P_X0 P_W hPW
      lam hlam P_obs x0 xTilde i I tiI
include hG hPW in
/-- Marginal infection-time posterior `ℙ(T_i^I = tiI | 𝒪_n)` expressed via `globalGamma`. -/
theorem cond_diffusionMeasure_infectionTime_eq_div_sum_globalGamma
    (xTilde : V → Finset CascadeProcess) (i : V) (I : CascadeProcess) (tiI : SmallTime V) :
    (ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | infectionTime G ω.init ω.delays i I = tiI.toENat}).toReal =
      (∑ x0 : V → Finset CascadeProcess, ∑ w : SmallObsTime V wMin wMax,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t i I = tiI then
            globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
              lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0) /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde)).toReal := by
  rw [toReal_cond_diffusionMeasure,
    toReal_diffusionMeasure_infectionTime_inter_obsEvent_eq_sum_globalGamma
      hG P_X0 P_W hPW lam hlam P_obs]
section Truncated
variable (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ)
  (hX0 : ∀ x0, (P_X0 x0).toReal = factorizedInitPrior fX0_node x0)
include hG hPW hX0 in
private theorem trunc_globalGammaPrime_sum_eq (Q : (V → CascadeProcess → ℕ∞) → Prop)
    (x0 xTilde : V → Finset CascadeProcess)
    (q : (V → CascadeProcess → TruncTime T_max) → Prop) [DecidablePred q]
    (hq : ∀ t : V → CascadeProcess → TruncTime T_max, q t ↔ Q (fun i I ↦ (t i I).toENat)) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0 ∧ Q (infectionTime G ω.init ω.delays)} ∩
          (obsEvent xTilde ∩ tmaxEvent G T_max))).toReal =
      ∑ w : TruncObsTime wMin wMax T_max, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2, if q t then
          globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
            (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0 := by
  have hE : ({ω : DiffusionSample V G | ω.init = x0 ∧ Q (infectionTime G ω.init ω.delays)} ∩
      (obsEvent xTilde ∩ tmaxEvent G T_max)) = {ω | ω.init = x0 ∧ ω.snapshot = xTilde ∧
        (∀ j J, infectionTime G x0 ω.delays j J < ((T_max + 1 : ℕ) : ℕ∞) ∨
          infectionTime G x0 ω.delays j J = ⊤) ∧ Q (infectionTime G x0 ω.delays)} :=
    Set.ext fun ω ↦ by
      simp only [Set.mem_inter_iff, mem_obsEvent_iff, mem_tmaxEvent_iff, enat_lt_succ_iff_le]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h3, h1 ▸ h4, h1 ▸ h2⟩,
        fun ⟨h1, h3, h4, h2⟩ ↦ ⟨⟨h1, h1.symm ▸ h2⟩, h3, h1.symm ▸ h4⟩⟩
  rw [bounded_globalGamma_sum_eq hG P_X0 P_W hPW lam hlam P_obs (T_max + 1)
    (obsEvent xTilde ∩ tmaxEvent G T_max) Q x0 xTilde q hq hE 1 fX0_node
    (by rw [hX0 x0, factorizedInitPrior_apply, one_mul])]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_; by_cases ht : q t <;> simp only [ht, ↓reduceIte]
  rw [globalGammaPrime_apply, mul_one]; congr 2; exact Finset.prod_congr rfl fun i _ ↦
    (truncNodeFactor_apply G fX0_node (fun j y x ↦ (P_obs j x y).toReal) T_max xTilde i w (x0 i)
      (t i) s).symm
include hG hPW hX0 in
/-- Exact `T_max`-truncated joint probability `ℙ(X^(0) = x0, 𝒪_n, tmaxEvent G T_max)` under a
factorized initial-state prior, expressed via `globalGammaPrime`. -/
theorem toReal_diffusionMeasure_init_obsEvent_tmaxEvent_eq_sum_globalGammaPrime
    (x0 xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0} ∩ obsEvent xTilde ∩ tmaxEvent G T_max)).toReal =
      ∑ w : TruncObsTime wMin wMax T_max, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node
            lam (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s := by
  simpa only [Set.inter_assoc, and_true, ite_true] using trunc_globalGammaPrime_sum_eq hG P_X0 P_W
    hPW lam hlam P_obs T_max fX0_node hX0 (fun _ ↦ True) x0 xTilde (fun _ ↦ True) fun _ ↦ Iff.rfl
include hG hPW hX0 in
/-- Truncated partition-function identity: `ℙ(𝒪_n ∩ tmaxEvent G T_max)` equals the full finite
sum of `globalGammaPrime`. -/
theorem toReal_diffusionMeasure_obsEvent_tmaxEvent_eq_sum_globalGammaPrime
    (xTilde : V → Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde ∩ tmaxEvent G T_max)).toReal =
      ∑ x0 : V → Finset CascadeProcess, ∑ w : TruncObsTime wMin wMax T_max,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node
            lam (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s := by
  rw [sum_init_toReal_diffusionMeasure]; refine Finset.sum_congr rfl fun x0 _ ↦ ?_
  rw [← Set.inter_assoc]
  exact toReal_diffusionMeasure_init_obsEvent_tmaxEvent_eq_sum_globalGammaPrime hG P_X0 P_W hPW
    lam hlam P_obs T_max fX0_node hX0 x0 xTilde
include hG hPW hX0 in
/-- Exact resampled posterior `ℙ'(X^(0) = x0 | 𝒪_n)` via `globalGammaPrime` (`eq:p'xi0`). -/
theorem cond_resampledMeasure_init_eq_div_sum_globalGammaPrime
    (x0 xTilde : V → Finset CascadeProcess)
    (hobs : resampledMeasure G P_X0 P_W lam hlam P_obs T_max (obsEvent xTilde) ≠ 0) :
    (ProbabilityTheory.cond (resampledMeasure G P_X0 P_W lam hlam P_obs T_max)
        (obsEvent xTilde) {ω | ω.init = x0}).toReal =
      (∑ w : TruncObsTime wMin wMax T_max, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node
            lam (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s) /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs
          (obsEvent xTilde ∩ tmaxEvent G T_max)).toReal := by
  rw [toReal_cond_resampledMeasure P_X0 P_W lam hlam P_obs T_max xTilde _ hobs,
    toReal_diffusionMeasure_init_obsEvent_tmaxEvent_eq_sum_globalGammaPrime hG P_X0 P_W hPW lam
      hlam P_obs T_max fX0_node hX0 x0 xTilde]
include hG hPW hX0 in
/-- Single-node initial-state `T_max`-truncated joint probability via `globalGammaPrime`. -/
theorem toReal_diffusionMeasure_nodeInit_obsEvent_tmaxEvent_eq_sum_globalGammaPrime
    (xTilde : V → Finset CascadeProcess) (i : V) (x0i : Finset CascadeProcess) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init i = x0i} ∩ obsEvent xTilde ∩ tmaxEvent G T_max)).toReal =
      ∑ x0 : V → Finset CascadeProcess, if x0 i = x0i then
        ∑ w : TruncObsTime wMin wMax T_max, ∑ t : V → CascadeProcess → TruncTime T_max,
          ∑ s : G.Dart → CascadeProcess → Fin 2,
            globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node
              lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0 := by
  rw [Set.inter_assoc]; exact sum_init_nodeInit_filter P_X0 P_W lam hlam P_obs
    (obsEvent xTilde ∩ tmaxEvent G T_max) i x0i _ fun x0 ↦ by
      rw [← Set.inter_assoc]
      exact toReal_diffusionMeasure_init_obsEvent_tmaxEvent_eq_sum_globalGammaPrime hG P_X0 P_W
        hPW lam hlam P_obs T_max fX0_node hX0 x0 xTilde
include hG hPW hX0 in
/-- Resampled single-node initial-state posterior `ℙ'(X_i^(0) = x0i | 𝒪_n)` via
`globalGammaPrime`. -/
theorem cond_resampledMeasure_nodeInit_eq_div_sum_globalGammaPrime
    (xTilde : V → Finset CascadeProcess) (i : V) (x0i : Finset CascadeProcess)
    (hobs : resampledMeasure G P_X0 P_W lam hlam P_obs T_max (obsEvent xTilde) ≠ 0) :
    (ProbabilityTheory.cond (resampledMeasure G P_X0 P_W lam hlam P_obs T_max)
        (obsEvent xTilde) {ω | ω.init i = x0i}).toReal =
      (∑ x0 : V → Finset CascadeProcess, if x0 i = x0i then
        ∑ w : TruncObsTime wMin wMax T_max, ∑ t : V → CascadeProcess → TruncTime T_max,
          ∑ s : G.Dart → CascadeProcess → Fin 2,
            globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node
              lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0) /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs
          (obsEvent xTilde ∩ tmaxEvent G T_max)).toReal := by
  rw [toReal_cond_resampledMeasure P_X0 P_W lam hlam P_obs T_max xTilde _ hobs,
    toReal_diffusionMeasure_nodeInit_obsEvent_tmaxEvent_eq_sum_globalGammaPrime hG P_X0 P_W hPW
      lam hlam P_obs T_max fX0_node hX0 xTilde i x0i]
include hG hPW hX0 in
/-- Exact `T_max`-truncated infection-time joint probability
`ℙ(X^(0) = x0, T_i^I = tiI, 𝒪_n, tmaxEvent G T_max)` via `globalGammaPrime`. -/
theorem toReal_diffusionMeasure_init_infTime_obsEvent_tmaxEvent_eq_sum_globalGammaPrime
    (x0 xTilde : V → Finset CascadeProcess) (i : V) (I : CascadeProcess) (tiI : TruncTime T_max) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0 ∧ infectionTime G ω.init ω.delays i I = tiI.toENat} ∩
          obsEvent xTilde ∩ tmaxEvent G T_max)).toReal =
      ∑ w : TruncObsTime wMin wMax T_max, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2, if t i I = tiI then
          globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node
            lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0 := by
  classical
  rw [Set.inter_assoc]; exact trunc_globalGammaPrime_sum_eq hG P_X0 P_W hPW lam hlam P_obs T_max
    fX0_node hX0 (fun T ↦ T i I = tiI.toENat) x0 xTilde (fun t ↦ t i I = tiI) fun t ↦
      ⟨fun h ↦ congrArg _ h, fun h ↦ BoundedTime.toENat_injective _ h⟩
include hG hPW hX0 in
/-- Marginal `T_max`-truncated infection-time joint probability
`ℙ(T_i^I = tiI, 𝒪_n, tmaxEvent G T_max)` via `globalGammaPrime`. -/
theorem toReal_diffusionMeasure_infTime_obsEvent_tmaxEvent_eq_sum_globalGammaPrime
    (xTilde : V → Finset CascadeProcess) (i : V) (I : CascadeProcess) (tiI : TruncTime T_max) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | infectionTime G ω.init ω.delays i I = tiI.toENat} ∩
          obsEvent xTilde ∩ tmaxEvent G T_max)).toReal =
      ∑ x0 : V → Finset CascadeProcess, ∑ w : TruncObsTime wMin wMax T_max,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t i I = tiI then
            globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node
              lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0 := by
  rw [Set.inter_assoc, sum_init_infTime_filter]
  refine Finset.sum_congr rfl fun x0 _ ↦ ?_; rw [← Set.inter_assoc]
  exact toReal_diffusionMeasure_init_infTime_obsEvent_tmaxEvent_eq_sum_globalGammaPrime hG P_X0
    P_W hPW lam hlam P_obs T_max fX0_node hX0 x0 xTilde i I tiI
include hG hPW hX0 in
/-- Resampled marginal infection-time posterior `ℙ'(T_i^I = tiI | 𝒪_n)` via `globalGammaPrime`. -/
theorem cond_resampledMeasure_infectionTime_eq_div_sum_globalGammaPrime
    (xTilde : V → Finset CascadeProcess) (i : V) (I : CascadeProcess) (tiI : TruncTime T_max)
    (hobs : resampledMeasure G P_X0 P_W lam hlam P_obs T_max (obsEvent xTilde) ≠ 0) :
    (ProbabilityTheory.cond (resampledMeasure G P_X0 P_W lam hlam P_obs T_max)
        (obsEvent xTilde) {ω | infectionTime G ω.init ω.delays i I = tiI.toENat}).toReal =
      (∑ x0 : V → Finset CascadeProcess, ∑ w : TruncObsTime wMin wMax T_max,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t i I = tiI then
            globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node
              lam (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s else 0) /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs
          (obsEvent xTilde ∩ tmaxEvent G T_max)).toReal := by
  rw [toReal_cond_resampledMeasure P_X0 P_W lam hlam P_obs T_max xTilde _ hobs,
    toReal_diffusionMeasure_infTime_obsEvent_tmaxEvent_eq_sum_globalGammaPrime hG P_X0 P_W hPW lam
      hlam P_obs T_max fX0_node hX0 xTilde i I tiI]
end Truncated
end GlobalFactorizations
end
end Papers.arxiv_2310_19138
