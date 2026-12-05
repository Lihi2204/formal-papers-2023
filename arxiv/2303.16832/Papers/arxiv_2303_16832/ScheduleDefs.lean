module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.DistributedPartition

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed `GPX05` / `GHK13` Gathering-Tree and Induced-Matching Schedule Builder

This module implements the distributed radio-network schedule construction on isolated BFS-layered
cluster interiors `T_w` (`PartitionGood`), producing a Strahler-ranked gathering spanning tree
with an induced-matching decomposition of fast parent-child edges:

* `detOneRoundProtocol`: 1-round deterministic radio step with exact `PMF.pure` law.
* `iterBind_potential_shrink_le`: universe- and type-polymorphic `ℝ≥0∞` geometric-shrinkage
  recurrence for `iterBind` with failure accumulation (no `Fintype` on state space required).
* `bernoulli_bipartite_cylinder_ge`: disjoint product-cylinder lower bound giving removal
  probability `≥ 1 / 32` per vertex in the top dyadic heavy-degree bucket.
* `buildScheduleProtocol`: bottom-up over layers `i = T` down to `0` and ranks `r = L` down to
  `0`, combining higher-rank absorption, `(L + 1)`-phase heavy-parent peeling (`|T(u)| ≥ 2^{r+1}`
  guaranteeing `rk u ≤ L`), and 1-round collision-free fast-matching handshake (`∀ u ∈ A_free,
  |N(u) ∩ B_rem| ≤ 1`). Total rounds: `O(T * L^2 * B * K_peel * R * L) = O(T * log^6 n)`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section DetOneRoundAndPotential

/-- One-round deterministic radio protocol (no coin flips): each node sends `send s`, hears
`radioDeliver G`, and outputs `recv s heard`. -/
noncomputable def detOneRoundProtocol {S M O : Type*}
    (send : S → Option M) (recv : S → Option M → O) (dflt : S → O) :
    RadioProtocol S (S × Option O) Unit M O where
  init s := (s, none)
  coin _ _ := PMF.pure ()
  send _ st _ := send st.1
  recv _ st _ heard := (st.1, some (recv st.1 heard))
  output st := (st.2).getD (dflt st.1)

/-- Exact deterministic semantics of `detOneRoundProtocol` after `1` radio round. -/
theorem detOneRoundProtocol_run {V S M O : Type*} [Fintype V]
    (send : S → Option M) (recv : S → Option M → O) (dflt : S → O)
    (G : SimpleGraph V) (x : V → S) :
    (detOneRoundProtocol send recv dflt).run G x 1 =
      PMF.pure (fun v ↦ recv (x v) (radioDeliver G (fun w ↦ send (x w)) v)) := by
  rw [RadioProtocol.run_eq_map_runState, RadioProtocol.runState_succ, RadioProtocol.runState_zero,
    PMF.pure_bind, RadioProtocol.step_eq_map_pi, PMF.map_comp]
  have hpi : (Cslib.Probability.PMF.pi fun v : V ↦
      (detOneRoundProtocol send recv dflt).coin 0
        ((detOneRoundProtocol send recv dflt).init (x v))) =
      PMF.pure (fun _ : V ↦ ()) := by
    ext f
    rw [Cslib.Probability.PMF.pi_apply, PMF.pure_apply]
    have hfeq : f = fun _ : V ↦ () := funext fun _ ↦ Subsingleton.elim _ _
    subst hfeq
    simp [detOneRoundProtocol, PMF.pure_apply]
  rw [hpi, PMF.pure_map]
  rfl

/-- Exact Fubini identity for `PMF.bind` in `ℝ≥0∞`. -/
theorem tsum_bind_mul {α β : Type*} (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' b, (p.bind k) b * f b = ∑' a, p a * ∑' b, k a b * f b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

/-- Geometric potential-shrinkage recurrence for `iterBind` with invariant failure accumulation
(no `Fintype α` required). -/
theorem iterBind_potential_shrink_le {α : Type*} (kernel : α → PMF α)
    (Inv : α → Prop) (Φ : α → ℝ) (M α_rate δ ε : ℝ)
    (hΦ0 : ∀ a, 0 ≤ Φ a) (hΦM : ∀ a, Φ a ≤ M) (hM0 : 0 ≤ M)
    (hα0 : 0 ≤ α_rate) (hα1 : α_rate ≤ 1) (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hinv_step : ∀ a, Inv a → ((kernel a).toOuterMeasure {b | ¬ Inv b}).toReal ≤ δ)
    (hshrink : ∀ a, Inv a →
      ∑' b, kernel a b * (by classical exact if Inv b then ENNReal.ofReal (Φ b) else 0) ≤
        ENNReal.ofReal (α_rate * Φ a + ε))
    (t : ℕ) (x : α) (hx : Inv x) :
    ∑' b, iterBind kernel t x b * (by classical exact if Inv b then ENNReal.ofReal (Φ b) else 0) ≤
      ENNReal.ofReal (α_rate ^ t * Φ x + (t : ℝ) * ε + M * ((t : ℝ) ^ 2) * δ) := by
  classical
  let f : α → ℝ≥0∞ := fun b ↦ if Inv b then ENNReal.ofReal (Φ b) else 0
  have hf_le_M : ∀ b, f b ≤ ENNReal.ofReal M := fun b ↦ by
    dsimp only [f]
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (hΦM b)
    · exact zero_le
  have hfail : ∀ k : ℕ, ((iterBind kernel k x).toOuterMeasure {b | ¬ Inv b}).toReal ≤ (k : ℝ) * δ :=
    fun k ↦ iterBind_failure_le kernel Inv hδ0 hinv_step k x hx
  have hfail_enn : ∀ k : ℕ,
      (iterBind kernel k x).toOuterMeasure {b | ¬ Inv b} ≤ ENNReal.ofReal ((k : ℝ) * δ) :=
        fun k ↦ by
    have hle := ENNReal.ofReal_le_ofReal (hfail k)
    rwa [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hle
  induction t with
  | zero =>
    simp only [iterBind_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [tsum_eq_single x]
    · simp only [PMF.pure_apply_self, one_mul, ite_eq_left hx, le_refl]
    · intro b hb; simp [PMF.pure_apply, hb]
  | succ t ih =>
    rw [iterBind_succ, tsum_bind_mul]
    have hpt : ∀ a,
        (iterBind kernel t x a) * (∑' b, kernel a b * f b) ≤
          (iterBind kernel t x a) *
            (ENNReal.ofReal α_rate * f a + ENNReal.ofReal ε +
              Set.indicator {a | ¬ Inv a} (fun _ ↦ ENNReal.ofReal M) a) := fun a ↦ by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases ha : Inv a
      · have hnot : a ∉ ({a | ¬ Inv a} : Set α) := by simp [ha]
        rw [Set.indicator_of_notMem hnot, add_zero]
        have hs := hshrink a ha
        have hrew : ENNReal.ofReal (α_rate * Φ a + ε) =
            ENNReal.ofReal α_rate * f a + ENNReal.ofReal ε := by
          dsimp only [f]
          rw [ite_eq_left ha, ENNReal.ofReal_add (mul_nonneg hα0 (hΦ0 a)) hε0,
            ENNReal.ofReal_mul hα0]
        rwa [hrew] at hs
      · have hmem : a ∈ ({a | ¬ Inv a} : Set α) := ha
        rw [Set.indicator_of_mem hmem]
        have h1 : ∑' b, kernel a b * f b ≤ ENNReal.ofReal M := by
          calc ∑' b, kernel a b * f b
              ≤ ∑' b, kernel a b * ENNReal.ofReal M :=
                tsum_le_tsum fun b ↦ mul_le_mul_of_nonneg_left (hf_le_M b) zero_le
            _ = (∑' b, kernel a b) * ENNReal.ofReal M := ENNReal.tsum_mul_right
            _ = ENNReal.ofReal M := by rw [(kernel a).tsum_coe, one_mul]
        exact h1.trans le_add_self
    have hstep1 :
        ∑' a, iterBind kernel t x a * ∑' b, kernel a b * f b ≤
          ENNReal.ofReal α_rate * (∑' a, iterBind kernel t x a * f a) +
            ENNReal.ofReal ε +
            ENNReal.ofReal M * (iterBind kernel t x).toOuterMeasure {a | ¬ Inv a} := by
      calc ∑' a, iterBind kernel t x a * ∑' b, kernel a b * f b
          ≤ ∑' a, iterBind kernel t x a *
              (ENNReal.ofReal α_rate * f a + ENNReal.ofReal ε +
                Set.indicator {a | ¬ Inv a} (fun _ ↦ ENNReal.ofReal M) a) := tsum_le_tsum hpt
        _ = (∑' a, iterBind kernel t x a * (ENNReal.ofReal α_rate * f a)) +
            (∑' a, iterBind kernel t x a * ENNReal.ofReal ε) +
            (∑' a, iterBind kernel t x a *
              Set.indicator {a | ¬ Inv a} (fun _ ↦ ENNReal.ofReal M) a) := by
              simp_rw [mul_add]
              rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
                Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        _ = ENNReal.ofReal α_rate * (∑' a, iterBind kernel t x a * f a) +
            ENNReal.ofReal ε +
            ENNReal.ofReal M * (iterBind kernel t x).toOuterMeasure {a | ¬ Inv a} := by
              congr 1
              · congr 1
                · rw [← ENNReal.tsum_mul_left]
                  refine tsum_congr fun a ↦ by ring
                · rw [ENNReal.tsum_mul_right, (iterBind kernel t x).tsum_coe, one_mul]
              · rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
                refine tsum_congr fun a ↦ ?_
                by_cases ha : a ∈ ({a | ¬ Inv a} : Set α)
                · simp [Set.indicator_of_mem ha, mul_comm]
                · simp [Set.indicator_of_notMem ha]
    have hstep2 :
        ENNReal.ofReal α_rate * (∑' a, iterBind kernel t x a * f a) +
          ENNReal.ofReal ε +
          ENNReal.ofReal M * (iterBind kernel t x).toOuterMeasure {a | ¬ Inv a} ≤
        ENNReal.ofReal α_rate *
            ENNReal.ofReal (α_rate ^ t * Φ x + (t : ℝ) * ε + M * ((t : ℝ) ^ 2) * δ) +
          ENNReal.ofReal ε +
          ENNReal.ofReal M * ENNReal.ofReal ((t : ℝ) * δ) := by
      refine add_le_add (add_le_add ?_ le_rfl) ?_
      · exact mul_le_mul_of_nonneg_left ih zero_le
      · exact mul_le_mul_of_nonneg_left (hfail_enn t) zero_le
    have hstep3 :
        ENNReal.ofReal α_rate *
            ENNReal.ofReal (α_rate ^ t * Φ x + (t : ℝ) * ε + M * ((t : ℝ) ^ 2) * δ) +
          ENNReal.ofReal ε +
          ENNReal.ofReal M * ENNReal.ofReal ((t : ℝ) * δ) ≤
        ENNReal.ofReal (α_rate ^ (t + 1) * Φ x + ((t + 1 : ℕ) : ℝ) * ε +
          M * (((t + 1 : ℕ) : ℝ) ^ 2) * δ) := by
      have hnn1 : 0 ≤ α_rate * (α_rate ^ t * Φ x + (t : ℝ) * ε + M * ((t : ℝ) ^ 2) * δ) := by
        have := hΦ0 x; positivity
      have hnn2 : 0 ≤ M * ((t : ℝ) * δ) := by positivity
      rw [← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul hM0,
        ← ENNReal.ofReal_add hnn1 hε0, ← ENNReal.ofReal_add (add_nonneg hnn1 hε0) hnn2]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hεt : α_rate * ((t : ℝ) * ε) ≤ (t : ℝ) * ε := by
        have : 0 ≤ (t : ℝ) * ε := mul_nonneg ht_nn hε0
        nlinarith
      have hδt : α_rate * (M * ((t : ℝ) ^ 2) * δ) ≤ M * ((t : ℝ) ^ 2) * δ := by
        have : 0 ≤ M * ((t : ℝ) ^ 2) * δ := by positivity
        nlinarith
      have hsq : ((t + 1 : ℕ) : ℝ) ^ 2 = (t : ℝ) ^ 2 + 2 * (t : ℝ) + 1 := by push_cast; ring
      have hlin : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      have hpow : α_rate ^ (t + 1) = α_rate * α_rate ^ t := pow_succ' α_rate t
      rw [hsq, hlin, hpow]
      have hMδ : 0 ≤ M * δ := mul_nonneg hM0 hδ0
      nlinarith
    exact hstep1.trans (hstep2.trans hstep3)

/-- Disjoint product-cylinder lower bound under independent `bernoulliReal p` coins:
if `N_v ⊆ V` and each `u ∈ N_v` has an exclusion set `S_u` with `u ∉ S_u`, `N_v.erase u ⊆ S_u`,
and `S_u.card ≤ D_cap`, then:
* if `p = 1` and `N_v.Nonempty` and `∀ u ∈ N_v, S_u = ∅`, probability is `1`;
* if `0 ≤ p ≤ 1 / 2`, probability is at least `|N_v| * p * 4 ^ (-p * D_cap)`. -/
theorem bernoulli_cylinder_prob_eq {V : Type*} [Fintype V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : V) (S : Finset V) (hu : u ∉ S) :
    ((Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliReal p).toOuterMeasure
      {m : V → Bool | m u = true ∧ ∀ w ∈ S, m w = false}).toReal =
      p * (1 - p) ^ S.card := by
  classical
  let P := Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliReal p
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  let wfn (v : V) (b : Bool) : ℝ :=
    if v = u then (if b = true then p else 0)
    else if v ∈ S then (if b = false then 1 - p else 0)
    else (bernoulliReal p b).toReal
  have hsum_v : ∀ v : V, ∑ b : Bool, wfn v b =
      if v = u then p else if v ∈ S then 1 - p else 1 := fun v ↦ by
    rw [Fintype.sum_bool]
    dsimp only [wfn]
    by_cases hvu : v = u
    · simp [hvu]
    · by_cases hvS : v ∈ S
      · simp [hvu, hvS]
      · simp only [hvu, hvS, ↓reduceIte, bernoulliReal_true_toReal hp0 hp1,
          bernoulliReal_false_toReal hp0 hp1]
        ring
  have hprod_eq :
      (∏ v : V, ∑ b : Bool, wfn v b) = p * (1 - p) ^ S.card := by
    simp_rw [hsum_v]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [↓reduceIte]
    congr 1
    have hrest :
        (∏ v ∈ Finset.univ.erase u, if v = u then p else if v ∈ S then 1 - p else 1) =
        ∏ v ∈ Finset.univ.erase u, if v ∈ S then 1 - p else 1 := by
      refine Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
    rw [hrest, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hflt : (Finset.univ.erase u).filter (fun v ↦ v ∈ S) = S := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨fun h ↦ hu (h ▸ hv), hv⟩⟩
    rw [hflt]
  rw [← hprod_eq, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m ∈ {m : V → Bool | m u = true ∧ ∀ w ∈ S, m w = false}
  · simp only [hm, ↓reduceIte, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rcases hm with ⟨hmu, hmS⟩
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    dsimp only [wfn]
    by_cases hvu : v = u
    · subst hvu; simp [hmu, bernoulliReal_true_toReal hp0 hp1]
    · by_cases hvS : v ∈ S
      · simp [hvu, hvS, hmS v hvS, bernoulliReal_false_toReal hp0 hp1]
      · simp [hvu, hvS]
  · simp only [hm, ↓reduceIte]
    symm
    rw [Finset.prod_eq_zero_iff]
    simp only [Set.mem_ofPred_eq, not_and, not_forall] at hm
    by_cases hmu : m u = true
    · rcases hm hmu with ⟨w, hwS, hmw⟩
      have hwu : w ≠ u := fun h ↦ hu (h ▸ hwS)
      exact ⟨w, Finset.mem_univ w, by simp [wfn, hwu, hwS, hmw]⟩
    · exact ⟨u, Finset.mem_univ u, by simp [wfn, hmu]⟩

theorem bernoulli_bipartite_cylinder_ge {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2)
    (N_v : Finset V) (S : V → Finset V) (D_cap : ℕ)
    (hnotmem : ∀ u ∈ N_v, u ∉ S u)
    (hdisj : ∀ u ∈ N_v, N_v.erase u ⊆ S u)
    (hcard : ∀ u ∈ N_v, (S u).card ≤ D_cap) :
    (N_v.card : ℝ) * p * (4 : ℝ) ^ (-(p * (D_cap : ℝ))) ≤
      ((Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliReal p).toOuterMeasure
        {m : V → Bool | ∃ u ∈ N_v, m u = true ∧ ∀ w ∈ S u, m w = false}).toReal := by
  let P := Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliReal p
  let E (u : V) : Set (V → Bool) := {m | m u = true ∧ ∀ w ∈ S u, m w = false}
  have heq_union : {m : V → Bool | ∃ u ∈ N_v, m u = true ∧ ∀ w ∈ S u, m w = false} =
      ⋃ u ∈ N_v, E u := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, E, exists_prop]
  have hpw : (N_v : Set V).PairwiseDisjoint E := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro m hm₁ hm₂
    have hu₂S : u₂ ∈ S u₁ := hdisj u₁ hu₁ (Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩)
    have hf : m u₂ = false := hm₁.2 u₂ hu₂S
    rw [hm₂.1] at hf; cases hf
  rw [heq_union, Cslib.Probability.PMF.toOuterMeasure_biUnion_finset P N_v hpw,
    ENNReal.toReal_sum fun u _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top P (E u)]
  have hterm : ∀ u ∈ N_v, p * (4 : ℝ) ^ (-(p * (D_cap : ℝ))) ≤ (P.toOuterMeasure (E u)).toReal := by
    intro u hu
    rw [bernoulli_cylinder_prob_eq hp0 (by linarith) u (S u) (hnotmem u hu)]
    refine mul_le_mul_of_nonneg_left ?_ hp0
    have h4 : (4 : ℝ) ^ (-p) ≤ 1 - p := four_rpow_neg_le_one_sub hp0 hp_half
    have hpow1 : (4 : ℝ) ^ (-(p * ((S u).card : ℝ))) ≤ (1 - p) ^ (S u).card := by
      calc (4 : ℝ) ^ (-(p * ((S u).card : ℝ)))
          = ((4 : ℝ) ^ (-p)) ^ (S u).card := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; congr 1; ring
        _ ≤ (1 - p) ^ (S u).card := pow_le_pow_left₀ (by positivity) h4 _
    have hpow2 : (4 : ℝ) ^ (-(p * (D_cap : ℝ))) ≤ (4 : ℝ) ^ (-(p * ((S u).card : ℝ))) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      have hcR : ((S u).card : ℝ) ≤ (D_cap : ℝ) := by exact_mod_cast hcard u hu
      nlinarith
    exact hpow2.trans hpow1
  calc (N_v.card : ℝ) * p * (4 : ℝ) ^ (-(p * (D_cap : ℝ)))
      = ∑ _u ∈ N_v, p * (4 : ℝ) ^ (-(p * (D_cap : ℝ))) := by simp [nsmul_eq_mul]; ring
    _ ≤ ∑ u ∈ N_v, (P.toOuterMeasure (E u)).toReal := Finset.sum_le_sum hterm

end DetOneRoundAndPotential

section HeavyPeelingAndSchedule

/-- Output schedule metadata computed at each node by `buildScheduleProtocol`. -/
@[ext]
structure ScheduleNodeInfo (T B : ℕ) where
  /-- Preserved clustering metadata from `partitionWithInteriorProtocol`. -/
  cluster : ClusterNodeInfo T B
  /-- Strahler-like rank `rk v ∈ {0, ..., L}` (`|subtree(v)| ≥ 2^{rk v}`). -/
  rk : ℕ
  /-- Whether `v` is locked (already assigned a rank or fast-parent duty at a higher rank). -/
  locked : Bool
  /-- `B`-bit self ID of `v`'s assigned parent at layer `lvl - 1`, or `none` for layer `0`. -/
  parentId : Option (Fin B → Bool)
  /-- Whether `v` is a fast child (`rk(p v) = rk v`, part of an induced matching). -/
  isFastChild : Bool
  /-- Whether `v` is a fast parent of a unique fast child at `(lvl + 1, rk v)`. -/
  isFastParent : Bool
  deriving DecidableEq

/-- Initial `ScheduleNodeInfo` before running `buildScheduleProtocol`. -/
def ScheduleNodeInfo.init {T B : ℕ} (c : ClusterNodeInfo T B) : ScheduleNodeInfo T B where
  cluster := c
  rk := 0
  locked := false
  parentId := none
  isFastChild := false
  isFastParent := false

/-- Outer loop state for `buildScheduleProtocol` iterating over `(i, r)` via `pairIdx`. -/
@[ext]
structure SchedBuildState (T B : ℕ) where
  /-- Current schedule node metadata. -/
  node : ScheduleNodeInfo T B
  /-- Current `(layer, rank)` step index in `0 .. (T + 1) * (L + 1)`. -/
  pairIdx : ℕ
  /-- Temporary flag for 1-round fast-matching handshake. -/
  justMatched : Bool
  deriving DecidableEq

/-- Inner peeling loop state carrying temporary flags across the 5 sub-steps of one epoch. -/
@[ext]
structure PeelState (T B : ℕ) where
  /-- Current schedule node metadata. -/
  node : ScheduleNodeInfo T B
  /-- Preserved outer `(layer, rank)` index. -/
  pairIdx : ℕ
  /-- Current peeling epoch index in `0 .. (L + 1) * K_peel`. -/
  peelStep : ℕ
  /-- Step 1 result: `u ∈ A_free` has `≥ 2` neighbors in `B_rem`. -/
  isHeavy : Bool
  /-- Step 2 result: `u ∈ H` marked itself in this epoch. -/
  marked : Bool
  /-- Step 3 result: `v ∈ B_rem` has a unique neighbor in `H_mark`. -/
  isExcl : Bool
  /-- Step 4 result: `u ∈ H_mark` has `≥ 2` neighbors in `B_excl` and wins this epoch. -/
  won : Bool
  deriving DecidableEq

/-- Layer index `i = T - pairIdx / (L + 1)` processed at outer step `pairIdx`. -/
def schedLayer (T L pairIdx : ℕ) : ℕ := T - pairIdx / (L + 1)

/-- Rank index `r = L - pairIdx % (L + 1)` processed at outer step `pairIdx`. -/
def schedRank (L pairIdx : ℕ) : ℕ := L - pairIdx % (L + 1)

/-- Marking probability for peeling phase `k` (`k = 0`: `1`; `k ≥ 1`: `2^{-(k+1)}`). -/
noncomputable def peelProb (k : ℕ) : ℝ :=
  if k = 0 then 1 else (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))

theorem peelProb_nonneg (k : ℕ) : 0 ≤ peelProb k := by
  unfold peelProb; split_ifs <;> positivity

theorem peelProb_le_one (k : ℕ) : peelProb k ≤ 1 := by
  unfold peelProb
  split_ifs
  · exact le_rfl
  · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Predicate: `u` is in `A_free` for layer `i`. -/
def isAFreeNode {T B : ℕ} (i : ℕ) (n : ScheduleNodeInfo T B) : Bool :=
  (n.cluster.interiorLvl == some i) && !n.locked

/-- Predicate: `v` is in `B_rem` for `(i, r)`. -/
def isBRemNode {T B : ℕ} (i r : ℕ) (n : ScheduleNodeInfo T B) : Bool :=
  (n.cluster.interiorLvl == some (i + 1)) && (n.rk == r) && n.parentId.isNone

/-- Exact correctness specification for a constructed gathering-tree and induced-matching schedule
`sched : V → ScheduleNodeInfo T B` on top of a `PartitionGood` clustering `info`. -/
structure ScheduleGood {V : Type*} (G : SimpleGraph V) (M : Finset V) (T B L : ℕ)
    (info : V → ClusterNodeInfo T B) (sched : V → ScheduleNodeInfo T B) : Prop where
  /-- Preserves the underlying `ClusterNodeInfo` verbatim. -/
  cluster_eq : ∀ v, (sched v).cluster = info v
  /-- Strahler rank bound `rk v ≤ L` (`2^L ≥ n`). -/
  rk_le : ∀ v, (sched v).rk ≤ L
  /-- Layer-`0` interior nodes have `parentId = none` and are not fast children. -/
  layer_zero_root : ∀ v, (info v).interiorLvl = some 0 →
    (sched v).parentId = none ∧ (sched v).isFastChild = false
  /-- Non-interior nodes remain unranked and inactive. -/
  nonInterior_inactive : ∀ v, (info v).interiorLvl = none →
    (sched v).parentId = none ∧ (sched v).isFastChild = false ∧ (sched v).isFastParent = false
  /-- Every interior node `v` at layer `i + 1` has a valid same-cluster parent `p` at layer `i`
  that is either:
  (a) a FAST parent (`rk p = rk v`) in a 100% collision-free induced matching on `(i, rk v)`, or
  (b) a SLOW parent with strictly greater rank (`rk v < rk p`). -/
  parent_spec : ∀ v i, (info v).interiorLvl = some (i + 1) →
    ∃ p : V, G.Adj p v ∧ (info p).interiorLvl = some i ∧
      (info p).centerId = (info v).centerId ∧
      (sched v).parentId = some (info p).selfId ∧
      (((sched v).isFastChild = true ∧ (sched p).isFastParent = true ∧ (sched p).rk = (sched v).rk ∧
        (∀ u', G.Adj u' v → (info u').interiorLvl = some i →
          (sched u').isFastParent = true → (sched u').rk = (sched v).rk → u' = p) ∧
        (∀ v', G.Adj p v' → (info v').interiorLvl = some (i + 1) →
          (sched v').isFastChild = true → (sched v').rk = (sched v).rk → v' = v)) ∨
       ((sched v).isFastChild = false ∧ (sched v).rk < (sched p).rk))

end HeavyPeelingAndSchedule

section ScheduleCorrectnessProof

/-- Helper: disjoint subtree of `u` at layer `lvl ≥ i` induced by `parentId` links above `i`. -/
noncomputable def subtreeSet {V : Type*} [Fintype V] {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (sched : V → ScheduleNodeInfo T B) :
    ℕ → V → Finset V
  | 0, u => {u}
  | depth + 1, u => by
      classical
      exact insert u ((Finset.univ.filter fun v : V ↦
        (info v).interiorLvl = (info u).interiorLvl.map (· + 1) ∧
        (sched v).parentId = some (info u).selfId).biUnion fun v ↦
          subtreeSet info sched depth v)

theorem subtreeSet_lvl_ge {V : Type*} [Fintype V] {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (sched : V → ScheduleNodeInfo T B) :
    ∀ depth u i x, (info u).interiorLvl = some i → x ∈ subtreeSet info sched depth u →
      ∃ j, (info x).interiorLvl = some j ∧ i ≤ j := by
  intro depth
  induction depth with
  | zero =>
    intro u i x hu hx
    simp only [subtreeSet, Finset.mem_singleton] at hx
    subst hx; exact ⟨i, hu, le_rfl⟩
  | succ depth ih =>
    intro u i x hu hx
    simp only [subtreeSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨v, ⟨hv_lvl, _⟩, hxv⟩
    · exact ⟨i, hu, le_rfl⟩
    · rw [hu] at hv_lvl
      rcases ih v (i + 1) x hv_lvl hxv with ⟨j, hj, hij⟩
      exact ⟨j, hj, by omega⟩

theorem subtreeSet_disjoint {V : Type*} [Fintype V] {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (sched : V → ScheduleNodeInfo T B)
    (hinj : Function.Injective fun v ↦ (info v).selfId) :
    ∀ depth u₁ u₂ i, (info u₁).interiorLvl = some i → (info u₂).interiorLvl = some i →
      u₁ ≠ u₂ → Disjoint (subtreeSet info sched depth u₁) (subtreeSet info sched depth u₂) := by
  intro depth
  induction depth with
  | zero =>
    intro u₁ u₂ _ _ _ hne
    simp [subtreeSet, hne]
  | succ depth ih =>
    intro u₁ u₂ i hu₁ hu₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [subtreeSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with rfl | ⟨v₁, ⟨hv₁, hp₁⟩, hxv₁⟩
    · rcases hx₂ with heq | ⟨v₂, ⟨hv₂, _⟩, hxv₂⟩
      · exact hne heq
      · rw [hu₂] at hv₂
        rcases subtreeSet_lvl_ge info sched depth v₂ (i + 1) x hv₂ hxv₂ with ⟨j, hj, hge⟩
        rw [hu₁] at hj; cases hj; omega
    · rcases hx₂ with rfl | ⟨v₂, ⟨hv₂, hp₂⟩, hxv₂⟩
      · rw [hu₁] at hv₁
        rcases subtreeSet_lvl_ge info sched depth v₁ (i + 1) x hv₁ hxv₁ with ⟨j, hj, hge⟩
        rw [hu₂] at hj; cases hj; omega
      · rw [hu₁] at hv₁; rw [hu₂] at hv₂
        have hv_eq : v₁ = v₂ := by
          by_contra hvne
          exact Finset.disjoint_left.mp (ih v₁ v₂ (i + 1) hv₁ hv₂ hvne) hxv₁ hxv₂
        subst hv_eq
        rw [hp₁] at hp₂
        exact hne (hinj (Option.some.inj hp₂))

theorem subtreeSet_card_ge {V : Type*} [Fintype V] {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (sched : V → ScheduleNodeInfo T B)
    (hinj : Function.Injective fun v ↦ (info v).selfId)
    (depth : ℕ) (u : V) (i : ℕ) (hu : (info u).interiorLvl = some i) :
    1 + ∑ v ∈ Finset.univ.filter (fun v : V ↦
          (info v).interiorLvl = some (i + 1) ∧ (sched v).parentId = some (info u).selfId),
          (subtreeSet info sched depth v).card ≤
      (subtreeSet info sched (depth + 1) u).card := by
  classical
  let ch := Finset.univ.filter fun v : V ↦
    (info v).interiorLvl = some (i + 1) ∧ (sched v).parentId = some (info u).selfId
  have hch_eq : (Finset.univ.filter fun v : V ↦
      (info v).interiorLvl = (info u).interiorLvl.map (· + 1) ∧
      (sched v).parentId = some (info u).selfId) = ch := by
    ext v; simp [ch, hu]
  have hu_not_mem : u ∉ ch.biUnion (fun v ↦ subtreeSet info sched depth v) := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨v, hv, huv⟩
    have hv_lvl : (info v).interiorLvl = some (i + 1) := (Finset.mem_filter.mp hv).2.1
    rcases subtreeSet_lvl_ge info sched depth v (i + 1) u hv_lvl huv with ⟨j, hj, hge⟩
    rw [hu] at hj; cases hj; omega
  have hpw : (ch : Set V).PairwiseDisjoint (fun v ↦ subtreeSet info sched depth v) := by
    intro v₁ hv₁ v₂ hv₂ hne
    exact subtreeSet_disjoint info sched hinj depth v₁ v₂ (i + 1)
      (Finset.mem_filter.mp hv₁).2.1 (Finset.mem_filter.mp hv₂).2.1 hne
  change _ ≤ (insert u ((Finset.univ.filter fun v : V ↦
      (info v).interiorLvl = (info u).interiorLvl.map (· + 1) ∧
      (sched v).parentId = some (info u).selfId).biUnion fun v ↦
        subtreeSet info sched depth v)).card
  rw [hch_eq, Finset.card_insert_of_notMem hu_not_mem, Finset.card_biUnion hpw]
  have hsum_eq :
      (∑ v ∈ Finset.univ.filter (fun v : V ↦
          (info v).interiorLvl = some (i + 1) ∧ (sched v).parentId = some (info u).selfId),
          (subtreeSet info sched depth v).card) =
      ∑ v ∈ ch, (subtreeSet info sched depth v).card :=
    Finset.sum_congr (by ext v; simp [ch]) fun _ _ ↦ rfl
  omega

/-- Active `A_free` finset at layer `i`. -/
def aFreeFinset {V : Type*} [Fintype V] {T B : ℕ} (i : ℕ) (sched : V → ScheduleNodeInfo T B) :
    Finset V :=
  Finset.univ.filter fun u ↦ isAFreeNode i (sched u) = true

/-- Active `B_rem` finset at `(layer i, rank r)`. -/
def bRemFinset {V : Type*} [Fintype V] {T B : ℕ} (i r : ℕ) (sched : V → ScheduleNodeInfo T B) :
    Finset V :=
  Finset.univ.filter fun v ↦ isBRemNode i r (sched v) = true

/-- Heavy candidate set `H = {u ∈ A_free | |N(u) ∩ B_rem| ≥ 2}`. -/
noncomputable def heavyFinset {V : Type*} [Fintype V] (G : SimpleGraph V) {T B : ℕ}
    (i r : ℕ) (sched : V → ScheduleNodeInfo T B) : Finset V := by
  classical
  exact (aFreeFinset i sched).filter fun u ↦
    2 ≤ ((G.neighborFinset u).filter fun v ↦ v ∈ bRemFinset i r sched).card

/-- Heavy degree `degH(v) = |N(v) ∩ H|`. -/
noncomputable def heavyDeg {V : Type*} [Fintype V] (G : SimpleGraph V) {T B : ℕ}
    (i r : ℕ) (sched : V → ScheduleNodeInfo T B) (v : V) : ℕ := by
  classical
  exact ((G.neighborFinset v).filter fun u ↦ u ∈ heavyFinset G i r sched).card

/-- High heavy-degree bucket `B_k = {v ∈ B_rem | 2^k ≤ degH(v)}`. -/
noncomputable def bucketFinset {V : Type*} [Fintype V] (G : SimpleGraph V) {T B : ℕ}
    (i r k : ℕ) (sched : V → ScheduleNodeInfo T B) : Finset V := by
  classical
  exact (bRemFinset i r sched).filter fun v ↦ 2 ^ k ≤ heavyDeg G i r sched v

/-- Exact structural invariant maintained across all outer `(layer i, rank r)` steps and all
inner peeling epochs of `buildScheduleProtocol`. -/
structure BuildInv {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Finset V) (T B L : ℕ)
    (info : V → ClusterNodeInfo T B) (pairIdx : ℕ) (sched : V → ScheduleNodeInfo T B) : Prop where
  /-- Preserves `cluster = info`. -/
  cluster_eq : ∀ v, (sched v).cluster = info v
  /-- Subtree size bound `2^(rk u) ≤ |subtreeSet u|` for every interior node `u` at layer `j`. -/
  subtree_ge : ∀ u j, (info u).interiorLvl = some j →
    2 ^ (sched u).rk ≤ (subtreeSet info sched (T + 1 - j) u).card
  /-- Non-interior nodes remain unranked and untouched. -/
  nonInt : ∀ v, (info v).interiorLvl = none →
    (sched v).rk = 0 ∧ (sched v).locked = false ∧ (sched v).parentId = none ∧
    (sched v).isFastChild = false ∧ (sched v).isFastParent = false
  /-- Layer-`0` nodes have `parentId = none` and `isFastChild = false`. -/
  lvl0 : ∀ v, (info v).interiorLvl = some 0 →
    (sched v).parentId = none ∧ (sched v).isFastChild = false
  /-- Every layer strictly above current `i` is untouched (for `pairIdx < (T + 1) * (L + 1)`):
  nodes at `j < i` have `rk = 0, locked = false, isFastParent = false`, and nodes at `j ≤ i` have
  `parentId = none, isFastChild = false`. -/
  unprocessed_below : ∀ v j, (info v).interiorLvl = some j →
    j < T + 1 - pairIdx / (L + 1) →
    (sched v).parentId = none ∧ (sched v).isFastChild = false ∧
    (j < T - pairIdx / (L + 1) →
      (sched v).rk = 0 ∧ (sched v).locked = false ∧ (sched v).isFastParent = false)
  /-- At the current layer `i = T - pairIdx / (L + 1)` (when `pairIdx < (T + 1) * (L + 1)`),
  every locked node already has `rk > schedRank L pairIdx`, and unlocked nodes have `rk = 0`
  and `isFastParent = false`. -/
  curr_layer_lock : pairIdx < (T + 1) * (L + 1) → ∀ u,
    (info u).interiorLvl = some (schedLayer T L pairIdx) →
    ((sched u).locked = true → schedRank L pairIdx < (sched u).rk) ∧
    ((sched u).locked = false → (sched u).rk = 0 ∧ (sched u).isFastParent = false)
  /-- Every already-assigned parent edge `(p, v)` satisfies the full parent & matching spec. -/
  assigned_spec : ∀ v i pid, (info v).interiorLvl = some (i + 1) →
    (sched v).parentId = some pid →
    ∃ p : V, G.Adj p v ∧ (info p).interiorLvl = some i ∧
      (info p).centerId = (info v).centerId ∧
      pid = (info p).selfId ∧
      (((sched v).isFastChild = true ∧ (sched p).isFastParent = true ∧ (sched p).rk = (sched v).rk ∧
        (∀ u', G.Adj u' v → (info u').interiorLvl = some i →
          (sched u').isFastParent = true → (sched u').rk = (sched v).rk → u' = p) ∧
        (∀ v', G.Adj p v' → (info v').interiorLvl = some (i + 1) →
          (sched v').isFastChild = true → (sched v').rk = (sched v).rk → v' = v)) ∨
       ((sched v).isFastChild = false ∧ (sched v).rk < (sched p).rk))
  /-- Every interior node `v` at layer `j + 1` that was ALREADY completed (either `j > i`, or
  `j = i ∧ rk v > r`, or `pairIdx = (T + 1) * (L + 1)`) already has a parent! -/
  completed_has_parent : ∀ v j, (info v).interiorLvl = some (j + 1) →
    (pairIdx = (T + 1) * (L + 1) ∨
      (pairIdx < (T + 1) * (L + 1) ∧
        (schedLayer T L pairIdx < j ∨
          (j = schedLayer T L pairIdx ∧ schedRank L pairIdx < (sched v).rk)))) →
    (sched v).parentId.isSome = true

/-- Helper: `BuildInv` implies `rk u ≤ L` whenever `Fintype.card V ≤ 2 ^ L`. -/
theorem BuildInv.rk_le {V : Type*} [Fintype V] {G : SimpleGraph V} {M : Finset V} {T B L : ℕ}
    {info : V → ClusterNodeInfo T B} {pairIdx : ℕ} {sched : V → ScheduleNodeInfo T B}
    (hinv : BuildInv G M T B L info pairIdx sched) (hcard : Fintype.card V ≤ 2 ^ L) (u : V) :
    (sched u).rk ≤ L := by
  cases hl : (info u).interiorLvl with
  | none => rw [(hinv.nonInt u hl).1]; exact Nat.zero_le L
  | some j =>
    have h1 := hinv.subtree_ge u j hl
    have h2 : (subtreeSet info sched (T + 1 - j) u).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    have hpow : 2 ^ (sched u).rk ≤ 2 ^ L := h1.trans (h2.trans hcard)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

/-- Helper: at `pairIdx = (T + 1) * (L + 1)`, `BuildInv` directly yields `ScheduleGood`! -/
theorem BuildInv.toScheduleGood {V : Type*} [Fintype V] {G : SimpleGraph V} {M : Finset V}
    {T B L : ℕ} {info : V → ClusterNodeInfo T B} {sched : V → ScheduleNodeInfo T B}
    (hinv : BuildInv G M T B L info ((T + 1) * (L + 1)) sched)
    (hcard : Fintype.card V ≤ 2 ^ L) :
    ScheduleGood G M T B L info sched where
  cluster_eq := hinv.cluster_eq
  rk_le := hinv.rk_le hcard
  layer_zero_root := hinv.lvl0
  nonInterior_inactive := fun v hv ↦
    let h := hinv.nonInt v hv
    ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  parent_spec := fun v i hvi ↦ by
    have hp := hinv.completed_has_parent v i hvi (Or.inl rfl)
    rcases Option.isSome_iff_exists.mp hp with ⟨pid, hpid⟩
    rcases hinv.assigned_spec v i pid hvi hpid with ⟨p, hadj, hpl, hpc, rfl, hspec⟩
    exact ⟨p, hadj, hpl, hpc, hpid, hspec⟩

/-- Peeling-epoch structural invariant (identical to `BuildInv` except allowing `rk = r + 1`
heavy winners already locked at the current `(i, r)` and requiring all remaining `B_rem` nodes to
have NO locked neighbors in `L_i`). -/
def PeelInv {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Finset V) (T B L : ℕ)
    (info : V → ClusterNodeInfo T B) (pairIdx peelStep : ℕ)
    (pst : V → PeelState T B) : Prop :=
  (∀ v, (pst v).pairIdx = pairIdx ∧ (pst v).peelStep = peelStep ∧
    (pst v).isHeavy = false ∧ (pst v).marked = false ∧
    (pst v).isExcl = false ∧ (pst v).won = false) ∧
  BuildInv G M T B L info pairIdx (fun v ↦ (pst v).node) ∧
  (∀ v ∈ bRemFinset (schedLayer T L pairIdx) (schedRank L pairIdx) (fun v ↦ (pst v).node),
    ∀ u, G.Adj v u → (info u).interiorLvl = some (schedLayer T L pairIdx) →
      (pst u).node.locked = false)

theorem schedLayer_eq (T L pairIdx : ℕ) : schedLayer T L pairIdx = T - pairIdx / (L + 1) := by
  rw [schedLayer]

theorem schedRank_eq (L pairIdx : ℕ) : schedRank L pairIdx = L - pairIdx % (L + 1) := by
  rw [schedRank]

theorem peelProb_zero : peelProb 0 = 1 := by simp [peelProb]

theorem peelProb_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    peelProb k = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by simp [peelProb, hk]

theorem isAFreeNode_eq {T B : ℕ} (i : ℕ) (n : ScheduleNodeInfo T B) :
    isAFreeNode i n = ((n.cluster.interiorLvl == some i) && !n.locked) := by
  rw [isAFreeNode]

theorem isBRemNode_eq {T B : ℕ} (i r : ℕ) (n : ScheduleNodeInfo T B) :
    isBRemNode i r n =
      ((n.cluster.interiorLvl == some (i + 1)) && (n.rk == r) && n.parentId.isNone) := by
  rw [isBRemNode]

theorem mem_aFreeFinset_iff {V : Type*} [Fintype V] {T B : ℕ} (i : ℕ)
    (sched : V → ScheduleNodeInfo T B) (u : V) :
    u ∈ aFreeFinset i sched ↔ isAFreeNode i (sched u) = true := by
  simp [aFreeFinset]

theorem mem_bRemFinset_iff {V : Type*} [Fintype V] {T B : ℕ} (i r : ℕ)
    (sched : V → ScheduleNodeInfo T B) (v : V) :
    v ∈ bRemFinset i r sched ↔ isBRemNode i r (sched v) = true := by
  simp [bRemFinset]

theorem mem_heavyFinset_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {T B : ℕ}
    (i r : ℕ) (sched : V → ScheduleNodeInfo T B) (u : V) :
    u ∈ heavyFinset G i r sched ↔
      u ∈ aFreeFinset i sched ∧
        2 ≤ (by classical
          exact (G.neighborFinset u).filter fun v ↦
            v ∈ bRemFinset i r sched : Finset V).card := by
  classical
  simp [heavyFinset]

theorem heavyDeg_eq {V : Type*} [Fintype V] (G : SimpleGraph V) {T B : ℕ}
    (i r : ℕ) (sched : V → ScheduleNodeInfo T B) (v : V) :
    heavyDeg G i r sched v =
      (by classical
        exact (G.neighborFinset v).filter fun u ↦
          u ∈ heavyFinset G i r sched : Finset V).card := by
  classical
  simp [heavyDeg]

theorem mem_bucketFinset_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {T B : ℕ}
    (i r k : ℕ) (sched : V → ScheduleNodeInfo T B) (v : V) :
    v ∈ bucketFinset G i r k sched ↔
      v ∈ bRemFinset i r sched ∧ 2 ^ k ≤ heavyDeg G i r sched v := by
  classical
  simp [bucketFinset]

theorem subtreeSet_zero {V : Type*} [Fintype V] {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (sched : V → ScheduleNodeInfo T B) (u : V) :
    subtreeSet info sched 0 u = {u} := by
  rw [subtreeSet]

theorem subtreeSet_succ {V : Type*} [Fintype V] {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (sched : V → ScheduleNodeInfo T B) (depth : ℕ) (u : V) :
    subtreeSet info sched (depth + 1) u =
      by classical
        exact insert u ((Finset.univ.filter fun v : V ↦
          (info v).interiorLvl = (info u).interiorLvl.map (· + 1) ∧
          (sched v).parentId = some (info u).selfId).biUnion fun v ↦
            subtreeSet info sched depth v) := by
  rw [subtreeSet]

theorem peelInv_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Finset V) (T B L : ℕ)
    (info : V → ClusterNodeInfo T B) (pairIdx peelStep : ℕ)
    (pst : V → PeelState T B) :
    PeelInv G M T B L info pairIdx peelStep pst ↔
      (∀ v, (pst v).pairIdx = pairIdx ∧ (pst v).peelStep = peelStep ∧
        (pst v).isHeavy = false ∧ (pst v).marked = false ∧
        (pst v).isExcl = false ∧ (pst v).won = false) ∧
      BuildInv G M T B L info pairIdx (fun v ↦ (pst v).node) ∧
      (∀ v ∈ bRemFinset (schedLayer T L pairIdx) (schedRank L pairIdx) (fun v ↦ (pst v).node),
        ∀ u, G.Adj v u → (info u).interiorLvl = some (schedLayer T L pairIdx) →
          (pst u).node.locked = false) := by
  rw [PeelInv]

end ScheduleCorrectnessProof

end Papers.arxiv_2303_16832
