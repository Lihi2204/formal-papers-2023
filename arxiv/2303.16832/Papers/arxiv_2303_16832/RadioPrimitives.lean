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

public import Papers.arxiv_2303_16832.LocalizedClustering
public import Papers.arxiv_2303_16832.RadioMIS

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reusable Radio Protocol Combinators and Bit-Scanning Primitives

This module provides reusable synchronous ad-hoc radio network building blocks shared across
`DistributedPartition.lean`, `FastSchedule.lean`, and `Compete.lean`:

* `DecayOK`, `decayProtocol_ok_whp`, `decayStepProtocol`, `decayStepProtocol_run`,
  `decayStepProtocol_failure_le`: state-preserving `Decay` steps with deterministic-reduction
  failure bounds (`≤ n ^ (-c)`).
* `localSampleProtocol`, `localSampleProtocol_run`, `uniformBitsPMF`, `uniformBits_injective_whp`,
  `pi_map_restrict_finset`, `pmf_bind_map_eq_of_preserved`: 1-round silent local randomness
  sampling and marginal preservation lemmas.
* `bitScanCarryProtocol`: `2 * B` sweeps of `Decay` (`O(B log^2 n) = O(log^3 n)` rounds), giving
  both exact **boundary detection** (`bitScan_diffBits_iff`) and exact **simulated collision
  detection** (`≥ 2` active neighbors with pairwise-distinct IDs, `bitScan_ge_two_iff`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section ProtocolCombinators

/-- Exact correctness specification for a single run of `Decay` on active messages `y`:
(1) every heard message came from some neighbor in `G`, and
(2) every node with at least one active neighbor hears some message. -/
def DecayOK {V M : Type*} (G : SimpleGraph V) (y : V → Option M) (out : V → Option M) : Prop :=
  (∀ v m, out v = some m → ∃ u, G.Adj v u ∧ y u = some m) ∧
  (∀ v, (∃ u, G.Adj v u ∧ (y u).isSome) → (out v).isSome)

theorem DecayOK.sound {V M : Type*} {G : SimpleGraph V} {y out : V → Option M}
    (h : DecayOK G y out) {v : V} {m : M} (hv : out v = some m) :
    ∃ u, G.Adj v u ∧ y u = some m :=
  h.1 v m hv

theorem DecayOK.complete {V M : Type*} {G : SimpleGraph V} {y out : V → Option M}
    (h : DecayOK G y out) {v : V} (hnb : ∃ u, G.Adj v u ∧ (y u).isSome) :
    (out v).isSome :=
  h.2 v hnb

/-- Combining soundness (`decayProtocol_run_heard_mem_neighbors`) with Claim `clm:decay`
(`decayProtocol_informs_neighbors_whp`): `R` iterations of `Decay` satisfy `DecayOK` with
failure probability at most `n ^ (-c)`. -/
theorem decayProtocol_ok_whp {V M : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c L R : ℕ) (hL : 1 ≤ L)
    (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (y : V → Option M) :
    (((decayProtocol M L).run G y (R * L)).toOuterMeasure
      {out | ¬ DecayOK G y out}).toReal ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  let μ := (decayProtocol M L).run G y (R * L)
  have hle :
      (μ.toOuterMeasure {out | ¬ DecayOK G y out}).toReal ≤
      (μ.toOuterMeasure
        {out | ∃ v : V, (∃ u, G.Adj v u ∧ (y u).isSome) ∧ (out v).isNone}).toReal := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine ENNReal.toReal_mono ?_ (tsum_le_tsum fun out ↦ ?_)
    · exact ne_of_lt (lt_of_le_of_lt (by
        rw [← PMF.toOuterMeasure_apply]
        exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _) ENNReal.one_lt_top)
    · by_cases hsupp : out ∈ μ.support
      · by_cases hbad : out ∈ ({out | ¬ DecayOK G y out} : Set _)
        · have hsound : ∀ v m, out v = some m → ∃ u, G.Adj v u ∧ y u = some m :=
            fun v m hv ↦ decayProtocol_run_heard_mem_neighbors G L y (R * L) hsupp hv
          have hmiss : out ∈ {out | ∃ v : V, (∃ u, G.Adj v u ∧ (y u).isSome) ∧ (out v).isNone} := by
            simp only [Set.mem_ofPred_eq]
            by_contra hall; push Not at hall
            apply hbad
            refine ⟨hsound, fun v hv ↦ ?_⟩
            have hnotnone := hall v hv
            cases h : out v <;> simp [h] at hnotnone ⊢
          rw [Set.indicator_of_mem hbad, Set.indicator_of_mem hmiss]
        · rw [Set.indicator_of_notMem hbad]; exact zero_le
      · have hz : μ out = 0 := by simpa [PMF.mem_support_iff] using hsupp
        simp [Set.indicator, hz]
  exact hle.trans (decayProtocol_informs_neighbors_whp G hn c L R hL hcard hR y)

/-- State-preserving wrapper around `decayProtocol M L`: broadcasts `active s` via `Decay` while
preserving `s`, then outputs `upd s heard`. -/
noncomputable def decayStepProtocol {S M : Type*} (L : ℕ)
    (active : S → Option M) (upd : S → Option M → S) :
    RadioProtocol S (S × DecayState M) Bool M S where
  init s := (s, (decayProtocol M L).init (active s))
  coin r st := (decayProtocol M L).coin r st.2
  send r st c := (decayProtocol M L).send r st.2 c
  recv r st c heard := (st.1, (decayProtocol M L).recv r st.2 c heard)
  output st := upd st.1 ((decayProtocol M L).output st.2)

private theorem decayStepProtocol_runState {V S M : Type*} [Fintype V]
    (L : ℕ) (active : S → Option M) (upd : S → Option M → S)
    (G : SimpleGraph V) (x : V → S) (T : ℕ) :
    (decayStepProtocol L active upd).runState G x T =
      ((decayProtocol M L).runState G (fun v ↦ active (x v)) T).map
        (fun cfg v ↦ (x v, cfg v)) := by
  induction T with
  | zero => simp [decayStepProtocol]
  | succ T ih =>
    rw [RadioProtocol.runState_succ, ih, PMF.bind_map, RadioProtocol.runState_succ, PMF.map_bind]
    congr 1
    funext cfg
    simp only [Function.comp_def, RadioProtocol.step_eq_map_pi, decayStepProtocol, PMF.map_comp]

/-- Exact distributional law of `decayStepProtocol`: running it for `T` rounds is identical to
running `decayProtocol` on `active ∘ x` and applying `upd` pointwise. -/
theorem decayStepProtocol_run {V S M : Type*} [Fintype V]
    (L : ℕ) (active : S → Option M) (upd : S → Option M → S)
    (G : SimpleGraph V) (x : V → S) (T : ℕ) :
    (decayStepProtocol L active upd).run G x T =
      ((decayProtocol M L).run G (fun v ↦ active (x v)) T).map
        (fun heard v ↦ upd (x v) (heard v)) := by
  rw [RadioProtocol.run_eq_map_runState, decayStepProtocol_runState, PMF.map_comp,
    RadioProtocol.run_eq_map_runState, PMF.map_comp]
  rfl

/-- Deterministic-reduction failure bound for `decayStepProtocol`: if `DecayOK` implies `good`,
then `R * L` rounds fail with probability at most `n ^ (-c)`. -/
theorem decayStepProtocol_failure_le {V S M : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c L R : ℕ) (hL : 1 ≤ L)
    (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (active : S → Option M) (upd : S → Option M → S)
    (x : V → S) (good : (V → S) → Prop)
    (hgood : ∀ heard : V → Option M, DecayOK G (fun v ↦ active (x v)) heard →
      good (fun v ↦ upd (x v) (heard v))) :
    (((decayStepProtocol L active upd).run G x (R * L)).toOuterMeasure
      {y | ¬ good y}).toReal ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  rw [decayStepProtocol_run, PMF.toOuterMeasure_map_apply]
  have hsub :
      (fun heard v ↦ upd (x v) (heard v)) ⁻¹' {y | ¬ good y} ⊆
      {heard | ¬ DecayOK G (fun v ↦ active (x v)) heard} := by
    intro heard hnot hok
    exact hnot (hgood heard hok)
  have hmono :
      (((decayProtocol M L).run G (fun v ↦ active (x v)) (R * L)).toOuterMeasure
        ((fun heard v ↦ upd (x v) (heard v)) ⁻¹' {y | ¬ good y})).toReal ≤
      (((decayProtocol M L).run G (fun v ↦ active (x v)) (R * L)).toOuterMeasure
        {heard | ¬ DecayOK G (fun v ↦ active (x v)) heard}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)
  exact hmono.trans (decayProtocol_ok_whp G hn c L R hL hcard hR (fun v ↦ active (x v)))

/-- One-round silent local randomness sampling protocol: every node independently draws a local
sample from `dist i` without transmitting and outputs `f i r` (with fallback `dflt i` before
round `1`). -/
noncomputable def localSampleProtocol {I R O : Type*}
    (dist : I → PMF R) (f : I → R → O) (dflt : I → O) :
    RadioProtocol I (I × Option R) R Empty O where
  init i := (i, none)
  coin _ st := dist st.1
  send _ _ _ := none
  recv _ st c _ := (st.1, some c)
  output st := match st.2 with | some r => f st.1 r | none => dflt st.1

/-- Exact distributional law of `localSampleProtocol` after `1` silent round. -/
theorem localSampleProtocol_run {V I R O : Type*} [Fintype V] [Finite R]
    (dist : I → PMF R) (f : I → R → O) (dflt : I → O)
    (G : SimpleGraph V) (x : V → I) :
    (localSampleProtocol dist f dflt).run G x 1 =
      (Cslib.Probability.PMF.pi fun v ↦ dist (x v)).map (fun r v ↦ f (x v) (r v)) := by
  rw [RadioProtocol.run_eq_map_runState, RadioProtocol.runState_succ, RadioProtocol.runState_zero,
    PMF.pure_bind, RadioProtocol.step_eq_map_pi, PMF.map_comp]
  rfl

/-- If a Markov kernel `k` preserves a projection `f` on its support, then `(μ.bind k).map f`
equals `μ.map f`. -/
theorem pmf_bind_map_eq_of_preserved {α β γ : Type*} (μ : PMF α) (k : α → PMF β)
    (f : α → γ) (g : β → γ)
    (hpres : ∀ a ∈ μ.support, ∀ b ∈ (k a).support, g b = f a) :
    (μ.bind k).map g = μ.map f := by
  classical
  rw [PMF.map_bind]
  ext c
  simp only [PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · have hka : (∑' b, if c = g b then k a b else 0) = if c = f a then 1 else 0 := by
      have heq : (fun b ↦ if c = g b then k a b else 0) =
          fun b ↦ if c = f a then k a b else 0 := by
        funext b
        by_cases hb : b ∈ (k a).support
        · rw [hpres a ha b hb]
        · have hz : k a b = 0 := by simpa [PMF.mem_support_iff] using hb
          simp [hz]
      rw [heq]
      by_cases hcf : c = f a
      · simp [hcf, (k a).tsum_coe]
      · simp [hcf]
    rw [hka]
    split_ifs <;> simp
  · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

/-- Uniform distribution on `B`-bit binary strings `Fin B → Bool` (i.i.d. fair coin flips). -/
noncomputable def uniformBitsPMF (B : ℕ) : PMF (Fin B → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin B ↦ bernoulliReal (1 / 2)

theorem uniformBitsPMF_apply (B : ℕ) (x : Fin B → Bool) :
    (uniformBitsPMF B x).toReal = (2 : ℝ) ^ (-(B : ℝ)) := by
  rw [uniformBitsPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have hfac : ∀ k : Fin B, (bernoulliReal (1 / 2) (x k)).toReal = (1 / 2 : ℝ) := fun k ↦ by
    cases x k with
    | false =>
      rw [bernoulliReal_false_toReal (by norm_num) (by norm_num)]; norm_num
    | true =>
      rw [bernoulliReal_true_toReal (by norm_num) (by norm_num)]
  simp_rw [hfac]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Pairwise distinctness of independent uniform `B`-bit IDs across `V`:
`ℙ(¬ Function.Injective ids) ≤ |V| ^ 2 * 2 ^ (-B)`. -/
theorem uniformBits_injective_whp {V : Type*} [Fintype V] (B : ℕ) :
    ((Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF B).toOuterMeasure
      {ids | ¬ Function.Injective ids}).toReal ≤
      (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
  classical
  let P : PMF (V → Fin B → Bool) := Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF B
  let pairs : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2
  have hcov : {ids : V → Fin B → Bool | ¬ Function.Injective ids} ⊆
      ⋃ p ∈ pairs, {ids : V → Fin B → Bool | ids p.1 = ids p.2} := by
    intro ids hnot
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hnot
    rcases hnot with ⟨u, v, heq, hne⟩
    simp only [Set.mem_iUnion₂, pairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact ⟨(u, v), hne, heq⟩
  have hpair : ∀ p ∈ pairs,
      (P.toOuterMeasure {ids | ids p.1 = ids p.2}).toReal = (2 : ℝ) ^ (-(B : ℝ)) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    dsimp only [P]
    rw [pi_split_coord_sum (fun _ : V ↦ uniformBitsPMF B) p.1]
    have hinner : ∀ r : {w : V // w ≠ p.1} → Fin B → Bool,
        (∑ x : Fin B → Bool, (uniformBitsPMF B x).toReal *
          if (fun w ↦ if h : w = p.1 then x else r ⟨w, h⟩) ∈ {ids | ids p.1 = ids p.2} then
            (1 : ℝ) else 0) = (2 : ℝ) ^ (-(B : ℝ)) := fun r ↦ by
      have hsingle : ∀ x : Fin B → Bool,
          ((uniformBitsPMF B x).toReal *
            if (fun w ↦ if h : w = p.1 then x else r ⟨w, h⟩) ∈ {ids | ids p.1 = ids p.2} then
              (1 : ℝ) else 0) =
          if x = r ⟨p.2, hne.symm⟩ then (2 : ℝ) ^ (-(B : ℝ)) else 0 := fun x ↦ by
        simp only [Set.mem_ofPred_eq, ↓reduceDIte, hne.symm]
        by_cases hxeq : x = r ⟨p.2, hne.symm⟩
        · simp [hxeq, uniformBitsPMF_apply]
        · simp [hxeq]
      simp_rw [hsingle]
      simp
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    have hsum1 : (∑ r : {w : V // w ≠ p.1} → Fin B → Bool,
        (Cslib.Probability.PMF.pi (fun _ : {w : V // w ≠ p.1} ↦ uniformBitsPMF B) r).toReal) =
          1 := by
      have hts := (Cslib.Probability.PMF.pi (fun _ : {w : V // w ≠
        p.1} ↦ uniformBitsPMF B)).tsum_coe
      rw [tsum_fintype] at hts
      have htr := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_sum fun r _ ↦ PMF.apply_ne_top _ r, ENNReal.toReal_one] at htr
      exact htr
    rw [hsum1, one_mul]
  have hmono : (P.toOuterMeasure {ids | ¬ Function.Injective ids}).toReal ≤
      (P.toOuterMeasure (⋃ p ∈ pairs, {ids | ids p.1 = ids p.2})).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hcov)
  have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P pairs
    (fun p ↦ {ids | ids p.1 = ids p.2})
  calc (P.toOuterMeasure {ids | ¬ Function.Injective ids}).toReal
      ≤ ∑ p ∈ pairs, (P.toOuterMeasure {ids | ids p.1 = ids p.2}).toReal := hmono.trans hunion
    _ = ∑ _p ∈ pairs, (2 : ℝ) ^ (-(B : ℝ)) := Finset.sum_congr rfl fun p hp ↦ hpair p hp
    _ = (pairs.card : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : pairs.card ≤ Fintype.card (V × V) := Finset.card_le_univ pairs
        rw [Fintype.card_prod] at hle
        have hleR : (pairs.card : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
          exact_mod_cast hle
        linarith [sq (Fintype.card V : ℝ)]

/-- Restricting an i.i.d. product PMF on `V` to a subset `M : Finset V` yields the i.i.d. product
PMF on `M`. -/
theorem pi_map_restrict_finset {V α : Type*} [Fintype V] [Finite α]
    (M : Finset V) (p : PMF α) :
    (Cslib.Probability.PMF.pi fun _ : V ↦ p).map (fun f (w : M) ↦ f w.1) =
      Cslib.Probability.PMF.pi fun _ : M ↦ p := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let e : (V → α) ≃ (M → α) × ({v : V // v ∉ M} → α) :=
    { toFun := fun f ↦ (fun w ↦ f w.1, fun w ↦ f w.1)
      invFun := fun z v ↦ if hv : v ∈ M then z.1 ⟨v, hv⟩ else z.2 ⟨v, hv⟩
      left_inv := fun f ↦ by funext v; by_cases hv : v ∈ M <;> simp [hv]
      right_inv := fun ⟨g, h⟩ ↦ by
        ext w
        · simp [w.2]
        · simp [w.2] }
  ext g
  rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h1 : ∀ a : M → α, ∀ b : {v : V // v ∉ M} → α,
      (if g = fun w ↦ e.symm (a, b) w.1 then Cslib.Probability.PMF.pi (fun _ : V ↦ p) (e.symm (a,
        b))
        else 0) =
      if a = g then
        (Cslib.Probability.PMF.pi (fun _ : M ↦ p) g) *
          (Cslib.Probability.PMF.pi (fun _ : {v : V // v ∉ M} ↦ p) b)
      else 0 := fun a b ↦ by
    have hproj : (fun w : M ↦ e.symm (a, b) w.1) = a := by
      funext w; simp [e, w.2]
    rw [hproj]
    by_cases hag : a = g
    · subst hag
      simp only [↓reduceIte, Cslib.Probability.PMF.pi_apply]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V ↦ v ∈ M)]
      congr 1
      · refine Finset.prod_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
          (fun v hv ↦ by simp [e, (Finset.mem_filter.mp hv).2])
      · refine Finset.prod_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
          (fun v hv ↦ by simp [e, (Finset.mem_filter.mp hv).2])
    · have hne : g ≠ a := fun h ↦ hag h.symm
      simp [hag, hne]
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    convert h1 a b).trans ?_
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hsum1 : ∑ b : {v : V // v ∉ M} → α,
        Cslib.Probability.PMF.pi (fun _ : {v : V // v ∉ M} ↦ p) b = 1 := by
      have hts := (Cslib.Probability.PMF.pi fun _ : {v : V // v ∉ M} ↦ p).tsum_coe
      rwa [tsum_fintype] at hts
    rw [hsum1, mul_one]
  · intro a _ ha
    simp only [ha, ↓reduceIte, Finset.sum_const_zero]
  · intro h; exact (h (Finset.mem_univ g)).elim

end ProtocolCombinators

section BitScanAndSimCD

/-- Local state for the `2 * B`-sweep bit-scanning primitive (`bitScanCarryProtocol`), carrying
an arbitrary payload `P` unchanged across sweeps. -/
@[ext]
structure BitScanState (P : Type*) (B : ℕ) where
  /-- Arbitrary node payload preserved unchanged across all `2 * B` sweeps. -/
  payload : P
  /-- Current sweep index in `0 .. 2 * B`. -/
  step : ℕ
  /-- Whether this node participates as an active transmitter. -/
  active : Bool
  /-- Node's `B`-bit string (e.g., cluster center ID or unique node ID). -/
  bits : Fin B → Bool
  /-- Whether this node heard an active neighbor with bit `k = false`. -/
  sawFalse : Fin B → Bool
  /-- Whether this node heard an active neighbor with bit `k = true`. -/
  sawTrue : Fin B → Bool
  deriving DecidableEq

/-- Initial `BitScanState` at sweep `0`. -/
def BitScanState.init {P : Type*} (B : ℕ) (payload : P) (active : Bool) (bits : Fin B → Bool) :
    BitScanState P B where
  payload := payload
  step := 0
  active := active
  bits := bits
  sawFalse := fun _ ↦ false
  sawTrue := fun _ ↦ false

@[simp]
theorem BitScanState.init_payload {P : Type*} (B : ℕ) (payload : P) (active : Bool)
    (bits : Fin B → Bool) : (BitScanState.init B payload active bits).payload = payload := by
  rw [BitScanState.init]

@[simp]
theorem BitScanState.init_step {P : Type*} (B : ℕ) (payload : P) (active : Bool)
    (bits : Fin B → Bool) : (BitScanState.init B payload active bits).step = 0 := by
  rw [BitScanState.init]

@[simp]
theorem BitScanState.init_active {P : Type*} (B : ℕ) (payload : P) (active : Bool)
    (bits : Fin B → Bool) : (BitScanState.init B payload active bits).active = active := by
  rw [BitScanState.init]

@[simp]
theorem BitScanState.init_bits {P : Type*} (B : ℕ) (payload : P) (active : Bool)
    (bits : Fin B → Bool) : (BitScanState.init B payload active bits).bits = bits := by
  rw [BitScanState.init]

/-- Active transmission filter for one sweep `s = st.step` (`k = s / 2`, `b = (s % 2 == 1)`). -/
def bitScanActive {P : Type*} {B : ℕ} (st : BitScanState P B) : Option Unit :=
  if h : st.step / 2 < B then
    if st.active && (st.bits ⟨st.step / 2, h⟩ == (st.step % 2 == 1)) then some () else none
  else none

/-- Local state update after one sweep of `bitScanCarryProtocol`. -/
def bitScanUpdate {P : Type*} {B : ℕ} (st : BitScanState P B) (heard : Option Unit) :
    BitScanState P B :=
  if h : st.step / 2 < B then
    let k : Fin B := ⟨st.step / 2, h⟩
    if st.step % 2 == 1 then
      { st with
        step := st.step + 1
        sawTrue := fun j ↦ if j = k then heard.isSome else st.sawTrue j }
    else
      { st with
        step := st.step + 1
        sawFalse := fun j ↦ if j = k then heard.isSome else st.sawFalse j }
  else
    { st with step := st.step + 1 }

/-- One sweep (`R * L` rounds) of `bitScanCarryProtocol`. -/
noncomputable def bitScanCarryStepProtocol (P : Type*) (B L : ℕ) :
    RadioProtocol (BitScanState P B) (BitScanState P B × DecayState Unit) Bool Unit
      (BitScanState P B) :=
  decayStepProtocol L bitScanActive bitScanUpdate

/-- Full `2 * B`-sweep bit-scanning radio protocol (`(2 * B) * (R * L)` rounds). -/
noncomputable def bitScanCarryProtocol (P : Type*) (B L R : ℕ) :
    RadioProtocol (BitScanState P B)
      ((BitScanState P B × DecayState Unit) ⊕ BitScanState P B) Bool Unit (BitScanState P B) :=
  radioIterate (bitScanCarryStepProtocol P B L) (R * L)

/-- Exact correctness predicate after all `2 * B` sweeps of `bitScanCarryProtocol`. -/
def BitScanCorrect {V P : Type*} {B : ℕ} (G : SimpleGraph V)
    (initCfg out : V → BitScanState P B) : Prop :=
  ∀ v : V,
    (out v).payload = (initCfg v).payload ∧
    (out v).active = (initCfg v).active ∧
    (out v).bits = (initCfg v).bits ∧
    (∀ k : Fin B,
      ((out v).sawFalse k = true ↔
        ∃ u, G.Adj v u ∧ (initCfg u).active = true ∧ (initCfg u).bits k = false) ∧
      ((out v).sawTrue k = true ↔
        ∃ u, G.Adj v u ∧ (initCfg u).active = true ∧ (initCfg u).bits k = true))

theorem BitScanCorrect.payload_eq {V P : Type*} {B : ℕ} {G : SimpleGraph V}
    {initCfg out : V → BitScanState P B} (h : BitScanCorrect G initCfg out) (v : V) :
    (out v).payload = (initCfg v).payload :=
  (h v).1

theorem BitScanCorrect.active_eq {V P : Type*} {B : ℕ} {G : SimpleGraph V}
    {initCfg out : V → BitScanState P B} (h : BitScanCorrect G initCfg out) (v : V) :
    (out v).active = (initCfg v).active :=
  (h v).2.1

theorem BitScanCorrect.bits_eq {V P : Type*} {B : ℕ} {G : SimpleGraph V}
    {initCfg out : V → BitScanState P B} (h : BitScanCorrect G initCfg out) (v : V) :
    (out v).bits = (initCfg v).bits :=
  (h v).2.2.1

/-- Every run of `bitScanCarryProtocol` preserves `payload`, `active`, and `bits` on its support. -/
theorem bitScanCarryProtocol_preserves {V P : Type*} [Fintype V] (B L R : ℕ) (hRL : 0 < R * L)
    (G : SimpleGraph V) (x : V → BitScanState P B) (k : ℕ)
    {y : V → BitScanState P B}
    (hy : y ∈ ((bitScanCarryProtocol P B L R).run G x (k * (R * L))).support) (v : V) :
    (y v).payload = (x v).payload ∧ (y v).active = (x v).active ∧ (y v).bits = (x v).bits := by
  rw [bitScanCarryProtocol, radioIterate_run_eq_iterBind _ _ hRL] at hy
  induction k generalizing y with
  | zero =>
    simp only [iterBind_zero, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [iterBind_succ, PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨prev, hprev, hstep⟩
    rw [bitScanCarryStepProtocol, decayStepProtocol_run, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨heard, _, rfl⟩
    have hp := ih hprev
    dsimp [bitScanUpdate]
    split_ifs <;> exact hp

/-- **Exact Bit-Scan Correctness w.h.p.**: running `bitScanCarryProtocol` for `(2 * B) * (R * L)`
rounds computes exact `sawFalse` and `sawTrue` bitmaps at every node with failure probability at
most `(2 * B) * n ^ (-c)`. -/
theorem bitScanCarryProtocol_correct_whp {V P : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c B L R : ℕ)
    (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (payload : V → P) (active : V → Bool) (bits : V → Fin B → Bool) :
    let x := fun v ↦ BitScanState.init B (payload v) (active v) (bits v)
    (((bitScanCarryProtocol P B L R).run G x ((2 * B) * (R * L))).toOuterMeasure
      {out | ¬ BitScanCorrect G x out}).toReal ≤
      ((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  intro x
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  rw [bitScanCarryProtocol, radioIterate_run_eq_iterBind _ _ hRL]
  let goodStep (t : ℕ) (cfg : V → BitScanState P B) : Prop :=
    ∀ v : V, (cfg v).step = t ∧ (cfg v).payload = payload v ∧
      (cfg v).active = active v ∧ (cfg v).bits = bits v ∧
      (∀ k : Fin B,
        (2 * k.1 < t → ((cfg v).sawFalse k = true ↔
          ∃ u, G.Adj v u ∧ active u = true ∧ bits u k = false)) ∧
        (2 * k.1 + 1 < t → ((cfg v).sawTrue k = true ↔
          ∃ u, G.Adj v u ∧ active u = true ∧ bits u k = true)))
  have hstep_gen : ∀ t ≤ 2 * B,
      ((iterBind (fun y ↦ (bitScanCarryStepProtocol P B L).run G y (R * L)) t x).toOuterMeasure
        {cfg | ¬ goodStep t cfg}).toReal ≤
      (t : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hx0 : goodStep 0 x := fun v ↦
        ⟨rfl, rfl, rfl, rfl, fun k ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩
      have h0 : (PMF.pure x).toOuterMeasure {cfg | ¬ goodStep 0 cfg} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun cfg ↦ ?_
        by_cases h : cfg = x
        · subst h; simp [Set.indicator_of_notMem, hx0]
        · by_cases hm : cfg ∈ ({cfg | ¬ goodStep 0 cfg} : Set _)
          · simp [Set.indicator_of_mem hm, PMF.pure_apply, h]
          · simp [Set.indicator_of_notMem hm]
      simp [iterBind_zero, h0]
    | succ t ih =>
      intro ht
      have h1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (iterBind (fun y ↦ (bitScanCarryStepProtocol P B L).run G y (R * L)) t x)
        (fun y ↦ (bitScanCarryStepProtocol P B L).run G y (R * L))
        {cfg | goodStep t cfg} {cfg | ¬ goodStep (t + 1) cfg}
        (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
        (fun cfg _ hcfg ↦ by
          refine decayStepProtocol_failure_le G hn c L R hL hcard hR
            bitScanActive bitScanUpdate cfg (goodStep (t + 1)) fun heard hok ↦ ?_
          have htd : t / 2 < B := by omega
          let k0 : Fin B := ⟨t / 2, htd⟩
          intro v
          rcases hcfg v with ⟨hstepv, hpayv, hactv, hbitsv, hsawv⟩
          have hact_char : ∀ u : V, (bitScanActive (cfg u)).isSome ↔
              active u = true ∧ bits u k0 = (t % 2 == 1) := fun u ↦ by
            rcases hcfg u with ⟨hsu, _, hau, hbu, _⟩
            simp only [bitScanActive, hsu, htd, ↓reduceDIte, hau, hbu, k0]
            by_cases hc : (active u && (bits u ⟨t / 2, htd⟩ == (t % 2 == 1))) = true
            · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              exact hc
            · have hcf : (active u && (bits u ⟨t / 2, htd⟩ == (t % 2 == 1))) = false := by
                cases h : (active u && (bits u ⟨t / 2, htd⟩ == (t % 2 == 1))) <;> simp_all
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
              intro ⟨h1, h2⟩
              simp [h1, h2] at hcf
          have hheard_iff : (heard v).isSome ↔
              ∃ u, G.Adj v u ∧ active u = true ∧ bits u k0 = (t % 2 == 1) := by
            constructor
            · intro hhs
              rcases Option.isSome_iff_exists.mp hhs with ⟨m, hm⟩
              rcases hok.1 v m hm with ⟨u, hvu, hu⟩
              have his : (bitScanActive (cfg u)).isSome := by simp [hu]
              exact ⟨u, hvu, (hact_char u).mp his⟩
            · rintro ⟨u, hvu, hau, hbu⟩
              exact hok.2 v ⟨u, hvu, (hact_char u).mpr ⟨hau, hbu⟩⟩
          by_cases hodd : (t % 2 == 1) = true
          · have hmod1 : t % 2 = 1 := by simpa using hodd
            have ht_eq : t = 2 * k0.1 + 1 := by dsimp [k0]; omega
            refine ⟨?_, ?_, ?_, ?_, fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
            · simp [bitScanUpdate, hstepv, htd, hodd]
            · simp [bitScanUpdate, hstepv, htd, hodd, hpayv]
            · simp [bitScanUpdate, hstepv, htd, hodd, hactv]
            · simp [bitScanUpdate, hstepv, htd, hodd, hbitsv]
            · simp only [bitScanUpdate, hstepv, htd, ↓reduceDIte, hodd, ↓reduceIte]
              exact (hsawv k).1 (by omega)
            · simp only [bitScanUpdate, hstepv, htd, ↓reduceDIte, hodd, ↓reduceIte]
              by_cases hkk : k = k0
              · subst hkk
                simp only [k0, ↓reduceIte]
                simpa [hodd] using hheard_iff
              · have hne_fin : k ≠ ⟨t / 2, htd⟩ := hkk
                simp only [hne_fin, ↓reduceIte]
                have hne : k.1 ≠ k0.1 := fun h ↦ hkk (Fin.ext h)
                exact (hsawv k).2 (by omega)
          · have hmod0 : t % 2 = 0 := by
              rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
              · exact h0
              · exfalso; apply hodd; simp [h1]
            have hodd_f : (t % 2 == 1) = false := by simp [hmod0]
            have ht_eq : t = 2 * k0.1 := by dsimp [k0]; omega
            refine ⟨?_, ?_, ?_, ?_, fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
            · simp [bitScanUpdate, hstepv, htd, hodd_f]
            · simp [bitScanUpdate, hstepv, htd, hodd_f, hpayv]
            · simp [bitScanUpdate, hstepv, htd, hodd_f, hactv]
            · simp [bitScanUpdate, hstepv, htd, hodd_f, hbitsv]
            · simp only [bitScanUpdate, hstepv, htd, ↓reduceDIte, hodd_f, Bool.false_eq_true,
                ↓reduceIte]
              by_cases hkk : k = k0
              · subst hkk
                simp only [k0, ↓reduceIte]
                simpa [hodd_f] using hheard_iff
              · have hne_fin : k ≠ ⟨t / 2, htd⟩ := hkk
                simp only [hne_fin, ↓reduceIte]
                have hne : k.1 ≠ k0.1 := fun h ↦ hkk (Fin.ext h)
                exact (hsawv k).1 (by omega)
            · simp only [bitScanUpdate, hstepv, htd, ↓reduceDIte, hodd_f, Bool.false_eq_true,
                ↓reduceIte]
              exact (hsawv k).2 (by omega))
      have hcompl : ({cfg | goodStep t cfg} : Set _)ᶜ = {cfg | ¬ goodStep t cfg} := rfl
      rw [iterBind_succ]
      rw [hcompl] at h1
      calc _ ≤ _ + _ := h1
        _ ≤ (t : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) + (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
            linarith [ih (by omega)]
        _ = ((t + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by push_cast; ring
  have hsub :
      {out : V → BitScanState P B | ¬ BitScanCorrect G x out} ⊆
      {cfg | ¬ goodStep (2 * B) cfg} := by
    intro out hnot hgood
    apply hnot
    intro v
    rcases hgood v with ⟨_, hpay, hact, hbits, hsaw⟩
    refine ⟨hpay, hact, hbits, fun k ↦ ⟨(hsaw k).1 (by omega), (hsaw k).2 (by omega)⟩⟩
  let μ_end := iterBind (fun y ↦ (bitScanCarryStepProtocol P B L).run G y (R * L)) (2 * B) x
  have hmono : (μ_end.toOuterMeasure {out | ¬ BitScanCorrect G x out}).toReal ≤
      (μ_end.toOuterMeasure {cfg | ¬ goodStep (2 * B) cfg}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ_end _)
      (MeasureTheory.OuterMeasure.mono μ_end.toOuterMeasure hsub)
  exact hmono.trans (hstep_gen (2 * B) le_rfl)

/-- **Exact Boundary Detection Corollary**: when all nodes participate in `bitScanCarryProtocol`
with their cluster center ID `bits`, node `v` sees a bit differing from `bits v` iff `v` has a
neighbor in a different cluster. -/
theorem bitScan_diffBits_iff {V P : Type*} {B : ℕ} {G : SimpleGraph V}
    {initCfg out : V → BitScanState P B} (hcor : BitScanCorrect G initCfg out)
    (hall : ∀ v, (initCfg v).active = true) (v : V) :
    (∃ k : Fin B,
      if (out v).bits k then (out v).sawFalse k = true else (out v).sawTrue k = true) ↔
    ∃ u, G.Adj v u ∧ (initCfg u).bits ≠ (initCfg v).bits := by
  rcases hcor v with ⟨_, _, hbitsv, hsaw⟩
  constructor
  · rintro ⟨k, hk⟩
    rw [hbitsv] at hk
    cases hbv : (initCfg v).bits k with
    | true =>
      simp only [hbv, ↓reduceIte] at hk
      rcases (hsaw k).1.mp hk with ⟨u, hvu, _, hbu⟩
      exact ⟨u, hvu, fun h ↦ by rw [h, hbv] at hbu; cases hbu⟩
    | false =>
      simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hk
      rcases (hsaw k).2.mp hk with ⟨u, hvu, _, hbu⟩
      exact ⟨u, hvu, fun h ↦ by rw [h, hbv] at hbu; cases hbu⟩
  · rintro ⟨u, hvu, hne⟩
    have hex : ∃ k : Fin B, (initCfg u).bits k ≠ (initCfg v).bits k := by
      by_contra h; push Not at h; exact hne (funext h)
    rcases hex with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hbitsv]
    cases hbv : (initCfg v).bits k with
    | true =>
      have hbu : (initCfg u).bits k = false := by
        cases hu : (initCfg u).bits k <;> simp_all
      simp only [↓reduceIte]
      exact (hsaw k).1.mpr ⟨u, hvu, hall u, hbu⟩
    | false =>
      have hbu : (initCfg u).bits k = true := by
        cases hu : (initCfg u).bits k <;> simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hsaw k).2.mpr ⟨u, hvu, hall u, hbu⟩

/-- **Exact Simulated Collision Detection (`≥ 2` Active Neighbors) Corollary**: when active nodes
carry pairwise-distinct `B`-bit IDs, node `v` hears both `false` and `true` at some bit position
`k` iff `v` has at least `2` distinct active neighbors in `G`. -/
theorem bitScan_ge_two_iff {V P : Type*} {B : ℕ} {G : SimpleGraph V}
    {initCfg out : V → BitScanState P B} (hcor : BitScanCorrect G initCfg out)
    (hinj : Function.Injective (fun u ↦ (initCfg u).bits)) (v : V) :
    (∃ k : Fin B, (out v).sawFalse k = true ∧ (out v).sawTrue k = true) ↔
    ∃ u₁ u₂, G.Adj v u₁ ∧ G.Adj v u₂ ∧
      (initCfg u₁).active = true ∧ (initCfg u₂).active = true ∧ u₁ ≠ u₂ := by
  rcases hcor v with ⟨_, _, _, hsaw⟩
  constructor
  · rintro ⟨k, hf, ht⟩
    rcases (hsaw k).1.mp hf with ⟨u₁, hvu₁, ha₁, hb₁⟩
    rcases (hsaw k).2.mp ht with ⟨u₂, hvu₂, ha₂, hb₂⟩
    refine ⟨u₁, u₂, hvu₁, hvu₂, ha₁, ha₂, fun h ↦ ?_⟩
    subst h; rw [hb₁] at hb₂; cases hb₂
  · rintro ⟨u₁, u₂, hvu₁, hvu₂, ha₁, ha₂, hne⟩
    have hnebits : (initCfg u₁).bits ≠ (initCfg u₂).bits := fun h ↦ hne (hinj h)
    have hex : ∃ k : Fin B, (initCfg u₁).bits k ≠ (initCfg u₂).bits k := by
      by_contra h; push Not at h; exact hnebits (funext h)
    rcases hex with ⟨k, hk⟩
    cases hb₁ : (initCfg u₁).bits k with
    | false =>
      have hb₂ : (initCfg u₂).bits k = true := by cases h : (initCfg u₂).bits k <;> simp_all
      exact ⟨k, (hsaw k).1.mpr ⟨u₁, hvu₁, ha₁, hb₁⟩, (hsaw k).2.mpr ⟨u₂, hvu₂, ha₂, hb₂⟩⟩
    | true =>
      have hb₂ : (initCfg u₂).bits k = false := by cases h : (initCfg u₂).bits k <;> simp_all
      exact ⟨k, (hsaw k).1.mpr ⟨u₂, hvu₂, ha₂, hb₂⟩, (hsaw k).2.mpr ⟨u₁, hvu₁, ha₁, hb₁⟩⟩

/-- **Exact `≥ 1` Active Neighbor Corollary** (`0 < B`): `v` hears at least one bit at position `0`
iff `v` has at least one active neighbor in `G`. -/
theorem bitScan_ge_one_iff {V P : Type*} {B : ℕ} (hB : 0 < B) {G : SimpleGraph V}
    {initCfg out : V → BitScanState P B} (hcor : BitScanCorrect G initCfg out) (v : V) :
    ((out v).sawFalse ⟨0, hB⟩ = true ∨ (out v).sawTrue ⟨0, hB⟩ = true) ↔
    ∃ u, G.Adj v u ∧ (initCfg u).active = true := by
  rcases hcor v with ⟨_, _, _, hsaw⟩
  constructor
  · rintro (hf | ht)
    · rcases (hsaw ⟨0, hB⟩).1.mp hf with ⟨u, hvu, ha, _⟩; exact ⟨u, hvu, ha⟩
    · rcases (hsaw ⟨0, hB⟩).2.mp ht with ⟨u, hvu, ha, _⟩; exact ⟨u, hvu, ha⟩
  · rintro ⟨u, hvu, ha⟩
    cases hb : (initCfg u).bits ⟨0, hB⟩ with
    | false => exact Or.inl ((hsaw ⟨0, hB⟩).1.mpr ⟨u, hvu, ha, hb⟩)
    | true => exact Or.inr ((hsaw ⟨0, hB⟩).2.mpr ⟨u, hvu, ha, hb⟩)

end BitScanAndSimCD

end Papers.arxiv_2303_16832
