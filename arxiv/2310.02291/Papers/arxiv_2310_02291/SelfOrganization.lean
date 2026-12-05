module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Kozlov, Alexander G. Tatashev,
   Marina V. Yashina, "Sufficient Loading Conditions for Self-organization in the
   $n$-dimensional Version of BML Model with Stochastic Direction Choice", arXiv:2310.02291
   (v1), https://arxiv.org/abs/2310.02291. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_02291/README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.TailBounds
public import Papers.arxiv_2310_02291.Diagonals

import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Sufficient Loading Conditions for Self-Organization in the $n$-Dimensional BML Model

This module proves that when the particle count $m$ does not exceed half the greatest common
divisor $d = \gcd(N_1, \dots, N_n)$ of the torus side lengths and the direction-change probability
satisfies $0 \le q < 1$, the $n$-dimensional BML traffic model self-organizes into a state of free
movement in finite expected time from every initial configuration.

## Main declarations

* `zmod_cycle_surjective_of_delays`, `zmod_infinite_visits_of_infinite_delays`: phase-sweep
  lemmas showing that a `ZMod d`-valued trajectory taking steps in $\{0, -1\}$ visits all residue
  classes after at least $d$ downward steps, and visits every residue class infinitely often when
  downward steps occur infinitely often.
* `lemma4_deterministic`, `lemma4_almost_sure`: repaired eventual vanishing of cyclic zero
  clusters of length at least $2$ along trajectories that never enter free movement (everywhere
  for $q = 0$, and almost surely for $0 \le q < 1$).
* `reaches_freeMovement_of_two_mul_le`: universal accessibility of the free-movement set whenever
  $2m \le d$ and $0 \le q < 1$.
* `theorem1_self_organization`, `theorem1_sup_meanHittingTime_lt_top`,
  `theorem1_ae_self_organization`, `theorem1_hasLaw`: finiteness and uniform boundedness of the
  expected self-organization time, almost-sure self-organization, and process-level expected
  hitting-time finiteness for $m \le d / 2$ and $0 \le q < 1$.
* `fourByFourNonFreeState`, `fourByFourFreeState`, `intended_domain_nonvacuity`: explicit
  intended-domain witnesses on the $4 \times 4$ discrete torus with $m = 2$ particles and $q = 1/2$.

## Source correspondence

* Section 4 (`KTYA_01.tex`): Lemma 4 (`lemma4_deterministic`, `lemma4_almost_sure`) and
  Theorem 1 (`theorem1_self_organization`, `theorem1_sup_meanHittingTime_lt_top`,
  `theorem1_ae_self_organization`, `theorem1_hasLaw`).

## Formalization Notes

* In Section 4 of `KTYA_01.tex` (`arXiv:2310.02291v1`), the statement of Lemma 4 writes "clusters
  of length less than 2" as a typographical slip for "clusters of zeros of length not less than 2"
  (as used in the proof of Lemma 4 and in the proof of Theorem 1).
* For $0 < q < 1$, the conclusion of Lemma 4 holds almost surely (`lemma4_almost_sure`) rather than
  for every positive-probability trajectory: on a $5 \times 5$ torus with $m = 3 < 25$ particles
  and $q = 1/2$, no configuration is a state of free movement, yet an alternating-direction
  positive-probability trajectory starting at $(0, 0), (0, 1), (4, 3)$ preserves a zero cluster
  of length $2$ at all times.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2310_02291

/-! ### Phase-sweep lemmas on `ZMod d` -/

/-- Any sequence `f : ℕ → ZMod d` whose steps satisfy `f (t + 1) = f t` or `f (t + 1) = f t - 1`
for all `t < T`, and which takes at least `d` downward `-1` steps before time `T`, visits every
element of `ZMod d` by time `T`. -/
theorem zmod_cycle_surjective_of_delays {d : ℕ} [NeZero d]
    (f : ℕ → ZMod d) (T : ℕ)
    (hstep : ∀ t < T, f (t + 1) = f t ∨ f (t + 1) = f t - 1)
    (hcard : d ≤ ((Finset.range T).filter (fun t ↦ f (t + 1) = f t - 1)).card) :
    ∀ a : ZMod d, ∃ t ≤ T, f t = a := by
  classical
  intro a
  let g : ℕ → ℤ := Nat.rec ((f 0).val : ℤ)
    (fun t gt ↦ if f (t + 1) = f t - 1 then gt - 1 else gt)
  have hg_zero : g 0 = ((f 0).val : ℤ) := rfl
  have hg_succ : ∀ t : ℕ,
      g (t + 1) = if f (t + 1) = f t - 1 then g t - 1 else g t := fun _ ↦ rfl
  have hg_cast : ∀ t ≤ T, (Int.cast (g t) : ZMod d) = f t := by
    intro t ht
    induction t with
    | zero => simp [hg_zero]
    | succ t ih =>
      rw [hg_succ]
      split_ifs with h
      · push_cast
        rw [ih (Nat.le_of_succ_le ht), h]
      · have hsame : f (t + 1) = f t := (hstep t (Nat.lt_of_succ_le ht)).resolve_right h
        rw [ih (Nat.le_of_succ_le ht), ← hsame]
  have hg_step : ∀ t : ℕ, g (t + 1) = g t ∨ g (t + 1) = g t - 1 := by
    intro t
    rw [hg_succ]
    split_ifs <;> simp
  have hg_sum : ∀ k : ℕ,
      g k + (((Finset.range k).filter (fun t ↦ f (t + 1) = f t - 1)).card : ℤ) = g 0 := by
    intro k
    induction k with
    | zero => simp [hg_zero]
    | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert, hg_succ]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
        omega
      · exact ih
  have hgT_le : g T ≤ g 0 - (d : ℤ) := by
    have hsumT := hg_sum T
    have hcardZ : (d : ℤ) ≤
        (((Finset.range T).filter (fun t ↦ f (t + 1) = f t - 1)).card : ℤ) :=
      Int.ofNat_le.mpr hcard
    omega
  let r : ℕ := (f 0 - a).val
  have hr_lt : r < d := ZMod.val_lt (f 0 - a)
  let z : ℤ := g 0 - (r : ℤ)
  have hz_ge : g T ≤ z := by omega
  have hz_le : z ≤ g 0 := by omega
  have hz_cast : (Int.cast z : ZMod d) = a := by
    dsimp only [z, r]
    rw [hg_zero]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  let decP : DecidablePred (fun t ↦ z ≤ g t) := Classical.decPred _
  let S : Finset ℕ := @Finset.filter ℕ (fun t ↦ z ≤ g t) decP (Finset.range (T + 1))
  have h0S : 0 ∈ S := (@Finset.mem_filter ℕ (fun t ↦ z ≤ g t) decP
    (Finset.range (T + 1)) 0).mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ T), hz_le⟩
  let t₀ : ℕ := S.max' ⟨0, h0S⟩
  have ht₀_mem : t₀ ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have ht₀_le : t₀ ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp
    ((@Finset.mem_filter ℕ (fun t ↦ z ≤ g t) decP (Finset.range (T + 1)) t₀).mp ht₀_mem).1)
  have hz_le_gt₀ : z ≤ g t₀ :=
    ((@Finset.mem_filter ℕ (fun t ↦ z ≤ g t) decP (Finset.range (T + 1)) t₀).mp ht₀_mem).2
  have hgt₀_eq : g t₀ = z := by
    rcases eq_or_lt_of_le ht₀_le with ht₀_eq | ht₀_lt
    · rw [← ht₀_eq] at hz_ge
      exact le_antisymm hz_ge hz_le_gt₀
    · have hsucc_notMem : t₀ + 1 ∉ S := fun hmem ↦ by
        have hle := Finset.le_max' S (t₀ + 1) hmem
        change t₀ + 1 ≤ t₀ at hle
        omega
      have hsucc_lt : g (t₀ + 1) < z := by
        by_contra hge
        push Not at hge
        exact hsucc_notMem ((@Finset.mem_filter ℕ (fun t ↦ z ≤ g t) decP
          (Finset.range (T + 1)) (t₀ + 1)).mpr
          ⟨Finset.mem_range.mpr (Nat.succ_lt_succ ht₀_lt), hge⟩)
      rcases hg_step t₀ with hsame | hdec <;> omega
  refine ⟨t₀, ht₀_le, ?_⟩
  rw [← hg_cast t₀ ht₀_le, hgt₀_eq, hz_cast]

/-- Any sequence `f : ℕ → ZMod d` with steps in `{0, -1}` that takes `-1` steps at infinitely
many times visits every residue class in `ZMod d` infinitely often. -/
theorem zmod_infinite_visits_of_infinite_delays {d : ℕ} [NeZero d]
    (f : ℕ → ZMod d)
    (hstep : ∀ t : ℕ, f (t + 1) = f t ∨ f (t + 1) = f t - 1)
    (hinf : {t : ℕ | f (t + 1) = f t - 1}.Infinite) :
    ∀ a : ZMod d, {t : ℕ | f t = a}.Infinite := by
  intro a
  rw [Set.infinite_iff_exists_gt]
  intro N₀
  have hdiff : ({t : ℕ | f (t + 1) = f t - 1} \ (Finset.range (N₀ + 1) : Set ℕ)).Infinite :=
    hinf.sdiff (Finset.finite_toSet _)
  obtain ⟨s, hs_sub, hs_card⟩ := hdiff.exists_subset_card_eq d
  let M : ℕ := s.sup id + 1
  let T : ℕ := M - (N₀ + 1)
  have hs_mem : ∀ t ∈ s, N₀ + 1 ≤ t ∧ t < M := by
    intro t ht
    have hmem := hs_sub ht
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt] at hmem
    have hle_sup : t ≤ s.sup id := Finset.le_sup (f := id) ht
    exact ⟨hmem.2, Nat.lt_succ_of_le hle_sup⟩
  let f' : ℕ → ZMod d := fun k ↦ f ((N₀ + 1) + k)
  have hf'_step : ∀ k < T, f' (k + 1) = f' k ∨ f' (k + 1) = f' k - 1 := by
    intro k _
    have hadd : (N₀ + 1) + (k + 1) = ((N₀ + 1) + k) + 1 := by omega
    dsimp only [f']
    rw [hadd]
    exact hstep ((N₀ + 1) + k)
  have himg_sub : s.image (fun t ↦ t - (N₀ + 1)) ⊆
      (Finset.range T).filter (fun k ↦ f' (k + 1) = f' k - 1) := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨t, ht, rfl⟩ := hk
    obtain ⟨ht_ge, ht_lt⟩ := hs_mem t ht
    have hmem := (hs_sub ht).1
    simp only [Set.mem_ofPred_eq] at hmem
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hadd1 : (N₀ + 1) + (t - (N₀ + 1) + 1) = t + 1 := by omega
    have hadd0 : (N₀ + 1) + (t - (N₀ + 1)) = t := by omega
    dsimp only [f']
    rw [hadd1, hadd0]
    exact hmem
  have himg_card : (s.image (fun t ↦ t - (N₀ + 1))).card = d := by
    rw [Finset.card_image_of_injOn, hs_card]
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    have h1 := (hs_mem t₁ ht₁).1
    have h2 := (hs_mem t₂ ht₂).1
    omega
  have hcard : d ≤ ((Finset.range T).filter (fun k ↦ f' (k + 1) = f' k - 1)).card :=
    calc
      d = (s.image (fun t ↦ t - (N₀ + 1))).card := himg_card.symm
      _ ≤ ((Finset.range T).filter (fun k ↦ f' (k + 1) = f' k - 1)).card :=
          Finset.card_le_card himg_sub
  obtain ⟨k, _, hk_eq⟩ := zmod_cycle_surjective_of_delays f' T hf'_step hcard a
  exact ⟨(N₀ + 1) + k, hk_eq, by omega⟩

/-! ### Repaired Lemma 4 (deterministic and almost-sure stochastic) -/

private theorem exists_numZeroClustersGeTwo_eq_zero_of_trajectory
    {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j)
    (σ : ℕ → BMLState N m)
    (hpos : ∀ t : ℕ, (σ (t + 1)).pos = movePos (σ t))
    (hinf : ∃ s : Fin m, {t : ℕ | ¬ Moves (σ t) s}.Infinite) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      numZeroClustersGeTwo (latticeGcd N) (diagVec (σ t) t) = 0 := by
  classical
  have hd_pos : 0 < latticeGcd N := latticeGcd_pos hn hN
  let _ : NeZero (latticeGcd N) := ⟨hd_pos.ne'⟩
  let c : ℕ → ℕ := fun t ↦ numZeroClustersGeTwo (latticeGcd N) (diagVec (σ t) t)
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun t ↦
    lemma3_numZeroClustersGeTwo_le hn hN (hpos t) t
  let k_min : ℕ := sInf (Set.range c)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, c t₀ = k_min := Nat.sInf_mem (Set.range_nonempty c)
  have hc_const : ∀ t : ℕ, t₀ ≤ t → c t = c t₀ := fun t ht ↦
    le_antisymm (hc_anti ht) (ht₀ ▸ Nat.sInf_le ⟨t, rfl⟩)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  change c t = 0
  rw [hc_const t ht]
  by_contra hc_ne
  obtain ⟨s, hs_inf⟩ := hinf
  have hex_one : ∃ x : ZMod (latticeGcd N), diagVec (σ t₀) t₀ x = 1 :=
    ⟨statePhi (σ t₀) t₀ s, (diagVec_eq_one_iff (σ t₀) t₀ _).mpr ⟨s, rfl⟩⟩
  have hcard_pos : 0 < (zeroClusterGeTwoLeftLimits (diagVec (σ t₀) t₀)).card := by
    have hEq := numZeroClustersGeTwo_of_exists (diagVec (σ t₀) t₀) hex_one
    change c t₀ = _ at hEq
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_pos
  have ha_all : ∀ t' : ℕ, t₀ ≤ t' → a ∈ zeroClusterGeTwoLeftLimits (diagVec (σ t') t') := by
    intro t' ht'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht'
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have hk_ge : t₀ ≤ t₀ + k := Nat.le_add_right t₀ k
      have hnum_eq : numZeroClustersGeTwo (latticeGcd N) (diagVec (σ (t₀ + k + 1)) (t₀ + k + 1)) =
          numZeroClustersGeTwo (latticeGcd N) (diagVec (σ (t₀ + k)) (t₀ + k)) := by
        change c (t₀ + k + 1) = c (t₀ + k)
        rw [hc_const (t₀ + k + 1) (by omega), hc_const (t₀ + k) hk_ge]
      rw [← add_assoc, lemma3_leftLimits_eq_of_num_eq hn hN (hpos (t₀ + k)) (t₀ + k) hnum_eq]
      exact ih hk_ge
  have hphi_ne : ∀ t' : ℕ, t₀ ≤ t' → statePhi (σ t') t' s ≠ a := by
    intro t' ht'
    obtain ⟨L, hL2, hcl⟩ := (mem_zeroClusterGeTwoLeftLimits _ _).mp (ha_all t' ht')
    have hz0 : diagVec (σ t') t' a = 0 := by
      simpa using hcl.2.2.2.1 0 (by omega)
    exact (diagVec_eq_zero_iff (σ t') t' a).mp hz0 s
  let f : ℕ → ZMod (latticeGcd N) := fun t' ↦ statePhi (σ t') t' s
  have hf_step : ∀ t' : ℕ, f (t' + 1) = f t' ∨ f (t' + 1) = f t' - 1 := fun t' ↦
    lemma1_statePhi_cases t' s (hpos t')
  have hf_inf : {t' : ℕ | f (t' + 1) = f t' - 1}.Infinite :=
    hs_inf.mono fun t' ht' ↦ lemma1_statePhi_of_not_moves (hpos t') ht'
  obtain ⟨t', hft', ht'_gt⟩ := (Set.infinite_iff_exists_gt.mp
    (zmod_infinite_visits_of_infinite_delays f hf_step hf_inf a)) t₀
  exact hphi_ne t' (Nat.le_of_lt ht'_gt) hft'

/-- **Eventual vanishing of cyclic zero clusters of length at least `2` (`q = 0`)**: if the
deterministic BML trajectory `bmlDetStep^[t] σ₀` never enters a state of free movement, then from
some time `t₀` onward the diagonal occupancy vector `diagVec (bmlDetStep^[t] σ₀) t` contains no
cyclic zero cluster of length at least `2`. -/
theorem lemma4_deterministic
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) (σ₀ : BMLState N m)
    (hnot : ∀ t : ℕ, ¬ IsFreeMovement N m 0 le_rfl zero_le_one (bmlDetStep^[t] σ₀)) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      numZeroClustersGeTwo (latticeGcd N) (diagVec (bmlDetStep^[t] σ₀) t) = 0 := by
  classical
  let σ : ℕ → BMLState N m := fun t ↦ bmlDetStep^[t] σ₀
  have hpos : ∀ t : ℕ, (σ (t + 1)).pos = movePos (σ t) := fun t ↦ by
    dsimp only [σ]
    rw [Function.iterate_succ_apply', bmlDetStep_pos]
  have hinf : ∃ s : Fin m, {t : ℕ | ¬ Moves (σ t) s}.Infinite := by
    by_contra hfin
    push Not at hfin
    have hfin' : ∀ s : Fin m, ({t : ℕ | ¬ Moves (σ t) s}).Finite := fun s ↦ hfin s
    let B : Finset ℕ := Finset.univ.biUnion fun s : Fin m ↦ (hfin' s).toFinset
    let T₀ : ℕ := B.sup id + 1
    have hfree : IsFreeMovement N m 0 le_rfl zero_le_one (σ T₀) := by
      rw [isFreeMovement_zero_iff]
      intro k s
      have hcomp : bmlDetStep^[k] (σ T₀) = σ (T₀ + k) := by
        dsimp only [σ]
        rw [← Function.iterate_add_apply, Nat.add_comm]
      rw [hcomp]
      by_contra hnot_moves
      have hmem : T₀ + k ∈ B := Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_univ s, (hfin' s).mem_toFinset.mpr hnot_moves⟩
      have hle : T₀ + k ≤ B.sup id := Finset.le_sup (f := id) hmem
      omega
    exact hnot T₀ hfree
  exact exists_numZeroClustersGeTwo_eq_zero_of_trajectory hn hN σ hpos hinf

private theorem ae_pos_eq_movePos
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ₀ : BMLState N m) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ₀)
      (bmlKernel N m q hq0 hq1),
      ∀ t : ℕ, (ω (t + 1)).pos = movePos (ω t) := by
  let κ := bmlKernel N m q hq0 hq1
  rw [MeasureTheory.ae_all_iff]
  intro t
  have hp : MeasurableSet {p : BMLState N m × BMLState N m | p.2.pos = movePos p.1} :=
    (Set.to_countable _).measurableSet
  apply (MeasureTheory.ae_map_iff
    (μ := TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ₀) κ)
    (p := fun p : BMLState N m × BMLState N m ↦ p.2.pos = movePos p.1)
    (f := fun ω : ℕ → BMLState N m ↦ (ω t, ω (t + 1))) (by fun_prop) hp).1
  rw [TauCeti.Probability.markovChainLaw_map_pair_succ, MeasureTheory.Measure.ae_compProd_iff hp]
  refine MeasureTheory.ae_of_all _ fun σ ↦
    MeasureTheory.ae_iff_of_countable.2 fun σ' hne ↦ ?_
  dsimp only
  rw [bmlKernel_apply_singleton] at hne
  exact pos_of_bmlStepPMF_pos (pos_iff_ne_zero.2 hne)

private theorem ae_infinite_visits_of_reaches
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (ν : MeasureTheory.Measure S) {y z : S}
    (hy : κ.IsRecurrent y) (hyz : κ.Reaches y z) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
      {t : ℕ | ω t = y}.Infinite → {t : ℕ | ω t = z}.Infinite := by
  let τ : (ℕ → S) → WithTop ℕ := MeasureTheory.hittingAfter (fun n ω ↦ ω n) {y} 0
  have hτ : MeasureTheory.IsStoppingTime
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S)) τ :=
    MeasureTheory.Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (measurableSet_singleton y)
  have hθ : Measurable (MeasureTheory.stoppedValue (fun n ↦ (TauCeti.Probability.shift S)^[n]) τ) :=
    MeasureTheory.measurable_stoppedValue_of_countable
      (fun n ↦ TauCeti.Probability.measurable_shift_iterate n) hτ.measurable'
  have hstopped : ∀ ω ∈ Set.univ ∩ {ω | τ ω ≠ ⊤},
      MeasureTheory.stoppedValue (fun n (ω : ℕ → S) ↦ ω n) τ ω = y := by
    intro ω ⟨_, hne⟩
    exact Set.mem_singleton_iff.mp (MeasureTheory.hittingAfter_mem_set_of_ne_top hne)
  have hlaw := MeasureTheory.Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    ν κ hτ MeasurableSet.univ hstopped
  have hdirac : ∀ᵐ w ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac y) κ,
      {n : ℕ | w n = z}.Infinite := by
    filter_upwards [hy.ae_hittingAfter_ne_top hyz,
      MeasureTheory.Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top
        (MeasureTheory.Measure.dirac y) κ
        (ProbabilityTheory.Kernel.isRecurrent_iff.mp (hy.of_reaches hyz))] with w h1 h2
    exact h2 h1
  have hInf_meas : MeasurableSet {w : ℕ → S | {n : ℕ | w n = z}.Infinite} :=
    TauCeti.Probability.measurableSet_setOf_infinite_setOf_eq
      (fun n ↦ measurable_pi_apply n) (measurableSet_singleton z)
  have hsmul : ∀ᵐ w ∂(TauCeti.Probability.markovChainLaw ν κ (Set.univ ∩ {ω | τ ω ≠ ⊤}) •
      TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac y) κ),
      {n : ℕ | w n = z}.Infinite := by
    rw [MeasureTheory.ae_iff, smul_apply, MeasureTheory.ae_iff.mp hdirac, smul_zero]
  rw [← hlaw] at hsmul
  have hτ_ne_meas : MeasurableSet {ω : ℕ → S | τ ω ≠ ⊤} :=
    (measurableSet_singleton ⊤).preimage hτ.measurable' |>.compl
  have hae_rest : ∀ᵐ ω ∂((TauCeti.Probability.markovChainLaw ν κ).restrict
      (Set.univ ∩ {ω | τ ω ≠ ⊤})),
      {n : ℕ | MeasureTheory.stoppedValue
        (fun n ↦ (TauCeti.Probability.shift S)^[n]) τ ω n = z}.Infinite :=
    (MeasureTheory.ae_map_iff hθ.aemeasurable hInf_meas).1 hsmul
  rw [MeasureTheory.ae_restrict_iff' (MeasurableSet.univ.inter hτ_ne_meas)] at hae_rest
  filter_upwards [hae_rest] with ω hω hy_inf
  obtain ⟨t₀, ht₀⟩ := hy_inf.nonempty
  have hτ_ne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top
    (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le t₀) ht₀)
  have hshift_inf := hω ⟨Set.mem_univ ω, hτ_ne⟩
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hτ_ne
  have hsub : (fun n : ℕ ↦ n + k) ''
      {n : ℕ | MeasureTheory.stoppedValue
        (fun n ↦ (TauCeti.Probability.shift S)^[n]) τ ω n = z} ⊆
      {t : ℕ | ω t = z} := by
    rintro _ ⟨n, hn, rfl⟩
    dsimp only [MeasureTheory.stoppedValue] at hn
    rw [← hk] at hn
    change (TauCeti.Probability.shift S)^[(↑k : WithTop ℕ).untopA] ω n = z at hn
    rw [TauCeti.Probability.shift_iterate_apply] at hn
    exact hn
  exact (hshift_inf.image fun _ _ _ _ h ↦ add_right_cancel h).mono hsub

/-- **Almost-sure vanishing of cyclic zero clusters of length at least `2` (`0 ≤ q < 1`)**: for
almost every sample path `ω` of the BML Markov chain started at `σ₀`, if `ω` never enters a state
of free movement, then from some time `t₀` onward the diagonal occupancy vector `diagVec (ω t) t`
contains no cyclic zero cluster of length at least `2`. -/
theorem lemma4_almost_sure
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ₀ : BMLState N m) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ₀)
      (bmlKernel N m q hq0 hq1.le),
      (∀ t : ℕ, ¬ IsFreeMovement N m q hq0 hq1.le (ω t)) →
        ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
          numZeroClustersGeTwo (latticeGcd N) (diagVec (ω t) t) = 0 := by
  classical
  let κ := bmlKernel N m q hq0 hq1.le
  let ν := MeasureTheory.Measure.dirac σ₀
  have htrans : ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
      ∀ y : BMLState N m, κ.IsTransient y → ¬ {t : ℕ | ω t = y}.Infinite := by
    rw [MeasureTheory.ae_all_iff]
    intro y
    by_cases hy : κ.IsTransient y
    · have hzero : TauCeti.Probability.markovChainLaw ν κ
          {ω : ℕ → BMLState N m | {t : ℕ | ω t = y}.Infinite} = 0 :=
        MeasureTheory.Measure.markovChainLaw_setOf_infinite_setOf_eq_eq_zero ν κ
          (ProbabilityTheory.Kernel.isTransient_iff_return_probability_lt_one.mp hy)
      have hae : ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
          ¬ {t : ℕ | ω t = y}.Infinite := by
        rw [MeasureTheory.ae_iff]
        convert hzero using 2
        ext ω
        simp
      filter_upwards [hae] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun _ hy' ↦ absurd hy' hy
  have hrec : ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
      ∀ y z : BMLState N m, κ.IsRecurrent y → κ.Reaches y z →
        {t : ℕ | ω t = y}.Infinite → {t : ℕ | ω t = z}.Infinite := by
    rw [MeasureTheory.ae_all_iff]
    intro y
    rw [MeasureTheory.ae_all_iff]
    intro z
    by_cases hy : κ.IsRecurrent y
    · by_cases hyz : κ.Reaches y z
      · exact (ae_infinite_visits_of_reaches κ ν hy hyz).mono fun _ hω _ _ ↦ hω
      · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h hyz
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hy
  filter_upwards [ae_pos_eq_movePos hq0 hq1.le σ₀, htrans, hrec]
    with ω hpos hω_trans hω_rec hnot
  obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber ω
  have hy_inf' : {t : ℕ | ω t = y}.Infinite := Set.infinite_coe_iff.mp hy_inf
  have hy_rec : κ.IsRecurrent y := by
    by_contra hnot_rec
    exact hω_trans y (ProbabilityTheory.Kernel.isTransient_iff.mpr hnot_rec) hy_inf'
  obtain ⟨t₀, ht₀⟩ := hy_inf'.nonempty
  have hy_not_free : ¬ IsFreeMovement N m q hq0 hq1.le y := ht₀ ▸ hnot t₀
  rw [isFreeMovement_iff_forall_reaches] at hy_not_free
  push Not at hy_not_free
  obtain ⟨z, hyz, s, hs_not⟩ := hy_not_free
  have hz_inf : {t : ℕ | ω t = z}.Infinite := hω_rec y z hy_rec hyz hy_inf'
  have hs_inf : {t : ℕ | ¬ Moves (ω t) s}.Infinite := by
    refine hz_inf.mono ?_
    intro t ht
    change ω t = z at ht
    simpa [ht] using hs_not
  exact exists_numZeroClustersGeTwo_eq_zero_of_trajectory hn hN ω hpos ⟨s, hs_inf⟩

/-! ### Theorem 1: Sufficient loading condition for self-organization (`m ≤ d / 2`) -/

/-- When `2 * m ≤ latticeGcd N` and `0 ≤ q < 1`, every initial configuration `σ₀` can reach a
state of free movement with positive multi-step probability under `bmlKernel`. -/
theorem reaches_freeMovement_of_two_mul_le
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) (hm : 2 * m ≤ latticeGcd N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ₀ : BMLState N m) :
    ∃ σF : BMLState N m,
      (bmlKernel N m q hq0 hq1.le).Reaches σ₀ σF ∧
        IsFreeMovement N m q hq0 hq1.le σF := by
  let κ := bmlKernel N m q hq0 hq1.le
  have hae : ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ₀) κ,
      ∃ t : ℕ, κ.Reaches σ₀ (ω t) ∧ IsFreeMovement N m q hq0 hq1.le (ω t) := by
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ σ₀,
      κ.ae_forall_reaches (MeasureTheory.Measure.dirac σ₀),
      lemma4_almost_sure hn hN hq0 hq1 σ₀] with ω h0 hreach hlem4
    by_cases hfree : ∃ t : ℕ, IsFreeMovement N m q hq0 hq1.le (ω t)
    · obtain ⟨t, ht⟩ := hfree
      exact ⟨t, h0 ▸ hreach 0 t (Nat.zero_le t), ht⟩
    · push Not at hfree
      obtain ⟨t₀, ht₀⟩ := hlem4 hfree
      exact ⟨t₀, h0 ▸ hreach 0 t₀ (Nat.zero_le t₀),
        isFreeMovement_of_no_zeroClusterGeTwo_at hn hN hm hq0 hq1.le (ω t₀) t₀ (ht₀ t₀ le_rfl)⟩
  obtain ⟨ω, t, hreach, hfree⟩ := hae.exists
  exact ⟨ω t, hreach, hfree⟩

/-- **Uniform finiteness of expected self-organization time**: when `m ≤ latticeGcd N / 2` and
`0 ≤ q < 1`, the supremum over all initial states of the mean hitting time of the free-movement
locus is finite. -/
theorem theorem1_sup_meanHittingTime_lt_top
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j)
    (hm : m ≤ latticeGcd N / 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (⨆ σ₀ : BMLState N m, (bmlKernel N m q hq0 hq1.le).meanSetHittingTime
      {σ : BMLState N m | IsFreeMovement N m q hq0 hq1.le σ} σ₀) < ⊤ := by
  let κ := bmlKernel N m q hq0 hq1.le
  let A : Set (BMLState N m) := {σ : BMLState N m | IsFreeMovement N m q hq0 hq1.le σ}
  have hA : MeasurableSet A := MeasurableSpace.measurableSet_top
  have hm2 : 2 * m ≤ latticeGcd N := by omega
  have hreach : ∀ σ₀ : BMLState N m, ∃ k : ℕ, 0 < (κ ^ k) σ₀ A := by
    intro σ₀
    obtain ⟨σF, hσF_reach, hσF_free⟩ :=
      reaches_freeMovement_of_two_mul_le hn hN hm2 hq0 hq1 σ₀
    obtain ⟨k, hk⟩ := (ProbabilityTheory.Kernel.reaches_def σ₀ σF).mp hσF_reach
    exact ⟨k, hk.trans_le (MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hσF_free))⟩
  exact κ.iSup_meanSetHittingTime_lt_top_of_finite hA hreach

/-- **Sufficient loading condition for self-organization**: when `m ≤ latticeGcd N / 2` and
`0 ≤ q < 1`, starting from any configuration `σ₀`, the expected time to reach a state of free
movement is finite. -/
theorem theorem1_self_organization
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j)
    (hm : m ≤ latticeGcd N / 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (σ₀ : BMLState N m) :
    (bmlKernel N m q hq0 hq1.le).meanSetHittingTime
      {σ : BMLState N m | IsFreeMovement N m q hq0 hq1.le σ} σ₀ < ⊤ :=
  (le_iSup _ σ₀).trans_lt (theorem1_sup_meanHittingTime_lt_top hn hN hm hq0 hq1)

/-- **Almost-sure self-organization**: when `m ≤ latticeGcd N / 2` and `0 ≤ q < 1`, almost every
sample path of the BML Markov chain started at `σ₀` reaches a state of free movement in finite
time. -/
theorem theorem1_ae_self_organization
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j)
    (hm : m ≤ latticeGcd N / 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (σ₀ : BMLState N m) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ₀)
      (bmlKernel N m q hq0 hq1.le),
      ∃ t₀ : ℕ, IsFreeMovement N m q hq0 hq1.le (ω t₀) := by
  let κ := bmlKernel N m q hq0 hq1.le
  let A : Set (BMLState N m) := {σ : BMLState N m | IsFreeMovement N m q hq0 hq1.le σ}
  have hA : MeasurableSet A := MeasurableSpace.measurableSet_top
  have hm2 : 2 * m ≤ latticeGcd N := by omega
  have hreach : ∀ σ : BMLState N m, ∃ k : ℕ, 0 < (κ ^ k) σ A := by
    intro σ
    obtain ⟨σF, hσF_reach, hσF_free⟩ :=
      reaches_freeMovement_of_two_mul_le hn hN hm2 hq0 hq1 σ
    obtain ⟨k, hk⟩ := (ProbabilityTheory.Kernel.reaches_def σ σF).mp hσF_reach
    exact ⟨k, hk.trans_le (MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hσF_free))⟩
  filter_upwards [κ.ae_hittingAfter_ne_top_of_finite hA hreach (MeasureTheory.Measure.dirac σ₀)]
    with ω hω
  rw [ne_eq, MeasureTheory.hittingAfter_eq_top_iff] at hω
  push Not at hω
  obtain ⟨t₀, _, ht₀⟩ := hω
  exact ⟨t₀, ht₀⟩

/-- **Process-level expected self-organization time**: for any stochastic process `X` whose
trajectory has the BML Markov chain law started at `σ₀`, the expected first entrance time into the
free-movement locus is finite when `m ≤ latticeGcd N / 2` and `0 ≤ q < 1`. -/
theorem theorem1_hasLaw
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j)
    (hm : m ≤ latticeGcd N / 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (σ₀ : BMLState N m)
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {X : ℕ → Ω → BMLState N m}
    (hX : ProbabilityTheory.HasLaw (fun ω t ↦ X t ω)
      (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ₀)
        (bmlKernel N m q hq0 hq1.le)) P) :
    ∫⁻ ω, ENat.toENNReal
      (MeasureTheory.hittingAfter X
        {σ : BMLState N m | IsFreeMovement N m q hq0 hq1.le σ} 0 ω) ∂P < ⊤ := by
  let κ := bmlKernel N m q hq0 hq1.le
  let A : Set (BMLState N m) := {σ : BMLState N m | IsFreeMovement N m q hq0 hq1.le σ}
  have hA : MeasurableSet A := MeasurableSpace.measurableSet_top
  rw [hX.lintegral_hittingAfter_eq hA,
    MeasureTheory.lintegral_dirac' σ₀ (κ.measurable_meanSetHittingTime hA)]
  exact theorem1_self_organization hn hN hm hq0 hq1 σ₀

/-! ### Non-vacuity and intended-domain witnesses -/

/-- Coordinatewise `NeZero` instance for the `4 × 4` discrete torus side lengths. -/
scoped instance instNeZeroFourByFour (j : Fin 2) : NeZero ((![4, 4] : Fin 2 → ℕ) j) :=
  ⟨by fin_cases j <;> decide⟩

/-- Non-free configuration of `2` particles on the `4 × 4` discrete torus at `(0, 0)` and `(0, 1)`
with directions `0` and `1`. -/
def fourByFourNonFreeState : BMLState ![4, 4] 2 where
  pos := ⟨fun s j ↦ if s.1 = 0 then 0 else if j.1 = 0 then 0 else 1, by
    intro a b hab
    have h1 := congrFun hab 1
    have h4 : (![4, 4] : Fin 2 → ℕ) 1 = 4 := rfl
    rcases a with ⟨_ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _, hb⟩
    · rfl
    · have h01 : ((0 : ℕ) : ZMod (![4, 4] 1)) = ((1 : ℕ) : ZMod (![4, 4] 1)) := h1
      rw [ZMod.natCast_eq_natCast_iff', h4] at h01
      omega
    · omega
    · have h10 : ((1 : ℕ) : ZMod (![4, 4] 1)) = ((0 : ℕ) : ZMod (![4, 4] 1)) := h1
      rw [ZMod.natCast_eq_natCast_iff', h4] at h10
      omega
    · rfl
    all_goals omega⟩
  dir := fun s ↦ if s.1 = 0 then 0 else 1

/-- Free-movement configuration of `2` particles on the `4 × 4` discrete torus at `(0, 0)` and
`(0, 2)` with directions `0` and `1`. -/
def fourByFourFreeState : BMLState ![4, 4] 2 where
  pos := ⟨fun s j ↦ if s.1 = 0 then 0 else if j.1 = 0 then 0 else 2, by
    intro a b hab
    have h1 := congrFun hab 1
    have h4 : (![4, 4] : Fin 2 → ℕ) 1 = 4 := rfl
    rcases a with ⟨_ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _, hb⟩
    · rfl
    · have h02 : ((0 : ℕ) : ZMod (![4, 4] 1)) = ((2 : ℕ) : ZMod (![4, 4] 1)) := h1
      rw [ZMod.natCast_eq_natCast_iff', h4] at h02
      omega
    · omega
    · have h20 : ((2 : ℕ) : ZMod (![4, 4] 1)) = ((0 : ℕ) : ZMod (![4, 4] 1)) := h1
      rw [ZMod.natCast_eq_natCast_iff', h4] at h20
      omega
    · rfl
    all_goals omega⟩
  dir := fun s ↦ if s.1 = 0 then 0 else 1

private theorem moves_of_two_particles {σ : BMLState ![4, 4] 2} (s : Fin 2)
    (h1 : ∀ s' : Fin 2, σ.pos s' ≠ σ.pos s + unitStep ![4, 4] (σ.dir s))
    (h2 : ∀ s' : Fin 2, σ.dir s' < σ.dir s →
      σ.pos s' + unitStep ![4, 4] (σ.dir s') ≠ σ.pos s + unitStep ![4, 4] (σ.dir s)) :
    Moves σ s := by
  by_contra hnot
  obtain ⟨s', hs'⟩ := exists_blocking_particle_of_not_moves σ hnot
  rcases hs' with heq | ⟨hlt, _, heq⟩
  · exact h1 s' heq
  · exact h2 s' hlt heq

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- **Intended-domain non-vacuity witness**: on the `4 × 4` torus with `m = 2` particles and
direction-change probability `q = 1 / 2`, `fourByFourNonFreeState` is not in free movement,
`fourByFourFreeState` is in free movement, and starting from `fourByFourNonFreeState` reaches free
movement in finite expected time. -/
theorem intended_domain_nonvacuity :
    ¬ IsFreeMovement ![4, 4] 2 (1 / 2) (by norm_num) (by norm_num) fourByFourNonFreeState ∧
      IsFreeMovement ![4, 4] 2 (1 / 2) (by norm_num) (by norm_num) fourByFourFreeState ∧
      (bmlKernel ![4, 4] 2 (1 / 2) (by norm_num) (by norm_num)).meanSetHittingTime
        {σ | IsFreeMovement ![4, 4] 2 (1 / 2) (by norm_num) (by norm_num) σ}
        fourByFourNonFreeState < ⊤ := by
  have hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hq1_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hq0_lt : (0 : ℝ) < 1 / 2 := by norm_num
  let κ := bmlKernel ![4, 4] 2 (1 / 2) hq0 hq1_lt.le
  let cell : ℕ → ℕ → Torus ![4, 4] :=
    fun x y j ↦ if j.1 = 0 then (x : ZMod (![4, 4] j)) else (y : ZMod (![4, 4] j))
  have hcell_ne0 : ∀ {x₀ y₀ x₁ y₁ : ℕ}, x₀ < 4 → x₁ < 4 → x₀ ≠ x₁ →
      cell x₀ y₀ ≠ cell x₁ y₁ := by
    intro x₀ y₀ x₁ y₁ hx₀ hx₁ hne heq
    have h0 := congrFun heq 0
    simp only [cell, Fin.val_zero, ↓reduceIte, Matrix.cons_val_zero] at h0
    have hmod : x₀ % 4 = x₁ % 4 := (ZMod.natCast_eq_natCast_iff' x₀ x₁ 4).mp h0
    omega
  have hcell_ne1 : ∀ {x₀ y₀ x₁ y₁ : ℕ}, y₀ < 4 → y₁ < 4 → y₀ ≠ y₁ →
      cell x₀ y₀ ≠ cell x₁ y₁ := by
    intro x₀ y₀ x₁ y₁ hy₀ hy₁ hne heq
    have h1 := congrFun heq 1
    simp only [cell, Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    have hmod : y₀ % 4 = y₁ % 4 := (ZMod.natCast_eq_natCast_iff' y₀ y₁ 4).mp h1
    omega
  have hcell_add0 : ∀ x y : ℕ,
      cell x y + unitStep ![4, 4] 0 = cell (x + 1) y := by
    intro x y
    ext j
    rcases fin_two_cases j with rfl | rfl
    · simp only [Pi.add_apply, cell, Fin.val_zero, ↓reduceIte, unitStep_apply_self]
      rw [Nat.cast_add, Nat.cast_one]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [Pi.add_apply, cell, Fin.val_one, one_ne_zero, ↓reduceIte,
        unitStep_apply_ne ![4, 4] hne]
      rw [add_zero]
  have hcell_add1 : ∀ x y : ℕ,
      cell x y + unitStep ![4, 4] 1 = cell x (y + 1) := by
    intro x y
    ext j
    rcases fin_two_cases j with rfl | rfl
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simp only [Pi.add_apply, cell, Fin.val_zero, ↓reduceIte,
        unitStep_apply_ne ![4, 4] hne]
      rw [add_zero]
    · simp only [Pi.add_apply, cell, Fin.val_one, one_ne_zero, ↓reduceIte, unitStep_apply_self]
      rw [Nat.cast_add, Nat.cast_one]
  have hnot_free : ¬ IsFreeMovement ![4, 4] 2 (1 / 2) hq0 hq1_lt.le fourByFourNonFreeState := by
    let σ₁ : BMLState ![4, 4] 2 :=
      { pos := ⟨fun s ↦ if s.1 = 0 then cell 1 0 else cell 0 2, by
          intro a b hab
          rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl
          · rfl
          · exact absurd hab (hcell_ne0 (by omega) (by omega) (by omega))
          · exact absurd hab (hcell_ne0 (by omega) (by omega) (by omega))
          · rfl⟩
        dir := fun s ↦ if s.1 = 0 then 1 else 0 }
    let σ₂ : BMLState ![4, 4] 2 :=
      { pos := ⟨fun s ↦ if s.1 = 0 then cell 1 1 else cell 1 2, by
          intro a b hab
          rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl
          · rfl
          · exact absurd hab (hcell_ne1 (by omega) (by omega) (by omega))
          · exact absurd hab (hcell_ne1 (by omega) (by omega) (by omega))
          · rfl⟩
        dir := fun _ ↦ 1 }
    have h0_pos0 : fourByFourNonFreeState.pos 0 = cell 0 0 := by
      ext j
      rcases fin_two_cases j with rfl | rfl <;> rfl
    have h0_pos1 : fourByFourNonFreeState.pos 1 = cell 0 1 := by
      ext j
      rcases fin_two_cases j with rfl | rfl <;> rfl
    have h0_dir0 : fourByFourNonFreeState.dir 0 = 0 := rfl
    have h0_dir1 : fourByFourNonFreeState.dir 1 = 1 := rfl
    have hm00 : Moves fourByFourNonFreeState 0 := by
      apply moves_of_two_particles 0
      · intro s' h
        rcases fin_two_cases s' with rfl | rfl
        · rw [h0_pos0, h0_dir0, hcell_add0] at h
          exact hcell_ne0 (by omega) (by omega) (by omega) h
        · rw [h0_pos1, h0_pos0, h0_dir0, hcell_add0] at h
          exact hcell_ne0 (by omega) (by omega) (by omega) h
      · intro s' hlt
        rcases fin_two_cases s' with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (Fin.not_lt_zero _)
    have hm01 : Moves fourByFourNonFreeState 1 := by
      apply moves_of_two_particles 1
      · intro s' h
        rcases fin_two_cases s' with rfl | rfl
        · rw [h0_pos0, h0_pos1, h0_dir1, hcell_add1] at h
          exact hcell_ne1 (by omega) (by omega) (by omega) h
        · rw [h0_pos1, h0_dir1, hcell_add1] at h
          exact hcell_ne1 (by omega) (by omega) (by omega) h
      · intro s' hlt h
        rcases fin_two_cases s' with rfl | rfl
        · rw [h0_pos0, h0_dir0, h0_pos1, h0_dir1, hcell_add0, hcell_add1] at h
          exact hcell_ne0 (by omega) (by omega) (by omega) h
        · exact absurd hlt (lt_irrefl _)
    have hpos1 : σ₁.pos = movePos fourByFourNonFreeState := by
      ext s j
      rcases fin_two_cases s with rfl | rfl
      · rw [movePos_apply_of_moves fourByFourNonFreeState hm00, h0_pos0, h0_dir0, hcell_add0]
        rfl
      · rw [movePos_apply_of_moves fourByFourNonFreeState hm01, h0_pos1, h0_dir1, hcell_add1]
        rfl
    have hm10 : Moves σ₁ 0 := by
      apply moves_of_two_particles 0
      · intro s' h
        rcases fin_two_cases s' with rfl | rfl
        · change cell 1 0 = cell 1 0 + unitStep ![4, 4] 1 at h
          rw [hcell_add1] at h
          exact hcell_ne1 (by omega) (by omega) (by omega) h
        · change cell 0 2 = cell 1 0 + unitStep ![4, 4] 1 at h
          rw [hcell_add1] at h
          exact hcell_ne0 (by omega) (by omega) (by omega) h
      · intro s' hlt h
        rcases fin_two_cases s' with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · change cell 0 2 + unitStep ![4, 4] 0 = cell 1 0 + unitStep ![4, 4] 1 at h
          rw [hcell_add0, hcell_add1] at h
          exact hcell_ne1 (by omega) (by omega) (by omega) h
    have hm11 : Moves σ₁ 1 := by
      apply moves_of_two_particles 1
      · intro s' h
        rcases fin_two_cases s' with rfl | rfl
        · change cell 1 0 = cell 0 2 + unitStep ![4, 4] 0 at h
          rw [hcell_add0] at h
          exact hcell_ne1 (by omega) (by omega) (by omega) h
        · change cell 0 2 = cell 0 2 + unitStep ![4, 4] 0 at h
          rw [hcell_add0] at h
          exact hcell_ne0 (by omega) (by omega) (by omega) h
      · intro s' hlt
        rcases fin_two_cases s' with rfl | rfl
        · exact absurd hlt (Fin.not_lt_zero _)
        · exact absurd hlt (lt_irrefl _)
    have hpos2 : σ₂.pos = movePos σ₁ := by
      ext s j
      rcases fin_two_cases s with rfl | rfl
      · rw [movePos_apply_of_moves σ₁ hm10]
        change (cell 1 1) j = (cell 1 0 + unitStep ![4, 4] 1) j
        rw [hcell_add1]
      · rw [movePos_apply_of_moves σ₁ hm11]
        change (cell 1 2) j = (cell 0 2 + unitStep ![4, 4] 0) j
        rw [hcell_add0]
    have h01 : 0 < κ fourByFourNonFreeState {σ₁} := by
      rw [bmlKernel_apply_singleton]
      exact bmlStepPMF_pos_of_pos_of_lt_one ![4, 4] 2 (1 / 2) hq0 hq1_lt.le hq0_lt hq1_lt hpos1
    have h12 : 0 < κ σ₁ {σ₂} := by
      rw [bmlKernel_apply_singleton]
      exact bmlStepPMF_pos_of_pos_of_lt_one ![4, 4] 2 (1 / 2) hq0 hq1_lt.le hq0_lt hq1_lt hpos2
    have hreach : κ.Reaches fourByFourNonFreeState σ₂ :=
      (ProbabilityTheory.Kernel.reaches_of_pos h01).trans
        (ProbabilityTheory.Kernel.reaches_of_pos h12)
    have hnot_moves : ¬ Moves σ₂ 0 := by
      intro hmoves
      have hp0 : posBeforeStep σ₂ (σ₂.dir 0).1 0 = σ₂.pos 0 :=
        posBeforeStep_apply_of_le σ₂ le_rfl
      have hp1 : posBeforeStep σ₂ (σ₂.dir 0).1 1 = σ₂.pos 1 :=
        posBeforeStep_apply_of_le σ₂ le_rfl
      have heq : posBeforeStep σ₂ (σ₂.dir 0).1 1 =
          posBeforeStep σ₂ (σ₂.dir 0).1 0 + unitStep ![4, 4] (σ₂.dir 0) := by
        rw [hp0, hp1]
        change cell 1 2 = cell 1 1 + unitStep ![4, 4] 1
        rw [hcell_add1]
      exact hmoves ⟨1, heq⟩
    intro hfree
    exact hnot_moves ((isFreeMovement_iff_forall_reaches ![4, 4] 2 (1 / 2) hq0 hq1_lt.le
      fourByFourNonFreeState).mp hfree σ₂ hreach 0)
  have hn : 0 < 2 := by omega
  have hN : ∀ j : Fin 2, 0 < (![4, 4] : Fin 2 → ℕ) j := by
    intro j
    rcases fin_two_cases j with rfl | rfl <;> decide
  have hgcd : latticeGcd ![4, 4] = 4 := by
    rw [latticeGcd_def]
    decide
  have hfree : IsFreeMovement ![4, 4] 2 (1 / 2) hq0 hq1_lt.le fourByFourFreeState := by
    have hm2 : 2 * 2 ≤ latticeGcd ![4, 4] := by rw [hgcd]
    have h0 : numZeroClustersGeTwo (latticeGcd ![4, 4]) (diagVec fourByFourFreeState 0) = 0 := by
      by_contra hne
      have hex_one : ∃ x : ZMod (latticeGcd ![4, 4]),
          diagVec fourByFourFreeState 0 x = 1 :=
        ⟨statePhi fourByFourFreeState 0 0,
          (diagVec_eq_one_iff fourByFourFreeState 0 _).mpr ⟨0, rfl⟩⟩
      rw [numZeroClustersGeTwo_of_exists _ hex_one] at hne
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨L, hL2, hcl⟩ := (mem_zeroClusterGeTwoLeftLimits _ _).mp ha
      have hL_lt : L < 4 := by
        rw [← hgcd]
        exact hcl.2.1
      have hprev1 := (diagVec_eq_one_iff fourByFourFreeState 0 (a - 1)).mp hcl.2.2.1
      have hz1 := (diagVec_eq_zero_iff fourByFourFreeState 0 (a + (1 : ℕ))).mp
        (hcl.2.2.2.1 1 (by omega))
      have hphi0 : statePhi fourByFourFreeState 0 0 = 0 := by
        rw [statePhi_def, diagonal_apply, Fin.sum_univ_two]
        have hp00 : fourByFourFreeState.pos 0 0 = 0 := rfl
        have hp01 : fourByFourFreeState.pos 0 1 = 0 := rfl
        rw [hp00, hp01, map_zero, map_zero, zero_add, Nat.cast_zero, sub_zero]
      have hphi1 : statePhi fourByFourFreeState 0 1 = 2 := by
        rw [statePhi_def, diagonal_apply, Fin.sum_univ_two]
        have hp10 : fourByFourFreeState.pos 1 0 = 0 := rfl
        have hp11 : fourByFourFreeState.pos 1 1 = 1 + 1 := rfl
        rw [hp10, hp11, map_zero, zero_add, map_add, map_one, Nat.cast_zero, sub_zero,
          one_add_one_eq_two]
      obtain ⟨s, hs⟩ := hprev1
      rcases fin_two_cases s with rfl | rfl
      · rw [hphi0] at hs
        have ha1 : a = 1 := by
          calc
            a = (a - 1) + 1 := (sub_add_cancel a 1).symm
            _ = 0 + 1 := by rw [hs]
            _ = 1 := zero_add 1
        have h1_ne := hz1 1
        rw [ha1, hphi1, Nat.cast_one] at h1_ne
        exact h1_ne one_add_one_eq_two.symm
      · rw [hphi1] at hs
        have ha3 : a = 3 := by
          calc
            a = (a - 1) + 1 := (sub_add_cancel a 1).symm
            _ = 2 + 1 := by rw [hs]
            _ = 3 := by norm_num
        have ha4 : a + (1 : ℕ) = 0 := by
          rw [ha3, Nat.cast_one]
          have h4 : ((latticeGcd ![4, 4] : ℕ) : ZMod (latticeGcd ![4, 4])) = 0 :=
            ZMod.natCast_self _
          rw [hgcd] at h4
          calc
            (3 : ZMod (latticeGcd ![4, 4])) + 1 = ((4 : ℕ) : ZMod (latticeGcd ![4, 4])) := by
              norm_num
            _ = 0 := h4
        have h0_ne := hz1 0
        rw [ha4, hphi0] at h0_ne
        exact h0_ne rfl
    exact isFreeMovement_of_numZeroClustersGeTwo_eq_zero hn hN hm2 hq0 hq1_lt.le
      fourByFourFreeState h0
  have hm_div : (2 : ℕ) ≤ latticeGcd ![4, 4] / 2 := by rw [hgcd]
  exact ⟨hnot_free, hfree, theorem1_self_organization hn hN hm_div hq0 hq1_lt
    fourByFourNonFreeState⟩

end Papers.arxiv_2310_02291

end
