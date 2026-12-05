module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2310_12394.Algorithm
public import Papers.arxiv_2310_12394.Defs
public import Papers.arxiv_2310_12394.Harmonic
public import Papers.arxiv_2310_12394.HarmonicPotential
public import Papers.arxiv_2310_12394.LineMatching
public import Papers.arxiv_2310_12394.Monotonicity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Step Cost Analysis Lemmas for Modified Doubled Harmonic

Formalizes the single-step potential invariant (`lemma:ec_invariant`), normalized cost functions
(`lemma:NL_funcs`, `lemma:N_facts`), and single-step trigger cost bound (`lemma:ei_crucial`) from
Section 4 of Stephen Arndt, Josh Ascher, and Kirk Pruhs,
*"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"*
(`arXiv:2310.12394`), together with a concrete counterexample showing why Case 5(e)–(f) of
`def:mdh` must read `p_ℓ, p_r` as the MDH right-assignment probabilities at `y_ℓ, y_r` rather than
the literal pseudo-distance ratio `R_pd`.

## Main definitions

* `normPos`, `normCost`: affine normalization `L_h` and normalized cost `N(α, γ)` (`main.tex:634`).
* `stepExpectedCost`, `nearestAvailDist`: expected single-step assignment cost and greedy distance.

## Main results

* `ec_invariant_step`: single-step version of Lemma `lemma:ec_invariant` (`main.tex:559-583`).
* `expected_cost_eq_normCost`: Lemma `lemma:NL_funcs` (`main.tex:636-642`).
* `normCost_mono_le`, `normCost_mono_ge`, `normCost_le_two_max_left`,
  `normCost_le_two_max_right`: Lemma `lemma:N_facts` (a)–(d) (`main.tex:646-672`).
* `ei_crucial_step`: single-step Lemma `lemma:ei_crucial` (`main.tex:674-702`).
* `literal_pseudoDist_case5_counterexample`: concrete `n = 10` unit-separated counterexample
  showing that reading `R(s_{ρ(h)}, y_r, s_{ρ(h+1)})` literally as the pseudo-distance ratio in
  `def:mdh` Case 5(e)–(f) violates `lemma:ei_crucial`.
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal

/-! ### Single-Step Non-Trigger Potential Invariant (`lemma:ec_invariant`) -/

section ECInvariantStep

variable {n : ℕ}

/-- Helper: if `x = A.orderEmbOfFin hA k` is the left neighbor of `r` in `A`, then
`countLt S A (S.loc r) = k.1 + 1`. -/
private theorem countLt_eq_succ_of_leftNeighbor {S : ServerConfig n} {A : Finset (Fin n)} {m : ℕ}
    (hA : A.card = m) {r : Fin n} {k : Fin m}
    (hL : leftNeighbor A r = some (A.orderEmbOfFin hA k)) :
    countLt S A (S.loc r) = k.1 + 1 := by
  rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hkr, hmax⟩
  have h1 : k.1 < countLt S A (S.loc r) :=
    (countLt_le_iff hA).mpr (S.strictMono hkr)
  have h2 : ¬ (k.1 + 1 < countLt S A (S.loc r)) := by
    intro hlt
    have hk1 : k.1 + 1 < m := by
      have hle : countLt S A (S.loc r) ≤ A.card := by
        have := countLt_le_countLe S A (S.loc r)
        have := countLe_le_card S A (S.loc r)
        omega
      omega
    have hlt_loc := (countLt_le_iff hA (k := ⟨k.1 + 1, hk1⟩)).mp hlt
    have hmem := Finset.orderEmbOfFin_mem A hA ⟨k.1 + 1, hk1⟩
    have hle := hmax _ hmem (S.strictMono.lt_iff_lt.mp hlt_loc)
    have hord := (A.orderEmbOfFin hA).le_iff_le.mp hle
    rw [Fin.le_def] at hord
    dsimp only at hord
    omega
  omega

/-- Helper: if `r ∉ A` and `x = A.orderEmbOfFin hA k` is the right neighbor of `r` in `A`, then
`countLt S A (S.loc r) = k.1`. -/
private theorem countLt_eq_of_rightNeighbor {S : ServerConfig n} {A : Finset (Fin n)} {m : ℕ}
    (hA : A.card = m) {r : Fin n} (hr : r ∉ A) {k : Fin m}
    (hR : rightNeighbor A r = some (A.orderEmbOfFin hA k)) :
    countLt S A (S.loc r) = k.1 := by
  rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hrk, hmin⟩
  have h1 : ¬ (k.1 < countLt S A (S.loc r)) := by
    intro hlt
    have hlt_loc := (countLt_le_iff hA).mp hlt
    exact not_lt.mpr (S.strictMono hrk).le hlt_loc
  have h2 : ∀ j : Fin m, j < k → j.1 < countLt S A (S.loc r) := by
    intro j hj
    apply (countLt_le_iff hA).mpr
    apply S.strictMono
    have hjk : A.orderEmbOfFin hA j < A.orderEmbOfFin hA k := (A.orderEmbOfFin hA).strictMono hj
    by_contra hge
    have hrj : r < A.orderEmbOfFin hA j := lt_of_le_of_ne (not_lt.mp hge)
      (fun heq ↦ hr (heq ▸ Finset.orderEmbOfFin_mem A hA j))
    exact not_le.mpr hjk (hmin _ (Finset.orderEmbOfFin_mem A hA j) hrj)
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · omega
  · have hlt := h2 ⟨k.1 - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
    dsimp only at hlt
    omega

/-- Helper: if `s_γ = Sι.orderEmbOfFin hQ b` is in the support of `harmonicStep S Z Sι r`, then
`b.1 ≤ countLt S Sι (S.loc r)`. -/
private theorem idx_le_countLt_of_harmonicStep {S : ServerConfig n} {Z : ℝ} {Sι : Finset (Fin n)}
    {m : ℕ} (hQ : Sι.card = m + 1) {r : Fin n} {b : Fin (m + 1)}
    (hs : Sι.orderEmbOfFin hQ b ∈ (harmonicStep S Z Sι r).support) :
    b.1 ≤ countLt S Sι (S.loc r) := by
  have hne : Sι.Nonempty := Finset.card_pos.mp (by omega)
  have hnb := mem_support_harmonicStep_neighbor S Z hne hs
  rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
  · omega
  · let bprev : Fin (m + 1) := ⟨b.1 - 1, by omega⟩
    have hprev_lt : Sι.orderEmbOfFin hQ bprev < Sι.orderEmbOfFin hQ b :=
      (Sι.orderEmbOfFin hQ).strictMono (by rw [Fin.lt_def]; dsimp only [bprev]; omega)
    have hprev_lt_r : Sι.orderEmbOfFin hQ bprev < r := by
      by_contra hge
      have hrb : r ≤ Sι.orderEmbOfFin hQ bprev := not_lt.mp hge
      rcases eq_or_lt_of_le hrb with heq | hlt
      · have hrι : r ∈ Sι := heq ▸ Finset.orderEmbOfFin_mem Sι hQ bprev
        exact ne_of_lt hprev_lt (heq.symm.trans (hnb.1 hrι).symm)
      · exact (hnb.2 _ (Finset.orderEmbOfFin_mem Sι hQ bprev)).1 ⟨hlt, hprev_lt⟩
    have hlt_cnt : bprev.1 < countLt S Sι (S.loc r) :=
      (countLt_le_iff hQ).mpr (S.strictMono hprev_lt_r)
    dsimp only [bprev] at hlt_cnt
    omega

/-- Helper: if `s_γ = Sι.orderEmbOfFin hQ b` is in the support of `harmonicStep S Z Sι r`, then
`countLe S Sι (S.loc r) ≤ b.1 + 1`. -/
private theorem countLe_le_succ_idx_of_harmonicStep {S : ServerConfig n} {Z : ℝ}
    {Sι : Finset (Fin n)} {m : ℕ} (hQ : Sι.card = m + 1) {r : Fin n} {b : Fin (m + 1)}
    (hs : Sι.orderEmbOfFin hQ b ∈ (harmonicStep S Z Sι r).support) :
    countLe S Sι (S.loc r) ≤ b.1 + 1 := by
  have hne : Sι.Nonempty := Finset.card_pos.mp (by omega)
  have hnb := mem_support_harmonicStep_neighbor S Z hne hs
  by_cases hlast : b.1 + 1 < m + 1
  · let bnext : Fin (m + 1) := ⟨b.1 + 1, hlast⟩
    have hlt_next : Sι.orderEmbOfFin hQ b < Sι.orderEmbOfFin hQ bnext :=
      (Sι.orderEmbOfFin hQ).strictMono (by rw [Fin.lt_def]; dsimp only [bnext]; omega)
    have hr_lt_next : r < Sι.orderEmbOfFin hQ bnext := by
      by_contra hge
      have hle : Sι.orderEmbOfFin hQ bnext ≤ r := not_lt.mp hge
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hrι : r ∈ Sι := heq ▸ Finset.orderEmbOfFin_mem Sι hQ bnext
        exact ne_of_lt hlt_next ((hnb.1 hrι).trans heq.symm)
      · exact (hnb.2 _ (Finset.orderEmbOfFin_mem Sι hQ bnext)).2 ⟨hlt_next, hlt⟩
    have hnot : ¬ (bnext.1 < countLe S Sι (S.loc r)) := by
      intro hlt
      have hle_loc := (countLe_le_iff hQ).mp hlt
      exact not_lt.mpr hle_loc (S.strictMono hr_lt_next)
    dsimp only [bnext] at hnot
    omega
  · have hle := countLe_le_card S Sι (S.loc r)
    omega

/-- Single-step Lemma `lemma:ec_invariant` (`main.tex:559-583`): for every pair `(s_σ, s_γ)` in the
support of `mdhCoupledNonTriggerStep S Z Sρ Sι r`, the optimal matching cost plus the excess step
cost `d(r, s_σ) - d(r, s_γ)` is non-increasing. -/
public theorem ec_invariant_step (S : ServerConfig n) (Z : ℝ) {Sρ Sι : Finset (Fin n)}
    (hcard : Sρ.card = Sι.card) (hSρ : Sρ.Nonempty) (r : Fin n)
    {s_σ s_γ : Fin n} (hmem : (s_σ, s_γ) ∈ (mdhCoupledNonTriggerStep S Z Sρ Sι r).support)
    (hcard' : (Sρ.erase s_σ).card = (Sι.erase s_γ).card) :
    optSubsetCost S (Sρ.erase s_σ) (Sι.erase s_γ) hcard' - optSubsetCost S Sρ Sι hcard +
      S.dist r s_σ - S.dist r s_γ ≤ 0 := by
  have hSρ_pos : 0 < Sρ.card := Finset.card_pos.mpr hSρ
  obtain ⟨m, hP⟩ : ∃ m, Sρ.card = m + 1 := ⟨Sρ.card - 1, by omega⟩
  have hQ : Sι.card = m + 1 := hcard.symm.trans hP
  have hSι_ne : Sι.Nonempty := Finset.card_pos.mp (by omega)
  have hsγ_supp : s_γ ∈ (harmonicStep S Z Sι r).support := by
    rw [← mdhCoupledNonTriggerStep_snd S Z hcard r, PMF.mem_support_map_iff]
    exact ⟨(s_σ, s_γ), hmem, rfl⟩
  have hsγ_mem : s_γ ∈ Sι := mem_support_harmonicStep_mem S Z hSι_ne r s_γ hsγ_supp
  -- Also prove `s_σ ∈ Sρ` directly from `mdhCoupledNonTriggerStep`
  have hsσ_mem : s_σ ∈ Sρ := by
    by_cases hr : r ∈ Sρ
    · rw [mdhCoupledNonTriggerStep_of_mem S Z hr, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨_, _, heq⟩
      exact (Prod.mk.inj heq).1 ▸ hr
    · cases hL : leftNeighbor Sρ r with
      | none =>
        cases hR : rightNeighbor Sρ r with
        | none =>
          exfalso; rcases hSρ with ⟨u, hu⟩
          exact hr ((le_antisymm (rightNeighbor_eq_none_iff.mp hR u hu)
            (leftNeighbor_eq_none_iff.mp hL u hu)) ▸ hu)
        | some sR =>
          rw [mdhCoupledNonTriggerStep_of_left_none S Z hr hL hR, PMF.mem_support_map_iff] at hmem
          rcases hmem with ⟨_, _, heq⟩
          exact (Prod.mk.inj heq).1 ▸ (rightNeighbor_eq_some_iff.mp hR).1
      | some sL =>
        cases hR : rightNeighbor Sρ r with
        | none =>
          rw [mdhCoupledNonTriggerStep_of_right_none S Z hr hL hR, PMF.mem_support_map_iff] at hmem
          rcases hmem with ⟨_, _, heq⟩
          exact (Prod.mk.inj heq).1 ▸ (leftNeighbor_eq_some_iff.mp hL).1
        | some sR =>
          by_cases hLI : InLeftIsland S Sρ Sι (S.loc r)
          · rw [mdhCoupledNonTriggerStep_of_leftIsland S Z hr hL hR hLI,
              PMF.mem_support_map_iff] at hmem
            rcases hmem with ⟨_, _, heq⟩
            exact (Prod.mk.inj heq).1 ▸ (leftNeighbor_eq_some_iff.mp hL).1
          · by_cases hRI : InRightIsland S Sρ Sι (S.loc r)
            · rw [mdhCoupledNonTriggerStep_of_rightIsland S Z hr hL hR hRI,
                PMF.mem_support_map_iff] at hmem
              rcases hmem with ⟨_, _, heq⟩
              exact (Prod.mk.inj heq).1 ▸ (rightNeighbor_eq_some_iff.mp hR).1
            · have hS : InStationaryIsland S Sρ Sι (S.loc r) :=
                inStationaryIsland_of_not_left_right S Sρ Sι hLI hRI
              rcases obs_well_defined_stationary S Sρ Sι hcard
                ⟨sL, (leftNeighbor_eq_some_iff.mp hL).1, (leftNeighbor_eq_some_iff.mp hL).2.1⟩
                ⟨sR, (rightNeighbor_eq_some_iff.mp hR).1, (rightNeighbor_eq_some_iff.mp hR).2.1⟩ hS
                with ⟨⟨u, huι, hur⟩, ⟨v, hvι, hrv⟩⟩
              cases hiL : leftNeighbor Sι r with
              | none => exact absurd (leftNeighbor_eq_none_iff.mp hiL u huι) (not_le.mpr hur)
              | some iL =>
                cases hiR : rightNeighbor Sι r with
                | none => exact absurd (rightNeighbor_eq_none_iff.mp hiR v hvι) (not_le.mpr hrv)
                | some iR =>
                  rw [mdhCoupledNonTriggerStep_of_stationary S Z hr hL hR hLI hRI hiL hiR] at hmem
                  rcases mem_support_twoPointPMF hmem with heq | heq
                  · exact (Prod.mk.inj heq).1 ▸ (leftNeighbor_eq_some_iff.mp hL).1
                  · exact (Prod.mk.inj heq).1 ▸ (rightNeighbor_eq_some_iff.mp hR).1
  have hsσ_rng : s_σ ∈ Set.range (Sρ.orderEmbOfFin hP) := by rwa [Finset.range_orderEmbOfFin]
  have hsγ_rng : s_γ ∈ Set.range (Sι.orderEmbOfFin hQ) := by rwa [Finset.range_orderEmbOfFin]
  rcases hsσ_rng with ⟨a, ha⟩
  rcases hsγ_rng with ⟨b, hb⟩
  have hDPQ_le : a ≤ b →
      optSubsetCost S (Sρ.erase s_σ) (Sι.erase s_γ) hcard' - optSubsetCost S Sρ Sι hcard ≤
        (S.loc (Sρ.orderEmbOfFin hP b) - S.loc s_σ) -
          |S.loc (Sρ.orderEmbOfFin hP b) - S.loc s_γ| := by
    intro hab
    have h := optSubsetCost_erase_sub_le_of_le S Sρ Sι hP hQ hab
    simpa only [ha, hb] using h
  have hDPQ_ge : b ≤ a →
      optSubsetCost S (Sρ.erase s_σ) (Sι.erase s_γ) hcard' - optSubsetCost S Sρ Sι hcard ≤
        (S.loc s_σ - S.loc (Sρ.orderEmbOfFin hP b)) -
          |S.loc (Sρ.orderEmbOfFin hP b) - S.loc s_γ| := by
    intro hba
    have h := optSubsetCost_erase_sub_le_of_ge S Sρ Sι hP hQ hba
    simpa only [ha, hb] using h
  rcases lt_trichotomy a b with hab | rfl | hba
  · -- Case 1: `a < b`. Prove `r ≤ s_σ` (no leftward assignment possible).
    have hr_le : r ≤ s_σ := by
      by_contra hgt
      have hsσ_lt_r : s_σ < r := lt_of_not_ge hgt
      by_cases hr : r ∈ Sρ
      · rw [mdhCoupledNonTriggerStep_of_mem S Z hr, PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨_, _, heq⟩
        exact ne_of_lt hsσ_lt_r (Prod.mk.inj heq).1.symm
      · cases hL : leftNeighbor Sρ r with
        | none =>
          cases hR : rightNeighbor Sρ r with
          | none =>
            exfalso; rcases hSρ with ⟨u, hu⟩
            exact hr ((le_antisymm (rightNeighbor_eq_none_iff.mp hR u hu)
              (leftNeighbor_eq_none_iff.mp hL u hu)) ▸ hu)
          | some sR =>
            rw [mdhCoupledNonTriggerStep_of_left_none S Z hr hL hR,
              PMF.mem_support_map_iff] at hmem
            rcases hmem with ⟨_, _, heq⟩
            have hsR_eq : s_σ = sR := (Prod.mk.inj heq).1.symm
            exact not_lt.mpr (le_of_lt (rightNeighbor_eq_some_iff.mp hR).2.1) (hsR_eq ▸ hsσ_lt_r)
        | some sL =>
          cases hR : rightNeighbor Sρ r with
          | none =>
            rw [mdhCoupledNonTriggerStep_of_right_none S Z hr hL hR,
              PMF.mem_support_map_iff] at hmem
            rcases hmem with ⟨_, _, heq⟩
            have hsL_eq : s_σ = sL := (Prod.mk.inj heq).1.symm
            have hlast := leftNeighbor_eq_last_of_right_none hP hr hR
            have heq_a : a = Fin.last m := (Sρ.orderEmbOfFin hP).injective
              (ha.trans (hsL_eq.trans (Option.some.inj (hL.symm.trans hlast))))
            exact not_lt.mpr (Fin.le_last b) (heq_a ▸ hab)
          | some sR =>
            by_cases hLI : InLeftIsland S Sρ Sι (S.loc r)
            · rw [mdhCoupledNonTriggerStep_of_leftIsland S Z hr hL hR hLI,
                PMF.mem_support_map_iff] at hmem
              rcases hmem with ⟨_, _, heq⟩
              have hsL_eq : s_σ = sL := (Prod.mk.inj heq).1.symm
              have hcntρ := countLt_eq_succ_of_leftNeighbor (S := S) hP (ha.symm ▸ hsL_eq ▸ hL)
              have hcntι := (inLeftIsland_iff S Sρ Sι (S.loc r)).mp hLI
              have hb_le := idx_le_countLt_of_harmonicStep hQ (hb.symm ▸ hsγ_supp)
              have hab' : a.1 < b.1 := hab
              omega
            · by_cases hRI : InRightIsland S Sρ Sι (S.loc r)
              · rw [mdhCoupledNonTriggerStep_of_rightIsland S Z hr hL hR hRI,
                  PMF.mem_support_map_iff] at hmem
                rcases hmem with ⟨_, _, heq⟩
                have hsR_eq : s_σ = sR := (Prod.mk.inj heq).1.symm
                exact not_lt.mpr (le_of_lt (rightNeighbor_eq_some_iff.mp hR).2.1)
                  (hsR_eq ▸ hsσ_lt_r)
              · have hS : InStationaryIsland S Sρ Sι (S.loc r) :=
                  inStationaryIsland_of_not_left_right S Sρ Sι hLI hRI
                rcases obs_well_defined_stationary S Sρ Sι hcard
                  ⟨sL, (leftNeighbor_eq_some_iff.mp hL).1, (leftNeighbor_eq_some_iff.mp hL).2.1⟩
                  ⟨sR, (rightNeighbor_eq_some_iff.mp hR).1, (rightNeighbor_eq_some_iff.mp hR).2.1⟩
                  hS with ⟨⟨u, huι, hur⟩, ⟨v, hvι, hrv⟩⟩
                cases hiL : leftNeighbor Sι r with
                | none => exact absurd (leftNeighbor_eq_none_iff.mp hiL u huι) (not_le.mpr hur)
                | some iL =>
                  cases hiR : rightNeighbor Sι r with
                  | none => exact absurd (rightNeighbor_eq_none_iff.mp hiR v hvι) (not_le.mpr hrv)
                  | some iR =>
                    rw [mdhCoupledNonTriggerStep_of_stationary S Z hr hL hR hLI hRI hiL hiR] at hmem
                    rcases mem_support_twoPointPMF hmem with heq | heq
                    · rcases Prod.mk.inj heq with ⟨hsL_eq, hiL_eq⟩
                      have hcntρ := countLt_eq_succ_of_leftNeighbor (S := S) hP
                        (ha.symm ▸ hsL_eq.symm ▸ hL)
                      have hcntι := countLt_eq_succ_of_leftNeighbor (S := S) hQ
                        (hb.symm ▸ hiL_eq.symm ▸ hiL)
                      have hstat := ((inStationaryIsland_iff S Sρ Sι (S.loc r)).mp hS).1
                      have hab' : a.1 < b.1 := hab
                      omega
                    · have hsR_eq : s_σ = sR := (Prod.mk.inj heq).1
                      exact not_lt.mpr (le_of_lt (rightNeighbor_eq_some_iff.mp hR).2.1)
                        (hsR_eq ▸ hsσ_lt_r)
    have h1 := hDPQ_le (le_of_lt hab)
    have hdist_rσ : S.dist r s_σ = S.loc s_σ - S.loc r := by
      simp only [ServerConfig.dist_eq_abs_sub]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (S.strictMono.monotone hr_le))]
    have htri : S.loc (Sρ.orderEmbOfFin hP b) - S.loc r ≤
        |S.loc (Sρ.orderEmbOfFin hP b) - S.loc s_γ| + S.dist r s_γ := by
      simp only [ServerConfig.dist_eq_abs_sub]
      have hle1 : S.loc (Sρ.orderEmbOfFin hP b) - S.loc r ≤
          |S.loc (Sρ.orderEmbOfFin hP b) - S.loc r| := le_abs_self _
      have hle2 := abs_sub_le (S.loc (Sρ.orderEmbOfFin hP b)) (S.loc s_γ) (S.loc r)
      rw [abs_sub_comm (S.loc s_γ) (S.loc r)] at hle2
      linarith
    linarith
  · -- Case 2: `a = b`
    have h1 := hDPQ_le le_rfl
    rw [ha, sub_self, zero_sub] at h1
    have htri : S.dist r s_σ ≤ S.dist r s_γ + |S.loc s_σ - S.loc s_γ| := by
      simp only [ServerConfig.dist_eq_abs_sub]
      have := abs_sub_le (S.loc r) (S.loc s_γ) (S.loc s_σ)
      rwa [abs_sub_comm (S.loc s_γ) (S.loc s_σ)] at this
    linarith
  · -- Case 3: `b < a`. Prove `s_σ ≤ r` (no rightward assignment possible).
    have hsσ_le : s_σ ≤ r := by
      by_contra hgt
      have hr_lt_sσ : r < s_σ := lt_of_not_ge hgt
      by_cases hr : r ∈ Sρ
      · rw [mdhCoupledNonTriggerStep_of_mem S Z hr, PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨_, _, heq⟩
        exact ne_of_lt hr_lt_sσ (Prod.mk.inj heq).1
      · cases hL : leftNeighbor Sρ r with
        | none =>
          cases hR : rightNeighbor Sρ r with
          | none =>
            exfalso; rcases hSρ with ⟨u, hu⟩
            exact hr ((le_antisymm (rightNeighbor_eq_none_iff.mp hR u hu)
              (leftNeighbor_eq_none_iff.mp hL u hu)) ▸ hu)
          | some sR =>
            rw [mdhCoupledNonTriggerStep_of_left_none S Z hr hL hR,
              PMF.mem_support_map_iff] at hmem
            rcases hmem with ⟨_, _, heq⟩
            have hsR_eq : s_σ = sR := (Prod.mk.inj heq).1.symm
            have hfirst := rightNeighbor_eq_first_of_left_none hP hr hL
            have heq_a : a = 0 := (Sρ.orderEmbOfFin hP).injective
              (ha.trans (hsR_eq.trans (Option.some.inj (hR.symm.trans hfirst))))
            exact not_lt.mpr (Fin.zero_le b) (heq_a ▸ hba)
        | some sL =>
          cases hR : rightNeighbor Sρ r with
          | none =>
            rw [mdhCoupledNonTriggerStep_of_right_none S Z hr hL hR,
              PMF.mem_support_map_iff] at hmem
            rcases hmem with ⟨_, _, heq⟩
            have hsL_eq : s_σ = sL := (Prod.mk.inj heq).1.symm
            exact not_lt.mpr (le_of_lt (leftNeighbor_eq_some_iff.mp hL).2.1) (hsL_eq ▸ hr_lt_sσ)
          | some sR =>
            by_cases hLI : InLeftIsland S Sρ Sι (S.loc r)
            · rw [mdhCoupledNonTriggerStep_of_leftIsland S Z hr hL hR hLI,
                PMF.mem_support_map_iff] at hmem
              rcases hmem with ⟨_, _, heq⟩
              have hsL_eq : s_σ = sL := (Prod.mk.inj heq).1.symm
              exact not_lt.mpr (le_of_lt (leftNeighbor_eq_some_iff.mp hL).2.1) (hsL_eq ▸ hr_lt_sσ)
            · by_cases hRI : InRightIsland S Sρ Sι (S.loc r)
              · rw [mdhCoupledNonTriggerStep_of_rightIsland S Z hr hL hR hRI,
                  PMF.mem_support_map_iff] at hmem
                rcases hmem with ⟨_, _, heq⟩
                have hsR_eq : s_σ = sR := (Prod.mk.inj heq).1.symm
                have hcntρ := countLt_eq_of_rightNeighbor (S := S) hP hr (ha.symm ▸ hsR_eq ▸ hR)
                have hcntι := (inRightIsland_iff S Sρ Sι (S.loc r)).mp hRI
                have hle_b := countLe_le_succ_idx_of_harmonicStep hQ (hb.symm ▸ hsγ_supp)
                have hba' : b.1 < a.1 := hba
                omega
              · have hS : InStationaryIsland S Sρ Sι (S.loc r) :=
                  inStationaryIsland_of_not_left_right S Sρ Sι hLI hRI
                have hr_not_ι : r ∉ Sι := fun hrι ↦
                  not_mem_imag_of_inStationaryIsland S Sρ Sι hS r hrι rfl
                rcases obs_well_defined_stationary S Sρ Sι hcard
                  ⟨sL, (leftNeighbor_eq_some_iff.mp hL).1, (leftNeighbor_eq_some_iff.mp hL).2.1⟩
                  ⟨sR, (rightNeighbor_eq_some_iff.mp hR).1, (rightNeighbor_eq_some_iff.mp hR).2.1⟩
                  hS with ⟨⟨u, huι, hur⟩, ⟨v, hvι, hrv⟩⟩
                cases hiL : leftNeighbor Sι r with
                | none => exact absurd (leftNeighbor_eq_none_iff.mp hiL u huι) (not_le.mpr hur)
                | some iL =>
                  cases hiR : rightNeighbor Sι r with
                  | none => exact absurd (rightNeighbor_eq_none_iff.mp hiR v hvι) (not_le.mpr hrv)
                  | some iR =>
                    rw [mdhCoupledNonTriggerStep_of_stationary S Z hr hL hR hLI hRI hiL hiR] at hmem
                    rcases mem_support_twoPointPMF hmem with heq | heq
                    · have hsL_eq : s_σ = sL := (Prod.mk.inj heq).1
                      exact not_lt.mpr (le_of_lt (leftNeighbor_eq_some_iff.mp hL).2.1)
                        (hsL_eq ▸ hr_lt_sσ)
                    · rcases Prod.mk.inj heq with ⟨hsR_eq, hiR_eq⟩
                      have hcntρ := countLt_eq_of_rightNeighbor (S := S) hP hr
                        (ha.symm ▸ hsR_eq.symm ▸ hR)
                      have hcntι := countLt_eq_of_rightNeighbor (S := S) hQ hr_not_ι
                        (hb.symm ▸ hiR_eq.symm ▸ hiR)
                      have hstat := ((inStationaryIsland_iff S Sρ Sι (S.loc r)).mp hS).1
                      have hba' : b.1 < a.1 := hba
                      omega
    have h1 := hDPQ_ge (le_of_lt hba)
    have hdist_rσ : S.dist r s_σ = S.loc r - S.loc s_σ := by
      simp only [ServerConfig.dist_eq_abs_sub]
      exact abs_of_nonneg (sub_nonneg.mpr (S.strictMono.monotone hsσ_le))
    have htri : S.loc r - S.loc (Sρ.orderEmbOfFin hP b) ≤
        |S.loc (Sρ.orderEmbOfFin hP b) - S.loc s_γ| + S.dist r s_γ := by
      simp only [ServerConfig.dist_eq_abs_sub]
      have hle1 : S.loc r - S.loc (Sρ.orderEmbOfFin hP b) ≤
          |S.loc r - S.loc (Sρ.orderEmbOfFin hP b)| := le_abs_self _
      have hle2 := abs_sub_le (S.loc r) (S.loc s_γ) (S.loc (Sρ.orderEmbOfFin hP b))
      rw [abs_sub_comm (S.loc s_γ) (S.loc (Sρ.orderEmbOfFin hP b))] at hle2
      linarith
    linarith

end ECInvariantStep

/-! ### Normalized Cost Functions (`lemma:NL_funcs`, `lemma:N_facts`) & `lemma:ei_crucial` -/

section TriggerStepCost

variable {n : ℕ}

/-- Linear transformation `L_h(x) = (x - a) / (b - a)` mapping `[a, b]` to `[0, 1]`
(`main.tex:634`). -/
@[expose] public noncomputable def normPos (a b x : ℝ) : ℝ :=
  (x - a) / (b - a)

/-- Normalized assignment cost `N(α, γ) = α (1 - γ) + (1 - α) γ` (`main.tex:634`). -/
@[expose] public def normCost (α γ : ℝ) : ℝ :=
  α * (1 - γ) + (1 - α) * γ

/-- Lemma `lemma:NL_funcs` (`main.tex:636-642`): expected cost of assigning `x ∈ [a, b]` to `a`
with probability `1 - p` and to `b` with probability `p` equals `(b - a) * N(L_h(x), p)`. -/
public theorem expected_cost_eq_normCost {a b x p : ℝ} (hab : a < b) :
    (1 - p) * (x - a) + p * (b - x) = (b - a) * normCost (normPos a b x) p := by
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  unfold normCost normPos
  field_simp [hne]
  ring

/-- Lemma `lemma:N_facts` (a) (`main.tex:650`): if `α ≤ β` and `γ ≤ 1/2`, then
`N(α, γ) ≤ N(β, γ)`. -/
public theorem normCost_mono_le {α β γ : ℝ} (hαβ : α ≤ β) (hγ : γ ≤ 1 / 2) :
    normCost α γ ≤ normCost β γ := by
  unfold normCost
  nlinarith

/-- Lemma `lemma:N_facts` (b) (`main.tex:651`): if `α ≥ β` and `γ ≥ 1/2`, then
`N(α, γ) ≤ N(β, γ)`. -/
public theorem normCost_mono_ge {α β γ : ℝ} (hβα : β ≤ α) (hγ : 1 / 2 ≤ γ) :
    normCost α γ ≤ normCost β γ := by
  unfold normCost
  nlinarith

/-- Lemma `lemma:N_facts` (c) (`main.tex:652`): if `0 ≤ β ≤ α ≤ 1/2` and `0 ≤ γ ≤ 1/2`, then
`N(α, γ) ≤ 2 * max α (N(β, γ))`. -/
public theorem normCost_le_two_max_left {α β γ : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) :
    normCost α γ ≤ 2 * max α (normCost β γ) := by
  unfold normCost
  rcases le_total γ α with hγα | hαγ
  · have hle : α * (1 - γ) + (1 - α) * γ ≤ 2 * α := by nlinarith
    exact le_trans hle (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  · have hle : α * (1 - γ) + (1 - α) * γ ≤ 2 * (β * (1 - γ) + (1 - β) * γ) := by nlinarith
    exact le_trans hle (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

/-- Lemma `lemma:N_facts` (d) (`main.tex:653`): if `1/2 ≤ α ≤ β ≤ 1` and `1/2 ≤ γ ≤ 1`, then
`N(α, γ) ≤ 2 * max (1 - α) (N(β, γ))`. -/
public theorem normCost_le_two_max_right {α β γ : ℝ} (hβ1 : β ≤ 1) (hαβ : α ≤ β)
    (hγ : 1 / 2 ≤ γ) (hγ1 : γ ≤ 1) :
    normCost α γ ≤ 2 * max (1 - α) (normCost β γ) := by
  have hsym : ∀ u v : ℝ, normCost u v = normCost (1 - u) (1 - v) := fun u v ↦ by
    unfold normCost; ring
  rw [hsym α γ, hsym β γ]
  exact normCost_le_two_max_left (by linarith) (by linarith) (by linarith) (by linarith)

/-- Expected single-step assignment distance of a PMF `μ` for a request arriving at `r`. -/
@[expose] public noncomputable def stepExpectedCost (S : ServerConfig n) (μ : PMF (Fin n))
    (r : Fin n) : ℝ :=
  ∑ s : Fin n, (μ s).toReal * S.dist r s

/-- Expansion of `stepExpectedCost` as the weighted sum of server distances. -/
public theorem stepExpectedCost_eq_sum (S : ServerConfig n) (μ : PMF (Fin n)) (r : Fin n) :
    stepExpectedCost S μ r = ∑ s : Fin n, (μ s).toReal * S.dist r s := rfl

/-- `stepExpectedCost` is always nonnegative. -/
public theorem stepExpectedCost_nonneg (S : ServerConfig n) (μ : PMF (Fin n)) (r : Fin n) :
    0 ≤ stepExpectedCost S μ r :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)

/-- `stepExpectedCost` of a deterministic assignment `PMF.pure s` is `S.dist r s`. -/
public theorem stepExpectedCost_pure (S : ServerConfig n) (s r : Fin n) :
    stepExpectedCost S (PMF.pure s) r = S.dist r s := by
  unfold stepExpectedCost
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hbs; simp [PMF.pure_apply, hbs]
  · intro hs; exact (hs (Finset.mem_univ s)).elim

/-- `stepExpectedCost` of `twoPointPMF sL sR p` for `p ∈ [0, 1]`. -/
public theorem stepExpectedCost_twoPoint (S : ServerConfig n) {sL sR r : Fin n} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stepExpectedCost S (twoPointPMF sL sR p) r = (1 - p) * S.dist r sL + p * S.dist r sR :=
  sum_twoPointPMF_mul sL sR hp0 hp1 (fun s ↦ S.dist r s)

/-- Distance from `r` to the nearest available server in `Sρ`. -/
public noncomputable def nearestAvailDist (S : ServerConfig n) (Sρ : Finset (Fin n))
    (hSρ : Sρ.Nonempty) (r : Fin n) : ℝ :=
  Sρ.inf' hSρ (fun s ↦ S.dist r s)

/-- `nearestAvailDist` is nonnegative. -/
public theorem nearestAvailDist_nonneg (S : ServerConfig n) {Sρ : Finset (Fin n)}
    (hSρ : Sρ.Nonempty) (r : Fin n) : 0 ≤ nearestAvailDist S Sρ hSρ r := by
  unfold nearestAvailDist
  rw [Finset.le_inf'_iff]
  exact fun s _ ↦ abs_nonneg _

/-- `nearestAvailDist ≤ S.dist r s` for any `s ∈ Sρ`. -/
public theorem nearestAvailDist_le (S : ServerConfig n) {Sρ : Finset (Fin n)}
    (hSρ : Sρ.Nonempty) {r s : Fin n} (hs : s ∈ Sρ) :
    nearestAvailDist S Sρ hSρ r ≤ S.dist r s :=
  Finset.inf'_le (fun u ↦ S.dist r u) hs

/-- For `r ∉ Sρ` with `leftNeighbor Sρ r = some sL` and `rightNeighbor Sρ r = some sR`,
`nearestAvailDist S Sρ hSρ r = min (S.dist r sL) (S.dist r sR)`. -/
public theorem nearestAvailDist_eq_min_neighbors (S : ServerConfig n) {Sρ : Finset (Fin n)}
    (hSρ : Sρ.Nonempty) {r sL sR : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = some sL) (hR : rightNeighbor Sρ r = some sR) :
    nearestAvailDist S Sρ hSρ r = min (S.dist r sL) (S.dist r sR) := by
  rcases leftNeighbor_eq_some_iff.mp hL with ⟨hsLρ, hLr, hLmax⟩
  rcases rightNeighbor_eq_some_iff.mp hR with ⟨hsRρ, hrR, hRmin⟩
  apply le_antisymm
  · exact le_min (nearestAvailDist_le S hSρ hsLρ) (nearestAvailDist_le S hSρ hsRρ)
  · unfold nearestAvailDist
    rw [Finset.le_inf'_iff]
    intro s hsρ
    rcases lt_trichotomy s r with hsr | rfl | hrs
    · have hsL : s ≤ sL := hLmax s hsρ hsr
      have hdist : S.dist r sL ≤ S.dist r s := by
        simp only [ServerConfig.dist_eq_abs_sub]
        rw [abs_of_nonneg (sub_nonneg.mpr (S.strictMono hLr).le),
          abs_of_nonneg (sub_nonneg.mpr (S.strictMono hsr).le)]
        linarith [S.strictMono.monotone hsL]
      exact le_trans (min_le_left _ _) hdist
    · exact (hr hsρ).elim
    · have hRs : sR ≤ s := hRmin s hsρ hrs
      have hdist : S.dist r sR ≤ S.dist r s := by
        simp only [ServerConfig.dist_eq_abs_sub]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (S.strictMono hrR).le),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (S.strictMono hrs).le)]
        linarith [S.strictMono.monotone hRs]
      exact le_trans (min_le_right _ _) hdist

/-- For `r ∈ [sL, sR]` with `sL < sR` adjacent in `Sρ`, `mdhAssignPMF` at any non-trigger point
`y ∈ (sL, sR)` (or at endpoints `sL, sR`) has expected cost
`(S.loc sR - S.loc sL) * normCost (normPos (S.loc sL) (S.loc sR) (S.loc y)) p_y`. -/
private theorem mdhAssignPMF_anchor_cost (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)}
    {sL sR : Fin n} (hadj : AdjacentAvail Sρ sL sR) {y : Fin n}
    (hLy : sL ≤ y) (hyR : y ≤ sR)
    (hy_nt : IsNonTriggerPoint S Z hist ht y ∨ y = sL ∨ y = sR) :
    stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι y) y =
      (S.loc sR - S.loc sL) *
        normCost (normPos (S.loc sL) (S.loc sR) (S.loc y))
          (mdhNonTriggerRightProb S Z Sρ Sι sL sR y) := by
  have hLR : S.loc sL < S.loc sR := S.strictMono hadj.2.2.1
  rcases eq_or_lt_of_le hLy with hy_eq | hLy_lt
  · rw [← hy_eq, mdhAssignPMF_of_mem S Z hist ht hadj.1, stepExpectedCost_pure,
      mdhNonTriggerRightProb_left]
    rw [ServerConfig.dist_eq_abs_sub]
    unfold normCost normPos
    simp
  rcases eq_or_lt_of_le hyR with hy_eq | hyR_lt
  · rw [hy_eq, mdhAssignPMF_of_mem S Z hist ht hadj.2.1, stepExpectedCost_pure,
      mdhNonTriggerRightProb_right S Z Sρ Sι hadj.2.2.1]
    have hne : S.loc sR - S.loc sL ≠ 0 := ne_of_gt (sub_pos.mpr hLR)
    rw [ServerConfig.dist_eq_abs_sub]
    unfold normCost normPos
    field_simp [hne]
    simp
  have hy_not : y ∉ Sρ := fun hyρ ↦ hadj.2.2.2 y hyρ ⟨hLy_lt, hyR_lt⟩
  have hnt : IsNonTriggerPoint S Z hist ht y := by
    rcases hy_nt with h | rfl | rfl
    · exact h
    · exact (lt_irrefl _ hLy_lt).elim
    · exact (lt_irrefl _ hyR_lt).elim
  have hLnb : leftNeighbor Sρ y = some sL := leftNeighbor_eq_some_iff.mpr
    ⟨hadj.1, hLy_lt, fun w hwρ hwy ↦ by
      by_contra hgt; exact hadj.2.2.2 w hwρ ⟨lt_of_not_ge hgt, lt_trans hwy hyR_lt⟩⟩
  have hRnb : rightNeighbor Sρ y = some sR := rightNeighbor_eq_some_iff.mpr
    ⟨hadj.2.1, hyR_lt, fun w hwρ hyw ↦ by
      by_contra hgt; exact hadj.2.2.2 w hwρ ⟨lt_trans hLy_lt hyw, lt_of_not_ge hgt⟩⟩
  have hassign : mdhAssignPMF S Z hist ht Sρ Sι y =
      twoPointPMF sL sR (mdhNonTriggerRightProb S Z Sρ Sι sL sR y) := by
    rw [mdhAssignPMF_of_neighbors S Z hist ht hy_not hLnb hRnb,
      mdhIntervalRightProb_of_nonTrigger S Z hist ht Sρ Sι hLy_lt hyR_lt hnt]
  have hp_mem := mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR y
  rw [hassign, stepExpectedCost_twoPoint S hp_mem.1 hp_mem.2]
  have hdL : S.dist y sL = S.loc y - S.loc sL := by
    simp only [ServerConfig.dist_eq_abs_sub]
    exact abs_of_nonneg (sub_nonneg.mpr (S.strictMono hLy_lt).le)
  have hdR : S.dist y sR = S.loc sR - S.loc y := by
    simp only [ServerConfig.dist_eq_abs_sub]
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (S.strictMono hyR_lt).le)
  rw [hdL, hdR]
  exact expected_cost_eq_normCost hLR

/-- Lemma `lemma:ei_crucial` (`main.tex:674-702`): for a triggering request `r` between adjacent
available servers `sL < sR` (Case 5), the expected single-step cost of MDH at `r` is at most
`2 * max (cost at y_ℓ) (max (cost at y_r) (greedy distance))`. -/
public theorem ei_crucial_case5 (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} (hSρ : Sρ.Nonempty)
    {r sL sR : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = some sL) (hR : rightNeighbor Sρ r = some sR)
    (htrig : IsTriggerPoint S Z hist ht r) :
    let hLr : sL < r := (leftNeighbor_eq_some_iff.mp hL).2.1
    let hrR : r < sR := (rightNeighbor_eq_some_iff.mp hR).2.1
    let yL := leftAnchor S Z hist ht sL r hLr
    let yR := rightAnchor S Z hist ht sR r hrR
    stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι r) r ≤
      2 * max (stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι yL) yL)
        (max (stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι yR) yR)
          (nearestAvailDist S Sρ hSρ r)) := by
  intro hLr hrR yL yR
  rcases leftNeighbor_eq_some_iff.mp hL with ⟨hsLρ, _, hLmax⟩
  rcases rightNeighbor_eq_some_iff.mp hR with ⟨hsRρ, _, hRmin⟩
  have hadj : AdjacentAvail Sρ sL sR := by
    refine ⟨hsLρ, hsRρ, lt_trans hLr hrR, fun w hwρ ⟨hLw, hwR⟩ ↦ ?_⟩
    rcases lt_trichotomy w r with hwr | rfl | hrw
    · exact not_lt.mpr (hLmax w hwρ hwr) hLw
    · exact hr hwρ
    · exact not_lt.mpr (hRmin w hwρ hrw) hwR
  have hLspec := leftAnchor_spec S Z hist ht hLr
  have hRspec := rightAnchor_spec S Z hist ht hrR
  have hLR : S.loc sL < S.loc sR := S.strictMono hadj.2.2.1
  have hlen : 0 < S.loc sR - S.loc sL := sub_pos.mpr hLR
  let α := normPos (S.loc sL) (S.loc sR) (S.loc r)
  let βL := normPos (S.loc sL) (S.loc sR) (S.loc yL)
  let βR := normPos (S.loc sL) (S.loc sR) (S.loc yR)
  let pL := mdhNonTriggerRightProb S Z Sρ Sι sL sR yL
  let pR := mdhNonTriggerRightProb S Z Sρ Sι sL sR yR
  have hpL_mem := mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR yL
  have hpR_mem := mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR yR
  have hβL0 : 0 ≤ βL := div_nonneg (sub_nonneg.mpr (S.strictMono.monotone hLspec.1)) (le_of_lt hlen)
  have hβLα : βL ≤ α :=
    div_le_div_of_nonneg_right (sub_le_sub_right (S.strictMono hLspec.2.1).le _) (le_of_lt hlen)
  have hαβR : α ≤ βR :=
    div_le_div_of_nonneg_right (sub_le_sub_right (S.strictMono hRspec.1).le _) (le_of_lt hlen)
  have hβR1 : βR ≤ 1 := by
    dsimp only [βR, normPos]
    rw [div_le_one hlen]
    exact sub_le_sub_right (S.strictMono.monotone hRspec.2.1) _
  have hcostL : stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι yL) yL =
      (S.loc sR - S.loc sL) * normCost βL pL :=
    mdhAssignPMF_anchor_cost S Z hist ht hadj hLspec.1
      (le_of_lt (lt_trans hLspec.2.1 hrR)) (hLspec.2.2.1.imp_right Or.inl)
  have hcostR : stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι yR) yR =
      (S.loc sR - S.loc sL) * normCost βR pR :=
    mdhAssignPMF_anchor_cost S Z hist ht hadj
      (le_of_lt (lt_trans hLr hRspec.1)) hRspec.2.1 (hRspec.2.2.1.imp_right Or.inr)
  have hgreedy : nearestAvailDist S Sρ hSρ r = (S.loc sR - S.loc sL) * min α (1 - α) := by
    rw [nearestAvailDist_eq_min_neighbors S hSρ hr hL hR]
    have hdL : S.dist r sL = (S.loc sR - S.loc sL) * α := by
      rw [ServerConfig.dist_eq_abs_sub]
      unfold α normPos
      rw [abs_of_nonneg (sub_nonneg.mpr (S.strictMono hLr).le)]
      field_simp [ne_of_gt hlen]
    have hdR : S.dist r sR = (S.loc sR - S.loc sL) * (1 - α) := by
      rw [ServerConfig.dist_eq_abs_sub]
      unfold α normPos
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (S.strictMono hrR).le)]
      field_simp [ne_of_gt hlen]
      ring
    rw [hdL, hdR, ← mul_min_of_nonneg _ _ (le_of_lt hlen)]
  have hnt_r : ¬ IsNonTriggerPoint S Z hist ht r :=
    (isNonTriggerPoint_iff_not_trigger S Z hist ht r).not.mpr (not_not.mpr htrig)
  have hr_assign : mdhAssignPMF S Z hist ht Sρ Sι r =
      twoPointPMF sL sR (mdhIntervalRightProb S Z hist ht Sρ Sι sL sR r) :=
    mdhAssignPMF_of_neighbors S Z hist ht hr hL hR
  have hp_mem := mdhIntervalRightProb_mem_Icc S Z hist ht Sρ Sι sL sR r
  have hcost_r : stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι r) r =
      (S.loc sR - S.loc sL) *
        normCost α (mdhIntervalRightProb S Z hist ht Sρ Sι sL sR r) := by
    rw [hr_assign, stepExpectedCost_twoPoint S hp_mem.1 hp_mem.2]
    have hdL : S.dist r sL = S.loc r - S.loc sL := by
      simp only [ServerConfig.dist_eq_abs_sub]
      exact abs_of_nonneg (sub_nonneg.mpr (S.strictMono hLr).le)
    have hdR : S.dist r sR = S.loc sR - S.loc r := by
      simp only [ServerConfig.dist_eq_abs_sub]
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (S.strictMono hrR).le)
    rw [hdL, hdR]
    exact expected_cost_eq_normCost hLR
  rw [hcost_r, hcostL, hcostR, hgreedy]
  rw [← mul_max_of_nonneg _ _ (le_of_lt hlen), ← mul_max_of_nonneg _ _ (le_of_lt hlen),
    ← mul_assoc, mul_comm 2 (S.loc sR - S.loc sL), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlen)
  have hprob_eq : mdhIntervalRightProb S Z hist ht Sρ Sι sL sR r =
      if pR < 1 / 2 then pR
      else if 1 / 2 < pL then pL
      else if S.loc r < (S.loc sL + S.loc sR) / 2 then pL
      else pR :=
    mdhIntervalRightProb_of_trigger S Z hist ht Sρ Sι hLr hrR hnt_r
  rw [hprob_eq]
  have hN_nn : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ normCost u v := by
    intro u v hu0 hu1 hv0 hv1; unfold normCost; nlinarith
  split_ifs with h1 h2 h3
  · -- Case 5(a): `pR < 1/2`
    have hle := normCost_mono_le hαβR (le_of_lt h1)
    have hnn := hN_nn βR pR (le_trans hβL0 (le_trans hβLα hαβR)) hβR1 hpR_mem.1 hpR_mem.2
    have hmax := le_trans (le_max_left (normCost βR pR) (min α (1 - α)))
      (le_max_right (normCost βL pL) _)
    linarith
  · -- Case 5(b): `1/2 < pL`
    have hle := normCost_mono_ge hβLα (le_of_lt h2)
    have hnn := hN_nn βL pL hβL0 (le_trans hβLα (le_trans hαβR hβR1)) hpL_mem.1 hpL_mem.2
    have hmax := le_max_left (normCost βL pL) (max (normCost βR pR) (min α (1 - α)))
    linarith
  · -- Case 5(c): `S.loc r < m`, `pL ≤ 1/2`
    have hα_half : α ≤ 1 / 2 := by
      dsimp only [α, normPos]
      rw [div_le_iff₀ hlen]
      linarith
    have hmin_eq : min α (1 - α) = α := min_eq_left (by linarith)
    have hle := normCost_le_two_max_left hβL0 hβLα hpL_mem.1 (not_lt.mp h2)
    have hmax : max α (normCost βL pL) ≤
        max (normCost βL pL) (max (normCost βR pR) (min α (1 - α))) := by
      rw [hmin_eq]
      exact max_le (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    linarith
  · -- Case 5(d): `m ≤ S.loc r`, `1/2 ≤ pR`
    have hα_half : 1 / 2 ≤ α := by
      dsimp only [α, normPos]
      rw [le_div_iff₀ hlen]
      linarith
    have hmin_eq : min α (1 - α) = 1 - α := min_eq_right (by linarith)
    have hle := normCost_le_two_max_right hβR1 hαβR (not_lt.mp h1) hpR_mem.2
    have hmax : max (1 - α) (normCost βR pR) ≤
        max (normCost βL pL) (max (normCost βR pR) (min α (1 - α))) := by
      rw [hmin_eq]
      exact max_le (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith

/-- Uniform trigger step bound covering all Cases 1, 2, 3, and 5 of `def:mdh` (`lemma:ei_crucial`,
`main.tex:674-702`): given any non-trigger servers `yL* < r < yR*` (where `yL*` is the global
rightmost non-trigger server `< r` if one exists, and `yR*` is the global leftmost non-trigger
server `> r` if one exists), the step cost at `r` is bounded by `2` times the max of the greedy
distance and the step costs at those deterministic non-trigger anchors. -/
public theorem ei_crucial_step (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} (hSρ : Sρ.Nonempty)
    {r : Fin n} (htrig : IsTriggerPoint S Z hist ht r) :
    stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι r) r ≤
      2 * (match hL : leftNeighbor Sρ r, hR : rightNeighbor Sρ r with
        | some sL, some sR =>
          if r ∈ Sρ then nearestAvailDist S Sρ hSρ r
          else
            let hLr : sL < r := (leftNeighbor_eq_some_iff.mp hL).2.1
            let hrR : r < sR := (rightNeighbor_eq_some_iff.mp hR).2.1
            max (stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι
                    (leftAnchor S Z hist ht sL r hLr))
                  (leftAnchor S Z hist ht sL r hLr))
              (max (stepExpectedCost S (mdhAssignPMF S Z hist ht Sρ Sι
                      (rightAnchor S Z hist ht sR r hrR))
                    (rightAnchor S Z hist ht sR r hrR))
                (nearestAvailDist S Sρ hSρ r))
        | _, _ => nearestAvailDist S Sρ hSρ r) := by
  by_cases hr : r ∈ Sρ
  · rw [mdhAssignPMF_of_mem S Z hist ht hr, stepExpectedCost_pure]
    have h0 : S.dist r r = 0 := S.dist_self r
    have hnn := nearestAvailDist_nonneg S hSρ r
    rw [h0]
    split
    · simp [hr]; linarith
    · linarith
  · split
    · rename_i sL sR hL hR
      simp only [hr, ↓reduceIte]
      exact ei_crucial_case5 S Z hist ht hSρ hr hL hR htrig
    · rename_i hne
      cases hL : leftNeighbor Sρ r with
      | none =>
        cases hR : rightNeighbor Sρ r with
        | none =>
          exfalso; rcases hSρ with ⟨u, hu⟩
          exact hr ((le_antisymm (rightNeighbor_eq_none_iff.mp hR u hu)
            (leftNeighbor_eq_none_iff.mp hL u hu)) ▸ hu)
        | some sR =>
          rw [mdhAssignPMF_of_left_none S Z hist ht hr hL hR, stepExpectedCost_pure]
          rcases rightNeighbor_eq_some_iff.mp hR with ⟨hsRρ, hrR, hRmin⟩
          have hEq : nearestAvailDist S Sρ hSρ r = S.dist r sR := by
            apply le_antisymm (nearestAvailDist_le S hSρ hsRρ)
            unfold nearestAvailDist
            rw [Finset.le_inf'_iff]
            intro s hsρ
            have hrs : r < s := lt_of_le_of_ne (leftNeighbor_eq_none_iff.mp hL s hsρ)
              (fun heq ↦ hr (heq ▸ hsρ))
            have hRs : sR ≤ s := hRmin s hsρ hrs
            simp only [ServerConfig.dist_eq_abs_sub]
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (S.strictMono hrR).le),
              abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (S.strictMono hrs).le)]
            linarith [S.strictMono.monotone hRs]
          rw [hEq]; linarith [S.dist_nonneg r sR]
      | some sL =>
        cases hR : rightNeighbor Sρ r with
        | none =>
          rw [mdhAssignPMF_of_right_none S Z hist ht hr hL hR, stepExpectedCost_pure]
          rcases leftNeighbor_eq_some_iff.mp hL with ⟨hsLρ, hLr, hLmax⟩
          have hEq : nearestAvailDist S Sρ hSρ r = S.dist r sL := by
            apply le_antisymm (nearestAvailDist_le S hSρ hsLρ)
            unfold nearestAvailDist
            rw [Finset.le_inf'_iff]
            intro s hsρ
            have hsr : s < r := lt_of_le_of_ne (rightNeighbor_eq_none_iff.mp hR s hsρ)
              (fun heq ↦ hr (heq.symm ▸ hsρ))
            have hsL : s ≤ sL := hLmax s hsρ hsr
            simp only [ServerConfig.dist_eq_abs_sub]
            rw [abs_of_nonneg (sub_nonneg.mpr (S.strictMono hLr).le),
              abs_of_nonneg (sub_nonneg.mpr (S.strictMono hsr).le)]
            linarith [S.strictMono.monotone hsL]
          rw [hEq]; linarith [S.dist_nonneg r sL]
        | some sR =>
          exact (hne sL sR hL hR).elim

/-- Concrete `n = 10` counterexample showing that if `def:mdh` Case 5(e)–(f) (`main.tex:391-392`)
is read literally using the pseudo-distance ratio `R_pd(s_{ρ(h)}, y_r, s_{ρ(h+1)})` rather than
the MDH right-assignment probability at `y_r`, then `lemma:ei_crucial` (`main.tex:674-702`) fails.

Specifically, on the unit-separated 10-server instance
`(-9650, 0, 1, 90, 92, 95, 100, 101, 102, 103)` with `Z = 10000`, available servers
`Sρ = {s_1, s_6} = {0, 100}`, and imaginary servers `Sι = {s_1, s_3} = {0, 90}`:
* `y_r = s_3 = 90` lies in a Right Island (`countLt S Sρ 90 = 1 < 2 = countLe S Sι 90`), so MDH
  assigns a request at `y_r` to `s_6 = 100` with probability `1` (cost `10`), while the greedy
  distance from `r = s_2 = 1` is `1` and the cost at `y_ℓ = s_1 = 0` is `0`, giving RHS
  `2 * max(0, 10, 1) = 20`.
* However, `Z / n^2 = 100`, so `pd(s_1, s_3) = 200` and `pd(s_3, s_6) = 300`, yielding literal
  ratio `R_pd(s_1, s_3, s_6) = 2/5 < 1/2`. Using `p = 2/5` at `r = s_2 = 1` gives expected cost
  `(3/5) * 1 + (2/5) * 99 = 201/5 = 40.2 > 20`. -/
public theorem literal_pseudoDist_case5_counterexample :
    ∃ (S : ServerConfig 10) (Sρ Sι : Finset (Fin 10)) (hSρ : Sρ.Nonempty)
      (sL r yR sR : Fin 10),
      S.UnitSeparated ∧ Sρ.card = Sι.card ∧
      sL < r ∧ r < yR ∧ yR < sR ∧
      leftNeighbor Sρ r = some sL ∧ rightNeighbor Sρ r = some sR ∧
      InRightIsland S Sρ Sι (S.loc yR) ∧
      let Z : ℝ := 10000
      let pLiteral := harmonicRightProb (pseudoDist S Z sL yR) (pseudoDist S Z yR sR)
      pLiteral < 1 / 2 ∧
      2 * max (S.dist sL sL) (max (S.dist yR sR) (nearestAvailDist S Sρ hSρ r)) <
        stepExpectedCost S (twoPointPMF sL sR pLiteral) r := by
  let coords : Fin 10 → ℝ := ![(-9650), 0, 1, 90, 92, 95, 100, 101, 102, 103]
  have hmono : StrictMono coords := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [coords] <;> norm_num
  let S : ServerConfig 10 := ⟨coords, hmono⟩
  have hsep : S.UnitSeparated := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [S, coords] <;> norm_num
  let sL : Fin 10 := 1
  let r : Fin 10 := 2
  let yR : Fin 10 := 3
  let sR : Fin 10 := 6
  let Sρ : Finset (Fin 10) := {sL, sR}
  let Sι : Finset (Fin 10) := {sL, yR}
  have hSρ : Sρ.Nonempty := ⟨sL, by simp [Sρ]⟩
  have hcard : Sρ.card = Sι.card := by decide
  have hL : leftNeighbor Sρ r = some sL := by
    refine leftNeighbor_eq_some_iff.mpr ⟨by simp [Sρ], by decide, fun x hx hxr ↦ ?_⟩
    simp only [Sρ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact absurd hxr (by decide)
  have hR : rightNeighbor Sρ r = some sR := by
    refine rightNeighbor_eq_some_iff.mpr ⟨by simp [Sρ], by decide, fun x hx hrx ↦ ?_⟩
    simp only [Sρ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact absurd hrx (by decide)
    · exact le_rfl
  have hRI : InRightIsland S Sρ Sι (S.loc yR) := by
    rw [inRightIsland_iff]
    have hpair_ord : ∀ (a b : Fin 10) (hab : a < b) (h2 : ({a, b} : Finset (Fin 10)).card = 2),
        ({a, b} : Finset (Fin 10)).orderEmbOfFin h2 0 = a ∧
        ({a, b} : Finset (Fin 10)).orderEmbOfFin h2 1 = b := by
      intro a b hab h2
      have h0m := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 10)) h2 0
      have h1m := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 10)) h2 1
      have hlt := (({a, b} : Finset (Fin 10)).orderEmbOfFin h2).strictMono
        (by decide : (0 : Fin 2) < 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
      rcases h0m with h0 | h0 <;> rcases h1m with h1 | h1
      · rw [h0, h1] at hlt; exact (lt_irrefl _ hlt).elim
      · exact ⟨h0, h1⟩
      · rw [h0, h1] at hlt; exact (not_lt.mpr (le_of_lt hab) hlt).elim
      · rw [h0, h1] at hlt; exact (lt_irrefl _ hlt).elim
    have h1 : countLt S Sρ (S.loc yR) = 1 := by
      have hcard_ρ : Sρ.card = 2 := by decide
      rcases hpair_ord sL sR (by decide) hcard_ρ with ⟨h0, h1⟩
      have hlt0 : (0 : Fin 2).1 < countLt S Sρ (S.loc yR) := by
        rw [countLt_le_iff hcard_ρ, h0]; simp [S, coords, sL, yR]
      have hnot1 : ¬ (1 : Fin 2).1 < countLt S Sρ (S.loc yR) := by
        rw [countLt_le_iff hcard_ρ, h1]; simp [S, coords, sR, yR]; norm_num
      change 0 < countLt S Sρ (S.loc yR) at hlt0
      change ¬ 1 < countLt S Sρ (S.loc yR) at hnot1
      omega
    have h2 : countLe S Sι (S.loc yR) = 2 := by
      have hcard_ι : Sι.card = 2 := by decide
      rcases hpair_ord sL yR (by decide) hcard_ι with ⟨_, h1⟩
      have hle := countLe_le_card S Sι (S.loc yR)
      have hgt : (1 : Fin 2).1 < countLe S Sι (S.loc yR) := by
        rw [countLe_le_iff hcard_ι, h1]
      change 1 < countLe S Sι (S.loc yR) at hgt
      omega
    omega
  refine ⟨S, Sρ, Sι, hSρ, sL, r, yR, sR, hsep, hcard, by decide, by decide, by decide, hL, hR, hRI,
    ?_⟩
  dsimp only
  have hadj_100 : ∀ h ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
      adjPseudoDist S 10000 h = ENNReal.ofReal 100 := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl <;>
    · rw [adjPseudoDist_eq_of_lt S 10000 (by decide) (by norm_num [S, coords])]
      norm_num [S, coords]
  have hpd_L : pseudoDist S 10000 sL yR = ENNReal.ofReal 200 := by
    rw [pseudoDist_of_le S 10000 (by decide : sL ≤ yR)]
    have hIco : Finset.Ico sL.1 yR.1 = {1, 2} := by decide
    rw [hIco, Finset.sum_pair (by decide),
      hadj_100 1 (by decide), hadj_100 2 (by decide),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hpd_R : pseudoDist S 10000 yR sR = ENNReal.ofReal 300 := by
    rw [pseudoDist_of_le S 10000 (by decide : yR ≤ sR)]
    have hIco : Finset.Ico yR.1 sR.1 = {3, 4, 5} := by decide
    rw [hIco, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hadj_100 3 (by decide), hadj_100 4 (by decide), hadj_100 5 (by decide),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hp_eq : harmonicRightProb (pseudoDist S 10000 sL yR) (pseudoDist S 10000 yR sR) = 2 / 5 := by
    rw [hpd_L, hpd_R,
      harmonicRightProb_eq_div (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hp_eq]
  refine ⟨by norm_num, ?_⟩
  rw [stepExpectedCost_twoPoint S (by norm_num) (by norm_num),
    nearestAvailDist_eq_min_neighbors S hSρ (by decide : r ∉ Sρ) hL hR]
  have hd_ss : S.dist sL sL = 0 := S.dist_self sL
  have hd_yR : S.dist yR sR = 10 := by
    rw [ServerConfig.dist_eq_abs_sub]; norm_num [S, coords, yR, sR]
  have hd_rL : S.dist r sL = 1 := by
    rw [ServerConfig.dist_eq_abs_sub]; norm_num [S, coords, r, sL]
  have hd_rR : S.dist r sR = 99 := by
    rw [ServerConfig.dist_eq_abs_sub]; norm_num [S, coords, r, sR]
  rw [hd_ss, hd_yR, hd_rL, hd_rR]
  norm_num

end TriggerStepCost

end Papers.arxiv_2310_12394
