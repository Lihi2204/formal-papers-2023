module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.MatchingCleanup
public import Papers.arxiv_2302_13330.PerfectMatchingStrategy

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Adaptive Perfect Matching Fiber Bijection, Chernoff Tail, and ODE `(8)` Domain

Fiber bijection and independent uniform law on surviving green targets, Chernoff target-load tail
bounds, one-step `(pmX, pmR)` formulas, and ODE `(8)` vector field, open bounded domain, and
Lipschitz bounds under standard Lean axioms for *Power of $k$ Choices in the Semi-Random Graph
Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `pmFiberEquiv`, `pmFiber_integral_eq_sum`: bijection between each deferred-decision equivalence
  class and `G → U`, and exact fiber-average reduction.
* `pm_badTargets_card_le`, `pm_snoc_step_formula`, `pmR_step_abs_le_of_hitCount_le`: Chernoff
  target-load tail bound and one-step state transition formulas.
* `pmODEField`, `pmODEDomain`, `pmODEBound`, `pmODELipConst`, `pmODEField_abs_le`,
  `pmODEField_lipschitzOn`: ODE `(8)` vector field, open bounded domain, and Lipschitz bounds.

## Source correspondence

Source file: `main.tex`:
* Section 4.1 (`\label{sec:pm_upperbound}`, lines 451--495).

## Formalization Notes

* See `Papers.arxiv_2302_13330.Properties` regarding even-order parity for
  `perfectMatchingProp`.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 1: Fiber Bijection, Conditional Uniform Law, and Chernoff Boundedness -/

section FiberAndChernoff

/-- Append a single edge choice `uv` to a `t`-round edge history `hist`. -/
abbrev pmSnoc {n t : ℕ} (hist : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    Fin (t + 1) → Fin n × Fin n := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv

/-- Number of green vertices in `G` whose target under `f : G → U` equals `v`. -/
abbrev pmHits {n : ℕ} {G U : Finset (Fin n)} (f : G → U) (v : Fin n) : ℕ :=
  (G.attach.filter fun g ↦ (f g).1 = v).card

theorem pmHits_def {n : ℕ} {G U : Finset (Fin n)} (f : G → U) (v : Fin n) :
    pmHits f v = (G.attach.filter fun g ↦ (f g).1 = v).card := (rfl)

/-- Active green vertex finset at the end of edge history `hist`. -/
abbrev pmG {n t : ℕ} (hist : Fin t → Fin n × Fin n) := pmGreenFinset (pmStateOfHist hist)

/-- Unsaturated vertex finset at the end of edge history `hist`. -/
abbrev pmU {n t : ℕ} (hist : Fin t → Fin n × Fin n) := pmUnsatFinset (pmStateOfHist hist)

private lemma pmGreenRound_mem_greenFinset {n t : ℕ} {hist : Fin t → Fin n × Fin n}
    {g : Fin n} {r : ℕ} (hr : (pmStateOfHist hist).greenRound g = some r) : g ∈ pmG hist := by
  rw [mem_pmGreenFinset, ((PMStateInv_def hist _).mp (pmStateOfHist_invariant hist)).2.2.2.1 g]
  simp [hr]

private lemma greenRound_lt_of_eq_some' {n t : ℕ} {hist : Fin t → Fin n × Fin n} {g : Fin n}
    {r : ℕ} (hr : (pmStateOfHist hist).greenRound g = some r) : r < t :=
  ((PMStateInv_def hist _).mp (pmStateOfHist_invariant hist)).2.2.2.2 g r hr |>.choose

private lemma greenRound_pmStep_eq_some {n t : ℕ} {st : PMState n} {uv : Fin n × Fin n}
    {g : Fin n} {r : ℕ} (h : (pmStep st t uv).greenRound g = some r) :
    st.greenRound g = some r ∨
      (g = uv.1 ∧ r = t ∧ pmIsUncol st uv.1 = true ∧ pmIsUnsat st uv.2 = true) := by
  rw [pmStep_def] at h; split_ifs at h with h1 h2 h3 h4 h5 <;> try dsimp only at h
  · rw [(pmEraseTargets_apply _ _ _ _ _ _).2] at h; split_ifs at h; exact .inl h
  · exact .inl h
  · cases hm : pmMate st.pairs uv.1 <;> rw [hm] at h <;> dsimp only at h
    · exact .inl h
    · cases htx : st.greenTarget _ <;> rw [htx] at h <;> dsimp only at h
      · exact .inl h
      · split_ifs at h <;> dsimp only at h
        · rw [(pmEraseTargets_apply _ _ _ _ _ _).2] at h; split_ifs at h; exact .inl h
        · split_ifs at h; exact .inl h
  · split_ifs at h with hgu; · cases h; exact .inr ⟨hgu, rfl, h4, h5⟩
    · exact .inl h
  · exact .inl h
  · exact .inl h

private lemma greenRound_castLE_eq_some' {n t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {hist : Fin t₂ → Fin n × Fin n} {g : Fin n} {r : ℕ} (hr_lt : r < t₁)
    (hr : (pmStateOfHist hist).greenRound g = some r) :
    (pmStateOfHist (hist ∘ Fin.castLE hle)).greenRound g = some r := by
  induction t₂, hle using Nat.le_induction with
  | base => simpa using hr
  | succ m hm ih =>
    have hsn : hist = pmSnoc (hist ∘ Fin.castSucc) (hist (Fin.last m)) :=
      funext (Fin.lastCases (by simp) fun _ ↦ by simp)
    rw [hsn, pmStateOfHist_snoc] at hr
    rcases greenRound_pmStep_eq_some hr with hprev | ⟨_, rfl, _⟩
    exacts [ih hprev, absurd (lt_of_lt_of_le hr_lt hm) (lt_irrefl _)]

private lemma surviving_case_c_at_round {n t : ℕ} (hist : Fin t → Fin n × Fin n) (s : Fin t)
    (hs : (pmStateOfHist hist).greenRound (hist s).1 = some s.1) :
    let st_s := pmStateOfHist (hist ∘ Fin.castLE s.2.le)
    pmIsUncol st_s (hist s).1 = true ∧ pmIsUnsat st_s (hist s).2 = true := by
  have hgr := greenRound_castLE_eq_some' (Nat.succ_le_of_lt s.2) (Nat.lt_succ_self s.1) hs
  rw [show hist ∘ Fin.castLE (Nat.succ_le_of_lt s.2) =
      pmSnoc (hist ∘ Fin.castLE s.2.le) (hist s) from
    funext (Fin.lastCases (by simp [Fin.castLE]) fun _ ↦ by simp [Fin.castLE]),
    pmStateOfHist_snoc] at hgr
  rcases greenRound_pmStep_eq_some hgr with h0 | ⟨_, _, hc1, hc2⟩
  exacts [absurd (greenRound_lt_of_eq_some' h0) (lt_irrefl _), ⟨hc1, hc2⟩]

private lemma pmState_pred_congr {n : ℕ} {st₁ st₂ : PMState n}
    (hp : st₁.pairs = st₂.pairs) (hgr : st₁.greenRound = st₂.greenRound)
    (hiff₁ : ∀ g, (st₁.greenTarget g).isSome ↔ (st₁.greenRound g).isSome)
    (hiff₂ : ∀ g, (st₂.greenTarget g).isSome ↔ (st₂.greenRound g).isSome) :
    (∀ v, pmIsUnsat st₁ v = pmIsUnsat st₂ v) ∧ (∀ v, pmIsGreen st₁ v = pmIsGreen st₂ v) ∧
    (∀ v, pmIsRed st₁ v = pmIsRed st₂ v) ∧ (∀ v, pmIsUncol st₁ v = pmIsUncol st₂ v) := by
  have hU : ∀ v, pmIsUnsat st₁ v = pmIsUnsat st₂ v := fun v ↦ by simp [pmIsUnsat_def, hp]
  have hG : ∀ v, pmIsGreen st₁ v = pmIsGreen st₂ v := fun v ↦ by
    rw [pmIsGreen_def, pmIsGreen_def, Bool.eq_iff_iff, hiff₁ v, hiff₂ v, hgr]
  have hR : ∀ v, pmIsRed st₁ v = pmIsRed st₂ v := fun v ↦ by
    rw [pmIsRed_def, pmIsRed_def, hp]; cases pmMate st₂.pairs v <;> simp [hG]
  exact ⟨hU, hG, hR, fun v ↦ by simp [pmIsUncol_def, hU, hR, hG]⟩

private noncomputable def pmRecon {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) : Fin t → Fin n × Fin n := fun s ↦
  if hs : (pmStateOfHist hist).greenRound (hist s).1 = some s.1 then
    ((hist s).1, (f ⟨(hist s).1, pmGreenRound_mem_greenFinset hs⟩).1)
  else hist s

private def pmReconInv {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) (st_r st'_r : PMState n) : Prop :=
  st'_r.greenRound = st_r.greenRound ∧
  (∀ (g : Fin n) (s : Fin t), st_r.greenRound g = some s.1 →
    (pmStateOfHist hist).greenRound g = some s.1 → g = (hist s).1 ∧
      ∃ (hg : g ∈ pmG hist), st'_r.greenTarget g = some (f ⟨g, hg⟩).1) ∧
  (∀ g : Fin n, (∀ s : ℕ, st_r.greenRound g = some s → (pmStateOfHist hist).greenRound g ≠ some s) →
    st'_r.greenTarget g = st_r.greenTarget g)

private lemma pmRecon_point_update {n t : ℕ} {hist : Fin t → Fin n × Fin n}
    {f : pmG hist → pmU hist} {st_r st'_r : PMState n} (hinv : pmReconInv hist f st_r st'_r)
    (p₁ p₂ : List (Fin n × Fin n)) (g₀ : Fin n) (y? : Option (Fin n)) (r? : Option ℕ)
    (hns₀ : ∀ s : ℕ, r? = some s → (pmStateOfHist hist).greenRound g₀ ≠ some s) :
    pmReconInv hist f
      ⟨p₁, fun g ↦ if g = g₀ then y? else st_r.greenTarget g,
           fun g ↦ if g = g₀ then r? else st_r.greenRound g⟩
      ⟨p₂, fun g ↦ if g = g₀ then y? else st'_r.greenTarget g,
           fun g ↦ if g = g₀ then r? else st'_r.greenRound g⟩ := by
  refine ⟨funext fun g ↦ by dsimp only; split_ifs <;> simp [hinv.1], fun g s h1 h2 ↦ ?_,
    fun g hns ↦ ?_⟩ <;> dsimp only at * <;> by_cases hg : g = g₀
  · subst hg; simp only [↓reduceIte] at h1; exact absurd h2 (hns₀ s.1 h1)
  · simp only [hg, ↓reduceIte] at h1 ⊢; exact hinv.2.1 g s h1 h2
  · subst hg; simp only [↓reduceIte]
  · simp only [hg, ↓reduceIte] at hns ⊢; exact hinv.2.2 g hns

private lemma pmRecon_erase_step {n t : ℕ} {hist : Fin t → Fin n × Fin n}
    {f : pmG hist → pmU hist} {st_r st'_r : PMState n} (hinv : pmReconInv hist f st_r st'_r)
    (hiff : ∀ g, (st_r.greenTarget g).isSome ↔ (st_r.greenRound g).isSome)
    (hiff' : ∀ g, (st'_r.greenTarget g).isSome ↔ (st'_r.greenRound g).isSome)
    (ht_lt : ∀ g s, st_r.greenRound g = some s → s < t)
    (hy_u : ∀ g s y, st_r.greenRound g = some s → (pmStateOfHist hist).greenRound g = some s →
      st_r.greenTarget g = some y → y ∈ pmU hist)
    (p₁ p₂ : List (Fin n × Fin n)) (a b : Fin n) (x? : Option (Fin n))
    (hna : a ∉ pmU hist) (hnb : b ∉ pmU hist)
    (hx_ne : ∀ g s, st_r.greenRound g = some s →
      (pmStateOfHist hist).greenRound g = some s → x? ≠ some g) :
    let E := pmEraseTargets st_r.greenTarget st_r.greenRound a b x?
    let E' := pmEraseTargets st'_r.greenTarget st'_r.greenRound a b x?
    pmReconInv hist f ⟨p₁, E.1, E.2⟩ ⟨p₂, E'.1, E'.2⟩ := by
  let st₀ := pmStateOfHist hist; let E := pmEraseTargets st_r.greenTarget st_r.greenRound a b x?
  let E' := pmEraseTargets st'_r.greenTarget st'_r.greenRound a b x?
  have hE := pmEraseTargets_apply st_r.greenTarget st_r.greenRound a b x?
  have hE' := pmEraseTargets_apply st'_r.greenTarget st'_r.greenRound a b x?
  have hne : ∀ w ∈ pmU hist, ¬ (w = a ∨ w = b) := fun w hw h ↦
    h.elim (fun ha ↦ hna (ha ▸ hw)) (fun hb ↦ hnb (hb ▸ hw))
  have hstep1 : ∀ g s, st_r.greenRound g = some s → st₀.greenRound g = some s →
      E'.1 g = st'_r.greenTarget g ∧ E.1 g = st_r.greenTarget g := fun g s h1 h2 ↦ by
    obtain ⟨_, hg_mem, hgt'_eq⟩ := hinv.2.1 g ⟨s, ht_lt g s h1⟩ h1 h2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hiff g).mpr (by simp [h1]))
    dsimp [E', E]; rw [(hE' g).1, (hE g).1,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hx_ne g s h1 h2)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hx_ne g s h1 h2)), hgt'_eq, hy]
    exact ⟨ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (f ⟨g, hg_mem⟩).2)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (hy_u g s y h1 h2 hy)))⟩
  refine ⟨funext fun g ↦ ?_, fun g s h1 h2 ↦ ?_, fun g hns ↦ ?_⟩ <;> dsimp only at *
  · by_cases hsurv : ∃ s, st_r.greenRound g = some s ∧ st₀.greenRound g = some s
    · obtain ⟨s, hs1, hs2⟩ := hsurv; obtain ⟨e1, e2⟩ := hstep1 g s hs1 hs2
      rw [(hE' g).2, (hE g).2, e1, e2, hinv.1, hs1, (hiff' g).mpr (by rw [hinv.1, hs1]; rfl),
        (hiff g).mpr (by rw [hs1]; rfl)]
    · rw [(hE' g).2, (hE g).2, (hE' g).1, (hE g).1,
        hinv.2.2 g fun s hs1 hs2 ↦ hsurv ⟨s, hs1, hs2⟩, hinv.1]
  · rw [(hE g).2] at h1; split_ifs at h1
    obtain ⟨hg_eq, hg_mem, hgt'_eq⟩ := hinv.2.1 g s h1 h2
    exact ⟨hg_eq, hg_mem, (hstep1 g s.1 h1 h2).1.trans hgt'_eq⟩
  · by_cases hsurv : ∃ s, st_r.greenRound g = some s ∧ st₀.greenRound g = some s
    · obtain ⟨s, hs1, hs2⟩ := hsurv
      have his : (E.1 g).isSome = true := (hstep1 g s hs1 hs2).2 ▸ (hiff g).mpr (by rw [hs1]; rfl)
      exact absurd hs2 (hns s (by rw [(hE g).2, his]; exact hs1))
    · rw [(hE' g).1, (hE g).1, hinv.2.2 g fun s hs1 hs2 ↦ hsurv ⟨s, hs1, hs2⟩]

private lemma pmRecon_step_non_surv {n t : ℕ} {hist : Fin t → Fin n × Fin n}
    {f : pmG hist → pmU hist} {st st' : PMState n} (r : ℕ) (u v : Fin n)
    (hp_prev : st'.pairs = st.pairs) (hinv_rec : pmReconInv hist f st st')
    (hiff : ∀ g, (st.greenTarget g).isSome ↔ (st.greenRound g).isSome)
    (hiff' : ∀ g, (st'.greenTarget g).isSome ↔ (st'.greenRound g).isSome)
    (ht_lt : ∀ g s, st.greenRound g = some s → s < t)
    (hy_u : ∀ g s y, st.greenRound g = some s → (pmStateOfHist hist).greenRound g = some s →
      st.greenTarget g = some y → y ∈ pmU hist)
    (hnot_u : ∀ w ∈ pairVertices (pmStep st r (u, v)).pairs, w ∉ pmU hist)
    (hsr : (pmStateOfHist hist).greenRound u ≠ some r)
    (hstep_x : ∀ x s_x, st.greenRound x = some s_x →
      (pmStep st r (u, v)).greenRound x = none → (pmStateOfHist hist).greenRound x ≠ some s_x) :
    (pmStep st' r (u, v)).pairs = (pmStep st r (u, v)).pairs ∧
      pmReconInv hist f (pmStep st r (u, v)) (pmStep st' r (u, v)) := by
  obtain ⟨hU_eq, _, hR_eq, hC_eq⟩ := pmState_pred_congr hp_prev hinv_rec.1 hiff' hiff
  rw [pmStep_def, pmStep_def, hU_eq u, hU_eq v, hR_eq u, hC_eq u]
  by_cases hu_u : pmIsUnsat st u = true
  · simp only [hu_u, ↓reduceIte]
    by_cases hv_u : (pmIsUnsat st v && decide (v ≠ u)) = true
    · have hsp : (pmStep st r (u, v)).pairs = st.pairs ++ [(u, v)] := by
        rw [pmStep_def]; simp only [hu_u, hv_u, ↓reduceIte]
      simp only [hv_u, ↓reduceIte]
      exact ⟨by simp [hp_prev], pmRecon_erase_step hinv_rec hiff hiff' ht_lt hy_u _ _ u v none
        (hnot_u u (by rw [hsp, pairVertices_def]; simp))
        (hnot_u v (by rw [hsp, pairVertices_def]; simp)) (fun _ _ _ _ h ↦ by cases h)⟩
    · simp only [hv_u, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp_prev, hinv_rec⟩
  · simp only [hu_u, Bool.false_eq_true, ↓reduceIte]
    by_cases hu_r : pmIsRed st u = true
    · simp only [hu_r, hp_prev, ↓reduceIte]
      cases hm : pmMate st.pairs u with
      | none => rw [pmIsRed_def, hm] at hu_r; cases hu_r
      | some x =>
        dsimp only
        have hgx : (st.greenTarget x).isSome = true := by
          simpa [pmIsRed_def, hm, pmIsGreen_def] using hu_r
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hgx
        obtain ⟨s_x, hs_x⟩ := Option.isSome_iff_exists.mp ((hiff x).mp hgx)
        have hnone_x : (pmStep st r (u, v)).greenRound x = none := by
          rw [pmStep_def]; simp only [hu_u, hu_r, hm, hy, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [pmEraseTargets_apply]
        have hx_ns := hstep_x x s_x hs_x hnone_x
        have hy' : st'.greenTarget x = some y := (hinv_rec.2.2 x fun s' hs' hfin' ↦ by
          rw [hs_x] at hs'; cases hs'; exact hx_ns hfin').trans hy
        rw [hy, hy']; dsimp only
        by_cases hv_aug : (pmIsUnsat st v && decide (v ≠ y)) = true
        · have hsp : (pmStep st r (u, v)).pairs =
              (st.pairs.filter fun p ↦ !decide (p.1 = x ∨ p.2 = x)) ++ [(y, x), (u, v)] := by
            rw [pmStep_def]; simp only [hu_u, hu_r, hm, hy, hv_aug, Bool.false_eq_true, ↓reduceIte]
          simp only [hv_aug, ↓reduceIte]
          exact ⟨trivial, pmRecon_erase_step hinv_rec hiff hiff' ht_lt hy_u _ _ y v (some x)
            (hnot_u y (by rw [hsp, pairVertices_def]; simp))
            (hnot_u v (by rw [hsp, pairVertices_def]; simp))
            (fun g s h1 h2 hg ↦ by cases hg; rw [hs_x] at h1; cases h1; exact hx_ns h2)⟩
        · simp only [hv_aug, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, pmRecon_point_update hinv_rec _ _ x none none fun _ h ↦ by cases h⟩
    · simp only [hu_r, Bool.false_eq_true, ↓reduceIte]
      by_cases hu_c : pmIsUncol st u = true
      · simp only [hu_c, ↓reduceIte]
        by_cases hv_u : pmIsUnsat st v = true
        · simp only [hv_u, ↓reduceIte]
          exact ⟨hp_prev, pmRecon_point_update hinv_rec _ _ u (some v) (some r)
            fun s hs hfin ↦ by cases hs; exact hsr hfin⟩
        · simp only [hv_u, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp_prev, hinv_rec⟩
      · simp only [hu_c, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp_prev, hinv_rec⟩

private lemma pmRecon_step_surv {n t : ℕ} {hist : Fin t → Fin n × Fin n}
    {f : pmG hist → pmU hist} {st st' : PMState n} (sr : Fin t) (v' : Fin n)
    (hp_prev : st'.pairs = st.pairs) (hinv_rec : pmReconInv hist f st st')
    (hiff : ∀ g, (st.greenTarget g).isSome ↔ (st.greenRound g).isSome)
    (hiff' : ∀ g, (st'.greenTarget g).isSome ↔ (st'.greenRound g).isSome)
    (hsr : (pmStateOfHist hist).greenRound (hist sr).1 = some sr.1)
    (hc : pmIsUncol st (hist sr).1 = true ∧ pmIsUnsat st (hist sr).2 = true)
    (hv' : pmIsUnsat st v' = true)
    (hfv : (f ⟨(hist sr).1, pmGreenRound_mem_greenFinset hsr⟩).1 = v') :
    (pmStep st' sr.1 ((hist sr).1, v')).pairs = (pmStep st sr.1 (hist sr)).pairs ∧
      pmReconInv hist f (pmStep st sr.1 (hist sr)) (pmStep st' sr.1 ((hist sr).1, v')) := by
  obtain ⟨hU_eq, _, hR_eq, hC_eq⟩ := pmState_pred_congr hp_prev hinv_rec.1 hiff' hiff
  have hc_u : pmIsUnsat st (hist sr).1 = false ∧ pmIsRed st (hist sr).1 = false :=
    (by simpa [pmIsUncol_def] using hc.1 : (_ ∧ _) ∧ _).1
  rw [pmStep_def, pmStep_def]; dsimp only
  simp only [hU_eq, hR_eq, hC_eq, hc_u.1, hc_u.2, hc.1, hc.2, hv', Bool.false_eq_true, ↓reduceIte]
  refine ⟨hp_prev, funext fun g ↦ by simp [hinv_rec.1], fun g s h1 h2 ↦ ?_, fun g hns ↦ ?_⟩
  · by_cases hgu : g = (hist sr).1 <;> simp only [hgu, ↓reduceIte] at h1 ⊢
    · subst hgu; obtain rfl : s = sr := Fin.ext (Option.some.inj h1).symm
      exact ⟨rfl, pmGreenRound_mem_greenFinset hsr, hfv ▸ rfl⟩
    · exact hinv_rec.2.1 g s h1 h2
  · by_cases hgu : g = (hist sr).1 <;> simp only [hgu, ↓reduceIte] at hns ⊢
    exacts [absurd hsr (hgu ▸ hns sr.1 rfl), hinv_rec.2.2 g hns]

private lemma pmRecon_spec {n t : ℕ} (hist : Fin t → Fin n × Fin n) (f : pmG hist → pmU hist) :
    ∀ (r : ℕ) (hr : r ≤ t),
      let st_r := pmStateOfHist (hist ∘ Fin.castLE hr)
      let st'_r := pmStateOfHist (pmRecon hist f ∘ Fin.castLE hr)
      st'_r.pairs = st_r.pairs ∧ pmReconInv hist f st_r st'_r := by
  let st₀ := pmStateOfHist hist
  have hinv₀ := (PMStateInv_def hist st₀).mp (pmStateOfHist_invariant hist)
  intro r; induction r with
  | zero => intro _; exact ⟨by simp, by simp, fun _ _ h0 _ ↦ by simp at h0, fun _ _ ↦ by simp⟩
  | succ r ih =>
    intro hr; have hr_le : r ≤ t := Nat.le_of_succ_le hr
    obtain ⟨hp_prev, hinv_rec⟩ := ih hr_le
    let st_r := pmStateOfHist (hist ∘ Fin.castLE hr_le)
    let st'_r := pmStateOfHist (pmRecon hist f ∘ Fin.castLE hr_le)
    have hinv_r := (PMStateInv_def _ _).mp (pmStateOfHist_invariant (hist ∘ Fin.castLE hr_le))
    have hiff := hinv_r.2.2.2.1
    have hiff' := ((PMStateInv_def _ _).mp
      (pmStateOfHist_invariant (pmRecon hist f ∘ Fin.castLE hr_le))).2.2.2.1
    let sr : Fin t := ⟨r, hr⟩
    have hcs (h : Fin t → Fin n × Fin n) : pmStateOfHist (h ∘ Fin.castLE hr) =
        pmStep (pmStateOfHist (h ∘ Fin.castLE hr_le)) r (h sr) := by
      rw [show h ∘ Fin.castLE hr = pmSnoc (h ∘ Fin.castLE hr_le) (h sr) from
        funext (Fin.lastCases (by simp [sr, Fin.castLE]) fun _ ↦ by simp [Fin.castLE]),
        pmStateOfHist_snoc]
    dsimp only; rw [hcs hist, hcs (pmRecon hist f)]
    change (pmStep st'_r r (pmRecon hist f sr)).pairs = (pmStep st_r r (hist sr)).pairs ∧
      pmReconInv hist f (pmStep st_r r (hist sr)) (pmStep st'_r r (pmRecon hist f sr))
    by_cases hsr : st₀.greenRound (hist sr).1 = some sr.1
    · have hc := surviving_case_c_at_round hist sr hsr
      let v' : Fin n := (f ⟨(hist sr).1, pmGreenRound_mem_greenFinset hsr⟩).1
      have hv' : pmIsUnsat st_r v' = true := by
        rw [pmIsUnsat_def, Bool.not_eq_true', decide_eq_false_iff_not]
        exact (mem_pmUnsatFinset _ _).mp (pmUnsatFinset_subset_castLE hr_le hist (f _).2)
      rw [show pmRecon hist f sr = ((hist sr).1, v') from by simp [pmRecon, st₀, hsr, v']]
      exact pmRecon_step_surv sr v' hp_prev hinv_rec hiff hiff' hsr hc hv' rfl
    · rw [show pmRecon hist f sr = hist sr from by simp [pmRecon, st₀, hsr]]
      exact pmRecon_step_non_surv (st := st_r) (st' := st'_r) r (hist sr).1 (hist sr).2
        hp_prev hinv_rec hiff hiff'
        (fun g s hs ↦ (greenRound_lt_of_eq_some' hs).trans hr)
        (fun g s y h1 h2 hy ↦ (hinv₀.2.2.1 g y ((hinv₀.2.2.2.2 g s h2).choose_spec.2.symm.trans
          (((hinv_r.2.2.2.2 g s h1).choose_spec.2).trans hy))).2.1)
        (fun w hw hwu ↦ (mem_pmUnsatFinset _ _).mp (pmUnsatFinset_subset_castLE hr hist hwu)
          (hcs hist ▸ hw))
        hsr (fun x s_x hs_x hnone hfin ↦ by
          have hn := greenRound_castLE_eq_some' hr
            ((greenRound_lt_of_eq_some' hs_x).trans (Nat.lt_succ_self r)) hfin
          rw [hcs hist] at hn; exact absurd (hn.symm.trans hnone) (by simp))

private lemma pmRecon_greenTarget {n t : ℕ} (hist : Fin t → Fin n × Fin n) (f : pmG hist → pmU hist)
    (g : pmG hist) : (pmStateOfHist (pmRecon hist f)).greenTarget g.1 = some (f g).1 := by
  have hinv := (PMStateInv_def hist _).mp (pmStateOfHist_invariant hist)
  have hsp := pmRecon_spec hist f t le_rfl
  rw [show hist ∘ Fin.castLE le_rfl = hist from rfl,
    show pmRecon hist f ∘ Fin.castLE le_rfl = pmRecon hist f from rfl] at hsp
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    ((hinv.2.2.2.1 g.1).mp ((mem_pmGreenFinset _ _).mp g.2))
  exact (hsp.2.2.1 g.1 ⟨r, (hinv.2.2.2.2 g.1 r hr).choose⟩ hr hr).2.2

/-- **Fiber Bijection**: every deferred-decision equivalence class `{h | pmDeferredEquiv t h hist}`
is canonically equivalent to target assignments
`pmGreenFinset (pmStateOfHist hist) → pmUnsatFinset (pmStateOfHist hist)`. -/
noncomputable def pmFiberEquiv {n t : ℕ} (hist : Fin t → Fin n × Fin n) :
    {h : Fin t → Fin n × Fin n // pmDeferredEquiv t h hist} ≃
      (pmGreenFinset (pmStateOfHist hist) → pmUnsatFinset (pmStateOfHist hist)) := by
  classical
  have hinv := (PMStateInv_def hist _).mp (pmStateOfHist_invariant hist)
  have hrecon_equiv : ∀ f, pmDeferredEquiv t (pmRecon hist f) hist := fun f ↦ by
    have hsp := pmRecon_spec hist f t le_rfl
    rw [show hist ∘ Fin.castLE le_rfl = hist from rfl,
      show pmRecon hist f ∘ Fin.castLE le_rfl = pmRecon hist f from rfl] at hsp
    rw [pmDeferredEquiv_def]; funext s; rw [pmDeferredSkeleton_def, pmDeferredSkeleton_def, hsp.2.1]
    by_cases hs : (pmStateOfHist hist).greenRound (hist s).1 = some s.1
    · rw [show pmRecon hist f s =
        ((hist s).1, (f ⟨(hist s).1, pmGreenRound_mem_greenFinset hs⟩).1)
        from by simp [pmRecon, hs]]; simp [hs]
    · rw [show pmRecon hist f s = hist s from by simp [pmRecon, hs]]
  have heq_target : ∀ {h : Fin t → Fin n × Fin n}, pmDeferredEquiv t h hist → ∀ g : pmG hist,
      ∃ w ∈ pmU hist, (pmStateOfHist h).greenTarget g.1 = some w := fun {h} heq g ↦ by
    have hinvh := (PMStateInv_def h _).mp (pmStateOfHist_invariant h)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((hinvh.2.2.2.1 g.1).mpr
      (by rw [pmDeferredEquiv_greenRound_eq heq]
          exact (hinv.2.2.2.1 g.1).mp ((mem_pmGreenFinset _ _).mp g.2)))
    refine ⟨w, ?_, hw⟩; rw [mem_pmUnsatFinset, ← pmDeferredEquiv_pairs_eq heq]
    exact (mem_pmUnsatFinset _ _).mp (hinvh.2.2.1 g.1 w hw).2.1
  refine
    { toFun := fun ⟨h, heq⟩ g ↦ ⟨(heq_target heq g).choose, (heq_target heq g).choose_spec.1⟩
      invFun := fun f ↦ ⟨pmRecon hist f, hrecon_equiv f⟩
      left_inv := fun ⟨h, heq⟩ ↦ Subtype.ext <| funext fun s ↦ by
        have hsk := congrFun ((pmDeferredEquiv_def t h hist).mp heq) s
        rw [pmDeferredSkeleton_def, pmDeferredSkeleton_def] at hsk
        have hgr_eq := pmDeferredEquiv_greenRound_eq heq
        by_cases hs : (pmStateOfHist hist).greenRound (hist s).1 = some s.1
        · have hfst : (h s).1 = (hist s).1 := by split_ifs at hsk <;> exact (Prod.mk.inj hsk).1
          have hsh : (pmStateOfHist h).greenRound (h s).1 = some s.1 := by rwa [hgr_eq, hfst]
          have hgt_s : some (h s).2 = (pmStateOfHist h).greenTarget (hist s).1 := by
            simpa [hfst] using (((PMStateInv_def h _).mp (pmStateOfHist_invariant h)).2.2.2.2
              (h s).1 s.1 hsh).choose_spec.2
          have hsnd := Option.some.inj ((heq_target heq
            ⟨(hist s).1, pmGreenRound_mem_greenFinset hs⟩).choose_spec.2.symm.trans hgt_s.symm)
          dsimp only [pmRecon]; split_ifs; exact Prod.ext hfst.symm hsnd
        · have hs' : (pmStateOfHist h).greenRound (h s).1 ≠ some s.1 := fun h0 ↦ by
            have hfst : (h s).1 = (hist s).1 := by split_ifs at hsk; exact (Prod.mk.inj hsk).1
            rw [hgr_eq, hfst] at h0; exact hs h0
          simp only [hs', hs, ↓reduceIte] at hsk; dsimp only [pmRecon]; split_ifs
          exact Prod.ext (Prod.mk.inj hsk).1.symm (Option.some.inj (Prod.mk.inj hsk).2).symm
      right_inv := fun f ↦ funext fun g ↦ Subtype.ext <| Option.some.inj
        ((heq_target (hrecon_equiv f) g).choose_spec.2.symm.trans (pmRecon_greenTarget hist f g)) }

private lemma pmFiberEquiv_symm_greenTarget {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) (g : pmG hist) :
    (pmStateOfHist ((pmFiberEquiv hist).symm f).1).greenTarget g.1 = some (f g).1 :=
  pmRecon_greenTarget hist f g

/-- Reconstructed history in the fiber of `hist` realizing target assignment `f`. -/
noncomputable abbrev pmFib {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) := ((pmFiberEquiv hist).symm f).1

theorem measurable_pmDeferredKey {n k : ℕ} (t : ℕ) :
    Measurable (pmDeferredKey (n := n) (k := k) t) := by
  rw [show pmDeferredKey (n := n) (k := k) t = fun ω ↦ Quotient.mk (pmDeferredSetoid n t)
      (fun (s : Fin t) ↦ trajEdges ω s.1) from funext fun ω ↦ by
    rw [pmDeferredKey_apply]; congr 1; funext s
    exact SemiRandomStrategy.trajEdgePrefix_apply t ω s]
  exact Measurable.of_discrete.comp (measurable_trajEdges_prefix t)

theorem pmDeferredKey_out_equiv {n k t : ℕ} (ω : ℕ → StepSample n k) :
    pmDeferredEquiv t (pmDeferredKey (n := n) (k := k) t ω).out
      (SemiRandomStrategy.trajEdgePrefix t ω) :=
  (pmDeferredSetoid_r _ _).mp <| Quotient.exact <|
    (Quotient.out_eq (pmDeferredKey (n := n) (k := k) t ω)).trans (pmDeferredKey_apply t ω)

theorem pmFiber_integral_eq_sum {n k t : ℕ} [NeZero n] [NeZero k]
    (q : Quotient (pmDeferredSetoid n t))
    (hμq : (pmAdaptiveStrategy n k).trajMeasure (pmDeferredKey t ⁻¹' {q}) ≠ 0)
    (g : (Fin (t + 1) → Fin n × Fin n) → ℝ) :
    let S := pmAdaptiveStrategy n k; let hist := q.out
    (S.trajMeasure.real (pmDeferredKey t ⁻¹' {q}))⁻¹ *
        ∫ ω in pmDeferredKey t ⁻¹' {q},
          g (SemiRandomStrategy.trajEdgePrefix (t + 1) ω) ∂S.trajMeasure =
      ((Fintype.card (pmG hist → pmU hist) : ℝ))⁻¹ * ∑ f : pmG hist → pmU hist,
        S.oneStepExp g ((pmFiberEquiv hist).symm f).1 := by
  classical
  dsimp only; set S := pmAdaptiveStrategy n k; set hist := q.out
  let Fib : Finset (Fin t → Fin n × Fin n) := Finset.univ.filter fun h ↦ pmDeferredEquiv t h hist
  have hFib_eq : ∀ h, h ∈ Fib ↔ Quotient.mk (pmDeferredSetoid n t) h = q := fun h ↦ by
    simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← q.out_eq, Quotient.eq]; exact (pmDeferredSetoid_r h hist).symm
  have hFib_card : Fib.card = Fintype.card (pmG hist → pmU hist) := by
    rw [Fintype.card_congr (pmFiberEquiv hist).symm, Fintype.card_subtype]
  have hpx (m : ℕ) : SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) m =
      fun ω (s : Fin m) ↦ trajEdges ω s :=
    funext fun ω ↦ funext fun s ↦ SemiRandomStrategy.trajEdgePrefix_apply m ω s
  have hpre_t : pmDeferredKey (n := n) (k := k) t ⁻¹' {q} =
      SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) t ⁻¹' (Fib : Set _) := by
    ext ω; simp [pmDeferredKey_apply, hFib_eq]
  have hconst : ∀ h ∈ Fib, (S.historyPMF t h).toReal = (S.historyPMF t hist).toReal := fun h hh ↦
    congrArg ENNReal.toReal (pmAdaptiveStrategy_historyPMF_const_of_deferredEquiv
      (Finset.mem_filter.mp hh).2)
  have hμ_fib : S.trajMeasure.real (pmDeferredKey t ⁻¹' {q}) =
      (Fib.card : ℝ) * (S.historyPMF t hist).toReal := by
    rw [hpre_t, hpx t, Measure.real_def, ← Measure.map_apply (measurable_trajEdges_prefix t)
        MeasurableSet.of_discrete, S.map_trajEdges_trajMeasure t, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, Finset.sum_congr rfl hconst,
      Finset.sum_const, nsmul_eq_mul]
  have hpos_pmf : 0 < (S.historyPMF t hist).toReal := pos_of_mul_pos_right
    (by rw [← hμ_fib, Measure.real_def]; exact ENNReal.toReal_pos hμq (measure_ne_top _ _))
    (by positivity)
  let trunc : (Fin (t + 1) → Fin n × Fin n) → (Fin t → Fin n × Fin n) := fun h i ↦ h i.castSucc
  have hpre_t1 : pmDeferredKey (n := n) (k := k) t ⁻¹' {q} =
      SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) (t + 1) ⁻¹'
        (trunc ⁻¹' (Fib : Set _)) := by
    rw [hpre_t]; ext ω; simp [trunc, hpx]
  rw [hμ_fib, hpre_t1, hpx (t + 1), ← setIntegral_map MeasurableSet.of_discrete
      Measurable.of_discrete.aestronglyMeasurable
      (measurable_trajEdges_prefix (t + 1)).aemeasurable,
    S.map_trajEdges_trajMeasure (t + 1), integral_fintype Integrable.of_finite]
  have hmass : ∀ h, ((S.historyPMF (t + 1)).toMeasure.restrict (trunc ⁻¹' (Fib : Set _))).real {h} =
      if trunc h ∈ Fib then (S.historyPMF (t + 1) h).toReal else 0 := fun h ↦ by
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.of_discrete]
    by_cases hth : trunc h ∈ Fib <;> simp [hth]
  simp_rw [smul_eq_mul, hmass, ite_mul, zero_mul]
  let e : (Fin t → Fin n × Fin n) × (Fin n × Fin n) ≃ (Fin (t + 1) → Fin n × Fin n) :=
    { toFun := fun p ↦ pmSnoc p.1 p.2, invFun := fun h ↦ (trunc h, h (Fin.last t)),
      left_inv := fun p ↦ Prod.ext (funext fun _ ↦ by simp [trunc]) (by simp),
      right_inv := fun h ↦ funext <| Fin.lastCases (by simp) fun _ ↦ by simp [trunc] }
  have hsplit : ∑ h : Fin (t + 1) → Fin n × Fin n,
      (if trunc h ∈ Fib then (S.historyPMF (t + 1) h).toReal * g h else 0) =
      ∑ h ∈ Fib, ∑ uv : Fin n × Fin n,
        (S.historyPMF (t + 1) (pmSnoc h uv)).toReal * g (pmSnoc h uv) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hpt (h : Fin t → Fin n × Fin n) :
        (∑ uv : Fin n × Fin n, if trunc (e (h, uv)) ∈ Fib then
          (S.historyPMF (t + 1) (e (h, uv))).toReal * g (e (h, uv)) else 0) =
        if h ∈ Fib then ∑ uv : Fin n × Fin n,
          (S.historyPMF (t + 1) (pmSnoc h uv)).toReal * g (pmSnoc h uv) else 0 := by
      have htr : ∀ uv, trunc (e (h, uv)) = h := fun _ ↦ funext fun _ ↦ by simp [e, trunc]
      simp_rw [htr]; by_cases hh : h ∈ Fib <;> simp [hh, e]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  have hinner : ∀ h ∈ Fib, ∑ uv : Fin n × Fin n,
      (S.historyPMF (t + 1) (pmSnoc h uv)).toReal * g (pmSnoc h uv) =
      (S.historyPMF t hist).toReal * S.oneStepExp g h := fun h hh ↦ by
    have hpmf : ∀ uv, (S.historyPMF (t + 1) (pmSnoc h uv)).toReal = (S.historyPMF t hist).toReal *
        ∑ sq : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ * ∑ iv : Fin k × Fin n,
          if (sq iv.1, iv.2) = uv then (S.choose t h sq iv).toReal else 0 := fun uv ↦ by
      rw [historyPMF_pmAdaptiveStrategy_snoc, ENNReal.toReal_mul, ← hconst h hh]
      refine congrArg (_ * ·) ?_
      have hnk : ((n ^ k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (NeZero.ne n))
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hnk)
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun sq _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
        ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
      exact congrArg _ (Finset.sum_congr rfl fun iv _ ↦ by split_ifs <;> simp [S])
    simp_rw [hpmf, mul_assoc]; rw [← Finset.mul_sum]; refine congrArg (_ * ·) ?_
    simp_rw [Finset.sum_mul, mul_assoc, Finset.sum_mul]; rw [Finset.sum_comm, S.oneStepExp_def]
    refine Finset.sum_congr rfl fun sq _ ↦ ?_; rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun iv _ ↦ (Finset.sum_eq_single (sq iv.1, iv.2)
      (fun uv _ hne ↦ by simp [hne.symm]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)).trans
      (by simp)
  rw [hsplit, Finset.sum_congr rfl hinner, ← Finset.mul_sum, mul_inv_rev,
    mul_comm ((S.historyPMF t hist).toReal)⁻¹, mul_assoc ((Fib.card : ℝ)⁻¹),
    ← mul_assoc ((S.historyPMF t hist).toReal)⁻¹, inv_mul_cancel₀ hpos_pmf.ne', one_mul, hFib_card]
  exact congrArg _ <| Finset.sum_bij (fun h hh ↦ pmFiberEquiv hist ⟨h, (Finset.mem_filter.mp hh).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((pmFiberEquiv hist).injective h))
    (fun f _ ↦ ⟨((pmFiberEquiv hist).symm f).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((pmFiberEquiv hist).symm f).2⟩, (pmFiberEquiv hist).apply_symm_apply f⟩)
    (fun h hh ↦ by rw [(pmFiberEquiv hist).symm_apply_apply ⟨h, (Finset.mem_filter.mp hh).2⟩])

private noncomputable def uniformSubPMF {α : Type*} (U : Finset α) (hU : U.Nonempty) : PMF U :=
  PMF.ofFintype (fun _ ↦ (U.card : ℝ≥0∞)⁻¹) (by rw [Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hU.card_pos.ne')
      (ENNReal.natCast_ne_top _)])

private lemma pm_hitCount_tail_le {n : ℕ} (G U : Finset (Fin n)) (hU : U.Nonempty) (v : Fin n)
    {μ₀ t : ℝ} (hμ₀ : (G.card : ℝ) / U.card ≤ μ₀) (ht : 0 ≤ t) :
    ((Finset.univ.filter fun f : G → U ↦ μ₀ + t ≤ (pmHits f v : ℝ)).card : ℝ) /
        (Fintype.card (G → U) : ℝ) ≤ Real.exp (-t ^ 2 / (2 * (μ₀ + t / 3))) := by
  classical
  let μ : Measure (G → U) := Measure.pi fun _ : G ↦ (uniformSubPMF U hU).toMeasure
  have hreal : μ.real {f : G → U | μ₀ + t ≤ (pmHits f v : ℝ)} =
      ((Finset.univ.filter fun f : G → U ↦ μ₀ + t ≤ (pmHits f v : ℝ)).card : ℝ) /
        (Fintype.card (G → U) : ℝ) := by
    have hsing : ∀ f : G → U, μ {f} = ((Fintype.card (G → U) : ℕ) : ℝ≥0∞)⁻¹ := fun f ↦ by
      have h0 : ∀ g : G, (uniformSubPMF U hU).toMeasure {f g} = (U.card : ℝ≥0∞)⁻¹ := fun g ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, uniformSubPMF,
          PMF.ofFintype_apply]
      simp_rw [μ, Measure.pi_singleton, h0, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, ← ENNReal.inv_pow, Nat.cast_pow]
    rw [Measure.real_def, show {f : G → U | μ₀ + t ≤ (pmHits f v : ℝ)} =
      ((Finset.univ.filter fun f : G → U ↦ μ₀ + t ≤ (pmHits f v : ℝ) : Finset (G → U)) : Set _)
      from by ext f; simp, ← sum_measure_singleton]
    simp_rw [hsing, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [← hreal]
  let X₀ : U → ℝ := fun u ↦ if u.1 = v then 1 else 0
  let X : G → (G → U) → ℝ := fun g f ↦ X₀ (f g)
  let p : ℝ := if v ∈ U then (U.card : ℝ)⁻¹ else 0
  have hint_g : ∀ g : G, μ[X g] = p := fun g ↦ by
    have hmp := (measurePreserving_eval (fun _ : G ↦ (uniformSubPMF U hU).toMeasure) g).map_eq
    change ∫ f, X₀ (Function.eval g f) ∂μ = p
    rw [← integral_map (Measurable.of_discrete (f := Function.eval g)).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmp, integral_fintype Integrable.of_finite]
    have hsm : ∀ u : U, (uniformSubPMF U hU).toMeasure.real {u} = (U.card : ℝ)⁻¹ := fun u ↦ by
      rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
        uniformSubPMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [smul_eq_mul, hsm, ← Finset.mul_sum, X₀]
    by_cases hv : v ∈ U
    · rw [Finset.sum_eq_single (⟨v, hv⟩ : U)
        (fun u _ hne ↦ by simp [show u.1 ≠ v from fun h ↦ hne (Subtype.ext h)])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp [p, hv]
    · rw [Finset.sum_eq_zero fun u _ ↦ by
        simp [show u.1 ≠ v from fun h ↦ hv (h ▸ u.2)], mul_zero]; simp [p, hv]
  let m : ℝ := ∑ g ∈ (Finset.univ : Finset G), μ[X g]
  have hm_eq : m = (G.card : ℝ) * p := by simp [m, hint_g]
  have hp_nn : 0 ≤ p := by dsimp [p]; split_ifs <;> positivity
  have hp_le : p ≤ (U.card : ℝ)⁻¹ := by dsimp [p]; split_ifs <;> [exact le_rfl; positivity]
  have hm_nn : 0 ≤ m := hm_eq ▸ mul_nonneg (Nat.cast_nonneg _) hp_nn
  have hm_le : m ≤ μ₀ := hm_eq ▸ (mul_le_mul_of_nonneg_left hp_le
    (Nat.cast_nonneg _)).trans ((div_eq_mul_inv _ _).symm.trans_le hμ₀)
  let t' : ℝ := μ₀ + t - m; have ht'_ge : t ≤ t' := by dsimp [t']; linarith
  have hsub : {f : G → U | μ₀ + t ≤ (pmHits f v : ℝ)} ⊆
      {f : G → U | m + t' ≤ ∑ g ∈ (Finset.univ : Finset G), X g f} := fun f hf ↦ by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    have hsum_eq : ∑ g : G, X g f = (pmHits f v : ℝ) := by
      simp only [X, X₀, pmHits, Finset.card_filter, ← Finset.univ_eq_attach]; push_cast; rfl
    rw [hsum_eq]; dsimp [t']; linarith
  have hind := ProbabilityTheory.iIndepFun_pi (μ := fun _ : G ↦ (uniformSubPMF U hU).toMeasure)
    (X := fun _ : G ↦ X₀) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((chernoff_sum_ge_le_exp hind
    (s := Finset.univ) (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun g _ ↦ Filter.Eventually.of_forall fun f ↦ by dsimp [X, X₀]; split_ifs <;> norm_num)
    (ht.trans ht'_ge)).trans (Real.exp_le_exp.mpr ?_))
  change -t' ^ 2 / (2 * (m + t' / 3)) ≤ -t ^ 2 / (2 * (μ₀ + t / 3))
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [show -(0 : ℝ) ^ 2 / (2 * (μ₀ + 0 / 3)) = 0 by norm_num]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div₀ (sq_nonneg t') (by nlinarith)
      (by dsimp [t']; linarith) (by dsimp [t']; linarith)

theorem pm_badTargets_card_le {n : ℕ} (G U : Finset (Fin n)) (hU : U.Nonempty)
    {μ₀ t : ℝ} (hμ₀ : (G.card : ℝ) / U.card ≤ μ₀) (ht : 0 ≤ t) :
    let bad := Finset.univ.filter fun f : G → U ↦ ∃ v ∈ U, μ₀ + t ≤ (pmHits f v : ℝ)
    (bad.card : ℝ) / (Fintype.card (G → U) : ℝ) ≤
      (U.card : ℝ) * Real.exp (-t ^ 2 / (2 * (μ₀ + t / 3))) := by
  classical
  dsimp only; let bad := Finset.univ.filter fun f : G → U ↦ ∃ v ∈ U, μ₀ + t ≤ (pmHits f v : ℝ)
  have hsub : bad ⊆ U.biUnion fun v ↦ Finset.univ.filter fun f : G → U ↦
      μ₀ + t ≤ (pmHits f v : ℝ) := fun f hf ↦ by
    obtain ⟨v, hv, hge⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
  calc (bad.card : ℝ) / (Fintype.card (G → U) : ℝ)
      ≤ ∑ v ∈ U, ((Finset.univ.filter fun f : G → U ↦
          μ₀ + t ≤ (pmHits f v : ℝ)).card : ℝ) / (Fintype.card (G → U) : ℝ) := by
        rw [← Finset.sum_div]; gcongr
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ U, Real.exp (-t ^ 2 / (2 * (μ₀ + t / 3))) :=
        Finset.sum_le_sum fun v _ ↦ pm_hitCount_tail_le G U hU v hμ₀ ht
    _ = (U.card : ℝ) * Real.exp (-t ^ 2 / (2 * (μ₀ + t / 3))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

theorem avg_fiber_indicator_eq {G U : Type*} [Fintype G] [Fintype U]
    [DecidableEq G] [DecidableEq U] [Nonempty U] (g₀ : G) (φ : (G → U) → U)
    (hφ : ∀ f u, φ (Function.update f g₀ u) = φ f) :
    ((Fintype.card (G → U) : ℝ))⁻¹ *
        ∑ f : G → U, (if f g₀ = φ f then (1 : ℝ) else 0) = (Fintype.card U : ℝ)⁻¹ := by
  let Φ : {f : G → U // f g₀ = φ f} × U ≃ (G → U) :=
    { toFun := fun p ↦ Function.update p.1.1 g₀ p.2
      invFun := fun f ↦ (⟨Function.update f g₀ (φ f), by simp [hφ]⟩, f g₀)
      left_inv := fun ⟨⟨f, hf⟩, _⟩ ↦ Prod.ext (Subtype.ext <| by
        ext g; by_cases hg : g = g₀ <;> simp [hg, hφ, hf]) (by simp)
      right_inv := fun _ ↦ by ext g; by_cases hg : g = g₀ <;> simp [hg] }
  have hU_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hF_pos : (0 : ℝ) < Fintype.card (G → U) := by positivity
  have hc : ((Finset.univ.filter fun f : G → U ↦ f g₀ = φ f).card : ℝ) * Fintype.card U =
      Fintype.card (G → U) := by
    exact_mod_cast (by rw [← Fintype.card_congr Φ, Fintype.card_prod, Fintype.card_subtype])
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp [hU_pos.ne', hF_pos.ne']; linarith

private lemma pmFiberEquiv_symm_greenTarget_eq_none {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) {g : Fin n} (hg : g ∉ pmG hist) :
    (pmStateOfHist (pmFib hist f)).greenTarget g = none := by
  have h1 := (PMStateInv_def hist _).mp (pmStateOfHist_invariant hist)
  have h2 := (PMStateInv_def (pmFib hist f) _).mp (pmStateOfHist_invariant _)
  rw [pmDeferredEquiv_greenRound_eq ((pmFiberEquiv hist).symm f).2] at h2
  rw [mem_pmGreenFinset] at hg
  exact Option.eq_none_iff_forall_not_mem.mpr fun w hw ↦
    hg ((h1.2.2.2.1 g).mpr ((h2.2.2.2.1 g).mp (by rw [Option.mem_def.mp hw]; rfl)))

private lemma pmFiberEquiv_symm_pred_eq {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) :
    let st := pmStateOfHist hist; let st_f := pmStateOfHist (pmFib hist f)
    (∀ v, pmIsUnsat st_f v = pmIsUnsat st v) ∧ (∀ v, pmIsGreen st_f v = pmIsGreen st v) ∧
    (∀ v, pmIsRed st_f v = pmIsRed st v) ∧ (∀ v, pmIsUncol st_f v = pmIsUncol st v) ∧
    pmX (pmFib hist f) = pmX hist ∧ pmR (pmFib hist f) = pmR hist := by
  have hinv := (PMStateInv_def hist _).mp (pmStateOfHist_invariant hist)
  have hinvf := (PMStateInv_def (pmFib hist f) _).mp (pmStateOfHist_invariant _)
  have hp := pmDeferredEquiv_pairs_eq ((pmFiberEquiv hist).symm f).2
  have hgr := pmDeferredEquiv_greenRound_eq ((pmFiberEquiv hist).symm f).2
  obtain ⟨hU, hG, hR, hC⟩ := pmState_pred_congr hp hgr hinvf.2.2.2.1 hinv.2.2.2.1
  exact ⟨hU, hG, hR, hC, by rw [pmX_def, pmX_def, hp],
    by rw [pmR_def, pmR_def]; congr 1; ext v; simp [mem_pmGreenFinset, ← pmIsGreen_def, hG]⟩

private lemma pm_eraseTargets_card_pairs {n : ℕ} (pairs : List (Fin n × Fin n))
    {gt : Fin n → Option (Fin n)} {gr : Fin n → Option ℕ} {G U : Finset (Fin n)} (f : G → U)
    (hgt_some : ∀ g : G, gt g.1 = some (f g).1) (hgt_none : ∀ g, g ∉ G → gt g = none)
    {a b : Fin n} (hab : a ≠ b) (x? : Option (Fin n))
    (hx? : ∀ x, x? = some x → ∃ hx : x ∈ G, (f ⟨x, hx⟩).1 = a ∨ (f ⟨x, hx⟩).1 = b) :
    (pmGreenFinset ⟨pairs, (pmEraseTargets gt gr a b x?).1,
        (pmEraseTargets gt gr a b x?).2⟩).card + pmHits f a + pmHits f b = G.card := by
  classical
  let E := pmEraseTargets gt gr a b x?
  let G' := pmGreenFinset ⟨pairs, E.1, E.2⟩
  have hG'_sub : G' ⊆ G := fun g hg ↦ by
    rw [mem_pmGreenFinset] at hg; dsimp only [G', E] at hg
    rw [(pmEraseTargets_apply gt gr a b x? g).1] at hg
    by_contra hg_n; split_ifs at hg <;> simp [hgt_none g hg_n] at hg
  have hmem_G' : ∀ g : G, g.1 ∈ G' ↔ (f g).1 ≠ a ∧ (f g).1 ≠ b := fun g ↦ by
    rw [mem_pmGreenFinset]; dsimp only [G', E]; rw [(pmEraseTargets_apply gt gr a b x? g.1).1]
    by_cases hgx : x? = some g.1
    · obtain ⟨hx, hfab⟩ := hx? g.1 hgx; rw [show (⟨g.1, hx⟩ : G) = g from rfl] at hfab
      simp only [hgx, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_and,
        not_not]; exact fun ha ↦ hfab.resolve_left ha
    · simp only [hgx, ↓reduceIte, hgt_some g]; split_ifs with h
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and, not_not]
        exact fun ha ↦ h.resolve_left ha
      · simp only [Option.isSome_some, true_iff]; exact not_or.mp h
  have hG'_eq : G'.card = (G.attach.filter fun g ↦ (f g).1 ≠ a ∧ (f g).1 ≠ b).card :=
    Finset.card_bij (fun g hg ↦ ⟨g, hG'_sub hg⟩)
      (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_G' ⟨g, hG'_sub hg⟩).mp hg⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun g hg ↦ ⟨g.1, (hmem_G' g).mpr (Finset.mem_filter.mp hg).2, by simp⟩)
  change G'.card + _ + _ = G.card; dsimp only [pmHits]
  rw [hG'_eq, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  trans ∑ _ ∈ G.attach, 1
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases h1 : (f g).1 = a <;> by_cases h2 : (f g).1 = b <;> simp [h1, h2, hab, hab.symm]
  · rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]

theorem pm_snoc_step_formula {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) (uv : Fin n × Fin n) :
    let st := pmStateOfHist hist; let sn := pmSnoc (pmFib hist f) uv
    (pmIsUnsat st uv.1 = true →
      (pmIsUnsat st uv.2 = true ∧ uv.2 ≠ uv.1 →
        pmX sn = pmX hist + 2 ∧ pmR sn + pmHits f uv.1 + pmHits f uv.2 = pmR hist) ∧
      (¬ (pmIsUnsat st uv.2 = true ∧ uv.2 ≠ uv.1) → pmX sn = pmX hist ∧ pmR sn = pmR hist)) ∧
    (pmIsUnsat st uv.1 = false → pmIsRed st uv.1 = true →
      ∃ x, pmMate st.pairs uv.1 = some x ∧ ∃ hx : x ∈ pmG hist, let y := (f ⟨x, hx⟩).1
        (pmIsUnsat st uv.2 = true ∧ uv.2 ≠ y →
          pmX sn = pmX hist + 2 ∧ pmR sn + pmHits f y + pmHits f uv.2 = pmR hist) ∧
        (¬ (pmIsUnsat st uv.2 = true ∧ uv.2 ≠ y) →
          pmX sn = pmX hist ∧ pmR sn + 1 = pmR hist)) ∧
    (pmIsUnsat st uv.1 = false → pmIsRed st uv.1 = false → pmIsUncol st uv.1 = true →
      (pmIsUnsat st uv.2 = true → pmX sn = pmX hist ∧ pmR sn = pmR hist + 1) ∧
      (pmIsUnsat st uv.2 = false → pmX sn = pmX hist ∧ pmR sn = pmR hist)) ∧
    (pmIsUnsat st uv.1 = false → pmIsRed st uv.1 = false → pmIsUncol st uv.1 = false →
      pmX sn = pmX hist ∧ pmR sn = pmR hist) := by
  dsimp only; have hinv := pmStateOfHist_invariant hist
  have hinvf := pmStateOfHist_invariant (pmFib hist f)
  obtain ⟨hU, _, hR, hC, hXf, hRf⟩ := pmFiberEquiv_symm_pred_eq hist f
  have hgt_some := pmFiberEquiv_symm_greenTarget hist f
  have hgt_none : ∀ g, g ∉ pmG hist → _ := fun g hg ↦
    pmFiberEquiv_symm_greenTarget_eq_none hist f hg
  have hpairs := pmDeferredEquiv_pairs_eq ((pmFiberEquiv hist).symm f).2
  have hgr_eq := pmDeferredEquiv_greenRound_eq ((pmFiberEquiv hist).symm f).2
  have hstep := pmStateOfHist_snoc (pmFib hist f) uv
  have hno : pmStateOfHist (pmSnoc (pmFib hist f) uv) = pmStateOfHist (pmFib hist f) →
      pmX (pmSnoc (pmFib hist f) uv) = pmX hist ∧
      pmR (pmSnoc (pmFib hist f) uv) = pmR hist := fun h ↦ by
    rw [pmX_def, pmR_def, h, ← pmX_def, ← pmR_def, hXf, hRf]; exact ⟨rfl, rfl⟩
  refine ⟨fun hu1 ↦ ⟨fun ⟨hv2, hne⟩ ↦ ?_, fun hnot ↦ ?_⟩, fun hu1 hr1 ↦ ?_,
    fun hu1 hr1 hc1 ↦ ⟨fun hv2 ↦ ?_, fun hv2 ↦ ?_⟩, fun hu1 hr1 hc1 ↦ ?_⟩
  · have hcond : (pmIsUnsat (pmStateOfHist hist) uv.2 && decide (uv.2 ≠ uv.1)) = true := by
      simp [hv2, hne]
    simp only [pmStep_def, hU, hu1, hcond, ↓reduceIte] at hstep
    exact ⟨by rw [pmX_def, hstep, List.length_append, List.length_singleton, hpairs, pmX_def]
              omega,
      by rw [pmR_def, pmR_def, hstep]
         exact pm_eraseTargets_card_pairs _ f hgt_some hgt_none hne.symm none fun _ h ↦ by cases h⟩
  · have hcond : (pmIsUnsat (pmStateOfHist hist) uv.2 && decide (uv.2 ≠ uv.1)) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hnot (by simpa using h)
    exact hno (by simpa only [pmStep_def, hU, hu1, hcond, Bool.false_eq_true, ↓reduceIte]
      using hstep)
  · cases hm : pmMate (pmStateOfHist hist).pairs uv.1 with
    | none => rw [pmIsRed_def, hm] at hr1; cases hr1
    | some x =>
      have hxG : x ∈ pmG hist :=
        (mem_pmGreenFinset _ x).mpr (by simpa [pmIsRed_def, hm, pmIsGreen_def] using hr1)
      refine ⟨x, rfl, hxG, ⟨fun ⟨hv2, hne⟩ ↦ ?_, fun hnot ↦ ?_⟩⟩
      · have hcond : (pmIsUnsat (pmStateOfHist hist) uv.2 &&
            decide (uv.2 ≠ (f ⟨x, hxG⟩).1)) = true := by simp [hv2, hne]
        simp only [pmStep_def, hU, hR, hu1, hr1, hpairs, hm, hgt_some ⟨x, hxG⟩, hcond,
          Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨_, hmem, _⟩ := pmMate_some_iff ((PMStateInv_def hist _).mp hinv).1.nodup hm
        exact ⟨by rw [pmX_def, hstep, pmStep_red_pairs_length
            ((PMStateInv_def hist _).mp hinv).1.nodup (hmem.elim Or.inr Or.inl), pmX_def]; omega,
          by rw [pmR_def, pmR_def, hstep]
             exact pm_eraseTargets_card_pairs _ f hgt_some hgt_none hne.symm (some x)
               fun w hw ↦ by cases hw; exact ⟨hxG, Or.inl rfl⟩⟩
      · have hcond : (pmIsUnsat (pmStateOfHist hist) uv.2 &&
            decide (uv.2 ≠ (f ⟨x, hxG⟩).1)) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hnot (by simpa using h)
        simp only [pmStep_def, hU, hR, hu1, hr1, hpairs, hm, hgt_some ⟨x, hxG⟩, hcond,
          Bool.false_eq_true, ↓reduceIte] at hstep
        refine ⟨by rw [pmX_def, hstep, ← pmX_def], ?_⟩
        rw [pmR_def, pmR_def, hstep, show pmGreenFinset _ = (pmG hist).erase x from by
          ext g; by_cases hgx : g = x <;> simp [mem_pmGreenFinset, Finset.mem_erase, hgx,
            ((PMStateInv_def (pmFib hist f) _).mp hinvf).2.2.2.1 g,
            ((PMStateInv_def hist _).mp hinv).2.2.2.1 g, hgr_eq],
          Finset.card_erase_of_mem hxG, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hxG⟩)]
  · simp only [pmStep_def, hU, hR, hC, hu1, hr1, hc1, hv2, Bool.false_eq_true, ↓reduceIte] at hstep
    have hnotG : uv.1 ∉ pmG hist := by
      rw [mem_pmGreenFinset, ← pmIsGreen_def]
      rw [pmIsUncol_def, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc1
      simpa [Bool.not_eq_true'] using hc1.2
    refine ⟨by rw [pmX_def, hstep, ← pmX_def, hXf], ?_⟩
    rw [pmR_def, pmR_def, hstep, show pmGreenFinset _ = insert uv.1 (pmG hist) from by
      ext g; by_cases hgu : g = uv.1 <;> simp [mem_pmGreenFinset, Finset.mem_insert, hgu,
        ((PMStateInv_def _ _).mp hinvf).2.2.2.1 g,
        ((PMStateInv_def hist _).mp hinv).2.2.2.1 g, hgr_eq],
      Finset.card_insert_of_notMem hnotG]
  · exact hno (by simpa only [pmStep_def, hU, hR, hC, hu1, hr1, hc1, hv2,
      Bool.false_eq_true, ↓reduceIte] using hstep)
  · exact hno (by simpa only [pmStep_def, hU, hR, hC, hu1, hr1, hc1,
      Bool.false_eq_true, ↓reduceIte] using hstep)

theorem pmR_step_abs_le_of_hitCount_le {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hgood : ∀ v ∈ pmU hist, (pmHits f v : ℝ) ≤ B₀) (uv : Fin n × Fin n) :
    |(pmR (pmSnoc (pmFib hist f) uv) : ℝ) - (pmR (pmFib hist f) : ℝ)| ≤ 2 * B₀ + 1 := by
  let sn := pmSnoc (pmFib hist f) uv
  have hall : ∀ w : Fin n, (pmHits f w : ℝ) ≤ B₀ := fun w ↦ by
    by_cases hw : w ∈ pmU hist; · exact hgood w hw
    · have h0 : pmHits f w = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun g _ h ↦ hw (h ▸ (f g).2))
      rw [h0, Nat.cast_zero]; exact hB₀
  change |(pmR sn : ℝ) - (pmR (pmFib hist f) : ℝ)| ≤ 2 * B₀ + 1
  rw [(pmFiberEquiv_symm_pred_eq hist f).2.2.2.2.2]
  obtain ⟨ha, hb, hc, hd⟩ := pm_snoc_step_formula hist f uv
  have hsum_bd (a b : Fin n) (h : pmR sn + pmHits f a + pmHits f b = pmR hist) :
      |(pmR sn : ℝ) - (pmR hist : ℝ)| ≤ 2 * B₀ + 1 := by
    have h0 : (pmR sn : ℝ) + (pmHits f a : ℝ) + (pmHits f b : ℝ) = (pmR hist : ℝ) := by
      exact_mod_cast h
    rw [show (pmR sn : ℝ) - (pmR hist : ℝ) = -((pmHits f a : ℝ) + (pmHits f b : ℝ)) by linarith,
      abs_neg, abs_of_nonneg (by positivity)]; linarith [hall a, hall b]
  by_cases hu1 : pmIsUnsat (pmStateOfHist hist) uv.1 = true
  · by_cases hcond : pmIsUnsat (pmStateOfHist hist) uv.2 = true ∧ uv.2 ≠ uv.1
    · exact hsum_bd uv.1 uv.2 ((ha hu1).1 hcond).2
    · rw [((ha hu1).2 hcond).2, sub_self, abs_zero]; linarith
  · have hu1f := Bool.eq_false_iff.mpr hu1
    by_cases hr1 : pmIsRed (pmStateOfHist hist) uv.1 = true
    · obtain ⟨x, _, hx, hb1, hb2⟩ := hb hu1f hr1
      by_cases hcond : pmIsUnsat (pmStateOfHist hist) uv.2 = true ∧ uv.2 ≠ (f ⟨x, hx⟩).1
      · exact hsum_bd (f ⟨x, hx⟩).1 uv.2 (hb1 hcond).2
      · have h0 : (pmR sn : ℝ) + 1 = (pmR hist : ℝ) := by exact_mod_cast (hb2 hcond).2
        rw [show (pmR sn : ℝ) - (pmR hist : ℝ) = -1 by linarith, abs_neg, abs_one]; linarith
    · have hr1f := Bool.eq_false_iff.mpr hr1
      by_cases hc1 : pmIsUncol (pmStateOfHist hist) uv.1 = true
      · by_cases hv2 : pmIsUnsat (pmStateOfHist hist) uv.2 = true
        · rw [((hc hu1f hr1f hc1).1 hv2).2, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
            abs_one]; linarith
        · rw [((hc hu1f hr1f hc1).2 (Bool.eq_false_iff.mpr hv2)).2, sub_self, abs_zero]; linarith
      · rw [(hd hu1f hr1f (Bool.eq_false_iff.mpr hc1)).2, sub_self, abs_zero]; linarith

end FiberAndChernoff

/-! ### Section 2: ODE `(8)` Field, Open Bounded Domain, Bounds, and Lipschitz Constant -/

section ODEFieldDomain

/-- ODE `(8)` vector field `F_0(s, x, r) = 2(1 - (x - r)^k)`,
`F_1(s, x, r) = -2(1 - (x - r)^k) r / (1 - x) - x^k + 2(x - r)^k - r^k`. -/
noncomputable def pmODEField (k : ℕ) : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ
  | 0, p => 2 * (1 - (p.2 0 - p.2 1) ^ k)
  | 1, p => -2 * (1 - (p.2 0 - p.2 1) ^ k) * p.2 1 / (1 - p.2 0) -
      (p.2 0) ^ k + 2 * (p.2 0 - p.2 1) ^ k - (p.2 1) ^ k

@[simp, grind =] theorem pmODEField_zero (k : ℕ) (p : ℝ × (Fin 2 → ℝ)) :
    pmODEField k 0 p = 2 * (1 - (p.2 0 - p.2 1) ^ k) := (rfl)
@[simp, grind =] theorem pmODEField_one (k : ℕ) (p : ℝ × (Fin 2 → ℝ)) :
    pmODEField k 1 p = -2 * (1 - (p.2 0 - p.2 1) ^ k) * p.2 1 / (1 - p.2 0) -
      (p.2 0) ^ k + 2 * (p.2 0 - p.2 1) ^ k - (p.2 1) ^ k := (rfl)

/-- Open bounded domain `pmODEDomain ε`: `-ε < s < 2`, `-ε < x < 1 - ε/3`, `-ε < r < 1 + ε`. -/
def pmODEDomain (ε : ℝ) : Set (ℝ × (Fin 2 → ℝ)) :=
  {p | -ε < p.1 ∧ p.1 < 2 ∧ -ε < p.2 0 ∧ p.2 0 < 1 - ε / 3 ∧ -ε < p.2 1 ∧ p.2 1 < 1 + ε}
theorem pmODEDomain_def (ε : ℝ) : pmODEDomain ε =
    {p | -ε < p.1 ∧ p.1 < 2 ∧ -ε < p.2 0 ∧ p.2 0 < 1 - ε / 3 ∧ -ε < p.2 1 ∧ p.2 1 < 1 + ε} :=
  (rfl)
@[simp, grind =] theorem pmODEDomain_iff (ε : ℝ) (p : ℝ × (Fin 2 → ℝ)) : p ∈ pmODEDomain ε ↔
    -ε < p.1 ∧ p.1 < 2 ∧ -ε < p.2 0 ∧ p.2 0 < 1 - ε / 3 ∧ -ε < p.2 1 ∧ p.2 1 < 1 + ε :=
  (Iff.rfl)

theorem isOpen_pmODEDomain (ε : ℝ) : IsOpen (pmODEDomain ε) := by
  rw [show pmODEDomain ε = Set.Ioo (-ε) 2 ×ˢ ({y : Fin 2 → ℝ | y 0 ∈ Set.Ioo (-ε) (1 - ε / 3)} ∩
      {y : Fin 2 → ℝ | y 1 ∈ Set.Ioo (-ε) (1 + ε)}) by ext ⟨s, y⟩; simp [pmODEDomain, and_assoc]]
  exact isOpen_Ioo.prod ((isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (continuous_apply 1)))

theorem isBounded_pmODEDomain (ε : ℝ) : Bornology.IsBounded (pmODEDomain ε) := by
  refine isBounded_iff_subset_closedBall 0 |>.mpr ⟨2 + |ε|, fun p hp ↦ ?_⟩
  rcases hp with ⟨_, _, _, _, _, _⟩; have := neg_le_abs ε; have := le_abs_self ε
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  rw [Fin.forall_fin_two]; simp only [Real.norm_eq_abs, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem zero_mem_pmODEDomain {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    ((0 : ℝ), (0 : Fin 2 → ℝ)) ∈ pmODEDomain ε := by
  simp only [pmODEDomain_iff, Pi.zero_apply]
  exact ⟨by linarith, by norm_num, by linarith, by linarith, by linarith, by linarith⟩

theorem le_infDist_frontier_pmODEDomain {ε : ℝ} {p : ℝ × (Fin 2 → ℝ)} {r : ℝ}
    (hp : p ∈ pmODEDomain ε) (_hr0 : 0 ≤ r) (h1 : r ≤ p.1 + ε) (h2 : r ≤ 2 - p.1)
    (h3 : r ≤ p.2 0 + ε) (h4 : r ≤ 1 - ε / 3 - p.2 0) (h5 : r ≤ p.2 1 + ε)
    (h6 : r ≤ 1 + ε - p.2 1) : r ≤ Metric.infDist p (frontier (pmODEDomain ε)) := by
  rw [← infDist_compl_eq_infDist_frontier_of_isBounded (isBounded_pmODEDomain ε) hp]
  refine (Metric.le_infDist (compl_nonempty_of_isBounded (isBounded_pmODEDomain ε))).mpr
    fun q hq ↦ ?_
  by_contra! hlt; rw [Prod.dist_eq, max_lt_iff] at hlt
  have hlt2 := (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg hlt.1)).mp hlt.2
  have d1 := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hlt.1 : |q.1 - p.1| < r)
  have d2 := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hlt2 0 : |q.2 0 - p.2 0| < r)
  have d3 := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hlt2 1 : |q.2 1 - p.2 1| < r)
  exact hq ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit uniform bound `pmODEBound k ε ≥ 1` on `pmODEDomain ε` for `0 < ε ≤ 1 / 8`. -/
noncomputable def pmODEBound (k : ℕ) (ε : ℝ) : ℝ := 12 * (1 + (3 : ℝ) ^ k) / ε + 4 * (3 : ℝ) ^ k + 1
theorem pmODEBound_def (k : ℕ) (ε : ℝ) :
    pmODEBound k ε = 12 * (1 + (3 : ℝ) ^ k) / ε + 4 * (3 : ℝ) ^ k + 1 := (rfl)
theorem one_le_pmODEBound (k : ℕ) {ε : ℝ} (hε : 0 < ε) : 1 ≤ pmODEBound k ε := by
  rw [pmODEBound_def]
  linarith [show 0 ≤ 12 * (1 + (3 : ℝ) ^ k) / ε + 4 * (3 : ℝ) ^ k by positivity]

private lemma pmDomain_coord_bounds {ε : ℝ} (_hε0 : 0 < ε) (_hε_le : ε ≤ 1 / 8)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p ∈ pmODEDomain ε) :
    |p.2 0| ≤ 1 ∧ |p.2 1| ≤ 2 ∧ |p.2 0 - p.2 1| ≤ 3 ∧ ε / 3 < 1 - p.2 0 := by
  rcases hp with ⟨_, _, hx0, hx1, hr0, hr1⟩
  have h1 : |p.2 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |p.2 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨h1, h2, (abs_sub _ _).trans (by linarith), by linarith⟩

theorem pmODEField_abs_le {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p ∈ pmODEDomain ε) (j : Fin 2) :
    |pmODEField k j p| ≤ pmODEBound k ε := by
  obtain ⟨hax, har, had, hw⟩ := pmDomain_coord_bounds hε0 hε_le hp
  have hpow : ∀ x : ℝ, |x| ≤ 3 → |x ^ k| ≤ (3 : ℝ) ^ k :=
    fun x hx ↦ (abs_pow x k).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hx k
  have hu : |1 - (p.2 0 - p.2 1) ^ k| ≤ 1 + (3 : ℝ) ^ k :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith [hpow _ had])
  rw [pmODEBound_def]; revert j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · rw [pmODEField_zero, abs_mul, abs_of_pos two_pos]
    have : 0 ≤ 12 * (1 + (3 : ℝ) ^ k) / ε := by positivity
    have : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    linarith
  · rw [pmODEField_one]
    have ht1 : |-2 * (1 - (p.2 0 - p.2 1) ^ k) * p.2 1 / (1 - p.2 0)| ≤
        12 * (1 + (3 : ℝ) ^ k) / ε := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos (by linarith : 0 < 1 - p.2 0)]
      exact (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
        har (abs_nonneg _) (by positivity)) (by linarith : (0 : ℝ) < ε / 3) hw.le).trans_eq
        (by ring)
    have ht3 : |2 * (p.2 0 - p.2 1) ^ k| ≤ 2 * (3 : ℝ) ^ k := by
      rw [abs_mul, abs_of_pos two_pos]; gcongr; exact hpow _ had
    have hx := hpow _ (hax.trans (by norm_num)); have hr := hpow _ (har.trans (by norm_num))
    linarith [ht1, ht3, hx, hr,
      abs_sub (-2 * (1 - (p.2 0 - p.2 1) ^ k) * p.2 1 / (1 - p.2 0) - (p.2 0) ^ k +
        2 * (p.2 0 - p.2 1) ^ k) ((p.2 1) ^ k),
      abs_add_le (-2 * (1 - (p.2 0 - p.2 1) ^ k) * p.2 1 / (1 - p.2 0) - (p.2 0) ^ k)
        (2 * (p.2 0 - p.2 1) ^ k),
      abs_sub (-2 * (1 - (p.2 0 - p.2 1) ^ k) * p.2 1 / (1 - p.2 0)) ((p.2 0) ^ k)]

/-- Explicit Lipschitz constant `pmODELipConst k ε` on `pmODEDomain ε` for `0 < ε ≤ 1 / 8`. -/
noncomputable def pmODELipConst (k : ℕ) (ε : ℝ) : ℝ≥0 :=
  ⟨(42 * (1 + (3 : ℝ) ^ k) + 31 * k * (3 : ℝ) ^ (k - 1)) / ε ^ 2, by positivity⟩
@[simp, grind =] theorem pmODELipConst_coe (k : ℕ) (ε : ℝ) :
    (pmODELipConst k ε : ℝ) = (42 * (1 + (3 : ℝ) ^ k) + 31 * k * (3 : ℝ) ^ (k - 1)) / ε ^ 2 :=
  (rfl)

theorem pm_abs_pow_sub_pow_le (k : ℕ) (M a b : ℝ) (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b| := by
  induction k with
  | zero => simp
  | succ k _ =>
    have hbk : |b ^ k| ≤ M ^ k := (abs_pow b k).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hb k
    calc |a ^ (k + 1) - b ^ (k + 1)| = |a * (a ^ k - b ^ k) + (a - b) * b ^ k| := by ring_nf
      _ ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
      _ ≤ M * ((k : ℝ) * M ^ (k - 1) * |a - b|) + |a - b| * M ^ k := by
          rw [abs_mul, abs_mul]; gcongr
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * |a - b| := by
          cases k with | zero => simp | succ m => simp [pow_succ]; ring

theorem pmODEField_lipschitzOn {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (j : Fin 2) :
    LipschitzOnWith (pmODELipConst k ε) (pmODEField k j) (pmODEDomain ε) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp q hq
  obtain ⟨hapx, hapr, hapd, hw1⟩ := pmDomain_coord_bounds hε0 hε_le hp
  obtain ⟨haqx, haqr, haqd, hw2⟩ := pmDomain_coord_bounds hε0 hε_le hq
  have hpq : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hdx : |p.2 0 - q.2 0| ≤ dist p q := (dist_le_pi_dist p.2 q.2 0).trans hpq
  have hdr : |p.2 1 - q.2 1| ≤ dist p q := (dist_le_pi_dist p.2 q.2 1).trans hpq
  have hpow_d : |(p.2 0 - p.2 1) ^ k - (q.2 0 - q.2 1) ^ k| ≤ 2 * k * 3 ^ (k - 1) * dist p q :=
    (pm_abs_pow_sub_pow_le k 3 _ _ (by norm_num) hapd haqd).trans (by
      have hd : |(p.2 0 - p.2 1) - (q.2 0 - q.2 1)| ≤ 2 * dist p q := by
        rw [show p.2 0 - p.2 1 - (q.2 0 - q.2 1) = (p.2 0 - q.2 0) - (p.2 1 - q.2 1) by ring]
        exact (abs_sub _ _).trans (by linarith)
      nlinarith [show 0 ≤ (k : ℝ) * 3 ^ (k - 1) by positivity])
  have hinv1 : 1 ≤ 1 / ε ^ 2 :=
    (one_le_div (sq_pos_of_pos hε0)).mpr (pow_le_one₀ hε0.le (by linarith))
  have hw1_e2 : ε ^ 2 / 3 < 1 - p.2 0 := by nlinarith
  rw [pmODELipConst_coe, Real.dist_eq]; revert j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · rw [pmODEField_zero, pmODEField_zero, show 2 * (1 - (p.2 0 - p.2 1) ^ k) -
      2 * (1 - (q.2 0 - q.2 1) ^ k) = -(2 * ((p.2 0 - p.2 1) ^ k - (q.2 0 - q.2 1) ^ k)) by ring,
      abs_neg, abs_mul, abs_of_pos two_pos]
    have hL4 : 4 * (k : ℝ) * 3 ^ (k - 1) ≤ (42 * (1 + 3 ^ k) + 31 * k * 3 ^ (k - 1)) / ε ^ 2 :=
      (by linarith [show 0 ≤ (k : ℝ) * 3 ^ (k - 1) by positivity,
        show 0 ≤ 42 * (1 + (3 : ℝ) ^ k) by positivity] :
        4 * (k : ℝ) * 3 ^ (k - 1) ≤ 42 * (1 + 3 ^ k) + 31 * k * 3 ^ (k - 1)).trans
        (by simpa [div_eq_mul_inv, one_div] using le_mul_of_one_le_right (by positivity) hinv1)
    nlinarith [dist_nonneg (x := p) (y := q)]
  · set u₁ := 1 - (p.2 0 - p.2 1) ^ k; set u₂ := 1 - (q.2 0 - q.2 1) ^ k
    set w₁ := 1 - p.2 0; set w₂ := 1 - q.2 0
    have hw1_pos : 0 < w₁ := by linarith
    have hw2_pos : 0 < w₂ := by linarith
    have hu2 : |u₂| ≤ 1 + (3 : ℝ) ^ k := (abs_sub _ _).trans
      (by rw [abs_one, abs_pow]; linarith [pow_le_pow_left₀ (abs_nonneg _) haqd k])
    have hdu : |u₂ - u₁| ≤ 2 * k * 3 ^ (k - 1) * dist p q := by
      dsimp [u₁, u₂]
      rwa [show 1 - _ - (1 - _) = (p.2 0 - p.2 1) ^ k - (q.2 0 - q.2 1) ^ k by ring]
    have hdw : |w₁ - w₂| ≤ dist p q := by
      dsimp [w₁, w₂]; rwa [show 1 - p.2 0 - (1 - q.2 0) = -(p.2 0 - q.2 0) by ring, abs_neg]
    have hdiv1 : ∀ (num c : ℝ), 0 ≤ c → |num| ≤ c * dist p q →
        |num / w₁| ≤ (3 * c / ε ^ 2) * dist p q := fun num c _ hnum ↦ by
      rw [abs_div, abs_of_pos hw1_pos]
      exact (div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < ε ^ 2 / 3)
        hw1_e2.le).trans_eq (by ring)
    have ht1 : |((u₂ - u₁) * p.2 1) / w₁| ≤ (12 * k * 3 ^ (k - 1) / ε ^ 2) * dist p q :=
      (hdiv1 _ (4 * k * 3 ^ (k - 1)) (by positivity) (by
        rw [abs_mul]
        exact (mul_le_mul hdu hapr (abs_nonneg _) (by positivity)).trans_eq (by ring))).trans_eq
        (by ring)
    have ht2 : |(u₂ * (q.2 1 - p.2 1)) / w₁| ≤ (3 * (1 + 3 ^ k) / ε ^ 2) * dist p q :=
      hdiv1 _ (1 + 3 ^ k) (by positivity) (by
        rw [abs_mul, abs_sub_comm (q.2 1)]
        exact mul_le_mul hu2 hdr (abs_nonneg _) (by positivity))
    have ht3 : |(u₂ * q.2 1 * (w₁ - w₂)) / (w₁ * w₂)| ≤ (18 * (1 + 3 ^ k) / ε ^ 2) * dist p q := by
      rw [abs_div, abs_of_pos (mul_pos hw1_pos hw2_pos), abs_mul, abs_mul]
      exact (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul hu2 haqr (abs_nonneg _)
        (by positivity)) hdw (abs_nonneg _) (by positivity))
        (by positivity : (0 : ℝ) < ε ^ 2 / 9) (by nlinarith)).trans_eq (by ring)
    have hfrac : |-2 * u₁ * p.2 1 / w₁ - -2 * u₂ * q.2 1 / w₂| ≤
        (24 * k * 3 ^ (k - 1) / ε ^ 2 + 42 * (1 + 3 ^ k) / ε ^ 2) * dist p q := by
      rw [show -2 * u₁ * p.2 1 / w₁ - -2 * u₂ * q.2 1 / w₂ = 2 * (((u₂ - u₁) * p.2 1) / w₁ +
        (u₂ * (q.2 1 - p.2 1)) / w₁ + (u₂ * q.2 1 * (w₁ - w₂)) / (w₁ * w₂)) by
          field_simp [hw1_pos.ne', hw2_pos.ne']; ring, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ht1 ht2)) ht3)) (by norm_num)).trans_eq (by ring)
    have hinv1_mul : ∀ c : ℝ, 0 ≤ c → c * dist p q ≤ (c / ε ^ 2) * dist p q := fun c hc ↦
      mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right hc hinv1).trans_eq (by rw [mul_one_div])) dist_nonneg
    have hpow_c : ∀ {a b : ℝ}, |a| ≤ 3 → |b| ≤ 3 → |a - b| ≤ dist p q →
        |b ^ k - a ^ k| ≤ (k * 3 ^ (k - 1) / ε ^ 2) * dist p q := fun ha hb hab ↦ by
      rw [abs_sub_comm]
      exact ((pm_abs_pow_sub_pow_le k 3 _ _ (by norm_num) ha hb).trans
        (mul_le_mul_of_nonneg_left hab (by positivity))).trans (hinv1_mul _ (by positivity))
    have hpx_d := hpow_c (hapx.trans (by norm_num)) (haqx.trans (by norm_num)) hdx
    have hpr_d := hpow_c (hapr.trans (by norm_num)) (haqr.trans (by norm_num)) hdr
    have h2d : |2 * ((p.2 0 - p.2 1) ^ k - (q.2 0 - q.2 1) ^ k)| ≤
        (4 * k * 3 ^ (k - 1) / ε ^ 2) * dist p q := by
      rw [abs_mul, abs_of_pos two_pos]
      exact (show 2 * |(p.2 0 - p.2 1) ^ k - (q.2 0 - q.2 1) ^ k| ≤
        4 * k * 3 ^ (k - 1) * dist p q by linarith).trans (hinv1_mul _ (by positivity))
    rw [pmODEField_one, pmODEField_one, show (-2 * u₁ * p.2 1 / w₁ - (p.2 0) ^ k +
      2 * (p.2 0 - p.2 1) ^ k - (p.2 1) ^ k) - (-2 * u₂ * q.2 1 / w₂ - (q.2 0) ^ k +
      2 * (q.2 0 - q.2 1) ^ k - (q.2 1) ^ k) = (-2 * u₁ * p.2 1 / w₁ - -2 * u₂ * q.2 1 / w₂) +
      ((q.2 0) ^ k - (p.2 0) ^ k) + 2 * ((p.2 0 - p.2 1) ^ k - (q.2 0 - q.2 1) ^ k) +
      ((q.2 1) ^ k - (p.2 1) ^ k) by ring]
    have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hfrac hpx_d)) h2d)) hpr_d)
    refine htot.trans (calc
      _ = ((42 * (1 + 3 ^ k) + 30 * k * 3 ^ (k - 1)) / ε ^ 2) * dist p q := by ring
      _ ≤ ((42 * (1 + 3 ^ k) + 31 * k * 3 ^ (k - 1)) / ε ^ 2) * dist p q := by
          gcongr; linarith [show 0 ≤ (k : ℝ) * 3 ^ (k - 1) by positivity])

end ODEFieldDomain

end Papers.arxiv_2302_13330
