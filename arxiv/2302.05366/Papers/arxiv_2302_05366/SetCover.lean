module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.SetCoverRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 5 (Part 2): Las Vegas Completion & Strict Competitiveness (`theorem:randsc`,
`intro-theorem:primal-dual`)

This module completes the Section 5 (`sec:set-cover`, `main.tex:780-813`) and Theorem 4
(`intro-theorem:primal-dual`, `main.tex:281-286`) formalization of `arXiv:2302.05366`:

- **Las Vegas feasibility (`randSCLasVegas_always_feasible`)**: per footnote 3 (`main.tex:788`),
  inserting a fallback covering set whenever a round leaves `e` uncovered guarantees 100%
  feasibility while preserving 100% laziness (`isLazySetCoverRIA_randSCLasVegas`).
- **Expected fallback potential (`one_step_mix_fallbackPot_le`)**: the expected total number of
  fallback insertions is bounded by `n * exp(-(c * log n))` (`≤ 1` for `c = 2`, `n ≥ 1`).
- **Strict `RAGame` competitiveness (`randSCLasVegas_competitive`,
  `intro_primal_dual_competitive`)**: for every `0 ≤ α ≤ 1`, the Las Vegas completion of `RandSC`
  with `O_{boost}` is strictly `(2 + min (4 * log n * (Nat.log 2 d + 1)) (4 * log n / α))`-
  competitive in `setCoverGame`.
- **Non-vacuity witness (`setCover_nonvacuous`)**: explicit 3-element instance on `Fin 3`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

section LasVegasHelpers

private theorem tsum_pmf_mul_const_lv {α : Type} (μ : PMF α) (c : ℝ≥0∞) :
    (∑' x, μ x * c) = c := by
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem lasVegasComplete_covers {U I : Type} [Fintype I] [DecidableEq U] [DecidableEq I]
    (inst : SetCoverInstance U I) (C : Finset I) (e : U) (A : Finset I) :
    inst.IsCovered (C ∪ lasVegasComplete inst C e A) e := by
  by_cases h : inst.IsCovered (C ∪ A) e
  · rwa [lasVegasComplete_of_covered inst h]
  · rw [lasVegasComplete_of_not_covered inst h]
    exact ⟨fallbackSet inst e,
      Finset.mem_union_right C (Finset.mem_insert_self _ _), (fallbackSet_mem inst e).2⟩

private theorem subset_lasVegasComplete {U I : Type} [Fintype I] [DecidableEq U] [DecidableEq I]
    (inst : SetCoverInstance U I) (C : Finset I) (e : U) (A : Finset I) :
    A ⊆ lasVegasComplete inst C e A := by
  by_cases h : inst.IsCovered (C ∪ A) e
  · rw [lasVegasComplete_of_covered inst h]
  · rw [lasVegasComplete_of_not_covered inst h]; exact Finset.subset_insert _ A

private theorem card_lasVegasComplete_sdiff_le {U I : Type} [Fintype I] [DecidableEq U]
    [DecidableEq I] (inst : SetCoverInstance U I) (C Astar : Finset I) (e : U) (A : Finset I) :
    ((lasVegasComplete inst C e A \ Astar).card : ℝ≥0∞) ≤
      ((A \ Astar).card : ℝ≥0∞) +
        (if inst.IsCovered (C ∪ A) e then 0 else 1) := by
  by_cases h : inst.IsCovered (C ∪ A) e
  · rw [lasVegasComplete_of_covered inst h]; simp [h]
  · rw [lasVegasComplete_of_not_covered inst h]
    simp only [h, ↓reduceIte]
    have hsub : insert (fallbackSet inst e) A \ Astar ⊆
        insert (fallbackSet inst e) (A \ Astar) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxA⟩
      rcases Finset.mem_insert.mp hxI with rfl | hxA'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxA', hxA⟩)
    have hnat := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    exact_mod_cast hnat

private theorem card_union_lasVegas_sdiff_le {U I : Type} [Fintype I] [DecidableEq U]
    [DecidableEq I] (inst : SetCoverInstance U I) (C Astar : Finset I) (e : U) (A : Finset I) :
    (((C ∪ lasVegasComplete inst C e A) \ Astar).card : ℝ≥0∞) ≤
      ((C \ Astar).card : ℝ≥0∞) + ((A \ Astar).card : ℝ≥0∞) +
        (if inst.IsCovered (C ∪ A) e then 0 else 1) := by
  have h1 : (((C ∪ lasVegasComplete inst C e A) \ Astar).card : ℝ≥0∞) ≤
      ((C \ Astar).card : ℝ≥0∞) + ((lasVegasComplete inst C e A \ Astar).card : ℝ≥0∞) := by
    exact_mod_cast card_sdiff_union_le
  exact h1.trans ((add_le_add_right
    (card_lasVegasComplete_sdiff_le inst C Astar e A) _).trans_eq (by ring))

end LasVegasHelpers

section LasVegasAnalysis

variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

private noncomputable def fallbackPot (inst : SetCoverInstance U I) (c : ℝ)
    (C : Finset I) (x : I → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * Real.log (Fintype.card U)))) *
    ∑ e' : U, elemPhi inst c C x e'

private theorem one_step_mix_fallbackPot_le (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs : List U) (e : U) (futReqs : List U) (pastAns : List (Finset I))
    (hlen : pastAns.length = pastReqs.length) :
    (∑' A, mixPMF α hα0 hα1
        ((oracleBoost inst c).oracleStep pastReqs e futReqs pastAns)
        ((randSCAlg inst c).randStep pastReqs e pastAns) A *
      ((if inst.IsCovered (boughtCover pastAns ∪ A) e then (0 : ℝ≥0∞) else 1) +
        fallbackPot inst c (boughtCover pastAns ∪ lasVegasComplete inst (boughtCover pastAns) e A)
          (replayFrac inst (pastReqs ++ [e])
            (pastAns ++ [lasVegasComplete inst (boughtCover pastAns) e A])))) ≤
      fallbackPot inst c (boughtCover pastAns) (replayFrac inst pastReqs pastAns) := by
  set scale : ℝ := c * Real.log (Fintype.card U)
  have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
  set C := boughtCover pastAns
  set x := replayFrac inst pastReqs pastAns
  have hx : ∀ i, 0 ≤ x i := replayFrac_nonneg inst pastReqs pastAns hlen
  have hrep_eq : ∀ A,
      replayFrac inst (pastReqs ++ [e]) (pastAns ++ [lasVegasComplete inst C e A]) =
        replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A]) := fun A => by
    rw [replayFrac_append_singleton inst pastReqs pastAns hlen e _,
      replayFrac_append_singleton inst pastReqs pastAns hlen e A]
  have hpoint : ∀ A,
      (if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
        fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
          (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])) ≤
      ENNReal.ofReal (Real.exp (-scale)) *
        ∑ e' : U, elemPhi inst c (C ∪ A)
          (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])) e' := by
    intro A
    set x' := replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])
    set CLV := C ∪ lasVegasComplete inst C e A
    have hsub : C ∪ A ⊆ CLV :=
      Finset.union_subset_union_right (subset_lasVegasComplete inst C e A)
    have hterm : ∀ e' : U,
        (if e' = e then ENNReal.ofReal (Real.exp scale) *
          (if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) else 0) +
        elemPhi inst c CLV x' e' ≤ elemPhi inst c (C ∪ A) x' e' := by
      intro e'
      by_cases heq : e' = e
      · subst heq
        have hCLV : inst.IsCovered CLV e' := lasVegasComplete_covers inst C e' A
        have hphi0 : elemPhi inst c CLV x' e' = 0 := elemPhi_of_covered inst c hCLV
        simp only [↓reduceIte, hphi0, add_zero]
        by_cases hcovA : inst.IsCovered (C ∪ A) e'
        · simp [hcovA]
        · have hncovC : ¬ inst.IsCovered C e' := fun hc' =>
            hcovA (isCovered_mono Finset.subset_union_left hc')
          have hx'eq : x' = fracStep inst x e' := by
            dsimp only [x']
            rw [replayFrac_append_singleton inst pastReqs pastAns hlen e' A]
            simp [C, x, hncovC]
          have hge1 : 1 ≤ ∑ i ∈ inst.coveringSets e', x' i := by
            rw [hx'eq]; exact one_le_sum_fracStep inst hx e'
          rw [elemPhi_of_not_covered inst c hcovA]
          simp only [hcovA, ↓reduceIte, mul_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (by dsimp only [scale]; nlinarith [hscale, hge1]))
      · simp only [heq, ↓reduceIte, zero_add]
        exact elemPhi_mono_cover inst c hsub x' e'
    have hsum_le : ENNReal.ofReal (Real.exp scale) *
          (if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
        ∑ e' : U, elemPhi inst c CLV x' e' ≤
        ∑ e' : U, elemPhi inst c (C ∪ A) x' e' := by
      calc ENNReal.ofReal (Real.exp scale) *
              (if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
            ∑ e' : U, elemPhi inst c CLV x' e'
          = (∑ e' : U, if e' = e then ENNReal.ofReal (Real.exp scale) *
              (if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) else 0) +
            ∑ e' : U, elemPhi inst c CLV x' e' := by simp
        _ = ∑ e' : U, ((if e' = e then ENNReal.ofReal (Real.exp scale) *
              (if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) else 0) +
            elemPhi inst c CLV x' e') := Finset.sum_add_distrib.symm
        _ ≤ ∑ e' : U, elemPhi inst c (C ∪ A) x' e' := Finset.sum_le_sum fun e' _ => hterm e'
    have hmul_id : ENNReal.ofReal (Real.exp (-scale)) * ENNReal.ofReal (Real.exp scale) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    calc (if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) + fallbackPot inst c CLV x'
        = ENNReal.ofReal (Real.exp (-scale)) *
            (ENNReal.ofReal (Real.exp scale) *
              (if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
            ∑ e' : U, elemPhi inst c CLV x' e') := by
          unfold fallbackPot
          rw [mul_add, ← mul_assoc, hmul_id, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-scale)) * ∑ e' : U, elemPhi inst c (C ∪ A) x' e' :=
          mul_le_mul_right hsum_le _
  set μ := mixPMF α hα0 hα1 ((oracleBoost inst c).oracleStep pastReqs e futReqs pastAns)
    ((randSCAlg inst c).randStep pastReqs e pastAns)
  calc (∑' A, μ A * ((if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
          fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
            (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [lasVegasComplete inst C e A]))))
      = ∑' A, μ A * ((if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
          fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
            (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A]))) :=
        tsum_congr fun A => by rw [hrep_eq A]
    _ ≤ ∑' A, μ A * (ENNReal.ofReal (Real.exp (-scale)) *
          ∑ e' : U, elemPhi inst c (C ∪ A)
            (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])) e') :=
        tsum_le_tsum fun A => mul_le_mul_right (hpoint A) _
    _ = ENNReal.ofReal (Real.exp (-scale)) *
          ∑' A, ∑ e' : U, μ A * elemPhi inst c (C ∪ A)
            (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])) e' := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun A => ?_
        rw [mul_left_comm, Finset.mul_sum]
    _ = ENNReal.ofReal (Real.exp (-scale)) *
          ∑ e' : U, ∑' A, μ A * elemPhi inst c (C ∪ A)
            (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])) e' := by
        congr 1; exact tsum_finset_sum_ennreal Finset.univ _
    _ ≤ ENNReal.ofReal (Real.exp (-scale)) * ∑ e' : U, elemPhi inst c C x e' :=
        mul_le_mul_right (Finset.sum_le_sum fun e' _ =>
          one_step_mix_elemPhi_le inst hc hα0 hα1 pastReqs e futReqs pastAns hlen e') _
    _ = fallbackPot inst c C x := rfl

/-- Every answer trajectory in the support of `randSCLasVegasAlg` + `oracleBoostLasVegas` produces
a feasible set cover for `σ` (`main.tex:788`, footnote 3). -/
theorem randSCLasVegas_always_feasible (inst : SetCoverInstance U I) (c : ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List U) {ans : List (Finset I)}
    (hans : ans ∈ (runDist (randSCLasVegasAlg inst c) (oracleBoostLasVegas inst c)
      α hα0 hα1 σ).support) :
    inst.IsFeasibleCover σ (boughtCover ans) := by
  have hgo : ∀ (remReqs pastReqs : List U) (pastAns ans : List (Finset I)),
      inst.IsFeasibleCover pastReqs (boughtCover pastAns) →
      ans ∈ (runFrom (randSCLasVegasAlg inst c) (oracleBoostLasVegas inst c)
        α hα0 hα1 pastReqs remReqs pastAns).support →
      inst.IsFeasibleCover (pastReqs ++ remReqs) (boughtCover ans) := by
    intro remReqs
    induction remReqs with
    | nil =>
      intro pastReqs pastAns ans hfeas hsup
      simp only [runFrom_nil, PMF.support_pure, Set.mem_singleton_iff] at hsup
      subst hsup; simpa using hfeas
    | cons e rest ih =>
      intro pastReqs pastAns ans hfeas hsup
      simp only [runFrom_cons, PMF.mem_support_bind_iff] at hsup
      rcases hsup with ⟨A_lv, hAlv_sup, hrest_sup⟩
      have hmap : mixPMF α hα0 hα1
          ((oracleBoostLasVegas inst c).oracleStep pastReqs e rest pastAns)
          ((randSCLasVegasAlg inst c).randStep pastReqs e pastAns) =
          (mixPMF α hα0 hα1
            ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
            ((randSCAlg inst c).randStep pastReqs e pastAns)).map
            (lasVegasComplete inst (boughtCover pastAns) e) := mixPMF_map_sc hα0 hα1 _ _ _
      rw [hmap, PMF.mem_support_map_iff] at hAlv_sup
      rcases hAlv_sup with ⟨A, _, rfl⟩
      have hfeas' : inst.IsFeasibleCover (pastReqs ++ [e])
          (boughtCover (pastAns ++ [lasVegasComplete inst (boughtCover pastAns) e A])) := by
        intro r hr
        rw [boughtCover_append, boughtCover_singleton]
        rcases List.mem_append.mp hr with hrp | hre
        · exact isCovered_mono Finset.subset_union_left (hfeas r hrp)
        · rw [List.mem_singleton] at hre; subst hre
          exact lasVegasComplete_covers inst (boughtCover pastAns) r A
      simpa [List.append_assoc] using ih (pastReqs ++ [e])
        (pastAns ++ [lasVegasComplete inst (boughtCover pastAns) e A]) ans hfeas' hrest_sup
  rw [runDist_eq_runFrom] at hans
  exact hgo σ [] [] ans (fun _ h => by simp at h) hans

private theorem runFrom_lasVegas_card_sdiff_le_log (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : List U) {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ e ∈ σ, (inst.coveringSets e).card ≤ d) :
    let Astar := inst.optCover σ
    let B : ℝ := 2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ)
    ∀ (remReqs pastReqs : List U) (pastAns : List (Finset I)),
      pastReqs ++ remReqs = σ → pastAns.length = pastReqs.length →
      (∑' ans, runFrom (randSCLasVegasAlg inst c) (oracleBoostLasVegas inst c) α hα0 hα1
          pastReqs remReqs pastAns ans *
        (((boughtCover ans) \ Astar).card : ℝ≥0∞)) ≤
      (((boughtCover pastAns) \ Astar).card : ℝ≥0∞) +
        ENNReal.ofReal (c * Real.log (Fintype.card U) *
          (B - ∑ i : I, replayFrac inst pastReqs pastAns i)) +
        fallbackPot inst c (boughtCover pastAns) (replayFrac inst pastReqs pastAns) := by
  intro Astar B remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _ _
    simp only [runFrom_nil, tsum_pure_mul_sc]
    exact le_add_right le_self_add
  | cons e rest ih =>
    intro pastReqs pastAns hσ hlen
    classical
    set C := boughtCover pastAns
    set x := replayFrac inst pastReqs pastAns
    set x' := if inst.IsCovered C e then x else fracStep inst x e
    set scale : ℝ := c * Real.log (Fintype.card U)
    have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
    have hσ' : (pastReqs ++ [e]) ++ rest = σ := by simpa [List.append_assoc] using hσ
    have hAstar_eq : inst.optCover (pastReqs ++ [e] ++ rest) = Astar := by rw [hσ']
    have hrep : ∀ A, replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A]) = x' := fun A =>
      replayFrac_append_singleton inst pastReqs pastAns hlen e A
    have hx'_le_B : (∑ i : I, x' i) ≤ B := by
      have hfeas_pref : inst.IsFeasibleCover (pastReqs ++ [e]) Astar := fun r hr =>
        (inst.optCover_spec σ).1 r (hσ' ▸ List.mem_append_left rest hr)
      have hdeg_pref : ∀ r ∈ pastReqs ++ [e], (inst.coveringSets r).card ≤ d := fun r hr =>
        hdeg r (hσ' ▸ List.mem_append_left rest hr)
      have hle := (replayFrac_sum_le inst (pastReqs ++ [e]) (pastAns ++ [∅])
        hfeas_pref hd hdeg_pref).2
      rwa [hrep ∅] at hle
    have hx_le_x' : (∑ i : I, x i) ≤ ∑ i : I, x' i := by
      have hxnn := replayFrac_nonneg inst pastReqs pastAns hlen
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [x']; split_ifs
      · exact le_rfl
      · exact (fracStep_nonneg_and_le inst hxnn e i).2
    have hstep := one_step_mix_card_sdiff_le inst hc hα0 hα1 pastReqs e rest pastAns hlen
    rw [hAstar_eq] at hstep
    have hfb := one_step_mix_fallbackPot_le inst hc hα0 hα1 pastReqs e rest pastAns hlen
    set μ := mixPMF α hα0 hα1 ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
      ((randSCAlg inst c).randStep pastReqs e pastAns)
    have hmap : mixPMF α hα0 hα1
        ((oracleBoostLasVegas inst c).oracleStep pastReqs e rest pastAns)
        ((randSCLasVegasAlg inst c).randStep pastReqs e pastAns) =
        μ.map (lasVegasComplete inst C e) := mixPMF_map_sc hα0 hα1 _ _ _
    rw [runFrom_cons, hmap, tsum_bind_mul_sc, tsum_map_mul_sc]
    calc (∑' A, μ A * ∑' ans, runFrom (randSCLasVegasAlg inst c) (oracleBoostLasVegas inst c)
            α hα0 hα1 (pastReqs ++ [e]) rest (pastAns ++ [lasVegasComplete inst C e A]) ans *
            (((boughtCover ans) \ Astar).card : ℝ≥0∞))
        ≤ ∑' A, μ A * ((((C ∪ lasVegasComplete inst C e A) \ Astar).card : ℝ≥0∞) +
            ENNReal.ofReal (scale * (B - ∑ i : I, x' i)) +
            fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
              (replayFrac inst (pastReqs ++ [e])
                (pastAns ++ [lasVegasComplete inst C e A]))) := by
          refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
          have hrec := ih (pastReqs ++ [e]) (pastAns ++ [lasVegasComplete inst C e A])
            hσ' (by simp [hlen])
          rw [boughtCover_append, boughtCover_singleton] at hrec
          conv at hrec => rhs; lhs; rhs; rw [hrep _]
          exact hrec
      _ ≤ ∑' A, μ A * (((C \ Astar).card : ℝ≥0∞) + ((A \ Astar).card : ℝ≥0∞) +
            ENNReal.ofReal (scale * (B - ∑ i : I, x' i)) +
            ((if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
              fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
                (replayFrac inst (pastReqs ++ [e])
                  (pastAns ++ [lasVegasComplete inst C e A])))) := by
          refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
          exact (add_le_add_left (add_le_add_left
            (card_union_lasVegas_sdiff_le inst C Astar e A) _) _).trans_eq (by ring)
      _ = ((C \ Astar).card : ℝ≥0∞) + (∑' A, μ A * ((A \ Astar).card : ℝ≥0∞)) +
            ENNReal.ofReal (scale * (B - ∑ i : I, x' i)) +
            (∑' A, μ A * ((if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
              fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
                (replayFrac inst (pastReqs ++ [e])
                  (pastAns ++ [lasVegasComplete inst C e A])))) := by
          simp_rw [mul_add, tsum_add, tsum_pmf_mul_const_lv]
      _ ≤ ((C \ Astar).card : ℝ≥0∞) +
            ENNReal.ofReal (scale * ((∑ i : I, x' i) - ∑ i : I, x i)) +
            ENNReal.ofReal (scale * (B - ∑ i : I, x' i)) + fallbackPot inst c C x :=
          add_le_add (add_le_add_left (add_le_add_right hstep _) _) hfb
      _ = ((C \ Astar).card : ℝ≥0∞) + ENNReal.ofReal (scale * (B - ∑ i : I, x i)) +
            fallbackPot inst c C x := by
          congr 1
          rw [add_assoc, ← ENNReal.ofReal_add
            (mul_nonneg hscale (sub_nonneg.mpr hx_le_x'))
            (mul_nonneg hscale (sub_nonneg.mpr hx'_le_B))]
          congr 2; ring

private theorem runFrom_lasVegas_card_sdiff_le_inv_alpha (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1) (σ : List U) :
    let Astar := inst.optCover σ
    let K : ℝ≥0∞ := ENNReal.ofReal (2 * (c * Real.log (Fintype.card U)) / α)
    ∀ (remReqs pastReqs : List U) (pastAns : List (Finset I)),
      pastReqs ++ remReqs = σ → pastAns.length = pastReqs.length →
      (∑' ans, runFrom (randSCLasVegasAlg inst c) (oracleBoostLasVegas inst c) α hαpos.le hα1
          pastReqs remReqs pastAns ans *
        (((boughtCover ans) \ Astar).card : ℝ≥0∞)) ≤
      (((boughtCover pastAns) \ Astar).card : ℝ≥0∞) +
        K * ((Astar \ boughtCover pastAns).card : ℝ≥0∞) +
        fallbackPot inst c (boughtCover pastAns) (replayFrac inst pastReqs pastAns) := by
  intro Astar K remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _ _
    simp only [runFrom_nil, tsum_pure_mul_sc]
    exact le_add_right le_self_add
  | cons e rest ih =>
    intro pastReqs pastAns hσ hlen
    classical
    set C := boughtCover pastAns
    set x := replayFrac inst pastReqs pastAns
    set scale : ℝ := c * Real.log (Fintype.card U)
    have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
    have hσ' : (pastReqs ++ [e]) ++ rest = σ := by simpa [List.append_assoc] using hσ
    have hAstar_eq : inst.optCover (pastReqs ++ [e] ++ rest) = Astar := by rw [hσ']
    have hfb := one_step_mix_fallbackPot_le inst hc hαpos.le hα1 pastReqs e rest pastAns hlen
    set μ := mixPMF α hαpos.le hα1 ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
      ((randSCAlg inst c).randStep pastReqs e pastAns)
    have hmap : mixPMF α hαpos.le hα1
        ((oracleBoostLasVegas inst c).oracleStep pastReqs e rest pastAns)
        ((randSCLasVegasAlg inst c).randStep pastReqs e pastAns) =
        μ.map (lasVegasComplete inst C e) := mixPMF_map_sc hαpos.le hα1 _ _ _
    rw [runFrom_cons, hmap, tsum_bind_mul_sc, tsum_map_mul_sc]
    by_cases hskip : inst.IsCovered C e ∨ 1 ≤ ∑ i ∈ inst.coveringSets e, x i
    · have hrand : (randSCAlg inst c).randStep pastReqs e pastAns = PMF.pure ∅ :=
        randSCAlg_step_skip inst c hskip
      have horc : (oracleBoost inst c).oracleStep pastReqs e rest pastAns = PMF.pure ∅ :=
        oracleBoost_step_skip inst c hskip
      have hμ : μ = PMF.pure ∅ := by
        ext A; simp only [μ, mixPMF_apply, horc, hrand]
        rw [← add_mul, ← ENNReal.ofReal_add hαpos.le (sub_nonneg.mpr hα1)]; simp
      change (∑' A, μ A * _) ≤ _
      rw [hμ, tsum_pure_mul_sc]
      rw [hμ, tsum_pure_mul_sc] at hfb
      have hrec := ih (pastReqs ++ [e]) (pastAns ++ [lasVegasComplete inst C e ∅])
        hσ' (by simp [hlen])
      rw [boughtCover_append, boughtCover_singleton] at hrec
      have hcard_lv : (((C ∪ lasVegasComplete inst C e ∅) \ Astar).card : ℝ≥0∞) ≤
          ((C \ Astar).card : ℝ≥0∞) +
            (if inst.IsCovered (C ∪ ∅) e then (0 : ℝ≥0∞) else 1) := by
        simpa using card_union_lasVegas_sdiff_le inst C Astar e ∅
      have hdiff_le : ((Astar \ (C ∪ lasVegasComplete inst C e ∅)).card : ℝ≥0∞) ≤
          ((Astar \ C).card : ℝ≥0∞) :=
        Nat.cast_le.mpr (Finset.card_le_card
          (Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left))
      exact hrec.trans ((add_le_add_left
        (add_le_add hcard_lv (mul_le_mul_right hdiff_le K)) _).trans
        ((le_of_eq (by ring)).trans (add_le_add_right hfb _)))
    · push Not at hskip
      obtain ⟨hncov, hlt⟩ := hskip
      have hE_diff := one_step_mix_opt_sdiff_drop inst c hαpos.le hα1 σ pastReqs e rest pastAns
        hσ hncov hlt (lasVegasComplete inst C e) (subset_lasVegasComplete inst C e)
      have hK_mul_alpha : K * ENNReal.ofReal α = ENNReal.ofReal (2 * scale) := by
        dsimp only [K, scale]
        rw [← ENNReal.ofReal_mul (div_nonneg (by positivity) hαpos.le),
          div_mul_cancel₀ _ (ne_of_gt hαpos)]
      have hstep := one_step_mix_card_sdiff_le_two inst hc hαpos.le hα1 pastReqs e rest pastAns hlen
      rw [hAstar_eq] at hstep
      calc (∑' A, μ A * ∑' ans, runFrom (randSCLasVegasAlg inst c) (oracleBoostLasVegas inst c)
              α hαpos.le hα1 (pastReqs ++ [e]) rest (pastAns ++ [lasVegasComplete inst C e A]) ans *
              (((boughtCover ans) \ Astar).card : ℝ≥0∞))
          ≤ ∑' A, μ A * ((((C ∪ lasVegasComplete inst C e A) \ Astar).card : ℝ≥0∞) +
              K * ((Astar \ (C ∪ lasVegasComplete inst C e A)).card : ℝ≥0∞) +
              fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
                (replayFrac inst (pastReqs ++ [e])
                  (pastAns ++ [lasVegasComplete inst C e A]))) := by
            refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
            have hrec := ih (pastReqs ++ [e]) (pastAns ++ [lasVegasComplete inst C e A])
              hσ' (by simp [hlen])
            rwa [boughtCover_append, boughtCover_singleton] at hrec
        _ ≤ ∑' A, μ A * (((C \ Astar).card : ℝ≥0∞) + ((A \ Astar).card : ℝ≥0∞) +
              K * ((Astar \ (C ∪ lasVegasComplete inst C e A)).card : ℝ≥0∞) +
              ((if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
                fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
                  (replayFrac inst (pastReqs ++ [e])
                    (pastAns ++ [lasVegasComplete inst C e A])))) := by
            refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
            exact (add_le_add_left (add_le_add_left
              (card_union_lasVegas_sdiff_le inst C Astar e A) _) _).trans_eq (by ring)
        _ = ((C \ Astar).card : ℝ≥0∞) + (∑' A, μ A * ((A \ Astar).card : ℝ≥0∞)) +
              K * (∑' A, μ A * ((Astar \ (C ∪ lasVegasComplete inst C e A)).card : ℝ≥0∞)) +
              (∑' A, μ A * ((if inst.IsCovered (C ∪ A) e then (0 : ℝ≥0∞) else 1) +
                fallbackPot inst c (C ∪ lasVegasComplete inst C e A)
                  (replayFrac inst (pastReqs ++ [e])
                    (pastAns ++ [lasVegasComplete inst C e A])))) := by
            simp_rw [mul_add, tsum_add, tsum_pmf_mul_const_lv]
            congr 2; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun A => by ring
        _ ≤ ((C \ Astar).card : ℝ≥0∞) + ENNReal.ofReal (2 * scale) +
              K * (∑' A, μ A * ((Astar \ (C ∪ lasVegasComplete inst C e A)).card : ℝ≥0∞)) +
              fallbackPot inst c C x :=
            add_le_add (add_le_add_left (add_le_add_right hstep _) _) hfb
        _ = ((C \ Astar).card : ℝ≥0∞) +
              K * ((∑' A, μ A * ((Astar \ (C ∪ lasVegasComplete inst C e A)).card : ℝ≥0∞)) +
                ENNReal.ofReal α) + fallbackPot inst c C x := by
            congr 1; rw [mul_add, hK_mul_alpha, add_assoc, add_comm (K * _)]
        _ ≤ ((C \ Astar).card : ℝ≥0∞) + K * ((Astar \ C).card : ℝ≥0∞) +
              fallbackPot inst c C x :=
            add_le_add_left (add_le_add_right (mul_le_mul_right hE_diff K) _) _

private theorem card_mul_exp_neg_two_log_le_one (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * Real.log (n : ℝ)))) ≤ 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnpos.le, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.exp (-(2 * Real.log (n : ℝ))) = ((n : ℝ) * (n : ℝ))⁻¹ := by
    rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log (n : ℝ) + Real.log (n : ℝ) by ring,
      Real.exp_add, Real.exp_log hnpos]
  rw [hexp, show (n : ℝ) * ((n : ℝ) * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ by field_simp [ne_of_gt hnpos]]
  exact inv_le_one_of_one_le₀ hn1

/-- **Theorem `theorem:randsc` (`main.tex:803-805`) — Las Vegas strict competitiveness in
`setCoverGame`**:
With rounding parameter `c = 2` and Las Vegas fallback completion (`main.tex:788`, footnote 3),
`RandSC` with `O_{boost}` is 100% lazy, 100% feasible, and strictly
`(2 + min (4 * log n * (Nat.log 2 d + 1)) (4 * log n / α))`-competitive in `setCoverGame inst`
(`O(log n * min (log d) (1 / α))`-competitive) for every `0 ≤ α ≤ 1`. -/
theorem randSCLasVegas_competitive (inst : SetCoverInstance U I)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsStrictlyCompetitive (setCoverGame inst) (randSCLasVegasAlg inst 2)
      (oracleBoostLasVegas inst 2) α hα0 hα1
      (2 + min
        (ENNReal.ofReal (4 * Real.log (Fintype.card U) * ((Nat.log 2 inst.maxDeg + 1 : ℕ) : ℝ)))
        (ENNReal.ofReal (4 * Real.log (Fintype.card U)) / ENNReal.ofReal α)) := by
  intro σ
  rw [expectedCost_eq_tsum, setCoverGame_optCost_eq]
  cases σ with
  | nil =>
    rw [inst.optCover_nil, Finset.card_empty, Nat.cast_zero, mul_zero, runDist_eq_runFrom,
      runFrom_nil, tsum_pure_mul_sc,
      setCoverGame_cost_of_feasible inst rfl (inst.isFeasibleCover_nil _), boughtCover_nil,
      Finset.card_empty, Nat.cast_zero]
  | cons e0 rs =>
    set σ := e0 :: rs
    set Astar := inst.optCover σ
    have hcardU : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨e0⟩
    have hd : 1 ≤ inst.maxDeg :=
      (Nat.succ_le_of_lt (Finset.card_pos.mpr (inst.coveringSets_nonempty e0))).trans
        (inst.card_coveringSets_le_maxDeg e0)
    have hdeg : ∀ e ∈ σ, (inst.coveringSets e).card ≤ inst.maxDeg := fun e _ =>
      inst.card_coveringSets_le_maxDeg e
    have h1opt : (1 : ℝ≥0∞) ≤ (Astar.card : ℝ≥0∞) := by
      exact_mod_cast inst.one_le_card_optCover (List.cons_ne_nil e0 rs)
    have hcost_eq : (∑' ans, runDist (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2)
          α hα0 hα1 σ ans * (setCoverGame inst).cost σ ans) =
        ∑' ans, runDist (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2) α hα0 hα1 σ ans *
          ((boughtCover ans).card : ℝ≥0∞) := by
      refine tsum_congr fun ans => ?_
      by_cases h0 : runDist (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2)
          α hα0 hα1 σ ans = 0
      · simp [h0]
      · have hsup := (PMF.mem_support_iff _ _).mpr h0
        have hlen := length_mem_support_runDist _ _ _ _ _ σ hsup
        have hfeas := randSCLasVegas_always_feasible inst 2 hα0 hα1 σ hsup
        rw [setCoverGame_cost_of_feasible inst hlen hfeas]
    rw [hcost_eq]
    have hfb_init : fallbackPot inst 2 (boughtCover ([] : List (Finset I)))
        (replayFrac inst [] []) ≤ 1 := by
      have heq : fallbackPot inst 2 (boughtCover ([] : List (Finset I)))
          (replayFrac inst [] []) =
          (Fintype.card U : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-(2 * Real.log (Fintype.card U)))) := by
        unfold fallbackPot
        have h1 : ∀ e' : U, elemPhi inst 2 (boughtCover ([] : List (Finset I)))
            (replayFrac inst [] []) e' = 1 := fun e' => by
          rw [boughtCover_nil, replayFrac_nil, elemPhi_empty_zero]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_comm]
      rw [heq]; exact card_mul_exp_neg_two_log_le_one (Fintype.card U) hcardU
    have hlog_bound : (∑' ans, runDist (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2)
          α hα0 hα1 σ ans * (((boughtCover ans) \ Astar).card : ℝ≥0∞)) ≤
        ENNReal.ofReal (4 * Real.log (Fintype.card U) * ((Nat.log 2 inst.maxDeg + 1 : ℕ) : ℝ)) *
          (Astar.card : ℝ≥0∞) + 1 := by
      have hs := runFrom_lasVegas_card_sdiff_le_log inst (by norm_num : (0 : ℝ) ≤ 2) hα0 hα1 σ
        hd hdeg σ [] [] rfl rfl
      rw [runDist_eq_runFrom]
      refine hs.trans (add_le_add ?_ hfb_init)
      rw [boughtCover_nil, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, zero_add,
        replayFrac_nil]
      simp only [Finset.sum_const_zero, sub_zero]
      rw [show (2 : ℝ) * Real.log (Fintype.card U) *
            (2 * ((Nat.log 2 inst.maxDeg + 1 : ℕ) : ℝ) * (Astar.card : ℝ)) =
          (4 * Real.log (Fintype.card U) * ((Nat.log 2 inst.maxDeg + 1 : ℕ) : ℝ)) *
            (Astar.card : ℝ) by ring,
        ENNReal.ofReal_mul (by have := log_natCast_nonneg (Fintype.card U); positivity),
        ENNReal.ofReal_natCast]
    have hmin_bound := min_scale_alpha_bound
      (s := 4 * Real.log (Fintype.card U))
      (by have := log_natCast_nonneg (Fintype.card U); positivity) hα0 rfl
      (fun hs0 => by rw [hs0, zero_mul, ENNReal.ofReal_zero]) hlog_bound fun hαpos => by
        have hs := runFrom_lasVegas_card_sdiff_le_inv_alpha inst (by norm_num : (0 : ℝ) ≤ 2)
          hαpos hα1 σ σ [] [] rfl rfl
        rw [runDist_eq_runFrom]
        refine hs.trans (add_le_add ?_ hfb_init)
        rw [boughtCover_nil, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, zero_add,
          Finset.sdiff_empty]
        rw [show 2 * ((2 : ℝ) * Real.log (Fintype.card U)) / α =
            (4 * Real.log (Fintype.card U)) / α by ring,
          ENNReal.ofReal_div_of_pos hαpos]
    calc (∑' ans, runDist (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2) α hα0 hα1 σ ans *
            ((boughtCover ans).card : ℝ≥0∞))
        ≤ ∑' ans, runDist (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2) α hα0 hα1 σ ans *
            ((Astar.card : ℝ≥0∞) + (((boughtCover ans) \ Astar).card : ℝ≥0∞)) :=
          tsum_le_tsum fun ans => mul_le_mul_right (card_boughtCover_le_opt_add_sdiff _ _) _
      _ = (Astar.card : ℝ≥0∞) +
            ∑' ans, runDist (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2)
              α hα0 hα1 σ ans * (((boughtCover ans) \ Astar).card : ℝ≥0∞) := by
          simp_rw [mul_add, tsum_add, tsum_pmf_mul_const_lv]
      _ ≤ (Astar.card : ℝ≥0∞) + (_ + 1) := add_le_add_right hmin_bound _
      _ ≤ (Astar.card : ℝ≥0∞) + (_ + (Astar.card : ℝ≥0∞)) :=
          add_le_add_right (add_le_add_right h1opt _) _
      _ = _ := by ring

/-- **Theorem `intro-theorem:primal-dual` (`main.tex:281-286`)**:
On any `n`-element set cover instance with maximum element degree `d`, the Las Vegas completion of
`RandSC` augmented with RIA (`O_{boost}`) at infusion parameter `0 ≤ α ≤ 1` is lazy and strictly
`(2 + min (4 * log n * (Nat.log 2 d + 1)) (4 * log n / α))`-competitive
(`O(min (log d * log n) (log n / α))`-competitive). -/
theorem intro_primal_dual_competitive (inst : SetCoverInstance U I)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsLazySetCoverRIA inst (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2) ∧
      IsStrictlyCompetitive (setCoverGame inst) (randSCLasVegasAlg inst 2)
        (oracleBoostLasVegas inst 2) α hα0 hα1
        (2 + min
          (ENNReal.ofReal (4 * Real.log (Fintype.card U) *
            ((Nat.log 2 inst.maxDeg + 1 : ℕ) : ℝ)))
          (ENNReal.ofReal (4 * Real.log (Fintype.card U)) / ENNReal.ofReal α)) :=
  ⟨isLazySetCoverRIA_randSCLasVegas inst 2, randSCLasVegas_competitive inst hα0 hα1⟩

/-- Non-vacuity witness for Section 5 on a 3-element universe `Fin 3` with 3 overlapping sets and
infusion parameter `α = 1 / 2`. -/
theorem setCover_nonvacuous :
    let inst : SetCoverInstance (Fin 3) (Fin 3) :=
      { sets := fun i => match i with
          | 0 => {0, 1}
          | 1 => {1, 2}
          | 2 => {0, 2}
        covers_all := fun e => by
          fin_cases e
          · exact ⟨0, by simp⟩
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩ }
    IsLazySetCoverRIA inst (randSCLasVegasAlg inst 2) (oracleBoostLasVegas inst 2) ∧
      IsStrictlyCompetitive (setCoverGame inst) (randSCLasVegasAlg inst 2)
        (oracleBoostLasVegas inst 2) (1 / 2) (by norm_num) (by norm_num)
        (2 + min
          (ENNReal.ofReal (4 * Real.log (Fintype.card (Fin 3)) *
            ((Nat.log 2 inst.maxDeg + 1 : ℕ) : ℝ)))
          (ENNReal.ofReal (4 * Real.log (Fintype.card (Fin 3))) / ENNReal.ofReal (1 / 2))) :=
  intro_primal_dual_competitive _ (by norm_num) (by norm_num)

end LasVegasAnalysis

end Papers.arxiv_2302_05366
