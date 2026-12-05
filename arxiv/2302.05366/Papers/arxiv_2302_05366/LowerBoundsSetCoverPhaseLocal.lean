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

public import Papers.arxiv_2302_05366.LowerBoundsSetCoverStrict
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.1 (Part 2): Phase-Local Companion to `thm:lb_setcover`

This module formalizes the positive companion theorem to `thm:lb_setcover` (`main.tex:872-892`)
under the phase-locality condition asserted at `main.tex:881,885`:

- `forestSetCoverInst R m`: disjoint union of `R` copies of the depth-`m` complete binary tree
  set cover instance (maximum element degree `≤ 2 ^ m`).
- `IsPhaseLocalOracle R m O`: oracle advice in phase `j` depends only on future requests within
  phase `j` (not on requests from later phases `j' > j`).
- `setCover_lower_bound_phase_local`: any uniform lazy randomness-oblivious family with
  phase-local oracles achieving `(c, b)`-competitiveness (`b ≠ ⊤`) across all finite `R`-tree
  instances of max degree `≤ d` satisfies `min ((1 / 2) * Real.log d) (1 / (2 * α)) ≤ c`.

By contrast, `Papers.arxiv_2302_05366.LowerBoundsSetCover` proves that WITHOUT phase locality
(under the literal Section 2 omniscient RO model), `thm:lb_setcover` is FALSE via cross-phase
answer encoding (`not_setCover_lower_bound`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

section PhaseLocalSetCover

/-- Disjoint union of `R` copies of the depth-`m` complete binary tree set cover instance.
Every element has degree at most `2 ^ m`, and concatenating `R` root-to-leaf paths has optimal
cover size at most `R`. -/
@[expose]
def forestSetCoverInst (R m : ℕ) :
    SetCoverInstance (Fin R × Fin (2 ^ (m + 1) - 1)) (Fin R × Fin (2 ^ m)) where
  sets ji := ((treeSetCoverInst m (2 ^ (m + 1) - 1) le_rfl).sets ji.2).image (Prod.mk ji.1)
  covers_all je := by
    obtain ⟨ℓ, hℓ⟩ := (treeSetCoverInst m (2 ^ (m + 1) - 1) le_rfl).covers_all je.2
    exact ⟨(je.1, ℓ), Finset.mem_image.mpr ⟨je.2, hℓ, rfl⟩⟩

/-- Every element in `forestSetCoverInst R m` is covered by at most `2 ^ m` sets. -/
theorem forestSetCoverInst_maxDeg_le (R m : ℕ) :
    (forestSetCoverInst R m).maxDeg ≤ 2 ^ m := by
  rw [(forestSetCoverInst R m).maxDeg_le_iff]
  intro je
  have hsub : (forestSetCoverInst R m).coveringSets je ⊆
      (Finset.univ : Finset (Fin (2 ^ m))).image (Prod.mk je.1) := by
    intro ji hji
    rw [SetCoverInstance.mem_coveringSets_iff] at hji
    simp only [forestSetCoverInst, Finset.mem_image] at hji
    rcases hji with ⟨e', _, heq⟩
    have hj : ji.1 = je.1 := congrArg Prod.fst heq
    exact Finset.mem_image.mpr ⟨ji.2, Finset.mem_univ _, Prod.ext hj.symm rfl⟩
  calc ((forestSetCoverInst R m).coveringSets je).card
      ≤ ((Finset.univ : Finset (Fin (2 ^ m))).image (Prod.mk je.1)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 ^ m))).card := Finset.card_image_le
    _ = 2 ^ m := by simp

/-- A set-cover oracle on `forestSetCoverInst R m` is *phase-local* if its advice on a request
`(j, e)` in phase `j` depends only on future requests within phase `j` (not on requests from later
phases `j' > j`), capturing the independence assumption asserted at `main.tex:881,885`. -/
@[expose]
def IsPhaseLocalOracle (R m : ℕ)
    (O : PMFOracle (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m)))) : Prop :=
  ∀ pastReqs (j : Fin R) e futReqs₁ futReqs₂ pastAns,
    futReqs₁.takeWhile (fun x => decide (x.1 = j)) =
      futReqs₂.takeWhile (fun x => decide (x.1 = j)) →
    O.oracleStep pastReqs (j, e) futReqs₁ pastAns =
      O.oracleStep pastReqs (j, e) futReqs₂ pastAns

private theorem tsum_bind_mul_pl {α β : Type} (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    (∑' b, (μ.bind k) b * f b) = ∑' a, μ a * ∑' b, k a b * f b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]

private theorem runFrom_append_of_indep {Req Ans : Type}
    (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (σ₁ σ₂ pastReqs : List Req) (pastAns : List Ans),
      (∀ pre r suf ans, pre ++ r :: suf = σ₁ →
        O.oracleStep (pastReqs ++ pre) r (suf ++ σ₂) ans =
          O.oracleStep (pastReqs ++ pre) r suf ans) →
      runFrom A O α hα0 hα1 pastReqs (σ₁ ++ σ₂) pastAns =
        (runFrom A O α hα0 hα1 pastReqs σ₁ pastAns).bind
          (fun ans₁ => runFrom A O α hα0 hα1 (pastReqs ++ σ₁) σ₂ ans₁) := by
  intro σ₁
  induction σ₁ with
  | nil =>
    intro σ₂ pastReqs pastAns _
    simp [runFrom_nil]
  | cons r rest ih =>
    intro σ₂ pastReqs pastAns hind
    simp only [List.cons_append, runFrom_cons, PMF.bind_bind]
    have hO0 : O.oracleStep pastReqs r (rest ++ σ₂) pastAns =
        O.oracleStep pastReqs r rest pastAns := by
      simpa using hind [] r rest pastAns rfl
    rw [hO0]
    congr 1; funext a
    have hrec := ih σ₂ (pastReqs ++ [r]) (pastAns ++ [a]) (fun pre r' suf ans h => by
      have h' := hind (r :: pre) r' suf ans (by simp [h])
      simpa [List.append_assoc] using h')
    simpa [List.append_assoc] using hrec

private theorem takeWhile_append_of_head_ne {α : Type} (p : α → Bool) :
    ∀ (l₁ l₂ : List α), (∀ x ∈ l₂.head?, p x = false) →
      (l₁ ++ l₂).takeWhile p = l₁.takeWhile p
  | [], [], _ => rfl
  | [], y :: ys, h => by simp [List.takeWhile, h y rfl]
  | x :: xs, l₂, h => by
    simp only [List.cons_append, List.takeWhile]
    cases hp : p x
    · rfl
    · dsimp only; congr 1; exact takeWhile_append_of_head_ne p xs l₂ h

/-- Concatenated `R`-phase request sequence on `forestSetCoverInst R m` for leaf tuple `ℓ`. -/
private def forestPath (R m : ℕ) (ℓ : Fin R → Fin (2 ^ m)) :
    List (Fin R × Fin (2 ^ (m + 1) - 1)) :=
  (List.finRange R).flatMap fun j =>
    (treeRootPath m (2 ^ (m + 1) - 1) le_rfl (ℓ j)).map (Prod.mk j)

private theorem optCost_forestPath_le (R m : ℕ) (ℓ : Fin R → Fin (2 ^ m)) :
    (setCoverGame (forestSetCoverInst R m)).optCost (forestPath R m ℓ) ≤ R := by
  rw [setCoverGame_optCost_eq]
  set S : Finset (Fin R × Fin (2 ^ m)) := Finset.univ.image (fun j : Fin R => (j, ℓ j))
  have hfeas : (forestSetCoverInst R m).IsFeasibleCover (forestPath R m ℓ) S := by
    intro je hje
    simp only [forestPath, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hje
    rcases hje with ⟨j, e, he, rfl⟩
    obtain ⟨i, hi, hie⟩ := treeRootPath_covered_by_leaf m (2 ^ (m + 1) - 1) le_rfl (ℓ j) e he
    rw [Finset.mem_singleton] at hi; subst hi
    exact ⟨(j, ℓ j), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩,
      Finset.mem_image.mpr ⟨e, hie, rfl⟩⟩
  have hle := ((forestSetCoverInst R m).optCover_spec (forestPath R m ℓ)).2 S hfeas
  have hcard : S.card ≤ R := (Finset.card_image_le).trans (by simp)
  exact_mod_cast hle.trans hcard

/-- Component-`j` projection of a set of forest indices. -/
private def compProj {R m : ℕ} (j : Fin R) (S : Finset (Fin R × Fin (2 ^ m))) :
    Finset (Fin (2 ^ m)) :=
  Finset.univ.filter fun ℓ => (j, ℓ) ∈ S

/-- Component-`j` lifting of a set of single-tree indices. -/
private def compLift {R m : ℕ} (j : Fin R) (S : Finset (Fin (2 ^ m))) :
    Finset (Fin R × Fin (2 ^ m)) :=
  S.image (Prod.mk j)

private theorem card_compProj_sum {R m : ℕ} (S : Finset (Fin R × Fin (2 ^ m))) :
    (∑ j : Fin R, (compProj j S).card) = S.card := by
  have hpart : ∀ j : Fin R, (compProj j S).card = (S.filter fun x => x.1 = j).card := by
    intro j
    refine Finset.card_bij (fun ℓ _ => (j, ℓ))
      (fun ℓ hℓ => by
        simp only [compProj, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        exact Finset.mem_filter.mpr ⟨hℓ, rfl⟩)
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun x hx => by
        simp only [Finset.mem_filter] at hx
        exact ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hx.2]; simpa using hx.1⟩,
          Prod.ext hx.2.symm rfl⟩)
  simp_rw [hpart]
  exact (Finset.sum_card_fiberwise_eq_card_filter S Finset.univ Prod.fst).trans (by simp)

private theorem mem_boughtCover_map_compLift_iff {R m : ℕ} (j : Fin R)
    (L : List (Finset (Fin (2 ^ m)))) (ℓ : Fin (2 ^ m)) :
    (j, ℓ) ∈ boughtCover (L.map (compLift j)) ↔ ℓ ∈ boughtCover L := by
  induction L with
  | nil => rw [List.map_nil, boughtCover_nil, boughtCover_nil]; simp
  | cons b bs ih =>
    rw [List.map_cons, boughtCover_cons, boughtCover_cons]
    simp only [Finset.mem_union, ih, compLift, Finset.mem_image]
    constructor
    · rintro (⟨ℓ', hℓ', hEq⟩ | h2)
      · rcases Prod.mk.inj hEq with ⟨_, rfl⟩; exact Or.inl hℓ'
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact Or.inl ⟨ℓ, h1, rfl⟩
      · exact Or.inr h2

private theorem compProj_boughtCover_empty_of_ne {R m : ℕ} (j : Fin R)
    (A : PMFRIAAlg (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m))))
    (O : PMFOracle (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m))))
    (hlazy : IsLazySetCoverRIA (forestSetCoverInst R m) A O)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (σ pastReqs : List (Fin R × Fin (2 ^ (m + 1) - 1)))
      (pastAns : List (Finset (Fin R × Fin (2 ^ m)))),
      (∀ p ∈ σ, p.1 ≠ j) →
      compProj j (boughtCover pastAns) = ∅ →
      ∀ ans ∈ (runFrom A O α hα0 hα1 pastReqs σ pastAns).support,
        compProj j (boughtCover ans) = ∅ := by
  intro σ
  induction σ with
  | nil =>
    intro pastReqs pastAns _ h0 ans hans
    simp only [runFrom_nil, PMF.support_pure, Set.mem_singleton_iff] at hans
    rwa [hans]
  | cons p rest ih =>
    intro pastReqs pastAns hne h0 ans hans
    rw [runFrom_cons, PMF.mem_support_bind_iff] at hans
    rcases hans with ⟨a, ha_mix, hans'⟩
    refine ih (pastReqs ++ [p]) (pastAns ++ [a])
      (fun q hq => hne q (List.mem_cons_of_mem p hq)) ?_ ans hans'
    have ha_sub : a ⊆ (forestSetCoverInst R m).coveringSets p := by
      by_cases hcov : (forestSetCoverInst R m).IsCovered (boughtCover pastAns) p
      · obtain ⟨hA, hO⟩ := (hlazy pastReqs p rest pastAns).1 hcov
        have ha_empty : a = ∅ := by
          rw [PMF.mem_support_iff, mixPMF_apply, hA, hO] at ha_mix
          by_contra hne0
          simp [PMF.pure_apply, hne0] at ha_mix
        rw [ha_empty]; exact Finset.empty_subset _
      · obtain ⟨hA, hO⟩ := (hlazy pastReqs p rest pastAns).2 hcov
        rw [PMF.mem_support_iff, mixPMF_apply] at ha_mix
        by_cases h1 : O.oracleStep pastReqs p rest pastAns a ≠ 0
        · exact hO a ((PMF.mem_support_iff _ _).mpr h1)
        · push Not at h1
          have h2 : A.randStep pastReqs p pastAns a ≠ 0 := by
            intro h2; simp [h1, h2] at ha_mix
          exact hA a ((PMF.mem_support_iff _ _).mpr h2)
    ext ℓ
    simp only [compProj, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, boughtCover_append, boughtCover_singleton,
      Finset.mem_union, not_or]
    refine ⟨?_, ?_⟩
    · intro hmem
      have : ℓ ∈ compProj j (boughtCover pastAns) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      rw [h0] at this; exact Finset.notMem_empty _ this
    · intro hmem
      have hcov_p := ha_sub hmem
      rw [SetCoverInstance.mem_coveringSets_iff] at hcov_p
      simp only [forestSetCoverInst, Finset.mem_image] at hcov_p
      rcases hcov_p with ⟨_, _, heq⟩
      exact hne p List.mem_cons_self (congrArg Prod.fst heq).symm

/-- Conditional single-phase lower bound: for any fixed prefix `(preReqs, preAns)` disjoint from
component `j`, averaging the component-`j` sets bought over `x : Fin (2 ^ m)` gives at least
`2 ^ m * treeE α m`. -/
private theorem forest_single_phase_cond_lb {R m : ℕ} (j : Fin R)
    (A : PMFRIAAlg (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m))))
    (O : PMFOracle (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m))))
    (hlazy : IsLazySetCoverRIA (forestSetCoverInst R m) A O)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (preReqs : List (Fin R × Fin (2 ^ (m + 1) - 1)))
    (preAns : List (Finset (Fin R × Fin (2 ^ m))))
    (hdisj_pre : compProj j (boughtCover preAns) = ∅)
    (hfeas_mid : ∀ x : Fin (2 ^ m), ∀ pre, pre <+: treeRootPath m (2 ^ (m + 1) - 1) le_rfl x →
      ∀ midAns ∈ (runFrom A O α hα0 hα1 preReqs (pre.map (Prod.mk j)) preAns).support,
        (forestSetCoverInst R m).IsFeasibleCover (pre.map (Prod.mk j)) (boughtCover midAns)) :
    (2 ^ m : ℝ≥0∞) * ENNReal.ofReal (treeE α m) ≤
    ∑ x : Fin (2 ^ m), ∑' midAns,
      runFrom A O α hα0 hα1 preReqs
        ((treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j)) preAns midAns *
        ((compProj j (boughtCover midAns)).card : ℝ≥0∞) := by
  let A_pre : PMFRIAAlg (Fin (2 ^ (m + 1) - 1)) (Finset (Fin (2 ^ m))) :=
    { randStep := fun curReqs e curAns =>
        (A.randStep (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
          (preAns ++ curAns.map (compLift j))).map (compProj j) }
  let O_pre : PMFOracle (Fin (2 ^ (m + 1) - 1)) (Finset (Fin (2 ^ m))) :=
    { oracleStep := fun curReqs e futReqs curAns =>
        (O.oracleStep (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
          (futReqs.map (Prod.mk j)) (preAns ++ curAns.map (compLift j))).map (compProj j) }
  have hcov_iff_pre : ∀ curAns e,
      (forestSetCoverInst R m).IsCovered (boughtCover (preAns ++ curAns.map (compLift j))) (j, e) ↔
      (treeSetCoverInst m (2 ^ (m + 1) - 1) le_rfl).IsCovered (boughtCover curAns) e := by
    intro curAns e
    rw [boughtCover_append]
    constructor
    · rintro ⟨⟨i, ℓ⟩, hmem, hie⟩
      simp only [forestSetCoverInst, Finset.mem_image] at hie
      rcases hie with ⟨e', he', hEq⟩
      rcases Prod.mk.inj hEq with ⟨hij, rfl⟩
      subst i
      rcases Finset.mem_union.mp hmem with h1 | h2
      · have : ℓ ∈ compProj j (boughtCover preAns) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        rw [hdisj_pre] at this; exact absurd this (Finset.notMem_empty _)
      · exact ⟨ℓ, (mem_boughtCover_map_compLift_iff j curAns ℓ).mp h2, he'⟩
    · rintro ⟨ℓ, hℓ, he⟩
      exact ⟨(j, ℓ),
        Finset.mem_union_right _ ((mem_boughtCover_map_compLift_iff j curAns ℓ).mpr hℓ),
        Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  have hlazy_pre : IsLazySetCoverRIA (treeSetCoverInst m (2 ^ (m + 1) - 1) le_rfl) A_pre O_pre := by
    intro curReqs e futReqs curAns
    constructor
    · intro hcov
      obtain ⟨hA, hO⟩ := (hlazy (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
        (futReqs.map (Prod.mk j)) (preAns ++ curAns.map (compLift j))).1
        ((hcov_iff_pre curAns e).mpr hcov)
      exact ⟨by
        dsimp only [A_pre]; rw [hA]; ext x
        simp [PMF.pure_apply, compProj],
        by
        dsimp only [O_pre]; rw [hO]; ext x
        simp [PMF.pure_apply, compProj]⟩
    · intro hncov
      have hncov' : ¬ (forestSetCoverInst R m).IsCovered
          (boughtCover (preAns ++ curAns.map (compLift j))) (j, e) :=
        fun h => hncov ((hcov_iff_pre curAns e).mp h)
      obtain ⟨hA, hO⟩ := (hlazy (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
        (futReqs.map (Prod.mk j)) (preAns ++ curAns.map (compLift j))).2 hncov'
      have hsub_proj : ∀ S, S ⊆ (forestSetCoverInst R m).coveringSets (j, e) →
          compProj j S ⊆ (treeSetCoverInst m (2 ^ (m + 1) - 1) le_rfl).coveringSets e := by
        intro S hS ℓ hℓ
        simp only [compProj, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        have hcov := hS hℓ
        rw [SetCoverInstance.mem_coveringSets_iff] at hcov
        simp only [forestSetCoverInst, Finset.mem_image] at hcov
        rcases hcov with ⟨e', he', hEq⟩
        rcases Prod.mk.inj hEq with ⟨_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩
      constructor
      · intro S hS; rw [PMF.mem_support_map_iff] at hS
        rcases hS with ⟨S', hS', rfl⟩; exact hsub_proj S' (hA S' hS')
      · intro S hS; rw [PMF.mem_support_map_iff] at hS
        rcases hS with ⟨S', hS', rfl⟩; exact hsub_proj S' (hO S' hS')
  have hrun_couple : ∀ (remReqs curReqs : List (Fin (2 ^ (m + 1) - 1)))
      (curAns : List (Finset (Fin (2 ^ m)))),
      (runFrom A_pre O_pre α hα0 hα1 curReqs remReqs curAns).map
        (fun ans => preAns ++ ans.map (compLift j)) =
      runFrom A O α hα0 hα1 (preReqs ++ curReqs.map (Prod.mk j))
        (remReqs.map (Prod.mk j)) (preAns ++ curAns.map (compLift j)) := by
    intro remReqs
    induction remReqs with
    | nil => intro curReqs curAns; simp [runFrom_nil]
    | cons e rest ih_r =>
      intro curReqs curAns
      simp only [List.map_cons, runFrom_cons, PMF.map_bind]
      have hstep_lift :
          (mixPMF α hα0 hα1 (O_pre.oracleStep curReqs e rest curAns)
            (A_pre.randStep curReqs e curAns)).map (compLift j) =
          mixPMF α hα0 hα1
            (O.oracleStep (preReqs ++ curReqs.map (Prod.mk j)) (j, e) (rest.map (Prod.mk j))
              (preAns ++ curAns.map (compLift j)))
            (A.randStep (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
              (preAns ++ curAns.map (compLift j))) := by
        have hmap_mix : ∀ (μ ν : PMF (Finset (Fin R × Fin (2 ^ m)))),
            (∀ S ∈ μ.support, compLift j (compProj j S) = S) →
            (∀ S ∈ ν.support, compLift j (compProj j S) = S) →
            (mixPMF α hα0 hα1 (μ.map (compProj j)) (ν.map (compProj j))).map (compLift j) =
              mixPMF α hα0 hα1 μ ν := by
          intro μ ν hμ hν
          ext S
          simp only [PMF.map_apply, mixPMF_apply]
          have hsum_id : ∀ (ρ : PMF (Finset (Fin R × Fin (2 ^ m)))),
              (∀ T ∈ ρ.support, compLift j (compProj j T) = T) →
              (∑' a, if S = compLift j a then (∑' T, if a = compProj j T then ρ T else 0)
                else 0) = ρ S := by
            intro ρ hρ
            have hrew : (∑' a, if S = compLift j a then
                (∑' T, if a = compProj j T then ρ T else 0) else 0) =
                ∑' T, if S = compLift j (compProj j T) then ρ T else 0 := by
              trans ∑' a, ∑' T, if S = compLift j a ∧ a = compProj j T then ρ T else 0
              · refine tsum_congr fun a => ?_; split_ifs with hSa <;> simp [hSa]
              · rw [tsum_comm]
                refine tsum_congr fun T => ?_
                rw [tsum_eq_single (compProj j T) (fun a ha => by simp [ha])]; simp
            rw [hrew]
            trans ∑' T, if S = T then ρ T else 0
            · refine tsum_congr fun T => ?_
              by_cases hT : T ∈ ρ.support
              · rw [hρ T hT]
              · have h0 : ρ T = 0 := by simpa [PMF.mem_support_iff] using hT
                simp [h0]
            · rw [tsum_eq_single S (fun T hT => by simp [Ne.symm hT])]; simp
          trans ENNReal.ofReal α * (∑' a, if S = compLift j a then
                (∑' T, if a = compProj j T then μ T else 0) else 0) +
              ENNReal.ofReal (1 - α) * (∑' a, if S = compLift j a then
                (∑' T, if a = compProj j T then ν T else 0) else 0)
          · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
            refine tsum_congr fun a => ?_
            by_cases hSa : S = compLift j a
            · simp only [hSa, ↓reduceIte]
              congr 1 <;> congr 1 <;>
                exact tsum_congr fun T => by by_cases hT : a = compProj j T <;> simp [hT]
            · simp [hSa]
          · rw [hsum_id μ hμ, hsum_id ν hν]
        have hfix : ∀ (ρ : PMF (Finset (Fin R × Fin (2 ^ m)))),
            (∀ S ∈ ρ.support, S ⊆ (forestSetCoverInst R m).coveringSets (j, e)) →
            ∀ S ∈ ρ.support, compLift j (compProj j S) = S := by
          intro ρ hρ S hS; ext ⟨i, ℓ⟩
          simp only [compLift, compProj, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨ℓ', hℓ', hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hℓ'
          · intro hmem
            have hcov := hρ S hS hmem
            rw [SetCoverInstance.mem_coveringSets_iff] at hcov
            simp only [forestSetCoverInst, Finset.mem_image] at hcov
            rcases hcov with ⟨_, _, hEq⟩
            have hi : i = j := congrArg Prod.fst hEq
            subst hi; exact ⟨ℓ, hmem, rfl⟩
        have hsub_all :
            (∀ S ∈ (A.randStep (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
                (preAns ++ curAns.map (compLift j))).support,
              S ⊆ (forestSetCoverInst R m).coveringSets (j, e)) ∧
            (∀ S ∈ (O.oracleStep (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
                (rest.map (Prod.mk j)) (preAns ++ curAns.map (compLift j))).support,
              S ⊆ (forestSetCoverInst R m).coveringSets (j, e)) := by
          by_cases hcov : (forestSetCoverInst R m).IsCovered
              (boughtCover (preAns ++ curAns.map (compLift j))) (j, e)
          · obtain ⟨hA, hO⟩ := (hlazy (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
              (rest.map (Prod.mk j)) (preAns ++ curAns.map (compLift j))).1 hcov
            rw [hA, hO]
            exact ⟨fun S hS => by
                     simp only [PMF.support_pure, Set.mem_singleton_iff] at hS
                     subst hS; exact Finset.empty_subset _,
                   fun S hS => by
                     simp only [PMF.support_pure, Set.mem_singleton_iff] at hS
                     subst hS; exact Finset.empty_subset _⟩
          · exact (hlazy (preReqs ++ curReqs.map (Prod.mk j)) (j, e)
              (rest.map (Prod.mk j)) (preAns ++ curAns.map (compLift j))).2 hcov
        exact hmap_mix _ _ (hfix _ hsub_all.2) (hfix _ hsub_all.1)
      rw [← hstep_lift, PMF.bind_map]
      congr 1; funext a
      have hrec := ih_r (curReqs ++ [e]) (curAns ++ [a])
      simpa [List.map_append, List.append_assoc] using hrec
  have hfeas_pre : ∀ x : Fin (2 ^ m), ∀ pre, pre <+: treeRootPath m (2 ^ (m + 1) - 1) le_rfl x →
      ∀ ans ∈ (runDist A_pre O_pre α hα0 hα1 pre).support,
        (treeSetCoverInst m (2 ^ (m + 1) - 1) le_rfl).IsFeasibleCover pre (boughtCover ans) := by
    intro x pre hpre ans hans
    have hmid_sup : preAns ++ ans.map (compLift j) ∈
        (runFrom A O α hα0 hα1 preReqs (pre.map (Prod.mk j)) preAns).support := by
      have hc := hrun_couple pre [] []
      simp only [List.map_nil, List.append_nil] at hc
      rw [← hc]
      have hans' : ans ∈ (runFrom A_pre O_pre α hα0 hα1 [] pre []).support := by
        rwa [← runDist_eq_runFrom]
      rw [PMF.mem_support_map_iff]
      exact ⟨ans, hans', rfl⟩
    have hf := hfeas_mid x pre hpre (preAns ++ ans.map (compLift j)) hmid_sup
    intro e he
    exact (hcov_iff_pre ans e).mp (hf (j, e) (List.mem_map.mpr ⟨e, he, rfl⟩))
  have htree := tree_avg_bought_ge_treeE m (2 ^ (m + 1) - 1) le_rfl A_pre O_pre hlazy_pre
    hα0 hα1 hfeas_pre
  refine htree.trans (Finset.sum_le_sum fun x _ => ?_)
  have hc := hrun_couple (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x) [] []
  simp only [List.map_nil, List.append_nil] at hc
  rw [← hc, runDist_eq_runFrom]
  have htsum_map : ∀ (μ : PMF (List (Finset (Fin (2 ^ m)))))
      (g : List (Finset (Fin R × Fin (2 ^ m))) → ℝ≥0∞),
      (∑' y, μ.map (fun ans => preAns ++ ans.map (compLift j)) y * g y) =
      ∑' ans, μ ans * g (preAns ++ ans.map (compLift j)) := by
    intro μ g
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun ans => ?_
    rw [tsum_eq_single (preAns ++ ans.map (compLift j)) (fun y hy => by simp [hy])]; simp
  rw [htsum_map]
  refine tsum_le_tsum fun ans => mul_le_mul_right ?_ _
  have hcard_le : (boughtCover ans).card ≤
      (compProj j (boughtCover (preAns ++ ans.map (compLift j)))).card := by
    refine Finset.card_le_card fun ℓ hℓ => ?_
    simp only [compProj, Finset.mem_filter, Finset.mem_univ, true_and, boughtCover_append]
    exact Finset.mem_union_right _ ((mem_boughtCover_map_compLift_iff j ans ℓ).mpr hℓ)
  exact_mod_cast hcard_le

/-- **Phase-local companion to Theorem `thm:lb_setcover` (`main.tex:872-892`)**:
Under the phase-locality condition `IsPhaseLocalOracle` asserted at `main.tex:881,885` (advice in
phase `j` depends only on requests within phase `j`), ANY family of lazy, randomness-oblivious
algorithms achieving a uniform competitive ratio `c` with finite additive constant `b ≠ ⊤` across
all finite `R`-tree instances of maximum element degree `≤ d` must satisfy
`min ((1 / 2) * Real.log d) (1 / (2 * α)) ≤ c`.
(Contrast `Papers.arxiv_2302_05366.LowerBoundsSetCover.not_setCover_lower_bound`, which refutes
`thm:lb_setcover` without phase locality via cross-phase answer encoding.) -/
theorem setCover_lower_bound_phase_local {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {c b : ℝ≥0∞} (hb : b ≠ ⊤)
    (huni : ∀ (R m : ℕ), 2 ^ m ≤ d →
      ∃ (A : PMFRIAAlg (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m))))
        (O : PMFOracle (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m)))),
        IsLazySetCoverRIA (forestSetCoverInst R m) A O ∧
        IsPhaseLocalOracle R m O ∧
        ∀ σ, expectedCost (setCoverGame (forestSetCoverInst R m)) A O α hα0 hα1 σ ≤
          c * (setCoverGame (forestSetCoverInst R m)).optCost σ + b) :
    min (ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (d : ℝ))) (1 / (2 * ENNReal.ofReal α)) ≤ c := by
  by_cases hc : c = ⊤
  · subst hc; exact le_top
  set m : ℕ := Nat.log 2 d
  have hm_le : 2 ^ m ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hE_le_c : ENNReal.ofReal (treeE α m) ≤ c := by
    have hR_bound : ∀ R : ℕ, 1 ≤ R →
        (R : ℝ≥0∞) * ENNReal.ofReal (treeE α m) ≤ (R : ℝ≥0∞) * c + b := by
      intro R hR
      obtain ⟨A, O, hlazy, hloc, hcomp⟩ := huni R m hm_le
      have hfeas_any : ∀ (σ : List (Fin R × Fin (2 ^ (m + 1) - 1))),
          (setCoverGame (forestSetCoverInst R m)).optCost σ ≤ R →
          ∀ ans ∈ (runDist A O α hα0 hα1 σ).support,
            (forestSetCoverInst R m).IsFeasibleCover σ (boughtCover ans) := by
        intro σ hopt ans hans
        by_contra hnot
        have hlt : expectedCost (setCoverGame (forestSetCoverInst R m)) A O α hα0 hα1 σ < ⊤ := by
          refine lt_of_le_of_lt ((hcomp σ).trans (add_le_add (mul_le_mul_right hopt c) le_rfl)) ?_
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc)
            (ENNReal.natCast_lt_top R), lt_top_iff_ne_top.mpr hb⟩
        have hpos : runDist A O α hα0 hα1 σ ans ≠ 0 := (PMF.mem_support_iff _ _).mp hans
        have htop : expectedCost (setCoverGame (forestSetCoverInst R m)) A O α hα0 hα1 σ = ⊤ := by
          rw [expectedCost_eq_tsum, eq_top_iff]
          calc (⊤ : ℝ≥0∞) = runDist A O α hα0 hα1 σ ans * ⊤ := (ENNReal.mul_top hpos).symm
            _ = runDist A O α hα0 hα1 σ ans *
                  (setCoverGame (forestSetCoverInst R m)).cost σ ans := by
                rw [setCoverGame_cost_of_not_feasible _ hnot]
            _ ≤ ∑' x, runDist A O α hα0 hα1 σ x *
                  (setCoverGame (forestSetCoverInst R m)).cost σ x :=
                le_tsum (fun x => runDist A O α hα0 hα1 σ x *
                  (setCoverGame (forestSetCoverInst R m)).cost σ x) ans
        exact hlt.ne htop
      have hphase_avg : ∀ j : Fin R,
          ((2 ^ m : ℝ≥0∞) ^ R) * ENNReal.ofReal (treeE α m) ≤
          ∑ ℓ : Fin R → Fin (2 ^ m), ∑' ans,
            runDist A O α hα0 hα1 (forestPath R m ℓ) ans *
              ((compProj j (boughtCover ans)).card : ℝ≥0∞) := by
        intro j
        let splitEquiv : (Fin R → Fin (2 ^ m)) ≃
            (Fin (2 ^ m) × ({i : Fin R // i ≠ j} → Fin (2 ^ m))) :=
          { toFun := fun ℓ => (ℓ j, fun i => ℓ i.1)
            invFun := fun p i => if h : i = j then p.1 else p.2 ⟨i, h⟩
            left_inv := fun ℓ => by funext i; by_cases h : i = j <;> simp [h]
            right_inv := fun p => by
              ext
              · simp
              · rename_i i; simp [i.2] }
        rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type_right]
        have hcard_rest :
            Fintype.card ({i : Fin R // i ≠ j} → Fin (2 ^ m)) = (2 ^ m) ^ (R - 1) := by
          have hcard_eq : Fintype.card {i : Fin R // i = j} = 1 := Fintype.card_unique
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
            Fintype.card_fin, hcard_eq]
        calc ((2 ^ m : ℝ≥0∞) ^ R) * ENNReal.ofReal (treeE α m)
            = ∑ _r : ({i : Fin R // i ≠ j} → Fin (2 ^ m)),
                (2 ^ m : ℝ≥0∞) * ENNReal.ofReal (treeE α m) := by
              rw [Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul, ← mul_assoc,
                Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ, Nat.sub_add_cancel hR]
          _ ≤ ∑ r : ({i : Fin R // i ≠ j} → Fin (2 ^ m)), ∑ x : Fin (2 ^ m), ∑' ans,
                runDist A O α hα0 hα1 (forestPath R m (splitEquiv.symm (x, r))) ans *
                  ((compProj j (boughtCover ans)).card : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hfin_split : List.finRange R =
                  (List.finRange R).take j.val ++ j :: (List.finRange R).drop (j.val + 1) := by
                have hjlt : j.val < (List.finRange R).length := by simp [j.isLt]
                have hget : (List.finRange R)[j.val]'hjlt = j := by simp
                conv_lhs => rw [← List.take_append_drop j.val (List.finRange R)]
                rw [List.drop_eq_getElem_cons hjlt, hget]
              have hpre_ne : ∀ i ∈ (List.finRange R).take j.val, i ≠ j := by
                intro i hi hEq; subst i
                rcases List.mem_iff_getElem.mp hi with ⟨t, ht, hgt⟩
                have htlt : t < j.val := by
                  have := List.length_take_le j.val (List.finRange R); omega
                have hval : (List.finRange R)[t]'(by simp; omega) = j := by
                  simpa [List.getElem_take] using hgt
                have : t = j.val := by have := congrArg Fin.val hval; simpa using this
                omega
              have hpost_ne : ∀ i ∈ (List.finRange R).drop (j.val + 1), i ≠ j := by
                intro i hi hEq; subst i
                rcases List.mem_iff_getElem.mp hi with ⟨t, ht, hgt⟩
                have hval : (List.finRange R)[j.val + 1 + t]'(by
                    simp only [List.length_drop, List.length_finRange] at ht; simp; omega) = j := by
                  simpa [List.getElem_drop] using hgt
                have : j.val + 1 + t = j.val := by have := congrArg Fin.val hval; simpa using this
                omega
              let preReqs : List (Fin R × Fin (2 ^ (m + 1) - 1)) :=
                ((List.finRange R).take j.val).flatMap fun i =>
                  if h : i = j then []
                  else (treeRootPath m (2 ^ (m + 1) - 1) le_rfl (r ⟨i, h⟩)).map (Prod.mk i)
              let postReqs : List (Fin R × Fin (2 ^ (m + 1) - 1)) :=
                ((List.finRange R).drop (j.val + 1)).flatMap fun i =>
                  if h : i = j then []
                  else (treeRootPath m (2 ^ (m + 1) - 1) le_rfl (r ⟨i, h⟩)).map (Prod.mk i)
              have hpath_eq : ∀ x : Fin (2 ^ m),
                  forestPath R m (splitEquiv.symm (x, r)) =
                    preReqs ++ (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j) ++
                      postReqs := by
                intro x; dsimp only [forestPath]
                conv_lhs => rw [hfin_split]
                simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
                have h1 : ((List.finRange R).take j.val).flatMap (fun i =>
                    (treeRootPath m (2 ^ (m + 1) - 1) le_rfl
                      (splitEquiv.symm (x, r) i)).map (Prod.mk i)) = preReqs := by
                  refine List.flatMap_congr fun i hi => ?_; simp [splitEquiv, hpre_ne i hi]
                have h2 : ((List.finRange R).drop (j.val + 1)).flatMap (fun i =>
                    (treeRootPath m (2 ^ (m + 1) - 1) le_rfl
                      (splitEquiv.symm (x, r) i)).map (Prod.mk i)) = postReqs := by
                  refine List.flatMap_congr fun i hi => ?_; simp [splitEquiv, hpost_ne i hi]
                have hmid : splitEquiv.symm (x, r) j = x := by simp [splitEquiv]
                rw [h1, h2, hmid]
              have hpre_fst : ∀ p ∈ preReqs, p.1 ≠ j := by
                intro p hp; simp only [preReqs, List.mem_flatMap] at hp
                rcases hp with ⟨i, hi, hp'⟩
                have hne := hpre_ne i hi
                simp only [hne, ↓reduceDIte, List.mem_map] at hp'
                rcases hp' with ⟨_, _, rfl⟩; exact hne
              have hpost_fst : ∀ p ∈ postReqs, p.1 ≠ j := by
                intro p hp; simp only [postReqs, List.mem_flatMap] at hp
                rcases hp with ⟨i, hi, hp'⟩
                have hne := hpost_ne i hi
                simp only [hne, ↓reduceDIte, List.mem_map] at hp'
                rcases hp' with ⟨_, _, rfl⟩; exact hne
              have hfact1 : ∀ x : Fin (2 ^ m),
                  runDist A O α hα0 hα1 (forestPath R m (splitEquiv.symm (x, r))) =
                    (runFrom A O α hα0 hα1 [] preReqs []).bind fun preAns =>
                      (runFrom A O α hα0 hα1 preReqs
                        ((treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                        preAns).bind fun midAns =>
                          runFrom A O α hα0 hα1
                            (preReqs ++ (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                            postReqs midAns := by
                intro x; rw [hpath_eq x, runDist_eq_runFrom, List.append_assoc]
                have hind1 : ∀ pre req suf ans, pre ++ req :: suf = preReqs →
                    O.oracleStep ([] ++ pre) req
                      (suf ++ ((treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j) ++
                        postReqs)) ans =
                    O.oracleStep ([] ++ pre) req suf ans := by
                  intro pre req suf ans hpre_eq
                  have hreq_ne : req.1 ≠ j := hpre_fst req (hpre_eq ▸ by simp)
                  rcases req with ⟨i, e⟩
                  refine hloc ([] ++ pre) i e _ _ ans ?_
                  refine takeWhile_append_of_head_ne (fun z => decide (z.1 = i)) suf _ ?_
                  intro z hz
                  have hne_cur : (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j) ≠ [] :=
                    by simp [treeRootPath_ne_nil]
                  have hz_head : z ∈ ((treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map
                      (Prod.mk j)).head? := by
                    cases hL : (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j) with
                    | nil => exact absurd hL hne_cur
                    | cons a tl => rw [hL] at hz; simpa using hz
                  have hz_mem := List.mem_of_mem_head? hz_head
                  simp only [List.mem_map] at hz_mem
                  rcases hz_mem with ⟨_, _, rfl⟩
                  simp only [decide_eq_false_iff_not]; exact hreq_ne.symm
                rw [runFrom_append_of_indep A O hα0 hα1 preReqs _ [] [] hind1]
                congr 1; funext preAns; simp only [List.nil_append]
                have hind2 : ∀ pre req suf ans,
                    pre ++ req :: suf =
                      (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j) →
                    O.oracleStep (preReqs ++ pre) req (suf ++ postReqs) ans =
                      O.oracleStep (preReqs ++ pre) req suf ans := by
                  intro pre req suf ans hcur_eq
                  have hreq_mem : req ∈ (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map
                      (Prod.mk j) := hcur_eq ▸ by simp
                  simp only [List.mem_map] at hreq_mem
                  rcases hreq_mem with ⟨e, _, rfl⟩
                  refine hloc (preReqs ++ pre) j e _ _ ans ?_
                  refine takeWhile_append_of_head_ne (fun z => decide (z.1 = j)) suf postReqs ?_
                  intro z hz
                  simp only [decide_eq_false_iff_not]
                  exact hpost_fst z (List.mem_of_mem_head? hz)
                exact runFrom_append_of_indep A O hα0 hα1 _ postReqs preReqs preAns hind2
              have hswap_pre : ∀ (f : Fin (2 ^ m) → List (Finset (Fin R × Fin (2 ^ m))) → ℝ≥0∞),
                  (∑ x : Fin (2 ^ m), ∑' preAns, f x preAns) =
                    ∑' preAns, ∑ x : Fin (2 ^ m), f x preAns := by
                intro f
                have : ∀ s : Finset (Fin (2 ^ m)),
                    (∑ x ∈ s, ∑' preAns, f x preAns) = ∑' preAns, ∑ x ∈ s, f x preAns := by
                  intro s; induction s using Finset.induction_on with
                  | empty => simp
                  | insert a s ha ihs => simp only [Finset.sum_insert ha, tsum_add, ihs]
                exact this Finset.univ
              have hmono_post : ∀ x midAns,
                  (compProj j (boughtCover midAns)).card ≤
                  ∑' ans, runFrom A O α hα0 hα1
                    (preReqs ++ (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                    postReqs midAns ans * ((compProj j (boughtCover ans)).card : ℝ≥0∞) := by
                intro x midAns
                calc ((compProj j (boughtCover midAns)).card : ℝ≥0∞)
                    = ∑' ans, runFrom A O α hα0 hα1
                        (preReqs ++ (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                        postReqs midAns ans *
                        ((compProj j (boughtCover midAns)).card : ℝ≥0∞) := by simp
                  _ ≤ _ := by
                    refine tsum_le_tsum fun ans => ?_
                    by_cases hs : ans ∈ (runFrom A O α hα0 hα1
                        (preReqs ++ (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                        postReqs midAns).support
                    · rcases (length_mem_support_runFrom A O α hα0 hα1 _ _ _ ans hs).2 with
                        ⟨tail, rfl⟩
                      refine mul_le_mul_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) _
                      intro ℓ hℓ
                      simp only [compProj, Finset.mem_filter, Finset.mem_univ, true_and,
                        boughtCover_append] at hℓ ⊢
                      exact Finset.mem_union_left _ hℓ
                    · have h0 : runFrom A O α hα0 hα1
                          (preReqs ++ (treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                          postReqs midAns ans = 0 := by
                        simpa [PMF.mem_support_iff] using hs
                      simp [h0]
              have hstep_r : ∀ x : Fin (2 ^ m),
                  (∑' preAns, runFrom A O α hα0 hα1 [] preReqs [] preAns *
                    ∑' midAns, runFrom A O α hα0 hα1 preReqs
                      ((treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                      preAns midAns * ((compProj j (boughtCover midAns)).card : ℝ≥0∞)) ≤
                  ∑' ans, runDist A O α hα0 hα1 (forestPath R m (splitEquiv.symm (x, r))) ans *
                    ((compProj j (boughtCover ans)).card : ℝ≥0∞) := by
                intro x
                rw [hfact1 x, tsum_bind_mul_pl]
                refine tsum_le_tsum fun preAns => mul_le_mul_right ?_ _
                rw [tsum_bind_mul_pl]
                exact tsum_le_tsum fun midAns => mul_le_mul_right (hmono_post x midAns) _
              calc (2 ^ m : ℝ≥0∞) * ENNReal.ofReal (treeE α m)
                  = ∑' preAns, runFrom A O α hα0 hα1 [] preReqs [] preAns *
                      ((2 ^ m : ℝ≥0∞) * ENNReal.ofReal (treeE α m)) := by simp
                _ ≤ ∑' preAns, ∑ x : Fin (2 ^ m),
                      runFrom A O α hα0 hα1 [] preReqs [] preAns *
                      ∑' midAns, runFrom A O α hα0 hα1 preReqs
                        ((treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                        preAns midAns * ((compProj j (boughtCover midAns)).card : ℝ≥0∞) := by
                    refine tsum_le_tsum fun preAns => ?_
                    rw [← Finset.mul_sum]
                    by_cases hps : preAns ∈ (runFrom A O α hα0 hα1 [] preReqs []).support
                    · refine mul_le_mul_right ?_ _
                      refine forest_single_phase_cond_lb j A O hlazy hα0 hα1 preReqs preAns
                        (compProj_boughtCover_empty_of_ne j A O hlazy hα0 hα1 preReqs [] []
                          hpre_fst (by rw [boughtCover_nil]; simp [compProj]) preAns hps) ?_
                      intro x pre hpre midAns hmid_sup
                      have hfull_sup : midAns ∈
                          (runDist A O α hα0 hα1 (preReqs ++ pre.map (Prod.mk j))).support := by
                        rw [runDist_eq_runFrom]
                        have hind : ∀ p req suf a', p ++ req :: suf = preReqs →
                            O.oracleStep ([] ++ p) req (suf ++ pre.map (Prod.mk j)) a' =
                              O.oracleStep ([] ++ p) req suf a' := by
                          intro p req suf a' hp
                          have hreq_ne : req.1 ≠ j := hpre_fst req (hp ▸ by simp)
                          rcases req with ⟨i, e⟩
                          refine hloc ([] ++ p) i e _ _ a' ?_
                          refine takeWhile_append_of_head_ne (fun z => decide (z.1 = i)) suf _ ?_
                          intro z hz
                          have hz_mem := List.mem_of_mem_head? hz
                          simp only [List.mem_map] at hz_mem
                          rcases hz_mem with ⟨_, _, rfl⟩
                          simp [hreq_ne.symm]
                        rw [runFrom_append_of_indep A O hα0 hα1 preReqs (pre.map (Prod.mk j))
                          [] [] hind, PMF.mem_support_bind_iff]
                        exact ⟨preAns, hps, by simpa using hmid_sup⟩
                      have hopt_le : (setCoverGame (forestSetCoverInst R m)).optCost
                          (preReqs ++ pre.map (Prod.mk j)) ≤ R := by
                        have hsub_fp : ∀ z ∈ preReqs ++ pre.map (Prod.mk j),
                            z ∈ forestPath R m (splitEquiv.symm (x, r)) := by
                          intro z hz; rw [hpath_eq x]
                          rcases List.mem_append.mp hz with h1 | h2
                          · exact List.mem_append_left _ (List.mem_append_left _ h1)
                          · simp only [List.mem_map] at h2
                            rcases h2 with ⟨e, he, rfl⟩
                            exact List.mem_append_left _ (List.mem_append_right _
                              (List.mem_map.mpr ⟨e, hpre.subset he, rfl⟩))
                        rw [setCoverGame_optCost_eq]
                        have hcov_fp := ((forestSetCoverInst R m).optCover_spec
                          (forestPath R m (splitEquiv.symm (x, r)))).1
                        have hcov_sub : (forestSetCoverInst R m).IsFeasibleCover
                            (preReqs ++ pre.map (Prod.mk j))
                            ((forestSetCoverInst R m).optCover
                              (forestPath R m (splitEquiv.symm (x, r)))) :=
                          fun z hz => hcov_fp z (hsub_fp z hz)
                        have hle1 := ((forestSetCoverInst R m).optCover_spec _).2 _ hcov_sub
                        have hle2 := optCost_forestPath_le R m (splitEquiv.symm (x, r))
                        rw [setCoverGame_optCost_eq] at hle2
                        exact (Nat.cast_le.mpr hle1).trans hle2
                      have hfb := hfeas_any (preReqs ++ pre.map (Prod.mk j)) hopt_le midAns
                        hfull_sup
                      intro z hz; exact hfb z (List.mem_append_right _ hz)
                    · have h0 : runFrom A O α hα0 hα1 [] preReqs [] preAns = 0 := by
                        simpa [PMF.mem_support_iff] using hps
                      simp [h0]
                _ = ∑ x : Fin (2 ^ m), ∑' preAns,
                      runFrom A O α hα0 hα1 [] preReqs [] preAns *
                      ∑' midAns, runFrom A O α hα0 hα1 preReqs
                        ((treeRootPath m (2 ^ (m + 1) - 1) le_rfl x).map (Prod.mk j))
                        preAns midAns * ((compProj j (boughtCover midAns)).card : ℝ≥0∞) :=
                    (hswap_pre _).symm
                _ ≤ _ := Finset.sum_le_sum fun x _ => hstep_r x
      have htot_lb : (R : ℝ≥0∞) * (((2 ^ m : ℝ≥0∞) ^ R) * ENNReal.ofReal (treeE α m)) ≤
          ∑ ℓ : Fin R → Fin (2 ^ m),
            expectedCost (setCoverGame (forestSetCoverInst R m)) A O α hα0 hα1
              (forestPath R m ℓ) := by
        calc (R : ℝ≥0∞) * (((2 ^ m : ℝ≥0∞) ^ R) * ENNReal.ofReal (treeE α m))
            = ∑ _j : Fin R, (((2 ^ m : ℝ≥0∞) ^ R) * ENNReal.ofReal (treeE α m)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ j : Fin R, ∑ ℓ : Fin R → Fin (2 ^ m), ∑' ans,
                runDist A O α hα0 hα1 (forestPath R m ℓ) ans *
                  ((compProj j (boughtCover ans)).card : ℝ≥0∞) :=
              Finset.sum_le_sum fun j _ => hphase_avg j
          _ = ∑ ℓ : Fin R → Fin (2 ^ m), ∑' ans,
                runDist A O α hα0 hα1 (forestPath R m ℓ) ans *
                  ((boughtCover ans).card : ℝ≥0∞) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              have hswap_j : ∀ (s : Finset (Fin R))
                  (f : Fin R → List (Finset (Fin R × Fin (2 ^ m))) → ℝ≥0∞),
                  (∑ j ∈ s, ∑' ans, f j ans) = ∑' ans, ∑ j ∈ s, f j ans := by
                intro s f; induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ihs => simp only [Finset.sum_insert ha, tsum_add, ihs]
              rw [hswap_j]
              refine tsum_congr fun ans => ?_
              rw [← Finset.mul_sum, ← Nat.cast_sum, card_compProj_sum]
          _ ≤ _ := by
              refine Finset.sum_le_sum fun ℓ _ => ?_
              rw [expectedCost_eq_tsum]
              refine tsum_le_tsum fun ans =>
                mul_le_mul_right (card_boughtCover_le_setCoverGame_cost _ _ _) _
      have htot_ub : (∑ ℓ : Fin R → Fin (2 ^ m),
            expectedCost (setCoverGame (forestSetCoverInst R m)) A O α hα0 hα1
              (forestPath R m ℓ)) ≤
          ((2 ^ m : ℝ≥0∞) ^ R) * ((R : ℝ≥0∞) * c + b) := by
        calc _ ≤ ∑ _ℓ : Fin R → Fin (2 ^ m), ((R : ℝ≥0∞) * c + b) := by
              refine Finset.sum_le_sum fun ℓ _ => (hcomp (forestPath R m ℓ)).trans ?_
              rw [mul_comm (R : ℝ≥0∞) c]
              exact add_le_add (mul_le_mul_right (optCost_forestPath_le R m ℓ) c) le_rfl
          _ = ((2 ^ m : ℝ≥0∞) ^ R) * ((R : ℝ≥0∞) * c + b) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hcomb := htot_lb.trans htot_ub
      rw [mul_left_comm (R : ℝ≥0∞) ((2 ^ m : ℝ≥0∞) ^ R)] at hcomb
      have h2_ne0 : ((2 ^ m : ℝ≥0∞) ^ R) ≠ 0 := by positivity
      have h2_top : ((2 ^ m : ℝ≥0∞) ^ R) ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))
      exact (ENNReal.mul_le_mul_iff_right h2_ne0 h2_top).mp hcomb
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < ENNReal.ofReal (treeE α m) - c := tsub_pos_of_lt hlt
    have hdiff_ne0 : ENNReal.ofReal (treeE α m) - c ≠ 0 := hdiff_pos.ne'
    have hdiff_top : ENNReal.ofReal (treeE α m) - c ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top tsub_le_self
    set δ : ℝ := (ENNReal.ofReal (treeE α m) - c).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hdiff_ne0 hdiff_top
    set R : ℕ := Nat.floor (b.toReal / δ) + 1
    have hR1 : 1 ≤ R := Nat.succ_le_succ (Nat.zero_le _)
    have hR_gt : b.toReal < (R : ℝ) * δ := by
      have h1 : b.toReal / δ < (R : ℝ) := by
        simpa [R, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (b.toReal / δ)
      exact (div_lt_iff₀ hδ_pos).mp h1
    have hRb : b < (R : ℝ≥0∞) * (ENNReal.ofReal (treeE α m) - c) := by
      have h1 : ENNReal.ofReal b.toReal < ENNReal.ofReal ((R : ℝ) * δ) :=
        (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) hδ_pos)).mpr hR_gt
      rwa [ENNReal.ofReal_toReal hb, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hdiff_top] at h1
    have hstep := hR_bound R hR1
    have hEq : (R : ℝ≥0∞) * ENNReal.ofReal (treeE α m) =
        (R : ℝ≥0∞) * c + (R : ℝ≥0∞) * (ENNReal.ofReal (treeE α m) - c) := by
      rw [← mul_add, add_tsub_cancel_of_le hlt.le]
    rw [hEq] at hstep
    have hRc_top : (R : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top R) hc
    exact not_lt_of_ge ((ENNReal.add_le_add_iff_left hRc_top).mp hstep) hRb
  by_cases hd2 : d < 2
  · have hd1 : d = 1 := by omega
    subst hd1
    have hlog1 : Real.log (1 : ℝ) = 0 := Real.log_one
    simp [hlog1]
  · push Not at hd2
    have hm1 : 1 ≤ m := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
    have hd_lt : (d : ℝ) ≤ ((2 : ℝ) ^ (m + 2)) := by
      have h1 : d < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
      have h2 : 2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (show d ≤ 2 ^ (m + 2) by omega)
    have hlog_le : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤
        (1 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : Real.log (d : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 2)) :=
        Real.log_le_log (by exact_mod_cast hd) hd_lt
      rw [Real.log_pow] at h1
      linarith
    exact (min_le_min_right _ (ENNReal.ofReal_le_ofReal hlog_le)).trans
      ((treeE_ge_min_log_inv_alpha hm1 hα0 hα1).trans hE_le_c)

/-- Non-vacuity witness for `setCover_lower_bound_phase_local`: at `d = 4` and `α = 1 / 2`, the
deterministic greedy lazy algorithm (buying all sets in `coveringSets e` on any uncovered `e`,
with identical oracle ignoring future requests) satisfies `IsLazySetCoverRIA`,
`IsPhaseLocalOracle`, and `4`-competitiveness (`b = 0`) uniformly across every `(R, m)` with
`2 ^ m ≤ 4`. -/
theorem setCover_lower_bound_phase_local_nonvacuous :
    ∀ (R m : ℕ), 2 ^ m ≤ 4 →
      ∃ (A : PMFRIAAlg (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m))))
        (O : PMFOracle (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m)))),
        IsLazySetCoverRIA (forestSetCoverInst R m) A O ∧
        IsPhaseLocalOracle R m O ∧
        ∀ σ, expectedCost (setCoverGame (forestSetCoverInst R m)) A O (1 / 2)
          (by norm_num) (by norm_num) σ ≤
          4 * (setCoverGame (forestSetCoverInst R m)).optCost σ + 0 := by
  classical
  intro R m hm
  let inst := forestSetCoverInst R m
  let stepFn : List (Fin R × Fin (2 ^ (m + 1) - 1)) → Fin R × Fin (2 ^ (m + 1) - 1) →
      List (Finset (Fin R × Fin (2 ^ m))) → Finset (Fin R × Fin (2 ^ m)) :=
    fun _ e pastAns => if inst.IsCovered (boughtCover pastAns) e then ∅ else inst.coveringSets e
  let A : PMFRIAAlg (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m))) :=
    { randStep := fun pastReqs e pastAns => PMF.pure (stepFn pastReqs e pastAns) }
  let O : PMFOracle (Fin R × Fin (2 ^ (m + 1) - 1)) (Finset (Fin R × Fin (2 ^ m))) :=
    { oracleStep := fun pastReqs e _ pastAns => PMF.pure (stepFn pastReqs e pastAns) }
  refine ⟨A, O, ?_, fun _ _ _ _ _ _ _ => rfl, ?_⟩
  · intro pastReqs e futReqs pastAns
    constructor
    · intro hcov
      exact ⟨by dsimp only [A, stepFn, inst]; simp only [hcov, ↓reduceIte],
             by dsimp only [O, stepFn, inst]; simp only [hcov, ↓reduceIte]⟩
    · intro hncov
      exact ⟨fun S hS => by
               dsimp only [A, stepFn, inst] at hS
               simp only [hncov, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hS
               rw [hS],
             fun S hS => by
               dsimp only [O, stepFn, inst] at hS
               simp only [hncov, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hS
               rw [hS]⟩
  · intro σ
    have hrun_inv : ∀ (rem past : List (Fin R × Fin (2 ^ (m + 1) - 1)))
        (pastAns : List (Finset (Fin R × Fin (2 ^ m)))) (Astar : Finset (Fin R × Fin (2 ^ m))),
        inst.IsFeasibleCover rem Astar →
        ∀ ans ∈ (runFrom A O (1 / 2) (by norm_num) (by norm_num) past rem pastAns).support,
          inst.IsFeasibleCover rem (boughtCover ans) ∧
          (boughtCover ans \ boughtCover pastAns).card ≤
            4 * (Astar \ boughtCover pastAns).card := by
      intro rem
      induction rem with
      | nil =>
        intro past pastAns Astar _ ans hans
        simp only [runFrom_nil, PMF.support_pure, Set.mem_singleton_iff] at hans
        subst hans
        exact ⟨fun _ h => by simp at h, by simp⟩
      | cons e rest ih =>
        intro past pastAns Astar hfeas ans hans
        rw [runFrom_cons, PMF.mem_support_bind_iff] at hans
        rcases hans with ⟨a, ha, hans'⟩
        have ha_eq : a = stepFn past e pastAns := by
          rw [PMF.mem_support_iff, mixPMF_apply] at ha
          by_contra hne
          simp [A, O, PMF.pure_apply, hne] at ha
        subst ha_eq
        have hrec := ih (past ++ [e]) (pastAns ++ [stepFn past e pastAns]) Astar
          (fun x hx => hfeas x (List.mem_cons_of_mem e hx)) ans hans'
        have hpref := (length_mem_support_runFrom A O (1 / 2) (by norm_num) (by norm_num)
          _ _ _ ans hans').2
        constructor
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · rcases hpref with ⟨tail, rfl⟩
            rw [boughtCover_append, boughtCover_append, boughtCover_singleton]
            by_cases hcov : inst.IsCovered (boughtCover pastAns) x
            · obtain ⟨i, hi, hix⟩ := hcov
              exact ⟨i, Finset.mem_union_left _ (Finset.mem_union_left _ hi), hix⟩
            · obtain ⟨i, hix⟩ := inst.covers_all x
              have hiS : i ∈ stepFn past x pastAns := by
                simp only [stepFn, hcov, ↓reduceIte]
                exact (inst.mem_coveringSets_iff).mpr hix
              exact ⟨i, Finset.mem_union_left _ (Finset.mem_union_right _ hiS), hix⟩
          · exact hrec.1 x hrest
        · have hsub_sdiff : boughtCover ans \ boughtCover pastAns ⊆
              (boughtCover ans \ boughtCover (pastAns ++ [stepFn past e pastAns])) ∪
              stepFn past e pastAns := by
            intro i hi
            rw [Finset.mem_sdiff] at hi
            by_cases hmem : i ∈ stepFn past e pastAns
            · exact Finset.mem_union_right _ hmem
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi.1, ?_⟩)
              rw [boughtCover_append, boughtCover_singleton, Finset.mem_union]
              rintro (h1 | h2)
              · exact hi.2 h1
              · exact hmem h2
          have hcard_split : (boughtCover ans \ boughtCover pastAns).card ≤
              (boughtCover ans \ boughtCover (pastAns ++ [stepFn past e pastAns])).card +
              (stepFn past e pastAns).card :=
            (Finset.card_le_card hsub_sdiff).trans (Finset.card_union_le _ _)
          by_cases hcov : inst.IsCovered (boughtCover pastAns) e
          · have h0 : stepFn past e pastAns = ∅ := by simp [stepFn, hcov]
            have hbc : boughtCover (pastAns ++ [stepFn past e pastAns]) = boughtCover pastAns := by
              rw [h0, boughtCover_append, boughtCover_singleton, Finset.union_empty]
            rw [hbc] at hrec hcard_split; rw [h0] at hcard_split
            simp only [Finset.card_empty, add_zero] at hcard_split
            exact hcard_split.trans hrec.2
          · have hF : stepFn past e pastAns = inst.coveringSets e := by simp [stepFn, hcov]
            have hF4 : (stepFn past e pastAns).card ≤ 4 := by
              rw [hF]
              exact ((inst.card_coveringSets_le_maxDeg e).trans
                (forestSetCoverInst_maxDeg_le R m)).trans hm
            obtain ⟨i, hiA, hie⟩ := hfeas e List.mem_cons_self
            have hi_not : i ∉ boughtCover pastAns := fun h => hcov ⟨i, h, hie⟩
            have hi_in : i ∈ boughtCover (pastAns ++ [stepFn past e pastAns]) := by
              rw [boughtCover_append, boughtCover_singleton, hF]
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hie⟩)
            have hA_drop : (Astar \ boughtCover (pastAns ++ [stepFn past e pastAns])).card + 1 ≤
                (Astar \ boughtCover pastAns).card := by
              have hsub : Astar \ boughtCover (pastAns ++ [stepFn past e pastAns]) ⊆
                  (Astar \ boughtCover pastAns).erase i := by
                intro y hy
                rw [Finset.mem_sdiff] at hy
                refine Finset.mem_erase.mpr ⟨fun h => hy.2 (h ▸ hi_in),
                  Finset.mem_sdiff.mpr ⟨hy.1, fun h => hy.2 ?_⟩⟩
                rw [boughtCover_append]; exact Finset.mem_union_left _ h
              have hle := Finset.card_le_card hsub
              have her := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hiA, hi_not⟩)
              omega
            have hrec2 := hrec.2
            omega
    rw [expectedCost_eq_tsum, setCoverGame_optCost_eq, add_zero]
    refine tsum_pmf_mul_le_of_support _ fun ans hans => ?_
    have hlen := length_mem_support_runDist A O (1 / 2) (by norm_num) (by norm_num) σ hans
    have hans' : ans ∈ (runFrom A O (1 / 2) (by norm_num) (by norm_num) [] σ []).support := by
      rwa [← runDist_eq_runFrom]
    have hinv := hrun_inv σ [] [] (inst.optCover σ) (inst.optCover_spec σ).1 ans hans'
    have hfeas : (forestSetCoverInst R m).IsFeasibleCover σ (boughtCover ans) := hinv.1
    rw [setCoverGame_cost_of_feasible _ hlen hfeas]
    have hbc0 : boughtCover ([] : List (Finset (Fin R × Fin (2 ^ m)))) = ∅ := rfl
    have hle := hinv.2
    rw [hbc0, Finset.sdiff_empty, Finset.sdiff_empty] at hle
    exact_mod_cast hle

end PhaseLocalSetCover

end Papers.arxiv_2302_05366
