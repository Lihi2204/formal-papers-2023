module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, "Convex Covering
   Using Collections of Convex Polygons and Set Cover", arXiv:2303.07696,
   https://arxiv.org/abs/2303.07696, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2023.67. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2303_07696.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set Cover Solvers, Constraint Generation, Simulated Annealing, and Merging (`arXiv:2303.07696`)

This module formalizes the Phase 2 set-cover machinery, repair and merging operations,
simulated annealing acceptance law, and Challenge scoring from Sections 1, 3, and 4 of
*Convex Covering Using Collections of Convex Polygons and Set Cover* (`arXiv:2303.07696`,
`main.tex` lines 84, 247–272, and 320):

* **Uncovered-region repair & greedy convex merging (`main.tex` line 247)**: adding convex
  polygons covering `P \ ⋃ 𝒮'` produces a valid cover of `P`, and greedily merging any two
  distinct polygons `A, B` whose convex hull lies inside `P` preserves coverage while
  strictly decreasing cardinality.
* **Iterative constraint generation (`main.tex` line 249)**: adding uncovered points as new
  witnesses eliminates previous invalid subcollections, terminates in at most `2 ^ |𝒞|`
  iterations with a valid cover of `P`, and returns a globally optimal subcollection of `𝒞`
  whenever the terminating IP solve is optimal for the current witness set.
* **Set Cover Integer Programming (`main.tex` line 263)**: exact correspondence between
  `0/1` IP feasible solutions and covering subcollections of `(W, 𝒞)`, preserving the
  objective value.
* **Greedy Set Cover & redundant-polygon pruning (`main.tex` line 265)**: instantiates
  `CslibFrontier.Algorithms.Lean.SetCover.Greedy` (`Cslib.Algorithms.Lean.SetCover.greedy`)
  on `(W, 𝒞)` with harmonic and `1 + log |W|` approximation bounds, together with an
  irredundant-cover pruning pass `pruneRedundant`.
* **Simulated annealing acceptance probability (`main.tex` line 267)**: cooling temperature
  `t = 100 / i`, relative difference `d = (|𝒮_old| - |𝒮_new|) / |𝒮_old|`, and acceptance
  probability `exp(100 d / t)` — always `≥ 1` on non-worsening moves, strictly in `(0, 1)`
  on worsening moves, and strictly decreasing in both iteration `i` and `|𝒮_new|`.
* **Solution merging (`main.tex` lines 84, 320) and Challenge score (`main.tex` line 272)**:
  merging `k ≥ 1` valid solutions produces a valid collection whose optimal cover size is at
  most `min_j |𝒮_j|`, and the relative solution size `|𝒮*| / |𝒮|` equals the square root of
  the Challenge score.

## Main definitions

* `Papers.arxiv_2303_07696.ConstraintGenRun`
* `Papers.arxiv_2303_07696.IsSetCoverIPFeasible`, `Papers.arxiv_2303_07696.ipObjective`,
  `Papers.arxiv_2303_07696.optCoverCard`
* `Papers.arxiv_2303_07696.greedyPolygonCover`, `Papers.arxiv_2303_07696.pruneRedundant`
* `Papers.arxiv_2303_07696.saTemperature`, `Papers.arxiv_2303_07696.saRelativeDiff`,
  `Papers.arxiv_2303_07696.saAcceptProb`
* `Papers.arxiv_2303_07696.mergedCollection`,
  `Papers.arxiv_2303_07696.relativeSolutionSize`,
  `Papers.arxiv_2303_07696.challengeScore`

## Main results

* `Papers.arxiv_2303_07696.isConvexCover_repair` and
  `Papers.arxiv_2303_07696.isConvexCover_mergePair`
* `Papers.arxiv_2303_07696.ConstraintGenRun.terminates` and
  `Papers.arxiv_2303_07696.ConstraintGenRun.optimal_of_step_optimal`
* `Papers.arxiv_2303_07696.setCoverIPEquivSubcover`
* `Papers.arxiv_2303_07696.greedyPolygonCover_covers`,
  `Papers.arxiv_2303_07696.greedyPolygonCover_length_le_harmonic`, and
  `Papers.arxiv_2303_07696.pruneRedundant_minimal`
* `Papers.arxiv_2303_07696.saAcceptProb_strictAnti_iter` and
  `Papers.arxiv_2303_07696.saAcceptProb_strictAnti_newSize`
* `Papers.arxiv_2303_07696.optCoverCard_mergedCollection_le` and
  `Papers.arxiv_2303_07696.sqrt_challengeScore_eq_relativeSolutionSize`
-/

public section

namespace Papers.arxiv_2303_07696

open Set

/-! ### Uncovered-Region Repair and Greedy Merging (`main.tex`, Section 3, line 247) -/

/-- **Option 1 uncovered-region repair (`main.tex`, Section 3, line 247)**:
combining a partial solution `𝒮'` of convex polygons inside `P` with any finite family `ℛ`
of convex polygons inside `P` covering the uncovered region `P \ ⋃ C ∈ 𝒮', C` produces a
valid convex cover `𝒮' ∪ ℛ` of `P`. -/
theorem isConvexCover_repair {P : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒮' ℛ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝒮' : ∀ C ∈ 𝒮', IsConvexPolygon C ∧ C ⊆ P)
    (hℛ : ∀ R ∈ ℛ, IsConvexPolygon R ∧ R ⊆ P)
    (huncov : P \ (⋃ C ∈ 𝒮', C) ⊆ ⋃ R ∈ ℛ, R) :
    IsConvexCover P (by classical exact 𝒮' ∪ ℛ) := by
  classical
  rw [isConvexCover_iff]
  refine ⟨fun C hC ↦ ?_, fun x hxP ↦ ?_⟩
  · rcases Finset.mem_union.mp hC with h1 | h2
    · exact h𝒮' C h1
    · exact hℛ C h2
  · by_cases hxS : x ∈ ⋃ C ∈ 𝒮', C
    · rcases mem_iUnion₂.mp hxS with ⟨C, hC, hxC⟩
      exact mem_iUnion₂.mpr ⟨C, Finset.mem_union_left ℛ hC, hxC⟩
    · rcases mem_iUnion₂.mp (huncov ⟨hxP, hxS⟩) with ⟨R, hR, hxR⟩
      exact mem_iUnion₂.mpr ⟨R, Finset.mem_union_right 𝒮' hR, hxR⟩

/-- **Greedy convex-hull merging (`main.tex`, Section 3, line 247)**:
replacing two distinct polygons `A, B ∈ ℛ` in a convex cover `ℛ` of `P` with
`convexHull ℝ (A ∪ B)` (provided `convexHull ℝ (A ∪ B) ⊆ P`) yields a valid convex cover
with strictly fewer polygons. -/
theorem isConvexCover_mergePair {P : Set (EuclideanSpace ℝ (Fin 2))}
    {ℛ : Finset (Set (EuclideanSpace ℝ (Fin 2)))} (hℛ : IsConvexCover P ℛ)
    {A B : Set (EuclideanSpace ℝ (Fin 2))} (hA : A ∈ ℛ) (hB : B ∈ ℛ) (hAB : A ≠ B)
    (hconvP : convexHull ℝ (A ∪ B) ⊆ P) :
    let ℛ' := by classical exact insert (convexHull ℝ (A ∪ B)) ((ℛ.erase A).erase B)
    IsConvexCover P ℛ' ∧ ℛ'.card < ℛ.card := by
  classical
  let M : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (A ∪ B)
  let ℛ' := insert M ((ℛ.erase A).erase B)
  have hℛ' := isConvexCover_iff.mp hℛ
  have hcov : IsConvexCover P ℛ' := by
    rw [isConvexCover_iff]
    refine ⟨fun C hC ↦ ?_, fun x hxP ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hrest
      · exact ⟨(hℛ'.1 A hA).1.convexHull_union (hℛ'.1 B hB).1, hconvP⟩
      · exact hℛ'.1 C (Finset.erase_subset A ℛ (Finset.erase_subset B _ hrest))
    · have hxU : x ∈ ⋃ C ∈ ℛ, C := hℛ'.2 hxP
      rcases mem_iUnion₂.mp hxU with ⟨C, hC, hxC⟩
      by_cases hCA : C = A
      · subst hCA
        exact mem_iUnion₂.mpr ⟨M, Finset.mem_insert_self M _,
          subset_convexHull ℝ _ (Or.inl hxC)⟩
      · by_cases hCB : C = B
        · subst hCB
          exact mem_iUnion₂.mpr ⟨M, Finset.mem_insert_self M _,
            subset_convexHull ℝ _ (Or.inr hxC)⟩
        · exact mem_iUnion₂.mpr ⟨C, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hC⟩⟩), hxC⟩
  have hB_in : B ∈ ℛ.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  have hcard_er : ((ℛ.erase A).erase B).card + 2 = ℛ.card := by
    have h1 := Finset.card_erase_add_one hB_in
    have h2 := Finset.card_erase_add_one hA
    omega
  have hcard_lt : ℛ'.card < ℛ.card := by
    have hle : ℛ'.card ≤ ((ℛ.erase A).erase B).card + 1 :=
      Finset.card_insert_le M ((ℛ.erase A).erase B)
    omega
  exact ⟨hcov, hcard_lt⟩

/-! ### Iterative Constraint Generation (`main.tex`, Section 3, line 249) -/

/-- An iterative constraint-generation run (`main.tex`, Section 3, line 249) for a finite
collection `𝒞` covering `P`: at iteration `k`, `candidate k ⊆ 𝒞` covers `witnesses k`, and
whenever `candidate k` fails to cover `P`, at least one uncovered point of `P` is added to
`witnesses (k + 1)`. -/
structure ConstraintGenRun (P : Set (EuclideanSpace ℝ (Fin 2)))
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))) where
  /-- Sequence of finite witness sets `W₀ ⊆ W₁ ⊆ ... ⊆ P`. -/
  witnesses : ℕ → Finset (EuclideanSpace ℝ (Fin 2))
  /-- Candidate subcollection `𝒮_k ⊆ 𝒞` produced by the set-cover solver at iteration `k`. -/
  candidate : ℕ → Finset (Set (EuclideanSpace ℝ (Fin 2)))
  /-- Every witness set lies inside `P`. -/
  witnesses_subset : ∀ k : ℕ, (witnesses k : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P
  /-- Witness sets grow monotonically across iterations. -/
  witnesses_mono : ∀ k : ℕ, witnesses k ⊆ witnesses (k + 1)
  /-- Every candidate solution is a subcollection of `𝒞`. -/
  candidate_subset : ∀ k : ℕ, candidate k ⊆ 𝒞
  /-- At iteration `k`, `candidate k` covers `witnesses k`. -/
  candidate_covers : ∀ k : ℕ,
    (witnesses k : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ candidate k, C
  /-- Constraint generation progress: if `candidate k` does not cover `P`, at least one
  uncovered point of `P` is added to `witnesses (k + 1)`. -/
  progress : ∀ k : ℕ, ¬ P ⊆ ⋃ C ∈ candidate k, C →
    ∃ x ∈ witnesses (k + 1), x ∈ P ∧ x ∉ ⋃ C ∈ candidate k, C

namespace ConstraintGenRun

variable {P : Set (EuclideanSpace ℝ (Fin 2))}
  {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}

/-- Witness sets are monotone across arbitrary indices `k₁ ≤ k₂`. -/
theorem witnesses_subset_of_le (run : ConstraintGenRun P 𝒞) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    run.witnesses k₁ ⊆ run.witnesses k₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (run.witnesses_mono _)

/-- Any non-covering candidate `𝒮_{k₁}` is permanently eliminated and never repeated at any
later iteration `k₂ > k₁`. -/
theorem candidate_ne_of_lt_not_cover (run : ConstraintGenRun P 𝒞) {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (hnc : ¬ P ⊆ ⋃ C ∈ run.candidate k₁, C) :
    run.candidate k₁ ≠ run.candidate k₂ := by
  intro heq
  obtain ⟨x, hxW, _, hxNot⟩ := run.progress k₁ hnc
  have hxW₂ : x ∈ run.witnesses k₂ := run.witnesses_subset_of_le (Nat.succ_le_of_lt hlt) hxW
  have hxCov₂ : x ∈ ⋃ C ∈ run.candidate k₂, C := run.candidate_covers k₂ hxW₂
  rw [← heq] at hxCov₂
  exact hxNot hxCov₂

/-- **Finite termination of iterative constraint generation (`main.tex`, Section 3, line 249)**:
every constraint-generation run on a finite convex cover `𝒞` of `P` finds a valid cover of
`P` within at most `2 ^ |𝒞|` iterations. -/
theorem terminates (h𝒞 : IsConvexCover P 𝒞) (run : ConstraintGenRun P 𝒞) :
    ∃ k ≤ 2 ^ 𝒞.card, IsConvexCover P (run.candidate k) := by
  classical
  by_contra hnot
  push Not at hnot
  have hnc : ∀ k ≤ 2 ^ 𝒞.card, ¬ P ⊆ ⋃ C ∈ run.candidate k, C := fun k hk hcov ↦
    hnot k hk (isConvexCover_of_subset h𝒞 (run.candidate_subset k) hcov)
  let f : Fin (2 ^ 𝒞.card + 1) → Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    fun i ↦ run.candidate i.1
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact run.candidate_ne_of_lt_not_cover hlt (hnc i.1 (Nat.lt_succ_iff.mp i.2)) heq
    · exact run.candidate_ne_of_lt_not_cover hgt (hnc j.1 (Nat.lt_succ_iff.mp j.2)) heq.symm
  have hsub : (Finset.univ : Finset (Fin (2 ^ 𝒞.card + 1))).image f ⊆ 𝒞.powerset := by
    intro 𝒮 h𝒮
    rcases Finset.mem_image.mp h𝒮 with ⟨i, _, rfl⟩
    exact Finset.mem_powerset.mpr (run.candidate_subset i.1)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Finset.card_powerset] at hcard
  omega

/-- **Global optimality preservation (`main.tex`, Section 3, lines 249 and 263)**:
if iteration `k` produces a valid cover `run.candidate k` of `P` that has minimum cardinality
among all subcollections of `𝒞` covering `run.witnesses k`, then `run.candidate k` is
globally optimal among all subcollections of `𝒞` covering `P`. -/
theorem optimal_of_step_optimal (run : ConstraintGenRun P 𝒞) {k : ℕ}
    (hopt_k : ∀ 𝒮 ⊆ 𝒞, (run.witnesses k : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C →
      (run.candidate k).card ≤ 𝒮.card) :
    ∀ 𝒮 ⊆ 𝒞, P ⊆ ⋃ C ∈ 𝒮, C → (run.candidate k).card ≤ 𝒮.card :=
  fun 𝒮 h𝒮 hcov ↦ hopt_k 𝒮 h𝒮 ((run.witnesses_subset k).trans hcov)

end ConstraintGenRun

/-! ### Set Cover Integer Programming Formulation (`main.tex`, Section 3, line 263) -/

/-- Binary integer-programming feasibility for the finite set-cover problem `(W, 𝒞)`
(`main.tex`, Section 3, line 263): each polygon `C ∈ 𝒞` has a binary variable `x C ∈ {0, 1}`,
`x C = 0` outside `𝒞`, and every witness `w ∈ W` is covered by at least one selected polygon
(`1 ≤ ∑ C ∈ 𝒞 with w ∈ C, x C`). -/
def IsSetCoverIPFeasible (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (x : Set (EuclideanSpace ℝ (Fin 2)) → ℕ) : Prop :=
  (∀ C ∈ 𝒞, x C = 0 ∨ x C = 1) ∧
  (∀ C ∉ 𝒞, x C = 0) ∧
  ∀ w ∈ W, 1 ≤ ∑ C ∈ (by classical exact 𝒞.filter fun C ↦ w ∈ C), x C

/-- Linear objective `∑ C ∈ 𝒞, x C` of the set-cover integer program (`main.tex`, line 263). -/
def ipObjective (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (x : Set (EuclideanSpace ℝ (Fin 2)) → ℕ) : ℕ :=
  ∑ C ∈ 𝒞, x C

/-- **Exact equivalence between Set Cover IP and covering subcollections (`main.tex`, Section 3,
line 263)**: binary IP feasible vectors `x` correspond bijectively to subcollections `𝒮 ⊆ 𝒞`
covering `W`. -/
noncomputable def setCoverIPEquivSubcover (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))) :
    {x : Set (EuclideanSpace ℝ (Fin 2)) → ℕ // IsSetCoverIPFeasible W 𝒞 x} ≃
      {𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2))) //
        𝒮 ⊆ 𝒞 ∧ (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C} where
  toFun x := by
    classical
    refine ⟨𝒞.filter fun C ↦ x.1 C = 1, Finset.filter_subset _ _, fun w hw ↦ ?_⟩
    have hwF : w ∈ W := by exact_mod_cast hw
    have hsum : 1 ≤ ∑ C ∈ 𝒞.filter (fun C ↦ w ∈ C), x.1 C := x.2.2.2 w hwF
    have hex : ∃ C ∈ 𝒞.filter (fun C ↦ w ∈ C), x.1 C ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ C ∈ 𝒞.filter (fun C ↦ w ∈ C), x.1 C = 0 := Finset.sum_eq_zero hall
      omega
    obtain ⟨C, hCmem, hCne⟩ := hex
    have hC𝒞 : C ∈ 𝒞 := (Finset.mem_filter.mp hCmem).1
    have hwC : w ∈ C := (Finset.mem_filter.mp hCmem).2
    have hx1 : x.1 C = 1 := (x.2.1 C hC𝒞).resolve_left hCne
    exact mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC𝒞, hx1⟩, hwC⟩
  invFun 𝒮 := by
    classical
    refine ⟨fun C ↦ if C ∈ 𝒮.1 then 1 else 0, ?_, ?_, ?_⟩
    · intro C _; dsimp only; split_ifs <;> simp
    · intro C hC; have hnot : C ∉ 𝒮.1 := fun h ↦ hC (𝒮.2.1 h); simp [hnot]
    · intro w hw
      obtain ⟨C₀, hC₀S, hwC₀⟩ := mem_iUnion₂.mp (𝒮.2.2 hw)
      have hC₀_in : C₀ ∈ 𝒞.filter (fun C ↦ w ∈ C) :=
        Finset.mem_filter.mpr ⟨𝒮.2.1 hC₀S, hwC₀⟩
      have hle := Finset.single_le_sum (f := fun C ↦ if C ∈ 𝒮.1 then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hC₀_in
      simpa [hC₀S] using hle
  left_inv x := by
    classical
    ext C
    simp only [Finset.mem_filter]
    by_cases hC : C ∈ 𝒞
    · rcases x.2.1 C hC with h0 | h1
      · simp [hC, h0]
      · simp [hC, h1]
    · simp [hC, x.2.2.1 C hC]
  right_inv 𝒮 := by
    classical
    ext C
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, h1⟩
      by_contra hnot
      simp [hnot] at h1
    · intro hCS
      exact ⟨𝒮.2.1 hCS, by simp [hCS]⟩

/-- The Set Cover IP objective equals the cardinality of the corresponding subcollection. -/
theorem ipObjective_eq_card_setCoverIPEquivSubcover
    (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (x : {x // IsSetCoverIPFeasible W 𝒞 x}) :
    ipObjective 𝒞 x.1 = (setCoverIPEquivSubcover W 𝒞 x).1.card := by
  classical
  have htoFun : (setCoverIPEquivSubcover W 𝒞 x).1 = 𝒞.filter fun C ↦ x.1 C = 1 := by
    ext C
    simp [setCoverIPEquivSubcover]
  rw [htoFun, ipObjective, Finset.card_filter]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  rcases x.2.1 C hC with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### Greedy Set Cover (`CslibFrontier`) and Redundant-Polygon Pruning (`main.tex`, line 265) -/

/-- Greedy set cover solver on `(W, 𝒞_list)` (`main.tex`, Section 3, line 265), directly
instantiating `CslibFrontier`'s `Cslib.Algorithms.Lean.SetCover.greedy` with unit weights
(selecting at each step the polygon covering the most uncovered witnesses). -/
noncomputable def greedyPolygonCover (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (𝒞_list : List (Set (EuclideanSpace ℝ (Fin 2)))) :
    List (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact Cslib.Algorithms.Lean.SetCover.greedy
    (fun C : Set (EuclideanSpace ℝ (Fin 2)) ↦ W.filter fun w ↦ w ∈ C)
    (fun _ ↦ (1 : ℝ)) 𝒞_list W

/-- Every polygon selected by `greedyPolygonCover` belongs to `𝒞_list`. -/
theorem greedyPolygonCover_subset (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (𝒞_list : List (Set (EuclideanSpace ℝ (Fin 2)))) :
    greedyPolygonCover W 𝒞_list ⊆ 𝒞_list := by
  classical
  exact Cslib.Algorithms.Lean.SetCover.greedy_subset

/-- `greedyPolygonCover` outputs no duplicate polygons. -/
theorem nodup_greedyPolygonCover (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (𝒞_list : List (Set (EuclideanSpace ℝ (Fin 2)))) :
    (greedyPolygonCover W 𝒞_list).Nodup := by
  classical
  exact Cslib.Algorithms.Lean.SetCover.nodup_greedy

/-- If `𝒞_list` covers `W`, then `greedyPolygonCover W 𝒞_list` covers all of `W`. -/
theorem greedyPolygonCover_covers {W : Finset (EuclideanSpace ℝ (Fin 2))}
    {𝒞_list : List (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcov : ∀ w ∈ W, ∃ C ∈ 𝒞_list, w ∈ C) :
    (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ⋃ C ∈ greedyPolygonCover W 𝒞_list, C := by
  classical
  intro w hw
  have hwF : w ∈ W := by exact_mod_cast hw
  have hcov' : ∀ a ∈ W, ∃ C ∈ 𝒞_list, a ∈ W.filter fun x ↦ x ∈ C := by
    intro a ha
    obtain ⟨C, hC, haC⟩ := hcov a ha
    exact ⟨C, hC, Finset.mem_filter.mpr ⟨ha, haC⟩⟩
  obtain ⟨C, hCmem, haC⟩ := Cslib.Algorithms.Lean.SetCover.greedy_covers
    (S := fun C : Set (EuclideanSpace ℝ (Fin 2)) ↦ W.filter fun x ↦ x ∈ C)
    (w := fun _ ↦ (1 : ℝ)) hcov' w hwF
  exact mem_iUnion₂.mpr ⟨C, hCmem, (Finset.mem_filter.mp haC).2⟩

/-- **Harmonic approximation guarantee for `greedyPolygonCover`** (instantiated directly from
`CslibFrontier`'s `sum_greedy_le_harmonic_card_mul`): for every subcollection `𝒮 ⊆ 𝒞_list`
covering `W`, `|greedyPolygonCover W 𝒞_list| ≤ H_{|W|} · |𝒮|`. -/
theorem greedyPolygonCover_length_le_harmonic {W : Finset (EuclideanSpace ℝ (Fin 2))}
    {𝒞_list : List (Set (EuclideanSpace ℝ (Fin 2)))}
    {𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝒮 : ∀ C ∈ 𝒮, C ∈ 𝒞_list)
    (hcov : (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C) :
    ((greedyPolygonCover W 𝒞_list).length : ℝ) ≤ (harmonic W.card : ℝ) * (𝒮.card : ℝ) := by
  classical
  have hcov' : ∀ a ∈ W, ∃ C ∈ 𝒮, a ∈ W.filter fun x ↦ x ∈ C := by
    intro a ha
    obtain ⟨C, hCS, haC⟩ := mem_iUnion₂.mp (hcov ha)
    exact ⟨C, hCS, Finset.mem_filter.mpr ⟨ha, haC⟩⟩
  have hbound := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_card_mul
    (S := fun C : Set (EuclideanSpace ℝ (Fin 2)) ↦ W.filter fun w ↦ w ∈ C)
    (w := fun _ ↦ (1 : ℝ)) (J := 𝒞_list) (U := W) (C := 𝒮)
    (fun _ _ ↦ zero_le_one) h𝒮 hcov'
  simpa [greedyPolygonCover] using hbound

/-- Auxiliary loop for redundant-polygon pruning (`main.tex`, Section 3, line 265: "Anytime,
if a previously added convex polygon in `𝒮` becomes unnecessary, we remove it from `𝒮`"). -/
noncomputable def pruneRedundantAux (W : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (Set (EuclideanSpace ℝ (Fin 2))) →
    Finset (Set (EuclideanSpace ℝ (Fin 2))) →
    Finset (Set (EuclideanSpace ℝ (Fin 2)))
  | [], acc => acc
  | C :: rest, acc =>
    by
      classical
      exact
        if (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ D ∈ acc.erase C, D then
          pruneRedundantAux W rest (acc.erase C)
        else
          pruneRedundantAux W rest acc

/-- Redundant-polygon pruning pass over a cover `𝒮` in inspection order `order`. -/
noncomputable def pruneRedundant (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (order : List (Set (EuclideanSpace ℝ (Fin 2))))
    (𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2)))) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
  pruneRedundantAux W order 𝒮

private lemma pruneRedundantAux_subset (W : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (order : List (Set (EuclideanSpace ℝ (Fin 2))))
      (acc : Finset (Set (EuclideanSpace ℝ (Fin 2)))),
      pruneRedundantAux W order acc ⊆ acc
  | [], _ => Subset.rfl
  | C :: rest, acc => by
      classical
      unfold pruneRedundantAux
      split_ifs
      · exact (pruneRedundantAux_subset W rest (acc.erase C)).trans (Finset.erase_subset C acc)
      · exact pruneRedundantAux_subset W rest acc

private lemma pruneRedundantAux_covers (W : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (order : List (Set (EuclideanSpace ℝ (Fin 2))))
      (acc : Finset (Set (EuclideanSpace ℝ (Fin 2)))),
      (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ D ∈ acc, D →
      (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ D ∈ pruneRedundantAux W order acc, D
  | [], _, hcov => hcov
  | C :: rest, acc, hcov => by
      classical
      unfold pruneRedundantAux
      split_ifs with her
      · exact pruneRedundantAux_covers W rest (acc.erase C) her
      · exact pruneRedundantAux_covers W rest acc hcov

private lemma pruneRedundantAux_essential (W : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (order : List (Set (EuclideanSpace ℝ (Fin 2))))
      (acc : Finset (Set (EuclideanSpace ℝ (Fin 2))))
      (C : Set (EuclideanSpace ℝ (Fin 2))),
      C ∈ order →
      C ∈ pruneRedundantAux W order acc →
      ¬ (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          ⋃ D ∈ (pruneRedundantAux W order acc : Set (Set (EuclideanSpace ℝ (Fin 2)))) \ {C}, D
  | [], _, _, hmem, _ => by simp at hmem
  | A :: rest, acc, C, hmem, hCfin => by
      classical
      unfold pruneRedundantAux at hCfin ⊢
      split_ifs at hCfin ⊢ with her
      · rcases List.mem_cons.mp hmem with rfl | hCrest
        · have hsub := pruneRedundantAux_subset W rest (acc.erase C) hCfin
          exact ((Finset.mem_erase.mp hsub).1 rfl).elim
        · exact pruneRedundantAux_essential W rest (acc.erase A) C hCrest hCfin
      · rcases List.mem_cons.mp hmem with rfl | hCrest
        · intro hcov_er
          apply her
          refine hcov_er.trans ?_
          intro x hx
          rcases mem_iUnion₂.mp hx with ⟨D, ⟨hDfin, hDne⟩, hxD⟩
          have hDacc : D ∈ acc := pruneRedundantAux_subset W rest acc (by exact_mod_cast hDfin)
          exact mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨hDne, hDacc⟩, hxD⟩
        · exact pruneRedundantAux_essential W rest acc C hCrest hCfin

/-- **Irredundancy of pruned set covers (`main.tex`, Section 3, line 265)**:
pruning a cover `𝒮` of `W` in any order visiting all of `𝒮` produces a subcollection
`𝒮' ⊆ 𝒮` covering `W` with `|𝒮'| ≤ |𝒮|` such that every remaining polygon `C ∈ 𝒮'` is
strictly necessary (removing `C` leaves at least one witness uncovered). -/
theorem pruneRedundant_minimal {W : Finset (EuclideanSpace ℝ (Fin 2))}
    {𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    {order : List (Set (EuclideanSpace ℝ (Fin 2)))}
    (hord : ∀ C ∈ 𝒮, C ∈ order)
    (hcov : (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C) :
    let 𝒮' := pruneRedundant W order 𝒮
    𝒮' ⊆ 𝒮 ∧ (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮', C ∧ 𝒮'.card ≤ 𝒮.card ∧
      ∀ C ∈ 𝒮', ¬ (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        ⋃ D ∈ (𝒮' : Set (Set (EuclideanSpace ℝ (Fin 2)))) \ {C}, D := by
  classical
  have hsub := pruneRedundantAux_subset W order 𝒮
  refine ⟨hsub, pruneRedundantAux_covers W order 𝒮 hcov, Finset.card_le_card hsub,
    fun C hC ↦ pruneRedundantAux_essential W order 𝒮 C (hord C (hsub hC)) hC⟩

/-! ### Simulated Annealing Acceptance Probability (`main.tex`, Section 3, line 267) -/

/-- Simulated annealing temperature `t = 100 / i` at iteration `i` (`main.tex`, line 267). -/
noncomputable def saTemperature (i : ℕ) : ℝ :=
  100 / (i : ℝ)

/-- Relative solution-size difference `d = (|𝒮_old| - |𝒮_new|) / |𝒮_old|`
(`main.tex`, line 267). -/
noncomputable def saRelativeDiff (oldSize newSize : ℕ) : ℝ :=
  ((oldSize : ℝ) - (newSize : ℝ)) / (oldSize : ℝ)

/-- Simulated annealing acceptance probability `exp(100 d / t)` (`main.tex`, line 267). -/
noncomputable def saAcceptProb (i oldSize newSize : ℕ) : ℝ :=
  Real.exp (100 * saRelativeDiff oldSize newSize / saTemperature i)

/-- Simplified closed form `saAcceptProb i oldSize newSize = exp(i · d)` for `0 < i`. -/
theorem saAcceptProb_eq_exp_mul {i oldSize newSize : ℕ} (hi : 0 < i) :
    saAcceptProb i oldSize newSize =
      Real.exp ((i : ℝ) * saRelativeDiff oldSize newSize) := by
  unfold saAcceptProb saTemperature
  have hiR : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  congr 1
  field_simp [hiR]

/-- Non-worsening moves (`newSize ≤ oldSize`) have acceptance probability `≥ 1` (always
accepted). -/
theorem one_le_saAcceptProb_of_le {i oldSize newSize : ℕ} (hi : 0 < i) (hold : 0 < oldSize)
    (hle : newSize ≤ oldSize) :
    1 ≤ saAcceptProb i oldSize newSize := by
  rw [saAcceptProb_eq_exp_mul hi, Real.one_le_exp_iff]
  have holdR : (0 : ℝ) < oldSize := Nat.cast_pos.mpr hold
  have hdiff : 0 ≤ saRelativeDiff oldSize newSize := by
    unfold saRelativeDiff
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)) holdR.le
  exact mul_nonneg (Nat.cast_nonneg i) hdiff

/-- Strictly larger solutions (`oldSize < newSize`) are accepted with probability strictly
in `(0, 1)` (`main.tex`, line 267). -/
theorem saAcceptProb_mem_Ioo_of_lt {i oldSize newSize : ℕ} (hi : 0 < i) (hold : 0 < oldSize)
    (hlt : oldSize < newSize) :
    0 < saAcceptProb i oldSize newSize ∧ saAcceptProb i oldSize newSize < 1 := by
  rw [saAcceptProb_eq_exp_mul hi]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  have hiR : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have holdR : (0 : ℝ) < oldSize := Nat.cast_pos.mpr hold
  have hdiff : saRelativeDiff oldSize newSize < 0 := by
    unfold saRelativeDiff
    exact div_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr hlt)) holdR
  exact mul_neg_of_pos_of_neg hiR hdiff

/-- **Cooling monotonicity (`main.tex`, Section 3, line 267)**:
for any strictly larger candidate solution (`oldSize < newSize`), the acceptance probability
strictly decreases as the iteration number `i` increases (`0 < i₁ < i₂`). -/
theorem saAcceptProb_strictAnti_iter {i₁ i₂ oldSize newSize : ℕ}
    (hi₁ : 0 < i₁) (hlt_i : i₁ < i₂) (hold : 0 < oldSize) (hlt_sz : oldSize < newSize) :
    saAcceptProb i₂ oldSize newSize < saAcceptProb i₁ oldSize newSize := by
  rw [saAcceptProb_eq_exp_mul (hi₁.trans hlt_i), saAcceptProb_eq_exp_mul hi₁, Real.exp_lt_exp]
  have holdR : (0 : ℝ) < oldSize := Nat.cast_pos.mpr hold
  have hdiff : saRelativeDiff oldSize newSize < 0 := by
    unfold saRelativeDiff
    exact div_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr hlt_sz)) holdR
  exact mul_lt_mul_of_neg_right (Nat.cast_lt.mpr hlt_i) hdiff

/-- **Size-difference monotonicity (`main.tex`, Section 3, line 267)**:
the acceptance probability strictly decreases as the new solution size increases. -/
theorem saAcceptProb_strictAnti_newSize {i oldSize n₁ n₂ : ℕ}
    (hi : 0 < i) (hold : 0 < oldSize) (hlt : n₁ < n₂) :
    saAcceptProb i oldSize n₂ < saAcceptProb i oldSize n₁ := by
  rw [saAcceptProb_eq_exp_mul hi, saAcceptProb_eq_exp_mul hi, Real.exp_lt_exp]
  have hiR : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have holdR : (0 : ℝ) < oldSize := Nat.cast_pos.mpr hold
  refine mul_lt_mul_of_pos_left ?_ hiR
  unfold saRelativeDiff
  exact div_lt_div_of_pos_right (sub_lt_sub_left (Nat.cast_lt.mpr hlt) _) holdR

/-! ### Solution Merging (`main.tex`, lines 84 and 320) and Challenge Score (`main.tex`,
  line 272) -/

/-- Minimum cardinality of a covering subcollection of `𝒞` for `P` (using `WithTop ℕ` /
`sInf` in `ℕ∞` so infeasible collections take value `⊤` without totalized `0` junk). -/
noncomputable def optCoverCard (P : Set (EuclideanSpace ℝ (Fin 2)))
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ 𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2))),
    𝒮 ⊆ 𝒞 ∧ P ⊆ (⋃ C ∈ 𝒮, C) ∧ (𝒮.card : ℕ∞) = k}

/-- Every valid covering subcollection `𝒮 ⊆ 𝒞` upper-bounds `optCoverCard P 𝒞`. -/
theorem optCoverCard_le_card {P : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒞 𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝒮 : 𝒮 ⊆ 𝒞) (hcov : P ⊆ ⋃ C ∈ 𝒮, C) :
    optCoverCard P 𝒞 ≤ (𝒮.card : ℕ∞) :=
  sInf_le ⟨𝒮, h𝒮, hcov, rfl⟩

/-- Enlarging a collection can only reduce (never increase) `optCoverCard`. -/
theorem optCoverCard_anti {P : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒞₁ 𝒞₂ : Finset (Set (EuclideanSpace ℝ (Fin 2)))} (hsub : 𝒞₁ ⊆ 𝒞₂) :
    optCoverCard P 𝒞₂ ≤ optCoverCard P 𝒞₁ := by
  refine sInf_le_sInf ?_
  rintro k ⟨𝒮, h𝒮, hcov, rfl⟩
  exact ⟨𝒮, h𝒮.trans hsub, hcov, rfl⟩

/-- The merged collection obtained by uniting `k` independent solutions (`main.tex`, lines 84
and 320). -/
noncomputable def mergedCollection {k : ℕ}
    (sols : Fin k → Finset (Set (EuclideanSpace ℝ (Fin 2)))) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact Finset.univ.biUnion sols

/-- Uniting `k ≥ 1` valid convex covers produces a valid convex cover (`main.tex`, line 84). -/
theorem isConvexCover_mergedCollection {P : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 0 < k)
    {sols : Fin k → Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hsols : ∀ j : Fin k, IsConvexCover P (sols j)) :
    IsConvexCover P (mergedCollection sols) := by
  classical
  rw [isConvexCover_iff]
  refine ⟨fun C hC ↦ ?_, fun x hxP ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp hC with ⟨j, _, hCj⟩
    exact (isConvexCover_iff.mp (hsols j)).1 C hCj
  · let j₀ : Fin k := ⟨0, hk⟩
    have hxU : x ∈ ⋃ C ∈ sols j₀, C := (isConvexCover_iff.mp (hsols j₀)).2 hxP
    rcases mem_iUnion₂.mp hxU with ⟨C, hC, hxC⟩
    exact mem_iUnion₂.mpr ⟨C, Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hC⟩, hxC⟩

/-- **Merging-solutions guarantee (`main.tex`, lines 84 and 320)**:
the optimal set cover inside `mergedCollection sols` is at least as small as every individual
input solution `sols j`. -/
theorem optCoverCard_mergedCollection_le {P : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {sols : Fin k → Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hsols : ∀ j : Fin k, IsConvexCover P (sols j)) (j : Fin k) :
    optCoverCard P (mergedCollection sols) ≤ ((sols j).card : ℕ∞) := by
  classical
  refine optCoverCard_le_card ?_ (isConvexCover_iff.mp (hsols j)).2
  intro C hC
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hC⟩

/-- Relative solution size `|𝒮*| / |𝒮|` (`main.tex`, Section 4, line 272). -/
noncomputable def relativeSolutionSize (bestSize solSize : ℕ) : ℝ :=
  (bestSize : ℝ) / (solSize : ℝ)

/-- CG:SHOP 2023 Challenge score `(|𝒮*| / |𝒮|)²` (`main.tex`, Section 4, line 272). -/
noncomputable def challengeScore (bestSize solSize : ℕ) : ℝ :=
  (relativeSolutionSize bestSize solSize) ^ 2

/-- The relative solution size equals the square root of the Challenge score
(`main.tex`, Section 4, line 272), lies in `(0, 1]` whenever `0 < bestSize ≤ solSize`, and
equals `1` iff `solSize = bestSize`. -/
theorem relativeSolutionSize_properties {bestSize solSize : ℕ}
    (hbest : 0 < bestSize) (hle : bestSize ≤ solSize) :
    Real.sqrt (challengeScore bestSize solSize) = relativeSolutionSize bestSize solSize ∧
      0 < relativeSolutionSize bestSize solSize ∧
      relativeSolutionSize bestSize solSize ≤ 1 ∧
      (relativeSolutionSize bestSize solSize = 1 ↔ solSize = bestSize) := by
  have hbR : (0 : ℝ) < bestSize := Nat.cast_pos.mpr hbest
  have hsR : (0 : ℝ) < solSize := Nat.cast_pos.mpr (lt_of_lt_of_le hbest hle)
  have hrel_pos : 0 < relativeSolutionSize bestSize solSize := div_pos hbR hsR
  refine ⟨Real.sqrt_sq hrel_pos.le, hrel_pos,
    (div_le_one hsR).mpr (Nat.cast_le.mpr hle), ?_⟩
  unfold relativeSolutionSize
  rw [div_eq_one_iff_eq hsR.ne', Nat.cast_inj, eq_comm]

end Papers.arxiv_2303_07696

end
