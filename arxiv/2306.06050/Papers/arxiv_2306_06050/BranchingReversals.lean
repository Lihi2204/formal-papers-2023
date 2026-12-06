module

/-
Source paper attribution (adapted work):
Authors: Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Title: "Branching via Cutting Plane Selection: Improving Hybrid Branching",
arXiv:2306.06050 (v2), https://arxiv.org/abs/2306.06050v2.
Copyright © 2023 Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode; disclaimer of warranties in
Section 5). This Lean 4 file is an AI-generated formalization adapted from the source
preprint; the source authors do not endorse this adaptation (no endorsement).
-/

public import Papers.arxiv_2306_06050.GomoryBranching

/-!
# Strong-Branching Choice, Weak-GMI Dominance Bridge, and Branching Reversals

Formalizes strong-branching candidate selection, the weak-GMI tableau cut-vector and half-space
dominance bridge, and the two variable-branching reversal theorems from Subsections 3.4, 4, and
5.1 of Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch, *"Branching via Cutting
Plane Selection: Improving Hybrid Branching"* (`arXiv:2306.06050v2`):

1. **Full strong branching choice (`EReal`) and Achterberg (2005) variants**:
   `IsFullStrongBranchChoice` (maximizing `strongBranchMinGainEReal` in `EReal` so infeasible
   child LPs evaluate to `⊤`), `IsFullStrongBranchChoiceWith`, `IsFullStrongWeightedBranchChoice`
   (Achterberg 2005 `μ`-weighted gain), `IsFullStrongProductBranchChoice` (Achterberg 2005
   `ε`-product score), `exists_isFullStrongBranchChoice`,
   `strongBranchMinGainEReal_eq_coe_strongBranchMinGain`,
   `isFullStrongBranchChoice_iff_strongBranchMinGainEReal`, and
   `isFullStrongBranchChoice_iff_strongBranchMinGain`.
2. **Weak-GMI cut-vector and half-space dominance bridge**: `weakGmiCutVec_nonbasic_eq`,
   `gmiCutVec_singleton_eq_intersectionCutVec`, `weakGmiBranchScore_eq_one_div_norm_weakGmiCutVec`,
   `weakGmiBranchScore_eq_one_div_norm_nonbasicWeakGmiCutVec`,
   `weakGmiBranchScore_eq_cutEfficacy_nonbasicWeakGmi`, and
   `gmiCutHalfspace_subset_weakGmiCutHalfspace`.
3. **Objective-freeness versus strong-branching objective sensitivity**:
   `exists_strongBranch_objective_reversal` and `exists_strongBranch_achterberg_objective_reversal`
   on `Fin 3 × Fin 7`, where both elementary child LP subproblems are nonempty and
   `strongBranchMinGain`, `strongBranchMinGainEReal`, `strongBranchWeightedGainEReal`
   (`μ ∈ [0, 1]`), and `strongBranchProductScoreEReal` (`ε ∈ [0, 1)`) all flip between `0` under
   `c₁` and `1` under `c₂` while `gmiBranchScore` and `weakGmiBranchScore` are
   objective-independent.
4. **Strengthening ranking reversal between weak-GMI and GMI branching**:
   `exists_gmi_vs_weakGmi_branching_reversal` on `Fin 2 × Fin 5`, where modular GMI strengthening
   reverses candidate selection from `1` under `IsWeakGMIBranchChoice` (`1 / √160 < 1 / √116`) to
   `0` under `IsGMIBranchChoice` (`1 / √116 < 1 / 4`).

All declarations are proved in standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2306_06050`.
-/

public section

open Set Optimization
open scoped Matrix

namespace Papers.arxiv_2306_06050

/-! ### 1. Full strong branching choice (`EReal`) and Achterberg (2005) variants -/

section FullStrongBranchingChoice
variable {n : Type*}

/-- Generic strong-branching greedy variable selection maximizing an `EReal`-valued
child-LP score function `score c P xLP` over `cands`. -/
def IsFullStrongBranchChoiceWith
    (score : (n → ℝ) → Set (n → ℝ) → (n → ℝ) → n → EReal)
    (cands : Finset n) (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) : Prop :=
  j ∈ cands ∧ ∀ k ∈ cands, score c P xLP k ≤ score c P xLP j

/-- Definitional equality for `IsFullStrongBranchChoiceWith`. -/
theorem isFullStrongBranchChoiceWith_def
    (score : (n → ℝ) → Set (n → ℝ) → (n → ℝ) → n → EReal)
    (cands : Finset n) (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) :
    IsFullStrongBranchChoiceWith score cands c P xLP j =
      (j ∈ cands ∧ ∀ k ∈ cands, score c P xLP k ≤ score c P xLP j) := by
  unfold IsFullStrongBranchChoiceWith; rfl

/-- Logical equivalence characterization of `IsFullStrongBranchChoiceWith`. -/
@[simp, grind =]
theorem isFullStrongBranchChoiceWith_iff
    {score : (n → ℝ) → Set (n → ℝ) → (n → ℝ) → n → EReal}
    {cands : Finset n} {c : n → ℝ} {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} :
    IsFullStrongBranchChoiceWith score cands c P xLP j ↔
      j ∈ cands ∧ ∀ k ∈ cands, score c P xLP k ≤ score c P xLP j := by
  unfold IsFullStrongBranchChoiceWith; rfl

/-- Every nonempty finite candidate set admits a maximizer for any `EReal` score. -/
theorem exists_isFullStrongBranchChoiceWith
    (score : (n → ℝ) → Set (n → ℝ) → (n → ℝ) → n → EReal)
    {cands : Finset n} (hne : cands.Nonempty) (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) :
    ∃ j, IsFullStrongBranchChoiceWith score cands c P xLP j := by
  simpa only [isFullStrongBranchChoiceWith_iff] using
    Finset.exists_max_image cands (score c P xLP) hne

variable [Fintype n] [DecidableEq n]

/-- Greedy variable selection by full strong branching: `j` belongs to `cands` and maximizes
the extended-real minimum dual-bound gain `strongBranchMinGainEReal c P xLP` across `cands`
(avoiding `Real.sInf ∅ = 0` totalization on infeasible child LPs). -/
def IsFullStrongBranchChoice (cands : Finset n) (c : n → ℝ) (P : Set (n → ℝ))
    (xLP : n → ℝ) (j : n) : Prop :=
  j ∈ cands ∧ ∀ k ∈ cands,
    strongBranchMinGainEReal c P xLP k ≤ strongBranchMinGainEReal c P xLP j

/-- Definitional equality for `IsFullStrongBranchChoice`. -/
theorem isFullStrongBranchChoice_def (cands : Finset n) (c : n → ℝ) (P : Set (n → ℝ))
    (xLP : n → ℝ) (j : n) :
    IsFullStrongBranchChoice cands c P xLP j =
      (j ∈ cands ∧ ∀ k ∈ cands,
        strongBranchMinGainEReal c P xLP k ≤ strongBranchMinGainEReal c P xLP j) := by
  unfold IsFullStrongBranchChoice; rfl

/-- Logical equivalence characterization of `IsFullStrongBranchChoice`. -/
@[simp, grind =]
theorem isFullStrongBranchChoice_iff {cands : Finset n} {c : n → ℝ} {P : Set (n → ℝ)}
    {xLP : n → ℝ} {j : n} :
    IsFullStrongBranchChoice cands c P xLP j ↔
      j ∈ cands ∧ ∀ k ∈ cands,
        strongBranchMinGainEReal c P xLP k ≤ strongBranchMinGainEReal c P xLP j := by
  unfold IsFullStrongBranchChoice; rfl

/-- Every nonempty finite candidate set admits a full strong branching maximizer. -/
theorem exists_isFullStrongBranchChoice {cands : Finset n} (hne : cands.Nonempty)
    (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) :
    ∃ j, IsFullStrongBranchChoice cands c P xLP j := by
  simpa only [isFullStrongBranchChoice_iff] using
    Finset.exists_max_image cands (strongBranchMinGainEReal c P xLP) hne

/-- Full strong branching variable selection under Achterberg (2005)'s `μ`-weighted dual-bound
gain `strongBranchWeightedGainEReal μ`. -/
def IsFullStrongWeightedBranchChoice (μ : ℝ) (cands : Finset n) (c : n → ℝ) (P : Set (n → ℝ))
    (xLP : n → ℝ) (j : n) : Prop :=
  IsFullStrongBranchChoiceWith (strongBranchWeightedGainEReal μ) cands c P xLP j

/-- Definitional equality for `IsFullStrongWeightedBranchChoice`. -/
theorem isFullStrongWeightedBranchChoice_def (μ : ℝ) (cands : Finset n) (c : n → ℝ)
    (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) :
    IsFullStrongWeightedBranchChoice μ cands c P xLP j =
      (j ∈ cands ∧ ∀ k ∈ cands,
        strongBranchWeightedGainEReal μ c P xLP k ≤
          strongBranchWeightedGainEReal μ c P xLP j) := by
  unfold IsFullStrongWeightedBranchChoice IsFullStrongBranchChoiceWith; rfl

/-- Logical equivalence characterization of `IsFullStrongWeightedBranchChoice`. -/
@[simp, grind =]
theorem isFullStrongWeightedBranchChoice_iff {μ : ℝ} {cands : Finset n} {c : n → ℝ}
    {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} :
    IsFullStrongWeightedBranchChoice μ cands c P xLP j ↔
      j ∈ cands ∧ ∀ k ∈ cands,
        strongBranchWeightedGainEReal μ c P xLP k ≤
          strongBranchWeightedGainEReal μ c P xLP j := by
  unfold IsFullStrongWeightedBranchChoice IsFullStrongBranchChoiceWith; rfl

/-- At `μ = 0`, `IsFullStrongWeightedBranchChoice 0` coincides with `IsFullStrongBranchChoice`. -/
theorem isFullStrongWeightedBranchChoice_zero_iff {cands : Finset n} {c : n → ℝ}
    {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} :
    IsFullStrongWeightedBranchChoice 0 cands c P xLP j ↔
      IsFullStrongBranchChoice cands c P xLP j := by
  simp only [isFullStrongWeightedBranchChoice_iff, isFullStrongBranchChoice_iff,
    strongBranchWeightedGainEReal_zero]

/-- Full strong branching variable selection under Achterberg (2005)'s `ε`-product dual-bound
score `strongBranchProductScoreEReal ε`. -/
def IsFullStrongProductBranchChoice (ε : ℝ) (cands : Finset n) (c : n → ℝ) (P : Set (n → ℝ))
    (xLP : n → ℝ) (j : n) : Prop :=
  IsFullStrongBranchChoiceWith (strongBranchProductScoreEReal ε) cands c P xLP j

/-- Definitional equality for `IsFullStrongProductBranchChoice`. -/
theorem isFullStrongProductBranchChoice_def (ε : ℝ) (cands : Finset n) (c : n → ℝ)
    (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) :
    IsFullStrongProductBranchChoice ε cands c P xLP j =
      (j ∈ cands ∧ ∀ k ∈ cands,
        strongBranchProductScoreEReal ε c P xLP k ≤
          strongBranchProductScoreEReal ε c P xLP j) := by
  unfold IsFullStrongProductBranchChoice IsFullStrongBranchChoiceWith; rfl

/-- Logical equivalence characterization of `IsFullStrongProductBranchChoice`. -/
@[simp, grind =]
theorem isFullStrongProductBranchChoice_iff {ε : ℝ} {cands : Finset n} {c : n → ℝ}
    {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} :
    IsFullStrongProductBranchChoice ε cands c P xLP j ↔
      j ∈ cands ∧ ∀ k ∈ cands,
        strongBranchProductScoreEReal ε c P xLP k ≤
          strongBranchProductScoreEReal ε c P xLP j := by
  unfold IsFullStrongProductBranchChoice IsFullStrongBranchChoiceWith; rfl

/-- When `xLP` minimizes `c ⬝ᵥ ·` on `P` and both elementary child LP subproblems are nonempty,
`strongBranchMinGainEReal c P xLP j` coincides with the `EReal` coercion of
`strongBranchMinGain c P xLP j`. -/
theorem strongBranchMinGainEReal_eq_coe_strongBranchMinGain {c : n → ℝ} {P : Set (n → ℝ)}
    {xLP : n → ℝ} {j : n} (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x)
    (hL : (splitLeft P (elemSplitVec j) ⌊xLP j⌋).Nonempty)
    (hR : (splitRight P (elemSplitVec j) ⌊xLP j⌋).Nonempty) :
    strongBranchMinGainEReal c P xLP j = ((strongBranchMinGain c P xLP j : ℝ) : EReal) := by
  obtain ⟨xL, hxL⟩ := hL
  obtain ⟨xR, hxR⟩ := hR
  have hL_le : strongBranchDownVal c P j xLP ≤ ((c ⬝ᵥ xL : ℝ) : EReal) := by
    rw [strongBranchDownVal_def]; exact milpOptValue_le_of_mem hxL
  have hR_le : strongBranchUpVal c P j xLP ≤ ((c ⬝ᵥ xR : ℝ) : EReal) := by
    rw [strongBranchUpVal_def]; exact milpOptValue_le_of_mem hxR
  have hmin_le : min (strongBranchDownVal c P j xLP) (strongBranchUpVal c P j xLP) ≤
      ((c ⬝ᵥ xL : ℝ) : EReal) := le_trans (min_le_left _ _) hL_le
  have hsub_ne_top : strongBranchMinGainEReal c P xLP j ≠ ⊤ := by
    rw [strongBranchMinGainEReal_def]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top (c ⬝ᵥ xL - c ⬝ᵥ xLP))
      (by
        rw [EReal.coe_sub]
        simpa only [sub_eq_add_neg] using
          add_le_add hmin_le (le_refl (-((c ⬝ᵥ xLP : ℝ) : EReal))))
  have hsub_ne_bot : strongBranchMinGainEReal c P xLP j ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (strongBranchMinGainEReal_nonneg hopt)
  rw [strongBranchMinGain_def]
  exact (EReal.coe_toReal hsub_ne_top hsub_ne_bot).symm

/-- `IsFullStrongBranchChoice` is definitionally equivalent to maximizing
`strongBranchMinGainEReal c P xLP` over `cands` (generalizing the bounded-nonempty real
equivalence). -/
theorem isFullStrongBranchChoice_iff_strongBranchMinGainEReal {cands : Finset n} {c : n → ℝ}
    {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} (_hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x)
    (_hchild : ∀ k ∈ cands, (splitLeft P (elemSplitVec k) ⌊xLP k⌋).Nonempty ∧
      (splitRight P (elemSplitVec k) ⌊xLP k⌋).Nonempty) :
    IsFullStrongBranchChoice cands c P xLP j ↔
      j ∈ cands ∧ ∀ k ∈ cands,
        strongBranchMinGainEReal c P xLP k ≤ strongBranchMinGainEReal c P xLP j :=
  isFullStrongBranchChoice_iff

/-- Under LP optimality of `xLP` on `P` and child LP nonemptiness across `cands`,
`IsFullStrongBranchChoice` is equivalent to maximizing `strongBranchMinGain c P xLP` over
`cands`. -/
theorem isFullStrongBranchChoice_iff_strongBranchMinGain {cands : Finset n} {c : n → ℝ}
    {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x)
    (hchild : ∀ k ∈ cands, (splitLeft P (elemSplitVec k) ⌊xLP k⌋).Nonempty ∧
      (splitRight P (elemSplitVec k) ⌊xLP k⌋).Nonempty) :
    IsFullStrongBranchChoice cands c P xLP j ↔
      j ∈ cands ∧ ∀ k ∈ cands,
        strongBranchMinGain c P xLP k ≤ strongBranchMinGain c P xLP j := by
  rw [isFullStrongBranchChoice_iff]
  refine and_congr_right fun hj ↦ forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
  rw [strongBranchMinGainEReal_eq_coe_strongBranchMinGain hopt (hchild k hk).1 (hchild k hk).2,
    strongBranchMinGainEReal_eq_coe_strongBranchMinGain hopt (hchild j hj).1 (hchild j hj).2,
    EReal.coe_le_coe_iff]

/-- Whenever candidate `j` has both child LP subproblems infeasible (e.g. an immediate node
pruning candidate) while `xLP` is LP-optimal on `P`, `IsFullStrongBranchChoice` selects `j` over
all candidates with finite child LP values (without `Real.sInf ∅ = 0` distortion). -/
theorem isFullStrongBranchChoice_of_both_children_empty {cands : Finset n} {c : n → ℝ}
    {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} (hj : j ∈ cands)
    (hL : splitLeft P (elemSplitVec j) ⌊xLP j⌋ = ∅)
    (hR : splitRight P (elemSplitVec j) ⌊xLP j⌋ = ∅) :
    IsFullStrongBranchChoice cands c P xLP j := by
  refine isFullStrongBranchChoice_iff.mpr ⟨hj, fun k _ ↦ ?_⟩
  rw [strongBranchMinGainEReal_eq_top_of_empty c P xLP j hL hR]
  exact le_top

/-- Whenever candidate `j` has at least one infeasible child LP subproblem and `xLP` is LP-optimal
on `P`, Achterberg's weighted (`0 < μ ≤ 1`) and product (`0 < ε`) strong-branching rules assign
`j` score `⊤` and select `j` over every candidate in `cands`. -/
theorem isFullStrongWeighted_and_product_of_child_empty {cands : Finset n} {c : n → ℝ}
    {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} (hj : j ∈ cands)
    (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x)
    (hinf : splitLeft P (elemSplitVec j) ⌊xLP j⌋ = ∅ ∨
      splitRight P (elemSplitVec j) ⌊xLP j⌋ = ∅) :
    (∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → IsFullStrongWeightedBranchChoice μ cands c P xLP j) ∧
      (∀ {ε : ℝ}, 0 < ε → IsFullStrongProductBranchChoice ε cands c P xLP j) := by
  refine ⟨fun hμ0 hμ1 ↦ isFullStrongWeightedBranchChoice_iff.mpr ⟨hj, fun k _ ↦ ?_⟩,
    fun hε ↦ isFullStrongProductBranchChoice_iff.mpr ⟨hj, fun k _ ↦ ?_⟩⟩
  · rw [strongBranchWeightedGainEReal_eq_top_of_empty hμ0 hμ1 hopt hinf]; exact le_top
  · rw [strongBranchProductScoreEReal_eq_top_of_empty hε c P xLP j hinf]; exact le_top

end FullStrongBranchingChoice

/-! ### 2. Weak-GMI cut-vector norm and half-space dominance bridge -/

section WeakGMIDominanceBridge
variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ}

omit [Fintype n] in
/-- Zeroing basic coordinates in `weakGmiCutVec` recovers the coordinatewise weak-GMI tableau
formula `if i ∈ B.carrier then 0 else weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j) i`. -/
theorem weakGmiCutVec_nonbasic_eq [DecidableEq n] (B : SimplexBasis A) (j : n) (b : m → ℝ) :
    weakGmiCutVec (fun i ↦ if i ∈ B.carrier then 0 else B.tableauCoeff j i) (B.basicSol b j) =
      fun i ↦ if i ∈ B.carrier then 0 else weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j) i := by
  ext i
  rw [weakGmiCutVec_apply]
  by_cases hi : i ∈ B.carrier
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    by_cases ha : 0 ≤ B.tableauCoeff j i
    · rw [weakGmiCoeff_of_nonneg (by simp [hi, ha]), weakGmiCoeff_of_nonneg ha]; simp [hi]
    · have ha' : B.tableauCoeff j i < 0 := lt_of_not_ge ha
      rw [weakGmiCoeff_of_neg (by simp [hi, ha']), weakGmiCoeff_of_neg ha']; simp [hi]

/-- Identification of the singleton-`{j}` GMI cut vector with the elementary-split intersection cut
vector for any `j ∈ branchingCandidates B J b`. -/
theorem gmiCutVec_singleton_eq_intersectionCutVec [DecidableEq n] (B : SimplexBasis A)
    {J : Set n} {b : m → ℝ} {j : n} (hj : j ∈ branchingCandidates B J b) :
    gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) =
      B.intersectionCutVec b (splitClosedSlab (elemSplitVec j) ⌊B.basicSol b j⌋) := by
  rcases mem_branchingCandidates_iff.mp hj with ⟨hjB, _, hfrac⟩
  exact (B.intersectionCutVec_splitClosedSlab_elemSplitVec hjB hfrac).1.symm

/-- Reciprocal Euclidean norm formula for `weakGmiBranchScore B b j` in terms of the nonbasic
tableau weak-GMI coefficients `weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j)` (Eq. (16))
via `B.intersectionCutVec_splitClosedSlab_elemSplitVec`. -/
theorem weakGmiBranchScore_eq_one_div_norm_weakGmiCutVec [DecidableEq n] (B : SimplexBasis A)
    {J : Set n} {b : m → ℝ} {j : n} (hj : j ∈ branchingCandidates B J b) :
    weakGmiBranchScore B b j =
      1 / ‖WithLp.toLp 2 (fun i ↦ if i ∈ B.carrier then 0 else
        weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j) i)‖ := by
  rcases mem_branchingCandidates_iff.mp hj with ⟨hjB, _, hfrac⟩
  rw [weakGmiBranchScore_eq_one_div_norm B hj,
    funext (B.intersectionCutVec_splitClosedSlab_elemSplitVec hjB hfrac).2]

/-- Reciprocal Euclidean norm formula for `weakGmiBranchScore B b j` written directly via
`weakGmiCutVec` on the nonbasic tableau row. -/
theorem weakGmiBranchScore_eq_one_div_norm_nonbasicWeakGmiCutVec [DecidableEq n]
    (B : SimplexBasis A) {J : Set n} {b : m → ℝ} {j : n}
    (hj : j ∈ branchingCandidates B J b) :
    weakGmiBranchScore B b j =
      1 / ‖WithLp.toLp 2 (weakGmiCutVec
        (fun i ↦ if i ∈ B.carrier then 0 else B.tableauCoeff j i) (B.basicSol b j))‖ := by
  rw [weakGmiBranchScore_eq_one_div_norm_weakGmiCutVec B hj, weakGmiCutVec_nonbasic_eq]

/-- Direct Euclidean cut-efficacy formula for `weakGmiBranchScore B b j` in terms of the nonbasic
tableau weak-GMI coefficients (Eq. (16)). -/
theorem weakGmiBranchScore_eq_cutEfficacy_nonbasicWeakGmi [DecidableEq n] (B : SimplexBasis A)
    {J : Set n} {b : m → ℝ} {j : n} (hj : j ∈ branchingCandidates B J b) :
    weakGmiBranchScore B b j =
      cutEfficacy (-fun i ↦ if i ∈ B.carrier then 0 else
        weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j) i) (-1) (B.basicSol b) := by
  rcases mem_branchingCandidates_iff.mp hj with ⟨hjB, _, hfrac⟩
  rw [weakGmiBranchScore_def,
    funext (B.intersectionCutVec_splitClosedSlab_elemSplitVec hjB hfrac).2]

/-- Strengthened GMI cut half-space inclusion into the weak-GMI cut half-space on the standard-form
LP feasible region `{x | LinearProgramming.IsPrimalFeasible A b x}` for any
`j ∈ branchingCandidates B J b`. -/
theorem gmiCutHalfspace_subset_weakGmiCutHalfspace (B : SimplexBasis A) {J : Set n}
    {b : m → ℝ} {j : n} (hj : j ∈ branchingCandidates B J b) :
    {x | LinearProgramming.IsPrimalFeasible A b x} ∩
        cutHalfspace (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) ⊆
      {x | LinearProgramming.IsPrimalFeasible A b x} ∩
        cutHalfspace (-gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j)) (-1) := by
  rcases mem_branchingCandidates_iff.mp hj with ⟨_, hjJ, hfrac⟩
  intro x ⟨hx_feas, hx_cut⟩
  refine ⟨hx_feas, mem_cutHalfspace_iff.mpr ?_⟩
  rw [mem_cutHalfspace_iff, neg_dotProduct, neg_le_neg_iff, ← gmiCutLhs_def] at hx_cut
  rw [neg_dotProduct, neg_le_neg_iff, ← gmiCutLhs_def]
  exact one_le_gmiCutLhs_of_subset hfrac (Set.singleton_subset_iff.mpr hjJ) hx_feas.nonneg hx_cut

end WeakGMIDominanceBridge

/-! ### 3. Objective-freeness versus strong-branching objective sensitivity -/

section ObjectiveReversal

private lemma forall_max_pair_iff {α β : Type*} [DecidableEq α] [LinearOrder β]
    {s : Finset α} {f : α → β} {a b : α} (hs : s = {a, b}) (hlt : f b < f a) (j : α) :
    (j ∈ s ∧ ∀ k ∈ s, f k ≤ f j) ↔ j = a := by
  subst hs
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨hj, hka, _⟩ ↦ ?_, fun hja ↦ ?_⟩
  · rcases hj with rfl | rfl <;> [rfl; exact absurd hka (not_le_of_gt hlt)]
  · subst hja; exact ⟨Or.inl rfl, le_rfl, hlt.le⟩

private def sbRevMatrix : Matrix (Fin 3) (Fin 7) ℝ := Matrix.of fun r ↦
  match r with
  | 0 => ![1, 0, 0, -1, 1, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, -1, 1]
  | 2 => ![0, 0, 1, 1, 1, 1, 1]

private noncomputable def sbRevRhs : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]

private def sbRevIntSet : Set (Fin 7) := {0, 1}

private noncomputable def sbRevSol : Fin 7 → ℝ := ![1 / 2, 1 / 2, 1, 0, 0, 0, 0]

private lemma isPrimalFeasible_sbRevMatrix_iff (v : Fin 7 → ℝ) :
    LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v ↔
      (v 0 - v 3 + v 4 = 1 / 2 ∧ v 1 - v 5 + v 6 = 1 / 2 ∧
        v 2 + v 3 + v 4 + v 5 + v 6 = 1) ∧ ∀ i, 0 ≤ v i := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine and_congr_left fun _ ↦ ⟨fun heq ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · have hr := congrFun heq 0
    dsimp [sbRevMatrix, sbRevRhs, Matrix.mulVec, dotProduct] at hr
    rw [Fin.sum_univ_seven] at hr; dsimp at hr; linarith
  · have hr := congrFun heq 1
    dsimp [sbRevMatrix, sbRevRhs, Matrix.mulVec, dotProduct] at hr
    rw [Fin.sum_univ_seven] at hr; dsimp at hr; linarith
  · have hr := congrFun heq 2
    dsimp [sbRevMatrix, sbRevRhs, Matrix.mulVec, dotProduct] at hr
    rw [Fin.sum_univ_seven] at hr; dsimp at hr; linarith
  · ext r; fin_cases r <;>
      (dsimp [sbRevMatrix, sbRevRhs, Matrix.mulVec, dotProduct]
       rw [Fin.sum_univ_seven]; dsimp; linarith)

private noncomputable def sbRevBasis : SimplexBasis sbRevMatrix :=
  have h3 : (Finset.univ : Finset ({0, 1, 2} : Finset (Fin 7))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x <;> simp_all
  SimplexBasis.mkOfLinearInv (A := sbRevMatrix) ({0, 1, 2} : Finset (Fin 7))
    { toFun := fun y j ↦ if j.1 = 0 then y 0 else if j.1 = 1 then y 1 else y 2
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl }
    (fun v ⟨j, hj⟩ ↦ by
      rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (change ∑ k : ({0, 1, 2} : Finset (Fin 7)), sbRevMatrix _ k.1 * v k = _
         rw [h3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [sbRevMatrix]))
    (fun y r ↦ by
      rw [h3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      fin_cases r <;> simp [sbRevMatrix])

private lemma basicSol_sbRevBasis :
    LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs sbRevSol ∧
      sbRevBasis.basicSol sbRevRhs = sbRevSol := by
  have hxLP : LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs sbRevSol :=
    (isPrimalFeasible_sbRevMatrix_iff sbRevSol).mpr ⟨by dsimp [sbRevSol]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num [sbRevSol]⟩
  have hBc : sbRevBasis.carrier = {0, 1, 2} := rfl
  refine ⟨hxLP, (sbRevBasis.eq_basicSol_of_mulVec_eq hxLP.1 fun i hi ↦ ?_).symm⟩
  fin_cases i <;> simp_all [sbRevSol]

private lemma compact_milpNonempty_and_candidates_sbRev :
    IsCompact {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v} ∧
      (milpStdFeasibleSet sbRevMatrix sbRevRhs sbRevIntSet).Nonempty ∧
      branchingCandidates sbRevBasis sbRevIntSet sbRevRhs = {0, 1} := by
  have hP_cpt : IsCompact {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v} := by
    refine (isCompact_Icc (a := (0 : Fin 7 → ℝ)) (b := fun _ ↦ 2)).of_isClosed_subset
      (isConvexPolyhedron_setOf_isPrimalFeasible sbRevMatrix sbRevRhs).isClosed fun v hv ↦ ?_
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv with ⟨⟨h0, h1, h2⟩, hnn⟩
    refine ⟨hnn, fun i ↦ ?_⟩
    have hv3 := hnn 3; have hv4 := hnn 4; have hv5 := hnn 5; have hv6 := hnn 6; have hv2 := hnn 2
    fin_cases i <;> dsimp <;> linarith
  have hmilp : (milpStdFeasibleSet sbRevMatrix sbRevRhs sbRevIntSet).Nonempty := by
    refine ⟨![1, 1, 0, 1 / 2, 0, 1 / 2, 0], mem_milpStdFeasibleSet_iff.mpr
      ⟨(isPrimalFeasible_sbRevMatrix_iff _).mpr ⟨by norm_num,
        fun i ↦ by fin_cases i <;> norm_num⟩, ?_⟩⟩
    rw [mem_mixedIntPoints_iff]; intro i hi
    rcases (by simpa [sbRevIntSet] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
      exact ⟨1, by norm_num⟩
  have hf_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hBc : sbRevBasis.carrier = {0, 1, 2} := rfl
  refine ⟨hP_cpt, hmilp, ?_⟩
  ext j; rw [mem_branchingCandidates_iff, hBc, basicSol_sbRevBasis.2]
  fin_cases j <;> norm_num [sbRevIntSet, sbRevSol, hf_half]

private lemma isPrimalOptimal_unique_sbRev {c : Fin 7 → ℝ} {w₀ w₁ : ℝ}
    (hcd : ∀ v, c ⬝ᵥ v = w₀ * v 3 + w₀ * v 4 + w₁ * v 5 + w₁ * v 6) (hw₀ : 0 < w₀)
    (hw₁ : 0 < w₁) :
    LinearProgramming.IsPrimalOptimal sbRevMatrix sbRevRhs c sbRevSol ∧
      ∀ v, LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v →
        c ⬝ᵥ v = c ⬝ᵥ sbRevSol → v = sbRevSol := by
  have hxLP_c : c ⬝ᵥ sbRevSol = 0 := by rw [hcd sbRevSol]; norm_num [sbRevSol]
  refine ⟨LinearProgramming.isPrimalOptimal_iff.mpr ⟨basicSol_sbRevBasis.1, fun v hv ↦ ?_⟩,
    fun v hv heq ↦ ?_⟩
  · rw [hxLP_c, hcd v]
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv with ⟨_, hnn⟩
    nlinarith [hnn 3, hnn 4, hnn 5, hnn 6]
  · rw [hxLP_c, hcd v] at heq
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv with ⟨⟨hr0, hr1, hr2⟩, hnn⟩
    have h30 : v 3 = 0 := by nlinarith [hnn 3, hnn 4, hnn 5, hnn 6]
    have h40 : v 4 = 0 := by nlinarith [hnn 3, hnn 4, hnn 5, hnn 6]
    have h50 : v 5 = 0 := by nlinarith [hnn 3, hnn 4, hnn 5, hnn 6]
    have h60 : v 6 = 0 := by nlinarith [hnn 3, hnn 4, hnn 5, hnn 6]
    ext i; fin_cases i <;> dsimp [sbRevSol] <;> linarith

private lemma child_mem_sbRev_zero :
    (![0, 1 / 2, 1 / 2, 0, 1 / 2, 0, 0] : Fin 7 → ℝ) ∈
        splitLeft {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (elemSplitVec 0) ⌊sbRevSol 0⌋ ∧
      (![1, 1 / 2, 1 / 2, 1 / 2, 0, 0, 0] : Fin 7 → ℝ) ∈
        splitRight {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (elemSplitVec 0) ⌊sbRevSol 0⌋ := by
  have hxLP0 : ⌊sbRevSol 0⌋ = 0 := by
    dsimp [sbRevSol]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hxLP0, splitLeft_elemSplitVec, splitRight_elemSplitVec]
  exact ⟨⟨(isPrimalFeasible_sbRevMatrix_iff _).mpr
      ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩, by norm_num⟩,
    ⟨(isPrimalFeasible_sbRevMatrix_iff _).mpr
      ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩, by norm_num⟩⟩

private lemma child_mem_sbRev_one :
    (![1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2] : Fin 7 → ℝ) ∈
        splitLeft {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (elemSplitVec 1) ⌊sbRevSol 1⌋ ∧
      (![1 / 2, 1, 1 / 2, 0, 0, 1 / 2, 0] : Fin 7 → ℝ) ∈
        splitRight {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (elemSplitVec 1) ⌊sbRevSol 1⌋ := by
  have hxLP1 : ⌊sbRevSol 1⌋ = 0 := by
    dsimp [sbRevSol]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hxLP1, splitLeft_elemSplitVec, splitRight_elemSplitVec]
  exact ⟨⟨(isPrimalFeasible_sbRevMatrix_iff _).mpr
      ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩, by norm_num⟩,
    ⟨(isPrimalFeasible_sbRevMatrix_iff _).mpr
      ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩, by norm_num⟩⟩

private lemma strongBranchMinGain_sbRev_zero {c : Fin 7 → ℝ} {w₀ w₁ : ℝ}
    (hcd : ∀ v, c ⬝ᵥ v = w₀ * v 3 + w₀ * v 4 + w₁ * v 5 + w₁ * v 6) (hw₀ : 0 ≤ w₀)
    (hw₁ : 0 ≤ w₁) :
    strongBranchMinGain c {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
      sbRevSol 0 = w₀ / 2 := by
  have hxLP0 : ⌊sbRevSol 0⌋ = 0 := by
    dsimp [sbRevSol]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  let vL : Fin 7 → ℝ := ![0, 1 / 2, 1 / 2, 0, 1 / 2, 0, 0]
  let vR : Fin 7 → ℝ := ![1, 1 / 2, 1 / 2, 1 / 2, 0, 0, 0]
  obtain ⟨hvL, hvR⟩ := child_mem_sbRev_zero
  rw [strongBranchMinGain_eq_of_child_min hvL (fun v hv ↦ ?_) hvR (fun v hv ↦ ?_),
    hcd vL, hcd vR, hcd sbRevSol]
  · dsimp [vL, vR, sbRevSol]; ring_nf; exact min_self _
  · rw [hxLP0, splitLeft_elemSplitVec] at hv
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv.1 with ⟨⟨hr0, _, _⟩, hnn⟩
    have hv0 : v 0 ≤ 0 := by simpa using hv.2
    have hv4 : 1 / 2 ≤ v 4 := by linarith [hnn 3]
    rw [hcd vL, hcd v]; dsimp [vL]; nlinarith [hnn 3, hnn 5, hnn 6]
  · rw [hxLP0, splitRight_elemSplitVec] at hv
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv.1 with ⟨⟨hr0, _, _⟩, hnn⟩
    have hv0 : 1 ≤ v 0 := by simpa using hv.2
    have hv3 : 1 / 2 ≤ v 3 := by linarith [hnn 4]
    rw [hcd vR, hcd v]; dsimp [vR]; nlinarith [hnn 4, hnn 5, hnn 6]

private lemma strongBranchMinGain_sbRev_one {c : Fin 7 → ℝ} {w₀ w₁ : ℝ}
    (hcd : ∀ v, c ⬝ᵥ v = w₀ * v 3 + w₀ * v 4 + w₁ * v 5 + w₁ * v 6) (hw₀ : 0 ≤ w₀)
    (hw₁ : 0 ≤ w₁) :
    strongBranchMinGain c {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
      sbRevSol 1 = w₁ / 2 := by
  have hxLP1 : ⌊sbRevSol 1⌋ = 0 := by
    dsimp [sbRevSol]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  let vL : Fin 7 → ℝ := ![1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2]
  let vR : Fin 7 → ℝ := ![1 / 2, 1, 1 / 2, 0, 0, 1 / 2, 0]
  obtain ⟨hvL, hvR⟩ := child_mem_sbRev_one
  rw [strongBranchMinGain_eq_of_child_min hvL (fun v hv ↦ ?_) hvR (fun v hv ↦ ?_),
    hcd vL, hcd vR, hcd sbRevSol]
  · dsimp [vL, vR, sbRevSol]; ring_nf; exact min_self _
  · rw [hxLP1, splitLeft_elemSplitVec] at hv
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv.1 with ⟨⟨_, hr1, _⟩, hnn⟩
    have hv1 : v 1 ≤ 0 := by simpa using hv.2
    have hv6 : 1 / 2 ≤ v 6 := by linarith [hnn 5]
    rw [hcd vL, hcd v]; dsimp [vL]; nlinarith [hnn 3, hnn 4, hnn 5]
  · rw [hxLP1, splitRight_elemSplitVec] at hv
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv.1 with ⟨⟨_, hr1, _⟩, hnn⟩
    have hv1 : 1 ≤ v 1 := by simpa using hv.2
    have hv5 : 1 / 2 ≤ v 5 := by linarith [hnn 6]
    rw [hcd vR, hcd v]; dsimp [vR]; nlinarith [hnn 3, hnn 4, hnn 6]

private lemma tableauRow_sbRevBasis :
    sbRevBasis.tableauRowVec 0 = ![1, 0, 0, -1, 1, 0, 0] ∧
      sbRevBasis.tableauRowVec 1 = ![0, 1, 0, 0, 0, -1, 1] := by
  have hBc : sbRevBasis.carrier = {0, 1, 2} := rfl
  have hB0 : (0 : Fin 7) ∈ sbRevBasis.carrier := by rw [hBc]; decide
  have hB1 : (1 : Fin 7) ∈ sbRevBasis.carrier := by rw [hBc]; decide
  have hcol (i : Fin 7) : sbRevBasis.basicSol (fun r ↦ sbRevMatrix r i) =
      ![sbRevMatrix 0 i, sbRevMatrix 1 i, sbRevMatrix 2 i, 0, 0, 0, 0] :=
    (sbRevBasis.eq_basicSol_of_mulVec_eq (by
        ext r; fin_cases r <;>
          (dsimp [sbRevMatrix, Matrix.mulVec, dotProduct]
           rw [Fin.sum_univ_seven]; dsimp; ring))
      fun k hk ↦ by rw [hBc] at hk; fin_cases k <;> simp_all).symm
  refine ⟨?_, ?_⟩
  · rw [sbRevBasis.tableauRowVec_eq_tableauCoeff hB0]; ext i
    rw [sbRevBasis.tableauCoeff_def, hcol i]; fin_cases i <;> simp [sbRevMatrix]
  · rw [sbRevBasis.tableauRowVec_eq_tableauCoeff hB1]; ext i
    rw [sbRevBasis.tableauCoeff_def, hcol i]; fin_cases i <;> simp [sbRevMatrix]

private lemma gmiCutVec_sbRevBasis_eq :
    gmiCutVec ({0} : Set (Fin 7)) (sbRevBasis.tableauRowVec 0)
        (sbRevBasis.basicSol sbRevRhs 0) = ![0, 0, 0, 2, 2, 0, 0] ∧
      gmiCutVec ({1} : Set (Fin 7)) (sbRevBasis.tableauRowVec 1)
        (sbRevBasis.basicSol sbRevRhs 1) = ![0, 0, 0, 0, 0, 2, 2] ∧
      gmiCutVec sbRevIntSet (sbRevBasis.tableauRowVec 0)
        (sbRevBasis.basicSol sbRevRhs 0) = ![0, 0, 0, 2, 2, 0, 0] ∧
      gmiCutVec sbRevIntSet (sbRevBasis.tableauRowVec 1)
        (sbRevBasis.basicSol sbRevRhs 1) = ![0, 0, 0, 0, 0, 2, 2] := by
  obtain ⟨hrow0, hrow1⟩ := tableauRow_sbRevBasis
  have hsol := basicSol_sbRevBasis.2
  have hf_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hvec0 {S : Set (Fin 7)} (h0 : (0 : Fin 7) ∈ S) (h3 : (3 : Fin 7) ∉ S)
      (h4 : (4 : Fin 7) ∉ S) :
      gmiCutVec S (sbRevBasis.tableauRowVec 0) (sbRevBasis.basicSol sbRevRhs 0) =
        ![0, 0, 0, 2, 2, 0, 0] := by
    rw [hrow0, hsol]; dsimp [sbRevSol]; ext i; rw [gmiCutVec_apply]
    fin_cases i
    · exact gmiCoeff_eq_zero_of_mem_of_intCast h0 (z := 1) (by norm_num)
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · dsimp; rw [gmiCoeff_of_notMem_of_neg h3 (by norm_num), hf_half]; norm_num
    · dsimp; rw [gmiCoeff_of_notMem_of_nonneg h4 (by norm_num), hf_half]; norm_num
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
  have hvec1 {S : Set (Fin 7)} (h1 : (1 : Fin 7) ∈ S) (h5 : (5 : Fin 7) ∉ S)
      (h6 : (6 : Fin 7) ∉ S) :
      gmiCutVec S (sbRevBasis.tableauRowVec 1) (sbRevBasis.basicSol sbRevRhs 1) =
        ![0, 0, 0, 0, 0, 2, 2] := by
    rw [hrow1, hsol]; dsimp [sbRevSol]; ext i; rw [gmiCutVec_apply]
    fin_cases i
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · exact gmiCoeff_eq_zero_of_mem_of_intCast h1 (z := 1) (by norm_num)
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · dsimp; rw [gmiCoeff_of_notMem_of_neg h5 (by norm_num), hf_half]; norm_num
    · dsimp; rw [gmiCoeff_of_notMem_of_nonneg h6 (by norm_num), hf_half]; norm_num
  refine ⟨hvec0 (mem_singleton 0) (by decide) (by decide),
    hvec1 (mem_singleton 1) (by decide) (by decide),
    hvec0 (by simp [sbRevIntSet]) (by simp [sbRevIntSet]) (by simp [sbRevIntSet]),
    hvec1 (by simp [sbRevIntSet]) (by simp [sbRevIntSet]) (by simp [sbRevIntSet])⟩

/-- **Objective-freeness of GMI/weak-GMI branching versus strong-branching objective sensitivity.**
There exists a compact, integer-feasible standard-form MILP `(A, b, J)` on `Fin 3 × Fin 7` with a
primal-feasible basis `B` (`branchingCandidates B J b = {0, 1}`), nonempty elementary child LP
subproblems on every candidate, and two objectives `c₁, c₂` for both of which `B.basicSol b` is
the unique LP-optimal solution, such that both `strongBranchMinGain` and `strongBranchMinGainEReal`
(and hence `IsFullStrongBranchChoice`) flip between `0` under `c₁` and `1` under `c₂` while
`gmiBranchScore B J b` and `weakGmiBranchScore B b` remain objective-independent with strictly
positive efficacy and `IsGMIBranchChoice B J b 0` and `IsWeakGMIBranchChoice B J b 0`. -/
theorem exists_strongBranch_objective_reversal :
    ∃ (A : Matrix (Fin 3) (Fin 7) ℝ) (b : Fin 3 → ℝ) (J : Set (Fin 7)) (B : SimplexBasis A)
      (c₁ c₂ : Fin 7 → ℝ),
      IsCompact {v | LinearProgramming.IsPrimalFeasible A b v} ∧
      (milpStdFeasibleSet A b J).Nonempty ∧
      branchingCandidates B J b = {0, 1} ∧
      (∀ k ∈ branchingCandidates B J b,
        (splitLeft {v | LinearProgramming.IsPrimalFeasible A b v} (elemSplitVec k)
            ⌊B.basicSol b k⌋).Nonempty ∧
          (splitRight {v | LinearProgramming.IsPrimalFeasible A b v} (elemSplitVec k)
            ⌊B.basicSol b k⌋).Nonempty) ∧
      LinearProgramming.IsPrimalOptimal A b c₁ (B.basicSol b) ∧
      LinearProgramming.IsPrimalOptimal A b c₂ (B.basicSol b) ∧
      (∀ v, LinearProgramming.IsPrimalFeasible A b v →
        c₁ ⬝ᵥ v = c₁ ⬝ᵥ B.basicSol b → v = B.basicSol b) ∧
      (∀ v, LinearProgramming.IsPrimalFeasible A b v →
        c₂ ⬝ᵥ v = c₂ ⬝ᵥ B.basicSol b → v = B.basicSol b) ∧
      strongBranchMinGain c₁ {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) 1 <
        strongBranchMinGain c₁ {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) 0 ∧
      strongBranchMinGain c₂ {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) 0 <
        strongBranchMinGain c₂ {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) 1 ∧
      strongBranchMinGainEReal c₁ {v | LinearProgramming.IsPrimalFeasible A b v}
          (B.basicSol b) 1 <
        strongBranchMinGainEReal c₁ {v | LinearProgramming.IsPrimalFeasible A b v}
          (B.basicSol b) 0 ∧
      strongBranchMinGainEReal c₂ {v | LinearProgramming.IsPrimalFeasible A b v}
          (B.basicSol b) 0 <
        strongBranchMinGainEReal c₂ {v | LinearProgramming.IsPrimalFeasible A b v}
          (B.basicSol b) 1 ∧
      (∀ j, IsFullStrongBranchChoice (branchingCandidates B J b) c₁
        {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) j ↔ j = 0) ∧
      (∀ j, IsFullStrongBranchChoice (branchingCandidates B J b) c₂
        {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) j ↔ j = 1) ∧
      0 < gmiBranchScore B J b 0 ∧
      0 < weakGmiBranchScore B b 0 ∧
      IsGMIBranchChoice B J b 0 ∧
      IsWeakGMIBranchChoice B J b 0 := by
  let c₁ : Fin 7 → ℝ := ![0, 0, 0, 2, 2, 1, 1]
  let c₂ : Fin 7 → ℝ := ![0, 0, 0, 1, 1, 2, 2]
  have hc1_dot (v : Fin 7 → ℝ) : c₁ ⬝ᵥ v = 2 * v 3 + 2 * v 4 + 1 * v 5 + 1 * v 6 := by
    dsimp [c₁, dotProduct]; rw [Fin.sum_univ_seven]; dsimp; ring
  have hc2_dot (v : Fin 7 → ℝ) : c₂ ⬝ᵥ v = 1 * v 3 + 1 * v 4 + 2 * v 5 + 2 * v 6 := by
    dsimp [c₂, dotProduct]; rw [Fin.sum_univ_seven]; dsimp; ring
  have hsol := basicSol_sbRevBasis.2
  obtain ⟨hcpt, hmilp, hcand⟩ := compact_milpNonempty_and_candidates_sbRev
  obtain ⟨hw0_vec, hw1_vec, hg0_vec, hg1_vec⟩ := gmiCutVec_sbRevBasis_eq
  have hc0 : (0 : Fin 7) ∈ branchingCandidates sbRevBasis sbRevIntSet sbRevRhs := by
    rw [hcand]; decide
  have hc1 : (1 : Fin 7) ∈ branchingCandidates sbRevBasis sbRevIntSet sbRevRhs := by
    rw [hcand]; decide
  have hchild :
      ∀ k ∈ branchingCandidates sbRevBasis sbRevIntSet sbRevRhs,
        (splitLeft {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (elemSplitVec k) ⌊sbRevBasis.basicSol sbRevRhs k⌋).Nonempty ∧
          (splitRight {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (elemSplitVec k) ⌊sbRevBasis.basicSol sbRevRhs k⌋).Nonempty := by
    intro k hk
    rw [hcand, Finset.mem_insert, Finset.mem_singleton] at hk
    rw [hsol]
    rcases hk with rfl | rfl
    · exact ⟨⟨_, child_mem_sbRev_zero.1⟩, ⟨_, child_mem_sbRev_zero.2⟩⟩
    · exact ⟨⟨_, child_mem_sbRev_one.1⟩, ⟨_, child_mem_sbRev_one.2⟩⟩
  have hnorm_eq :
      ‖WithLp.toLp 2 (![0, 0, 0, 0, 0, 2, 2] : Fin 7 → ℝ)‖ =
        ‖WithLp.toLp 2 (![0, 0, 0, 2, 2, 0, 0] : Fin 7 → ℝ)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_toLp_two_sq, norm_toLp_two_sq]; norm_num [dotProduct, Fin.sum_univ_seven])
  have hg_eq : gmiBranchScore sbRevBasis sbRevIntSet sbRevRhs 1 =
      gmiBranchScore sbRevBasis sbRevIntSet sbRevRhs 0 := by
    rw [gmiBranchScore_eq_one_div_norm sbRevBasis hc1,
      gmiBranchScore_eq_one_div_norm sbRevBasis hc0, hg1_vec, hg0_vec, hnorm_eq]
  have hw_eq : weakGmiBranchScore sbRevBasis sbRevRhs 1 =
      weakGmiBranchScore sbRevBasis sbRevRhs 0 := by
    rw [weakGmiBranchScore_eq_one_div_norm sbRevBasis hc1,
      weakGmiBranchScore_eq_one_div_norm sbRevBasis hc0, hw1_vec, hw0_vec, hnorm_eq]
  have hopt1 := isPrimalOptimal_unique_sbRev hc1_dot (by norm_num) (by norm_num)
  have hopt2 := isPrimalOptimal_unique_sbRev hc2_dot (by norm_num) (by norm_num)
  have hlt1 :
      strongBranchMinGain c₁ {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (sbRevBasis.basicSol sbRevRhs) 1 <
        strongBranchMinGain c₁ {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (sbRevBasis.basicSol sbRevRhs) 0 := by
    rw [hsol, strongBranchMinGain_sbRev_one hc1_dot (by norm_num) (by norm_num),
      strongBranchMinGain_sbRev_zero hc1_dot (by norm_num) (by norm_num)]
    norm_num
  have hlt2 :
      strongBranchMinGain c₂ {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (sbRevBasis.basicSol sbRevRhs) 0 <
        strongBranchMinGain c₂ {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (sbRevBasis.basicSol sbRevRhs) 1 := by
    rw [hsol, strongBranchMinGain_sbRev_zero hc2_dot (by norm_num) (by norm_num),
      strongBranchMinGain_sbRev_one hc2_dot (by norm_num) (by norm_num)]
    norm_num
  have hlt1_ereal :
      strongBranchMinGainEReal c₁ {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (sbRevBasis.basicSol sbRevRhs) 1 <
        strongBranchMinGainEReal c₁ {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (sbRevBasis.basicSol sbRevRhs) 0 := by
    have hopt1' := (LinearProgramming.isPrimalOptimal_iff.mp (hsol.symm ▸ hopt1.1)).2
    rw [strongBranchMinGainEReal_eq_coe_strongBranchMinGain hopt1'
        (hchild 1 hc1).1 (hchild 1 hc1).2,
      strongBranchMinGainEReal_eq_coe_strongBranchMinGain hopt1'
        (hchild 0 hc0).1 (hchild 0 hc0).2,
      EReal.coe_lt_coe_iff]
    exact hlt1
  have hlt2_ereal :
      strongBranchMinGainEReal c₂ {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (sbRevBasis.basicSol sbRevRhs) 0 <
        strongBranchMinGainEReal c₂ {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
          (sbRevBasis.basicSol sbRevRhs) 1 := by
    have hopt2' := (LinearProgramming.isPrimalOptimal_iff.mp (hsol.symm ▸ hopt2.1)).2
    rw [strongBranchMinGainEReal_eq_coe_strongBranchMinGain hopt2'
        (hchild 0 hc0).1 (hchild 0 hc0).2,
      strongBranchMinGainEReal_eq_coe_strongBranchMinGain hopt2'
        (hchild 1 hc1).1 (hchild 1 hc1).2,
      EReal.coe_lt_coe_iff]
    exact hlt2
  refine ⟨sbRevMatrix, sbRevRhs, sbRevIntSet, sbRevBasis, c₁, c₂, hcpt, hmilp, hcand, hchild,
    hsol.symm ▸ hopt1.1, hsol.symm ▸ hopt2.1,
    fun v hv heq ↦ by rw [hsol] at heq ⊢; exact hopt1.2 v hv heq,
    fun v hv heq ↦ by rw [hsol] at heq ⊢; exact hopt2.2 v hv heq, hlt1, hlt2,
    hlt1_ereal, hlt2_ereal, fun j ↦ ?_, fun j ↦ ?_,
    gmiBranchScore_pos sbRevBasis hmilp hc0,
    weakGmiBranchScore_pos sbRevBasis hmilp hc0,
    isGMIBranchChoice_iff.mpr ⟨hc0, fun k hk ↦ ?_⟩,
    isWeakGMIBranchChoice_iff.mpr ⟨hc0, fun k hk ↦ ?_⟩⟩
  · rw [isFullStrongBranchChoice_iff]; exact forall_max_pair_iff hcand hlt1_ereal j
  · rw [isFullStrongBranchChoice_iff]
    exact forall_max_pair_iff (hcand.trans (Finset.pair_comm 0 1)) hlt2_ereal j
  · simp only [hcand, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> [exact le_rfl; exact hg_eq.le]
  · simp only [hcand, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> [exact le_rfl; exact hw_eq.le]

private lemma strongBranchWeighted_and_product_sbRev_zero (μ ε : ℝ) {c : Fin 7 → ℝ} {w₀ w₁ : ℝ}
    (hcd : ∀ v, c ⬝ᵥ v = w₀ * v 3 + w₀ * v 4 + w₁ * v 5 + w₁ * v 6) (hw₀ : 0 ≤ w₀)
    (hw₁ : 0 ≤ w₁) :
    strongBranchWeightedGainEReal μ c
        {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v} sbRevSol 0 =
        ((w₀ / 2 : ℝ) : EReal) ∧
      strongBranchProductScoreEReal ε c
        {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v} sbRevSol 0 =
          ((max (w₀ / 2) ε * max (w₀ / 2) ε : ℝ) : EReal) := by
  have hxLP0 : ⌊sbRevSol 0⌋ = 0 := by
    dsimp [sbRevSol]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  let vL : Fin 7 → ℝ := ![0, 1 / 2, 1 / 2, 0, 1 / 2, 0, 0]
  let vR : Fin 7 → ℝ := ![1, 1 / 2, 1 / 2, 1 / 2, 0, 0, 0]
  obtain ⟨hvL, hvR⟩ := child_mem_sbRev_zero
  have hminL : ∀ v ∈ splitLeft {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
      (elemSplitVec 0) ⌊sbRevSol 0⌋, c ⬝ᵥ vL ≤ c ⬝ᵥ v := fun v hv ↦ by
    rw [hxLP0, splitLeft_elemSplitVec] at hv
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv.1 with ⟨⟨hr0, _, _⟩, hnn⟩
    have hv0 : v 0 ≤ 0 := by simpa using hv.2
    have hv4 : 1 / 2 ≤ v 4 := by linarith [hnn 3]
    rw [hcd vL, hcd v]; dsimp [vL]; nlinarith [hnn 3, hnn 5, hnn 6]
  have hminR : ∀ v ∈ splitRight {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
      (elemSplitVec 0) ⌊sbRevSol 0⌋, c ⬝ᵥ vR ≤ c ⬝ᵥ v := fun v hv ↦ by
    rw [hxLP0, splitRight_elemSplitVec] at hv
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv.1 with ⟨⟨hr0, _, _⟩, hnn⟩
    have hv0 : 1 ≤ v 0 := by simpa using hv.2
    have hv3 : 1 / 2 ≤ v 3 := by linarith [hnn 4]
    rw [hcd vR, hcd v]; dsimp [vR]; nlinarith [hnn 4, hnn 5, hnn 6]
  have hvL_val : c ⬝ᵥ vL - c ⬝ᵥ sbRevSol = w₀ / 2 := by
    rw [hcd vL, hcd sbRevSol]; dsimp [vL, sbRevSol]; ring
  have hvR_val : c ⬝ᵥ vR - c ⬝ᵥ sbRevSol = w₀ / 2 := by
    rw [hcd vR, hcd sbRevSol]; dsimp [vR, sbRevSol]; ring
  refine ⟨?_, ?_⟩
  · rw [strongBranchWeightedGainEReal_eq_of_child_min μ hvL hminL hvR hminR, hvL_val, hvR_val,
      min_self, max_self]
    congr 1; ring
  · rw [strongBranchProductScoreEReal_eq_of_child_min ε hvL hminL hvR hminR, hvL_val, hvR_val]

private lemma strongBranchWeighted_and_product_sbRev_one (μ ε : ℝ) {c : Fin 7 → ℝ} {w₀ w₁ : ℝ}
    (hcd : ∀ v, c ⬝ᵥ v = w₀ * v 3 + w₀ * v 4 + w₁ * v 5 + w₁ * v 6) (hw₀ : 0 ≤ w₀)
    (hw₁ : 0 ≤ w₁) :
    strongBranchWeightedGainEReal μ c
        {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v} sbRevSol 1 =
        ((w₁ / 2 : ℝ) : EReal) ∧
      strongBranchProductScoreEReal ε c
        {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v} sbRevSol 1 =
          ((max (w₁ / 2) ε * max (w₁ / 2) ε : ℝ) : EReal) := by
  have hxLP1 : ⌊sbRevSol 1⌋ = 0 := by
    dsimp [sbRevSol]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  let vL : Fin 7 → ℝ := ![1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2]
  let vR : Fin 7 → ℝ := ![1 / 2, 1, 1 / 2, 0, 0, 1 / 2, 0]
  obtain ⟨hvL, hvR⟩ := child_mem_sbRev_one
  have hminL : ∀ v ∈ splitLeft {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
      (elemSplitVec 1) ⌊sbRevSol 1⌋, c ⬝ᵥ vL ≤ c ⬝ᵥ v := fun v hv ↦ by
    rw [hxLP1, splitLeft_elemSplitVec] at hv
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv.1 with ⟨⟨_, hr1, _⟩, hnn⟩
    have hv1 : v 1 ≤ 0 := by simpa using hv.2
    have hv6 : 1 / 2 ≤ v 6 := by linarith [hnn 5]
    rw [hcd vL, hcd v]; dsimp [vL]; nlinarith [hnn 3, hnn 4, hnn 5]
  have hminR : ∀ v ∈ splitRight {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
      (elemSplitVec 1) ⌊sbRevSol 1⌋, c ⬝ᵥ vR ≤ c ⬝ᵥ v := fun v hv ↦ by
    rw [hxLP1, splitRight_elemSplitVec] at hv
    rcases (isPrimalFeasible_sbRevMatrix_iff v).mp hv.1 with ⟨⟨_, hr1, _⟩, hnn⟩
    have hv1 : 1 ≤ v 1 := by simpa using hv.2
    have hv5 : 1 / 2 ≤ v 5 := by linarith [hnn 6]
    rw [hcd vR, hcd v]; dsimp [vR]; nlinarith [hnn 3, hnn 4, hnn 6]
  have hvL_val : c ⬝ᵥ vL - c ⬝ᵥ sbRevSol = w₁ / 2 := by
    rw [hcd vL, hcd sbRevSol]; dsimp [vL, sbRevSol]; ring
  have hvR_val : c ⬝ᵥ vR - c ⬝ᵥ sbRevSol = w₁ / 2 := by
    rw [hcd vR, hcd sbRevSol]; dsimp [vR, sbRevSol]; ring
  refine ⟨?_, ?_⟩
  · rw [strongBranchWeightedGainEReal_eq_of_child_min μ hvL hminL hvR hminR, hvL_val, hvR_val,
      min_self, max_self]
    congr 1; ring
  · rw [strongBranchProductScoreEReal_eq_of_child_min ε hvL hminL hvR hminR, hvL_val, hvR_val]

/-- **Objective sensitivity across Achterberg (2005) strong-branching scoring rules.** On the
same compact, integer-feasible standard-form MILP on `Fin 3 × Fin 7`, for every weighted-score
parameter `μ : ℝ` (including `0` and SCIP's `1 / 6`) and every product-score floor
`ε ∈ [0, 1)` (including Achterberg 2005's `10⁻⁶`), both `IsFullStrongWeightedBranchChoice μ`
and `IsFullStrongProductBranchChoice ε` reverse between `0` under `c₁` and `1` under `c₂` while
`IsGMIBranchChoice` and `IsWeakGMIBranchChoice` remain objective-independent. -/
theorem exists_strongBranch_achterberg_objective_reversal :
    ∃ (A : Matrix (Fin 3) (Fin 7) ℝ) (b : Fin 3 → ℝ) (J : Set (Fin 7)) (B : SimplexBasis A)
      (c₁ c₂ : Fin 7 → ℝ),
      IsCompact {v | LinearProgramming.IsPrimalFeasible A b v} ∧
      (milpStdFeasibleSet A b J).Nonempty ∧
      branchingCandidates B J b = {0, 1} ∧
      LinearProgramming.IsPrimalOptimal A b c₁ (B.basicSol b) ∧
      LinearProgramming.IsPrimalOptimal A b c₂ (B.basicSol b) ∧
      (∀ μ : ℝ,
        (∀ j, IsFullStrongWeightedBranchChoice μ (branchingCandidates B J b) c₁
          {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) j ↔ j = 0) ∧
        (∀ j, IsFullStrongWeightedBranchChoice μ (branchingCandidates B J b) c₂
          {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) j ↔ j = 1)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
        (∀ j, IsFullStrongProductBranchChoice ε (branchingCandidates B J b) c₁
          {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) j ↔ j = 0) ∧
        (∀ j, IsFullStrongProductBranchChoice ε (branchingCandidates B J b) c₂
          {v | LinearProgramming.IsPrimalFeasible A b v} (B.basicSol b) j ↔ j = 1)) ∧
      IsGMIBranchChoice B J b 0 ∧
      IsWeakGMIBranchChoice B J b 0 := by
  let c₁ : Fin 7 → ℝ := ![0, 0, 0, 2, 2, 1, 1]
  let c₂ : Fin 7 → ℝ := ![0, 0, 0, 1, 1, 2, 2]
  have hc1_dot (v : Fin 7 → ℝ) : c₁ ⬝ᵥ v = 2 * v 3 + 2 * v 4 + 1 * v 5 + 1 * v 6 := by
    dsimp [c₁, dotProduct]; rw [Fin.sum_univ_seven]; dsimp; ring
  have hc2_dot (v : Fin 7 → ℝ) : c₂ ⬝ᵥ v = 1 * v 3 + 1 * v 4 + 2 * v 5 + 2 * v 6 := by
    dsimp [c₂, dotProduct]; rw [Fin.sum_univ_seven]; dsimp; ring
  have hsol := basicSol_sbRevBasis.2
  obtain ⟨hcpt, hmilp, hcand⟩ := compact_milpNonempty_and_candidates_sbRev
  obtain ⟨hw0_vec, hw1_vec, hg0_vec, hg1_vec⟩ := gmiCutVec_sbRevBasis_eq
  have hc0 : (0 : Fin 7) ∈ branchingCandidates sbRevBasis sbRevIntSet sbRevRhs := by
    rw [hcand]; decide
  have hc1 : (1 : Fin 7) ∈ branchingCandidates sbRevBasis sbRevIntSet sbRevRhs := by
    rw [hcand]; decide
  have hnorm_eq :
      ‖WithLp.toLp 2 (![0, 0, 0, 0, 0, 2, 2] : Fin 7 → ℝ)‖ =
        ‖WithLp.toLp 2 (![0, 0, 0, 2, 2, 0, 0] : Fin 7 → ℝ)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_toLp_two_sq, norm_toLp_two_sq]; norm_num [dotProduct, Fin.sum_univ_seven])
  have hg_eq : gmiBranchScore sbRevBasis sbRevIntSet sbRevRhs 1 =
      gmiBranchScore sbRevBasis sbRevIntSet sbRevRhs 0 := by
    rw [gmiBranchScore_eq_one_div_norm sbRevBasis hc1,
      gmiBranchScore_eq_one_div_norm sbRevBasis hc0, hg1_vec, hg0_vec, hnorm_eq]
  have hw_eq : weakGmiBranchScore sbRevBasis sbRevRhs 1 =
      weakGmiBranchScore sbRevBasis sbRevRhs 0 := by
    rw [weakGmiBranchScore_eq_one_div_norm sbRevBasis hc1,
      weakGmiBranchScore_eq_one_div_norm sbRevBasis hc0, hw1_vec, hw0_vec, hnorm_eq]
  have hopt1 := isPrimalOptimal_unique_sbRev hc1_dot (by norm_num) (by norm_num)
  have hopt2 := isPrimalOptimal_unique_sbRev hc2_dot (by norm_num) (by norm_num)
  refine ⟨sbRevMatrix, sbRevRhs, sbRevIntSet, sbRevBasis, c₁, c₂, hcpt, hmilp, hcand,
    hsol.symm ▸ hopt1.1, hsol.symm ▸ hopt2.1, fun μ ↦ ?_, fun ε hε0 hε1 ↦ ?_,
    isGMIBranchChoice_iff.mpr ⟨hc0, fun k hk ↦ ?_⟩,
    isWeakGMIBranchChoice_iff.mpr ⟨hc0, fun k hk ↦ ?_⟩⟩
  · have hw1 :
        strongBranchWeightedGainEReal μ c₁
            {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (sbRevBasis.basicSol sbRevRhs) 1 <
          strongBranchWeightedGainEReal μ c₁
            {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (sbRevBasis.basicSol sbRevRhs) 0 := by
      rw [hsol, (strongBranchWeighted_and_product_sbRev_one μ 0 hc1_dot (by norm_num)
        (by norm_num)).1,
        (strongBranchWeighted_and_product_sbRev_zero μ 0 hc1_dot (by norm_num) (by norm_num)).1,
        EReal.coe_lt_coe_iff]
      norm_num
    have hw2 :
        strongBranchWeightedGainEReal μ c₂
            {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (sbRevBasis.basicSol sbRevRhs) 0 <
          strongBranchWeightedGainEReal μ c₂
            {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (sbRevBasis.basicSol sbRevRhs) 1 := by
      rw [hsol, (strongBranchWeighted_and_product_sbRev_zero μ 0 hc2_dot (by norm_num)
        (by norm_num)).1,
        (strongBranchWeighted_and_product_sbRev_one μ 0 hc2_dot (by norm_num) (by norm_num)).1,
        EReal.coe_lt_coe_iff]
      norm_num
    exact ⟨fun j ↦ by
        rw [isFullStrongWeightedBranchChoice_iff]; exact forall_max_pair_iff hcand hw1 j,
      fun j ↦ by
        rw [isFullStrongWeightedBranchChoice_iff]
        exact forall_max_pair_iff (hcand.trans (Finset.pair_comm 0 1)) hw2 j⟩
  · have hlt_sq : max (1 / 2 : ℝ) ε * max (1 / 2 : ℝ) ε < max (1 : ℝ) ε * max (1 : ℝ) ε := by
      have hm1 : max (1 : ℝ) ε = 1 := max_eq_left hε1.le
      have hm2 : max (1 / 2 : ℝ) ε < 1 := max_lt (by norm_num) hε1
      have hm2_nn : 0 ≤ max (1 / 2 : ℝ) ε := le_max_of_le_right hε0
      rw [hm1, mul_one]
      nlinarith
    have hp1 :
        strongBranchProductScoreEReal ε c₁
            {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (sbRevBasis.basicSol sbRevRhs) 1 <
          strongBranchProductScoreEReal ε c₁
            {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (sbRevBasis.basicSol sbRevRhs) 0 := by
      rw [hsol, (strongBranchWeighted_and_product_sbRev_one 0 ε hc1_dot (by norm_num)
        (by norm_num)).2,
        (strongBranchWeighted_and_product_sbRev_zero 0 ε hc1_dot (by norm_num) (by norm_num)).2,
        EReal.coe_lt_coe_iff]
      simpa using hlt_sq
    have hp2 :
        strongBranchProductScoreEReal ε c₂
            {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (sbRevBasis.basicSol sbRevRhs) 0 <
          strongBranchProductScoreEReal ε c₂
            {v | LinearProgramming.IsPrimalFeasible sbRevMatrix sbRevRhs v}
            (sbRevBasis.basicSol sbRevRhs) 1 := by
      rw [hsol, (strongBranchWeighted_and_product_sbRev_zero 0 ε hc2_dot (by norm_num)
        (by norm_num)).2,
        (strongBranchWeighted_and_product_sbRev_one 0 ε hc2_dot (by norm_num) (by norm_num)).2,
        EReal.coe_lt_coe_iff]
      simpa using hlt_sq
    exact ⟨fun j ↦ by
        rw [isFullStrongProductBranchChoice_iff]; exact forall_max_pair_iff hcand hp1 j,
      fun j ↦ by
        rw [isFullStrongProductBranchChoice_iff]
        exact forall_max_pair_iff (hcand.trans (Finset.pair_comm 0 1)) hp2 j⟩
  · simp only [hcand, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> [exact le_rfl; exact hg_eq.le]
  · simp only [hcand, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> [exact le_rfl; exact hw_eq.le]

end ObjectiveReversal

/-! ### 4. Strengthening ranking-reversal theorem between weak-GMI and GMI branching -/

section WeakGMIvsGMIReversal

private def gmiRevMatrix : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun r ↦ if r = 0 then ![1, 0, 6, 2, 0] else ![0, 1, 0, 2, 5]

private noncomputable def gmiRevRhs : Fin 2 → ℝ := fun _ ↦ 1 / 2

private def gmiRevIntSet : Set (Fin 5) := {0, 1, 2}

private noncomputable def gmiRevSol : Fin 5 → ℝ := ![1 / 2, 1 / 2, 0, 0, 0]

private lemma isPrimalFeasible_gmiRevMatrix_iff (x : Fin 5 → ℝ) :
    LinearProgramming.IsPrimalFeasible gmiRevMatrix gmiRevRhs x ↔
      (x 0 + 6 * x 2 + 2 * x 3 = 1 / 2 ∧ x 1 + 2 * x 3 + 5 * x 4 = 1 / 2) ∧ ∀ i, 0 ≤ x i := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine and_congr_left fun _ ↦ ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hr := congrFun heq 0
    dsimp [gmiRevMatrix, gmiRevRhs, Matrix.mulVec, dotProduct] at hr
    rw [Fin.sum_univ_five] at hr; dsimp at hr; linarith
  · have hr := congrFun heq 1
    dsimp [gmiRevMatrix, gmiRevRhs, Matrix.mulVec, dotProduct] at hr
    rw [Fin.sum_univ_five] at hr; dsimp at hr; linarith
  · ext r; rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
      (dsimp [gmiRevMatrix, gmiRevRhs, Matrix.mulVec, dotProduct]
       rw [Fin.sum_univ_five]; dsimp; linarith)

private noncomputable def gmiRevBasis : SimplexBasis gmiRevMatrix :=
  have h2 : (Finset.univ : Finset ({0, 1} : Finset (Fin 5))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by ext ⟨x, hx⟩; fin_cases x <;> simp_all
  SimplexBasis.mkOfLinearInv (A := gmiRevMatrix) ({0, 1} : Finset (Fin 5))
    { toFun := fun y j ↦ if j.1 = 0 then y 0 else y 1
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl }
    (fun v ⟨j, hj⟩ ↦ by
      rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl <;>
        (change ∑ k : ({0, 1} : Finset (Fin 5)), gmiRevMatrix _ k.1 * v k = _
         rw [h2, Finset.sum_pair (by decide)]; simp [gmiRevMatrix]))
    (fun y r ↦ by
      rw [h2, Finset.sum_pair (by decide)]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [gmiRevMatrix])

private lemma basicSol_and_tableauRow_gmiRevBasis :
    LinearProgramming.IsPrimalFeasible gmiRevMatrix gmiRevRhs gmiRevSol ∧
      gmiRevBasis.basicSol gmiRevRhs = gmiRevSol ∧
      gmiRevBasis.tableauRowVec 0 = ![1, 0, 6, 2, 0] ∧
      gmiRevBasis.tableauRowVec 1 = ![0, 1, 0, 2, 5] := by
  have hB0 : (0 : Fin 5) ∈ gmiRevBasis.carrier := by
    change (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)); decide
  have hB1 : (1 : Fin 5) ∈ gmiRevBasis.carrier := by
    change (1 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)); decide
  have hxLP : LinearProgramming.IsPrimalFeasible gmiRevMatrix gmiRevRhs gmiRevSol :=
    (isPrimalFeasible_gmiRevMatrix_iff gmiRevSol).mpr
      ⟨by dsimp [gmiRevSol]; norm_num, fun i ↦ by fin_cases i <;> norm_num [gmiRevSol]⟩
  have hsol : gmiRevBasis.basicSol gmiRevRhs = gmiRevSol :=
    (gmiRevBasis.eq_basicSol_of_mulVec_eq hxLP.1 fun k hk ↦ by
      fin_cases k <;> simp_all [gmiRevSol]).symm
  have hcol (i : Fin 5) : gmiRevBasis.basicSol (fun r ↦ gmiRevMatrix r i) =
      ![gmiRevMatrix 0 i, gmiRevMatrix 1 i, 0, 0, 0] :=
    (gmiRevBasis.eq_basicSol_of_mulVec_eq (by
        ext r; rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
          (dsimp [gmiRevMatrix, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_five]; dsimp; ring))
      fun k hk ↦ by fin_cases k <;> simp_all).symm
  refine ⟨hxLP, hsol, ?_, ?_⟩
  · rw [gmiRevBasis.tableauRowVec_eq_tableauCoeff hB0]; ext i
    rw [gmiRevBasis.tableauCoeff_def, hcol i]; fin_cases i <;> simp [gmiRevMatrix]
  · rw [gmiRevBasis.tableauRowVec_eq_tableauCoeff hB1]; ext i
    rw [gmiRevBasis.tableauCoeff_def, hcol i]; fin_cases i <;> simp [gmiRevMatrix]

private lemma compact_optimal_and_candidates_gmiRev :
    IsCompact {x | LinearProgramming.IsPrimalFeasible gmiRevMatrix gmiRevRhs x} ∧
      LinearProgramming.IsPrimalOptimal gmiRevMatrix gmiRevRhs ![-1, -1, 0, 0, 0]
        (gmiRevBasis.basicSol gmiRevRhs) ∧
      (![0, 0, 0, 1 / 4, 0] : Fin 5 → ℝ) ∈
        milpStdFeasibleSet gmiRevMatrix gmiRevRhs gmiRevIntSet ∧
      branchingCandidates gmiRevBasis gmiRevIntSet gmiRevRhs = {0, 1} := by
  obtain ⟨hxLP_feas, hsol, _, _⟩ := basicSol_and_tableauRow_gmiRevBasis
  have hP_cpt : IsCompact {x | LinearProgramming.IsPrimalFeasible gmiRevMatrix gmiRevRhs x} := by
    refine (isCompact_Icc (a := (0 : Fin 5 → ℝ)) (b := fun _ ↦ 1)).of_isClosed_subset
      (isConvexPolyhedron_setOf_isPrimalFeasible gmiRevMatrix gmiRevRhs).isClosed fun x hx ↦ ?_
    rcases (isPrimalFeasible_gmiRevMatrix_iff x).mp hx with ⟨⟨hr0, hr1⟩, hnn⟩
    refine ⟨hnn, fun i ↦ ?_⟩
    have hx0 := hnn 0; have hx1 := hnn 1; have hx2 := hnn 2; have hx3 := hnn 3; have hx4 := hnn 4
    fin_cases i <;> dsimp <;> linarith
  have hLP_opt : LinearProgramming.IsPrimalOptimal gmiRevMatrix gmiRevRhs ![-1, -1, 0, 0, 0]
      (gmiRevBasis.basicSol gmiRevRhs) := by
    rw [hsol, LinearProgramming.isPrimalOptimal_iff]
    refine ⟨hxLP_feas, fun x hx ↦ ?_⟩
    rcases (isPrimalFeasible_gmiRevMatrix_iff x).mp hx with ⟨⟨hr0, hr1⟩, hnn⟩
    dsimp [gmiRevSol, dotProduct]; rw [Fin.sum_univ_five, Fin.sum_univ_five]; dsimp
    linarith [hnn 2, hnn 3, hnn 4]
  have hx_milp : (![0, 0, 0, 1 / 4, 0] : Fin 5 → ℝ) ∈
      milpStdFeasibleSet gmiRevMatrix gmiRevRhs gmiRevIntSet := by
    refine mem_milpStdFeasibleSet_iff.mpr
      ⟨(isPrimalFeasible_gmiRevMatrix_iff _).mpr ⟨by norm_num,
        fun i ↦ by fin_cases i <;> norm_num⟩, ?_⟩
    rw [mem_mixedIntPoints_iff]; intro i hi
    rcases (by simpa [gmiRevIntSet] using hi : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      exact ⟨0, by norm_num⟩
  have hf_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hBc : gmiRevBasis.carrier = {0, 1} := rfl
  refine ⟨hP_cpt, hLP_opt, hx_milp, ?_⟩
  ext j; rw [mem_branchingCandidates_iff, hBc, hsol]
  fin_cases j <;> norm_num [gmiRevIntSet, gmiRevSol, hf_half]

private lemma gmiCutVec_gmiRevBasis_eq :
    gmiCutVec ({0} : Set (Fin 5)) (gmiRevBasis.tableauRowVec 0)
        (gmiRevBasis.basicSol gmiRevRhs 0) = ![0, 0, 12, 4, 0] ∧
      gmiCutVec ({1} : Set (Fin 5)) (gmiRevBasis.tableauRowVec 1)
        (gmiRevBasis.basicSol gmiRevRhs 1) = ![0, 0, 0, 4, 10] ∧
      gmiCutVec gmiRevIntSet (gmiRevBasis.tableauRowVec 0)
        (gmiRevBasis.basicSol gmiRevRhs 0) = ![0, 0, 0, 4, 0] ∧
      gmiCutVec gmiRevIntSet (gmiRevBasis.tableauRowVec 1)
        (gmiRevBasis.basicSol gmiRevRhs 1) = ![0, 0, 0, 4, 10] := by
  obtain ⟨_, hsol, hrow0, hrow1⟩ := basicSol_and_tableauRow_gmiRevBasis
  have hf_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hrow1_vec {S : Set (Fin 5)} (h1 : (1 : Fin 5) ∈ S) (h3 : (3 : Fin 5) ∉ S)
      (h4 : (4 : Fin 5) ∉ S) :
      gmiCutVec S (gmiRevBasis.tableauRowVec 1) (gmiRevBasis.basicSol gmiRevRhs 1) =
        ![0, 0, 0, 4, 10] := by
    rw [hrow1, hsol]; dsimp [gmiRevSol]; ext i; rw [gmiCutVec_apply]
    fin_cases i
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · exact gmiCoeff_eq_zero_of_mem_of_intCast h1 (z := 1) (by norm_num)
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · dsimp; rw [gmiCoeff_of_notMem_of_nonneg h3 (by norm_num), hf_half]; norm_num
    · dsimp; rw [gmiCoeff_of_notMem_of_nonneg h4 (by norm_num), hf_half]; norm_num
  refine ⟨?_, hrow1_vec (mem_singleton 1) (by decide) (by decide), ?_,
    hrow1_vec (by simp [gmiRevIntSet]) (by simp [gmiRevIntSet]) (by simp [gmiRevIntSet])⟩
  · rw [hrow0, hsol]; dsimp [gmiRevSol]; ext i; rw [gmiCutVec_apply]
    fin_cases i
    · exact gmiCoeff_eq_zero_of_mem_of_intCast (mem_singleton 0) (z := 1) (by norm_num)
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · rw [gmiCoeff_of_notMem_of_nonneg (by decide) (by norm_num), hf_half]; norm_num
    · rw [gmiCoeff_of_notMem_of_nonneg (by decide) (by norm_num), hf_half]; norm_num
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
  · rw [hrow0, hsol]; dsimp [gmiRevSol]; ext i; rw [gmiCutVec_apply]
    fin_cases i
    · exact gmiCoeff_eq_zero_of_mem_of_intCast (by simp [gmiRevIntSet]) (z := 1) (by norm_num)
    · exact gmiCoeff_eq_zero_of_eq_zero rfl
    · exact gmiCoeff_eq_zero_of_mem_of_intCast (by simp [gmiRevIntSet]) (z := 6) (by norm_num)
    · rw [gmiCoeff_of_notMem_of_nonneg (by simp [gmiRevIntSet]) (by norm_num), hf_half]; norm_num
    · exact gmiCoeff_eq_zero_of_eq_zero rfl

private lemma one_div_norm_toLp_lt_of_dotProduct_lt {u v : Fin 5 → ℝ} (hu_sq : u ⬝ᵥ u < v ⬝ᵥ v)
    (hu_pos : 0 < u ⬝ᵥ u) :
    1 / ‖WithLp.toLp 2 v‖ < 1 / ‖WithLp.toLp 2 u‖ := by
  have hnu_sq : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := norm_toLp_two_sq u
  have hnv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := norm_toLp_two_sq v
  have hnu_pos : 0 < ‖WithLp.toLp 2 u‖ := by
    by_contra hle; have h0 : ‖WithLp.toLp 2 u‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hnu_sq; norm_num at hnu_sq; linarith
  refine one_div_lt_one_div_of_lt hnu_pos ?_
  by_contra hge
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hge) 2
  linarith

/-- **Strengthening ranking reversal between weak-GMI and GMI branching.** On the compact,
integer-feasible standard-form MILP `x₀ + 6 x₂ + 2 x₃ = 1/2`, `x₁ + 2 x₃ + 5 x₄ = 1/2`, `x ≥ 0`
with `J = {0, 1, 2}` and LP-optimal basis `B = {0, 1}`, weak-GMI branching strictly selects
candidate `1` (`1 / √160 < 1 / √116`) whereas modularly strengthened GMI branching zeroes out the
integer entry `6` on `x₂` and strictly selects candidate `0` (`1 / √116 < 1 / 4`). -/
theorem exists_gmi_vs_weakGmi_branching_reversal :
    ∃ (A : Matrix (Fin 2) (Fin 5) ℝ) (b : Fin 2 → ℝ) (J : Set (Fin 5)) (B : SimplexBasis A),
      IsCompact {x | LinearProgramming.IsPrimalFeasible A b x} ∧
      LinearProgramming.IsPrimalOptimal A b ![-1, -1, 0, 0, 0] (B.basicSol b) ∧
      (![0, 0, 0, 1 / 4, 0] : Fin 5 → ℝ) ∈ milpStdFeasibleSet A b J ∧
      branchingCandidates B J b = {0, 1} ∧
      weakGmiBranchScore B b 0 < weakGmiBranchScore B b 1 ∧
      gmiBranchScore B J b 1 < gmiBranchScore B J b 0 ∧
      (∀ j, IsWeakGMIBranchChoice B J b j ↔ j = 1) ∧
      (∀ j, IsGMIBranchChoice B J b j ↔ j = 0) := by
  obtain ⟨hP_cpt, hLP_opt, hx_milp, hcand⟩ := compact_optimal_and_candidates_gmiRev
  obtain ⟨hw0_vec, hw1_vec, hg0_vec, hg1_vec⟩ := gmiCutVec_gmiRevBasis_eq
  have hc0 : (0 : Fin 5) ∈ branchingCandidates gmiRevBasis gmiRevIntSet gmiRevRhs := by
    rw [hcand]; decide
  have hc1 : (1 : Fin 5) ∈ branchingCandidates gmiRevBasis gmiRevIntSet gmiRevRhs := by
    rw [hcand]; decide
  have hw_lt : weakGmiBranchScore gmiRevBasis gmiRevRhs 0 <
      weakGmiBranchScore gmiRevBasis gmiRevRhs 1 := by
    rw [weakGmiBranchScore_eq_one_div_norm gmiRevBasis hc0,
      weakGmiBranchScore_eq_one_div_norm gmiRevBasis hc1, hw0_vec, hw1_vec]
    exact one_div_norm_toLp_lt_of_dotProduct_lt (by norm_num [dotProduct, Fin.sum_univ_five])
      (by norm_num [dotProduct, Fin.sum_univ_five])
  have hg_lt : gmiBranchScore gmiRevBasis gmiRevIntSet gmiRevRhs 1 <
      gmiBranchScore gmiRevBasis gmiRevIntSet gmiRevRhs 0 := by
    rw [gmiBranchScore_eq_one_div_norm gmiRevBasis hc1,
      gmiBranchScore_eq_one_div_norm gmiRevBasis hc0, hg1_vec, hg0_vec]
    exact one_div_norm_toLp_lt_of_dotProduct_lt (by norm_num [dotProduct, Fin.sum_univ_five])
      (by norm_num [dotProduct, Fin.sum_univ_five])
  refine ⟨gmiRevMatrix, gmiRevRhs, gmiRevIntSet, gmiRevBasis, hP_cpt, hLP_opt, hx_milp, hcand,
    hw_lt, hg_lt, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [isWeakGMIBranchChoice_iff]
    exact forall_max_pair_iff (hcand.trans (Finset.pair_comm 0 1)) hw_lt j
  · rw [isGMIBranchChoice_iff]
    exact forall_max_pair_iff hcand hg_lt j

end WeakGMIvsGMIReversal

end Papers.arxiv_2306_06050
