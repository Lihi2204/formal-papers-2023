module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Rafael C. S.
   Schouery, "Solving Cutting Stock Problems via an Extended Ryan-Foster Branching Scheme and
   Fast Column Generation", arXiv:2308.03595, https://arxiv.org/abs/2308.03595. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03595.Defs
public import PaperLib.Optimization.IntegerProgramming.ReducedCostFixing
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primal Heuristics and Model Optimizations for Cutting Stock
Formalizes `sec::PH`, `sec::Optimization` (`article.tex:391-492`) and `Fig1a.tex`/`Fig1b.tex`
of `arXiv:2308.03595` under standard Lean axioms.
## Main declarations
`binCopyWeight`, `binarization_preserves_coverage`, `maxWasteBudget`, `roundingSelect`,
`rounding_improvement_guarantee`, `rfSelectPatterns`, `rf_terminates_and_covers`,
`polyhedronIntegralityRatio_mem_Icc`, `satisfiesCrfIneq_of_localBranching`,
`crf_strictly_weaker_than_localBranching`, `historicUpdate`, `exists_max_historicKey`,
`IsDemandConsistent`, `splayKeep`, `splay_completeness`, `splayKeep_completeness`,
`fig1a_isDemandConsistent`, `fig1b_inconsistent_item4`, `SatisfiesDualIneq17`,
`dualIneq17_eq_of_forall_demand_pos`, `dualIneq17_strictly_weakens_lm`,
`patternWaste_le_maxWasteBudget_of_pos`, `mcrc_eq_zero_on_allowed`,
`mcrc_eq_zero_of_isScfIntFeasible`.
## Source correspondence
`article.tex:395-424` (Binarization, Rounding, RF, PI Ratio, LB/CRF), `428-464` &
`Fig1a.tex`/`Fig1b.tex` (Historic, Splay), `465-487` (Dual `(17)`, Waste, MCRC).
## Formalization notes
None (`468-472` notes `(17)` weakens LM; see `dualIneq17_strictly_weakens_lm`).
-/

public section
namespace Papers.arxiv_2308_03595
open scoped Matrix

private def emptyValidPat {ι : Type*} [Fintype ι] (inst : CspInstance ι) (c : ι → ℕ)
    (hw : ∑ i, c i * inst.size i ≤ inst.capacity) (hd : ∀ i, c i ≤ inst.demand i) :
    ValidPattern inst (ConflictSpec.empty ι) :=
  ⟨⟨c⟩, by rw [isValidPattern_iff, patternWeight_def, ConflictSpec.empty_graph,
    ConflictSpec.empty_selfConflict]; exact ⟨hw, hd, fun _ _ _ h ↦ h.elim, fun _ h ↦ h.elim⟩⟩

/-! ### 1. Solution Binarization (`sec::PH`, `article.tex:395`) -/
section Binarization
variable {ι : Type*} [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
/-- Copy weight in the binary split of `lam`: `⌊lam P⌋₊` unit copies plus `lam P - ⌊lam P⌋₊`. -/
noncomputable def binCopyWeight (lam : ValidPattern inst C → ℝ)
    (c : Σ P : ValidPattern inst C, Fin (⌊lam P⌋₊ + 1)) : ℝ :=
  if c.2.val < ⌊lam c.1⌋₊ then 1 else lam c.1 - (⌊lam c.1⌋₊ : ℝ)
lemma binCopyWeight_def (lam : ValidPattern inst C → ℝ) (c) : binCopyWeight lam c =
    if c.2.val < ⌊lam c.1⌋₊ then 1 else lam c.1 - (⌊lam c.1⌋₊ : ℝ) := by rfl
@[simp] lemma binCopyWeight_apply (lam : ValidPattern inst C → ℝ) (P : ValidPattern inst C)
    (k : Fin (⌊lam P⌋₊ + 1)) : binCopyWeight lam ⟨P, k⟩ =
      if k.val < ⌊lam P⌋₊ then 1 else lam P - (⌊lam P⌋₊ : ℝ) := by rfl
private lemma sum_binCopyWeight_pattern (lam : ValidPattern inst C → ℝ) (P) :
    ∑ k : Fin (⌊lam P⌋₊ + 1), binCopyWeight lam ⟨P, k⟩ = lam P := by
  rw [Fin.sum_univ_castSucc]; simp [binCopyWeight_apply]
/-- Every copy weight in the binary split of a nonnegative solution lies in `[0, 1]`. -/
theorem binCopyWeight_mem_Icc {lam : ValidPattern inst C → ℝ} (hnn : ∀ P, 0 ≤ lam P)
    (c : Σ P, Fin (⌊lam P⌋₊ + 1)) : binCopyWeight lam c ∈ Set.Icc (0 : ℝ) 1 := by
  rcases c with ⟨P, k⟩; rw [binCopyWeight_apply]; split_ifs; exacts [⟨by norm_num, le_rfl⟩,
    ⟨sub_nonneg.mpr (Nat.floor_le (hnn P)), by linarith [Nat.lt_floor_add_one (lam P)]⟩]
/-- Summing binarized copy weights preserves `lmPrimalObj`. -/
theorem sum_binCopyWeight_eq (lam : ValidPattern inst C → ℝ) :
    ∑ c : (Σ P, Fin (⌊lam P⌋₊ + 1)), binCopyWeight lam c = lmPrimalObj lam := by
  rw [Fintype.sum_sigma, lmPrimalObj_def]
  exact Finset.sum_congr rfl fun P _ ↦ sum_binCopyWeight_pattern lam P
/-- Item coverage `∑ a_i^P λ_P` is preserved identically under solution binarization. -/
theorem sum_count_mul_binCopyWeight_eq (lam : ValidPattern inst C → ℝ) (i : ι) :
    ∑ c : (Σ P, Fin (⌊lam P⌋₊ + 1)), (c.1.1.count i : ℝ) * binCopyWeight lam c =
      ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * lam P := by
  rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun P _ ↦ by
    dsimp; rw [← Finset.mul_sum, sum_binCopyWeight_pattern]
/-- Solution binarization preserves objective value, coverage, and SRI cuts with `[0, 1]`. -/
theorem binarization_preserves_coverage {cuts : Finset (Finset ι)}
    {lam : ValidPattern inst C → ℝ} (hP : IsLmPrimalFeasible inst C cuts lam) :
    (∀ c, binCopyWeight lam c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ c : (Σ P, Fin (⌊lam P⌋₊ + 1)), binCopyWeight lam c = lmPrimalObj lam) ∧
      (∀ i, (inst.demand i : ℝ) ≤ ∑ c : (Σ P, Fin (⌊lam P⌋₊ + 1)),
        (c.1.1.count i : ℝ) * binCopyWeight lam c) ∧
      (∀ T ∈ cuts, ∑ c : (Σ P, Fin (⌊lam P⌋₊ + 1)),
        (if sriPatterns T c.1.1 then binCopyWeight lam c else 0) ≤ 1) := by
  rw [isLmPrimalFeasible_def] at hP; refine ⟨binCopyWeight_mem_Icc hP.1,
    sum_binCopyWeight_eq lam, fun i ↦ (sum_count_mul_binCopyWeight_eq lam i).symm ▸ hP.2.1 i,
    fun T hT ↦ ?_⟩
  rw [Fintype.sum_sigma]; exact (Finset.sum_congr rfl fun P _ ↦ by
    split_ifs <;> [exact sum_binCopyWeight_pattern lam P; simp]).trans_le (hP.2.2 T hT)
end Binarization

/-! ### 2. Rounding Heuristic (`sec::rounding`, `article.tex:397-400`) -/
section RoundingHeuristic
variable {ι : Type*} [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
/-- Waste budget `R^t_max = (z(λ^inc) - 1) * W - W_sum` for improving integer solutions. -/
def maxWasteBudget (inst : CspInstance ι) (zInc : ℕ) : ℤ :=
  ((zInc : ℤ) - 1) * (inst.capacity : ℤ) - (totalSize inst : ℤ)
lemma maxWasteBudget_def (inst : CspInstance ι) (zInc : ℕ) : maxWasteBudget inst zInc =
    ((zInc : ℤ) - 1) * (inst.capacity : ℤ) - (totalSize inst : ℤ) := by rfl
/-- Total pattern waste `∑ P, R_P * x_P` of an integer solution `x`. -/
noncomputable def totalPatternWaste (inst : CspInstance ι) (x : ValidPattern inst C → ℕ) : ℕ :=
  ∑ P : ValidPattern inst C, patternWaste inst P.1 * x P
lemma totalPatternWaste_def (inst : CspInstance ι) (x : ValidPattern inst C → ℕ) :
    totalPatternWaste inst x = ∑ P : ValidPattern inst C, patternWaste inst P.1 * x P := by rfl
/-- Capacity conservation: pattern waste plus covered item sizes equals `z(x) * W`. -/
theorem totalPatternWaste_add_covered_eq (x : ValidPattern inst C → ℕ) :
    totalPatternWaste inst x + ∑ i : ι, (∑ P : ValidPattern inst C, P.1.count i * x P) *
        inst.size i = scfIntObj x * inst.capacity := by
  have hswap : (∑ i : ι, (∑ P : ValidPattern inst C, P.1.count i * x P) * inst.size i) =
      ∑ P : ValidPattern inst C, patternWeight inst P.1 * x P := by
    simp_rw [Finset.sum_mul, mul_right_comm _ (x _) _]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, patternWeight_def]
  rw [totalPatternWaste_def, hswap, ← Finset.sum_add_distrib, scfIntObj_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [← add_mul, add_comm (patternWaste inst P.1), patternWeight_add_waste_eq P.2, mul_comm]
/-- Improving integer solutions (`z(x) + 1 ≤ zInc`) have waste `≤ R^t_max` and `0 ≤ R^t_max`. -/
theorem totalPatternWaste_le_maxWasteBudget_of_improving {x : ValidPattern inst C → ℕ}
    {zInc : ℕ} (hdem : ∀ i, inst.demand i ≤ ∑ P : ValidPattern inst C, P.1.count i * x P)
    (himp : scfIntObj x + 1 ≤ zInc) :
    0 ≤ maxWasteBudget inst zInc ∧ (totalPatternWaste inst x : ℤ) ≤ maxWasteBudget inst zInc ∧
      (scfIntObj x : ℤ) * (inst.capacity : ℤ) - (totalSize inst : ℤ) ≤
        maxWasteBudget inst zInc := by
  let cov : ι → ℕ := fun i ↦ ∑ P : ValidPattern inst C, P.1.count i * x P
  have hidZ : (totalPatternWaste inst x : ℤ) + ∑ i, (cov i : ℤ) * inst.size i =
      (scfIntObj x : ℤ) * inst.capacity := by exact_mod_cast totalPatternWaste_add_covered_eq x
  have hcovZ : (totalSize inst : ℤ) ≤ ∑ i, (cov i : ℤ) * inst.size i := by exact_mod_cast
    (show totalSize inst ≤ ∑ i, cov i * inst.size i by
      rw [totalSize_def]; exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hdem i))
  have hmul : (scfIntObj x : ℤ) * inst.capacity ≤ ((zInc : ℤ) - 1) * inst.capacity :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  rw [maxWasteBudget_def]
  exact ⟨by linarith [Int.natCast_nonneg (totalPatternWaste inst x)], by linarith, by linarith⟩
/-- Residual demand vector after packing `P`. -/
def remDemandStep (dem : ι → ℕ) (P : ValidPattern inst C) : ι → ℕ := fun i ↦ dem i - P.1.count i
@[simp] lemma remDemandStep_apply (dem : ι → ℕ) (P : ValidPattern inst C) (i : ι) :
    remDemandStep dem P i = dem i - P.1.count i := by rfl
/-- Effective waste of pattern `P` against `dem`, counting pattern waste plus over-coverage. -/
def effPatternWaste (inst : CspInstance ι) (dem : ι → ℕ) (P : ValidPattern inst C) : ℤ :=
  (inst.capacity : ℤ) - ∑ i : ι, (min (P.1.count i) (dem i) : ℤ) * (inst.size i : ℤ)
lemma effPatternWaste_def (inst : CspInstance ι) (dem : ι → ℕ) (P : ValidPattern inst C) :
    effPatternWaste inst dem P = (inst.capacity : ℤ) -
      ∑ i : ι, (min (P.1.count i) (dem i) : ℤ) * (inst.size i : ℤ) := by rfl
/-- Greedy rounding selection loop (`sec::rounding`). -/
noncomputable def roundingSelect (lamMin : ℝ) (lam : ValidPattern inst C → ℝ)
    (cands : List (ValidPattern inst C)) (dem : ι → ℕ) (remWaste : ℤ) :
    List (ValidPattern inst C) × (ι → ℕ) × ℤ :=
  let _ := Classical.propDecidable
  match cands with
  | [] => ([], dem, remWaste)
  | P :: rest => let w := effPatternWaste inst dem P
      if lamMin ≤ lam P ∧ w ≤ remWaste then
        let r := roundingSelect lamMin lam rest (remDemandStep dem P) (remWaste - w)
        (P :: r.1, r.2.1, r.2.2) else roundingSelect lamMin lam rest dem remWaste
/-- Loop invariant of `roundingSelect`: `remWaste ≥ 0`, waste conservation, and demand cover. -/
theorem roundingSelect_invariant (lamMin : ℝ) (lam : ValidPattern inst C → ℝ)
    (cands : List (ValidPattern inst C)) (dem : ι → ℕ) {remWaste : ℤ} (hrem : 0 ≤ remWaste) :
    let res := roundingSelect lamMin lam cands dem remWaste
    0 ≤ res.2.2 ∧ (res.1.length : ℤ) * (inst.capacity : ℤ) +
        (∑ i : ι, (res.2.1 i : ℤ) * (inst.size i : ℤ)) + res.2.2 =
        (∑ i : ι, (dem i : ℤ) * (inst.size i : ℤ)) + remWaste ∧
      (∀ i, dem i ≤ res.2.1 i + (res.1.map fun P ↦ P.1.count i).sum) := by
  classical
  induction cands generalizing dem remWaste with
  | nil => simp [roundingSelect, hrem]
  | cons P rest ih =>
      simp only [roundingSelect]; split_ifs with hcond
      · obtain ⟨h0, h1, h2⟩ := ih (remDemandStep dem P) (sub_nonneg.mpr hcond.2)
        have hsum : (∑ i : ι, (remDemandStep dem P i : ℤ) * (inst.size i : ℤ)) + ∑ i : ι,
            (min (P.1.count i) (dem i) : ℤ) * (inst.size i : ℤ) =
            ∑ i : ι, (dem i : ℤ) * inst.size i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← add_mul, remDemandStep_apply]; congr 1; exact_mod_cast
              show dem i - P.1.count i + min (P.1.count i) (dem i) = dem i by omega
        refine ⟨h0, by
          rw [effPatternWaste_def] at h1 ⊢
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at *; linarith,
          fun i ↦ by have := h2 i; simp only [List.map_cons, List.sum_cons,
            remDemandStep_apply] at *; omega⟩
      · exact ih dem hrem
/-- Improvement guarantee: `roundingSelect` + residual `resPack` improves on `zInc`. -/
theorem rounding_improvement_guarantee (lamMin : ℝ) (lam : ValidPattern inst C → ℝ)
    (cands : List (ValidPattern inst C)) {zInc : ℕ} (hz : 0 ≤ maxWasteBudget inst zInc)
    (resPack : List (ValidPattern inst C))
    (hresCov : ∀ i, (roundingSelect lamMin lam cands inst.demand
        (maxWasteBudget inst zInc)).2.1 i ≤ (resPack.map fun P ↦ P.1.count i).sum)
    (hresWaste : (resPack.length : ℤ) * (inst.capacity : ℤ) - (∑ i : ι, ((roundingSelect lamMin
        lam cands inst.demand (maxWasteBudget inst zInc)).2.1 i : ℤ) * (inst.size i : ℤ)) ≤
      (roundingSelect lamMin lam cands inst.demand (maxWasteBudget inst zInc)).2.2) :
    let sel := (roundingSelect lamMin lam cands inst.demand (maxWasteBudget inst zInc)).1
    (∀ i, inst.demand i ≤ ((sel ++ resPack).map fun P ↦ P.1.count i).sum) ∧
      (sel ++ resPack).length + 1 ≤ zInc := by
  set res := roundingSelect lamMin lam cands inst.demand (maxWasteBudget inst zInc)
  obtain ⟨_, h1, hcov⟩ := roundingSelect_invariant lamMin lam cands inst.demand hz
  change (res.1.length : ℤ) * (inst.capacity : ℤ) + (∑ i : ι, (res.2.1 i : ℤ) *
    (inst.size i : ℤ)) + res.2.2 = (∑ i : ι, (inst.demand i : ℤ) * (inst.size i : ℤ)) +
    maxWasteBudget inst zInc at h1
  change ∀ i, inst.demand i ≤ res.2.1 i + (res.1.map fun P ↦ P.1.count i).sum at hcov
  refine ⟨fun i ↦ by have := hcov i; have := hresCov i; simp; omega, ?_⟩
  rw [maxWasteBudget_def, totalSize_def] at h1
  have := le_of_mul_le_mul_right (show ((res.1.length + resPack.length : ℕ) : ℤ) *
      (inst.capacity : ℤ) ≤ ((zInc : ℤ) - 1) * (inst.capacity : ℤ) by push_cast at h1 ⊢; linarith)
    (Int.natCast_pos.mpr inst.cap_pos)
  rw [List.length_append]; omega
end RoundingHeuristic

/-! ### 3. Relax-and-Fix, Polyhedron Integrality Ratio, and CRF (`article.tex:402-424`) -/
section RelaxAndFixAndCrf
variable {ι : Type*} [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
/-- Initial RF gap `g = z(λ^inc) - z^safe - 1` (`article.tex:405`). -/
def rfGap (zInc : ℕ) (zSafe : ℝ) : ℝ := (zInc : ℝ) - zSafe - 1
lemma rfGap_def (zInc : ℕ) (zSafe : ℝ) : rfGap zInc zSafe = (zInc : ℝ) - zSafe - 1 := by rfl
/-- Items over-covered by pattern list `S` relative to `dem`. -/
def overCoveredItems (dem : ι → ℕ) (S : List (ValidPattern inst C)) : Finset ι :=
  Finset.univ.filter fun i ↦ dem i < (S.map fun P ↦ P.1.count i).sum
lemma overCoveredItems_def (dem : ι → ℕ) (S : List (ValidPattern inst C)) :
    overCoveredItems dem S =
      Finset.univ.filter fun i ↦ dem i < (S.map fun P ↦ P.1.count i).sum := by rfl
@[simp] lemma mem_overCoveredItems_iff {dem : ι → ℕ} {S : List (ValidPattern inst C)} {i : ι} :
    i ∈ overCoveredItems dem S ↔ dem i < (S.map fun P ↦ P.1.count i).sum := by
  simp [overCoveredItems_def]
/-- Greedy tail loop for RF selection (`article.tex:405`). -/
noncomputable def rfSelectTail (lam : ValidPattern inst C → ℝ) (dem : ι → ℕ) (initCov : Finset ι)
    (g : ℝ) (cur : List (ValidPattern inst C)) :
    List (ValidPattern inst C) → List (ValidPattern inst C) × ℝ
  | [] => (cur, g)
  | P :: rest => let _ := Classical.propDecidable
      if 1 / 2 < lam P ∧ 1 - lam P ≤ g ∧ overCoveredItems dem (cur ++ [P]) = initCov then
        rfSelectTail lam dem initCov (g - (1 - lam P)) (cur ++ [P]) rest
      else rfSelectTail lam dem initCov g cur rest
/-- RF variable selection (`article.tex:405`): unit variables first, else head + greedy tail. -/
noncomputable def rfSelectPatterns (lam : ValidPattern inst C → ℝ) (dem : ι → ℕ) (g : ℝ)
    (cands : List (ValidPattern inst C)) : List (ValidPattern inst C) × ℝ :=
  let _ := Classical.propDecidable
  if ∃ P ∈ cands, lam P = 1 then (cands.filter fun P ↦ lam P = 1, g)
  else match cands with
  | [] => ([], g)
  | P₀ :: rest =>
      rfSelectTail lam dem (overCoveredItems dem [P₀]) (g - (1 - lam P₀)) [P₀] rest
private lemma rfSelectTail_nonempty {lam : ValidPattern inst C → ℝ} {dem : ι → ℕ}
    {initCov : Finset ι} : ∀ (rest : List (ValidPattern inst C)) (g : ℝ) (cur),
    cur ≠ [] → (rfSelectTail lam dem initCov g cur rest).1 ≠ []
  | [], _, _, hc => hc
  | Q :: rest, g, cur, hc => by
      classical
      simp only [rfSelectTail]; split_ifs
      exacts [rfSelectTail_nonempty rest _ (cur ++ [Q]) (by simp),
        rfSelectTail_nonempty rest g cur hc]
private lemma rfSelectTail_invariant (lam : ValidPattern inst C → ℝ) (dem : ι → ℕ)
    (initCov : Finset ι) (g : ℝ) (cur rest : List (ValidPattern inst C))
    (hcur : cur ≠ []) (hcov : overCoveredItems dem cur = initCov) (hg : 0 ≤ g) :
    let res := rfSelectTail lam dem initCov g cur rest
    res.1 ≠ [] ∧ overCoveredItems dem res.1 = initCov ∧ 0 ≤ res.2 ∧
      (∀ P ∈ res.1, P ∈ cur ∨ (P ∈ rest ∧ 1 / 2 < lam P)) := by
  classical
  induction rest generalizing g cur with
  | nil => exact ⟨hcur, hcov, hg, fun _ hP ↦ Or.inl hP⟩
  | cons P rest ih =>
      simp only [rfSelectTail]; split_ifs with hcond
      · have h := ih (g - (1 - lam P)) (cur ++ [P]) (by simp) hcond.2.2
          (sub_nonneg.mpr hcond.2.1)
        exact ⟨h.1, h.2.1, h.2.2.1, fun Q hQ ↦ (h.2.2.2 Q hQ).elim (fun hq ↦
          (List.mem_append.mp hq).elim Or.inl fun hs ↦ by
            rcases List.mem_singleton.mp hs with rfl; exact Or.inr ⟨List.mem_cons_self, hcond.1⟩)
          fun ⟨hq, hl⟩ ↦ Or.inr ⟨List.mem_cons_of_mem _ hq, hl⟩⟩
      · have h := ih g cur hcur hcov hg; exact ⟨h.1, h.2.1, h.2.2.1, fun Q hQ ↦
          (h.2.2.2 Q hQ).imp id fun ⟨hq, hl⟩ ↦ ⟨List.mem_cons_of_mem _ hq, hl⟩⟩
/-- When `cands` is nonempty, `rfSelectPatterns` selects a nonempty list (preventing looping). -/
theorem rfSelectPatterns_nonempty (lam : ValidPattern inst C → ℝ) (dem : ι → ℕ) (g : ℝ)
    {cands : List (ValidPattern inst C)} (hc : cands ≠ []) :
    (rfSelectPatterns lam dem g cands).1 ≠ [] := by
  classical
  simp only [rfSelectPatterns]; split_ifs with hex
  · obtain ⟨P, hP, _⟩ := hex
    exact fun e ↦ absurd (List.filter_eq_nil_iff.mp e P hP) (by simp_all)
  · rcases cands with _ | ⟨P₀, rest⟩
    exacts [absurd rfl hc, rfSelectTail_nonempty rest _ [P₀] (by simp)]
/-- In fractional branch (`0 ≤ g - (1 - lam P₀)`), `rfSelectPatterns` keeps `g' ≥ 0` and cov. -/
theorem rfSelectPatterns_tail_invariant {lam : ValidPattern inst C → ℝ} {dem : ι → ℕ} {g : ℝ}
    {P₀ : ValidPattern inst C} {rest : List (ValidPattern inst C)}
    (hno1 : ¬ ∃ P ∈ P₀ :: rest, lam P = 1) (hg : 0 ≤ g - (1 - lam P₀)) :
    let res := rfSelectPatterns lam dem g (P₀ :: rest)
    overCoveredItems dem res.1 = overCoveredItems dem [P₀] ∧ 0 ≤ res.2 ∧
      ∀ P ∈ res.1, P = P₀ ∨ (P ∈ rest ∧ 1 / 2 < lam P) := by
  classical
  have hr : rfSelectPatterns lam dem g (P₀ :: rest) = rfSelectTail lam dem
      (overCoveredItems dem [P₀]) (g - (1 - lam P₀)) [P₀] rest := by
    rw [rfSelectPatterns, ite_eq_right_iff.mpr fun h ↦ absurd h hno1]
  have hinv := rfSelectTail_invariant lam dem (overCoveredItems dem [P₀])
    (g - (1 - lam P₀)) [P₀] rest (by simp) rfl hg
  exact hr ▸ ⟨hinv.2.1, hinv.2.2.1, fun P hP ↦ (hinv.2.2.2 P hP).imp List.mem_singleton.mp id⟩
/-- Residual demand update after fixing pattern list `F`. -/
def remDemandList (dem : ι → ℕ) (F : List (ValidPattern inst C)) : ι → ℕ :=
  fun i ↦ dem i - (F.map fun P ↦ P.1.count i).sum
@[simp] lemma remDemandList_apply (dem : ι → ℕ) (F : List (ValidPattern inst C)) (i : ι) :
    remDemandList dem F i = dem i - (F.map fun P ↦ P.1.count i).sum := by rfl
/-- Bounded-fuel outer Relax-and-Fix loop (`article.tex:405`). -/
noncomputable def rfRunLoop (step : (ι → ℕ) → List (ValidPattern inst C)) :
    ℕ → (ι → ℕ) → List (ValidPattern inst C) × (ι → ℕ)
  | 0, dem => ([], dem)
  | k + 1, dem => let _ := Classical.propDecidable
      if ∀ i, dem i = 0 then ([], dem)
      else let F := step dem; let r := rfRunLoop step k (remDemandList dem F); (F ++ r.1, r.2)
/-- Exact finite termination and demand-coverage theorem for Relax-and-Fix when `I'` shrinks. -/
theorem rf_terminates_and_covers (step : (ι → ℕ) → List (ValidPattern inst C))
    (hprog : ∀ dem : ι → ℕ, (∃ i, 0 < dem i) →
      ∃ P ∈ step dem, ∃ i, 0 < dem i ∧ 0 < P.1.count i) :
    let out := rfRunLoop step (∑ i : ι, inst.demand i) inst.demand
    (∀ i, out.2 i = 0) ∧ (∀ i, inst.demand i ≤ (out.1.map fun P ↦ P.1.count i).sum) := by
  classical
  suffices ∀ (n : ℕ) (dem : ι → ℕ), (∑ i : ι, dem i ≤ n) → (∀ i, (rfRunLoop step n dem).2 i = 0) ∧
      (∀ i, dem i ≤ ((rfRunLoop step n dem).1.map fun P ↦ P.1.count i).sum) from
    this (∑ i : ι, inst.demand i) inst.demand le_rfl
  intro n; induction n with
  | zero =>
      intro dem hs
      have h0 : ∀ i, dem i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hs)
      exact ⟨h0, fun i ↦ by simp [rfRunLoop, h0 i]⟩
  | succ k ih =>
      intro dem hs; simp only [rfRunLoop]; split_ifs with hz
      · exact ⟨hz, fun i ↦ by simp [hz i]⟩
      · obtain ⟨P₀, hPm, i₀, _, hc⟩ := hprog dem
          (by push Not at hz; exact hz.imp fun _ ↦ Nat.pos_of_ne_zero)
        have hle : P₀.1.count i₀ ≤ ((step dem).map fun P ↦ P.1.count i₀).sum :=
          List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hPm)
        have hlt : ∑ i : ι, remDemandList dem (step dem) i < ∑ i : ι, dem i :=
          Finset.sum_lt_sum (fun i _ ↦ by simp)
            ⟨i₀, Finset.mem_univ i₀, by simp only [remDemandList_apply]; omega⟩
        have hih := ih (remDemandList dem (step dem)) (by omega)
        exact ⟨hih.1, fun i ↦ by have := hih.2 i; simp only [List.map_append, List.sum_append,
          remDemandList_apply] at *; omega⟩
/-- Polyhedron Integrality Ratio (`article.tex:410`): fraction of objective weight on integers. -/
noncomputable def polyhedronIntegralityRatio (lam : ValidPattern inst C → ℝ) : ℝ :=
  (∑ P ∈ @Finset.filter _ (fun P ↦ ∃ z : ℤ, (z : ℝ) = lam P) (Classical.decPred _) Finset.univ,
      lam P) / lmPrimalObj lam
lemma polyhedronIntegralityRatio_def (lam : ValidPattern inst C → ℝ) :
    polyhedronIntegralityRatio lam = (∑ P ∈ @Finset.filter _ (fun P ↦ ∃ z : ℤ, (z : ℝ) = lam P)
      (Classical.decPred _) Finset.univ, lam P) / lmPrimalObj lam := by rfl
/-- For nonnegative `lam` with `lmPrimalObj lam > 0`, the ratio lies in `[0, 1]`. -/
theorem polyhedronIntegralityRatio_mem_Icc {lam : ValidPattern inst C → ℝ}
    (hnn : ∀ P, 0 ≤ lam P) (hpos : 0 < lmPrimalObj lam) :
    polyhedronIntegralityRatio lam ∈ Set.Icc (0 : ℝ) 1 := by
  rw [polyhedronIntegralityRatio_def]; rw [lmPrimalObj_def] at hpos ⊢
  exact ⟨div_nonneg (Finset.sum_nonneg fun P _ ↦ hnn P) hpos.le,
    (div_le_one hpos).mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun P _ _ ↦ hnn P)⟩
/-- If every component of `lam` is integral and `lmPrimalObj lam > 0`, the ratio equals `1`. -/
theorem polyhedronIntegralityRatio_eq_one_of_int {lam : ValidPattern inst C → ℝ}
    (hint : ∀ P, ∃ z : ℤ, (z : ℝ) = lam P) (hpos : 0 < lmPrimalObj lam) :
    polyhedronIntegralityRatio lam = 1 := by
  have hfilt : @Finset.filter (ValidPattern inst C) (fun P ↦ ∃ z : ℤ, (z : ℝ) = lam P)
      (Classical.decPred _) Finset.univ = Finset.univ := by ext P; simp [hint P]
  rw [polyhedronIntegralityRatio_def, hfilt, ← lmPrimalObj_def]; exact div_self hpos.ne'
/-- Local Branching constraint `(15)` (`article.tex:411-414`). -/
def SatisfiesLocalBranching (lamInc lam : ValidPattern inst C → ℝ) (k : ℝ) : Prop :=
  (∑ P ∈ @Finset.filter _ (fun P ↦ lamInc P = 0) (Classical.decPred _) Finset.univ, lam P) +
    (∑ P ∈ @Finset.filter _ (fun P ↦ lamInc P = 1) (Classical.decPred _) Finset.univ,
      (1 - lam P)) ≤ k
lemma satisfiesLocalBranching_def (lamInc lam : ValidPattern inst C → ℝ) (k : ℝ) :
    SatisfiesLocalBranching lamInc lam k = ((∑ P ∈ @Finset.filter _ (fun P ↦ lamInc P = 0)
      (Classical.decPred _) Finset.univ, lam P) + (∑ P ∈ @Finset.filter _
        (fun P ↦ lamInc P = 1) (Classical.decPred _) Finset.univ, (1 - lam P)) ≤ k) := by rfl
/-- Constrained Relax-and-Fix (CRF) inequality `(16)` (`article.tex:418`). -/
def SatisfiesCrfIneq (SInc : Finset (ValidPattern inst C)) (lam : ValidPattern inst C → ℝ)
    (k : ℝ) : Prop := (SInc.card : ℝ) - k ≤ ∑ P ∈ SInc, lam P
lemma satisfiesCrfIneq_def (SInc : Finset (ValidPattern inst C)) (lam : ValidPattern inst C → ℝ)
    (k : ℝ) : SatisfiesCrfIneq SInc lam k = ((SInc.card : ℝ) - k ≤ ∑ P ∈ SInc, lam P) := by rfl
/-- Nonnegative `lam` matching `≥ |S^inc| - k` patterns of `S^inc` satisfies CRF `(16)`. -/
theorem satisfiesCrfIneq_of_matching_patterns {SInc M : Finset (ValidPattern inst C)}
    {lam : ValidPattern inst C → ℝ} {k : ℝ} (hnn : ∀ P, 0 ≤ lam P) (hsub : M ⊆ SInc)
    (hcard : (SInc.card : ℝ) - k ≤ (M.card : ℝ)) (hone : ∀ P ∈ M, 1 ≤ lam P) :
    SatisfiesCrfIneq SInc lam k := by
  rw [satisfiesCrfIneq_def]
  have := (show (M.card : ℝ) = ∑ _P ∈ M, (1 : ℝ) by simp).symm ▸ Finset.sum_le_sum hone
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun P _ _ ↦ hnn P; linarith
/-- In `[0, 1]`, for `SInc ⊆ {P | lamInc P = 1}`, Local Branching `(15)` implies CRF `(16)`. -/
theorem satisfiesCrfIneq_of_localBranching {SInc : Finset (ValidPattern inst C)}
    {lamInc lam : ValidPattern inst C → ℝ} {k : ℝ} (hbin : ∀ P, lam P ∈ Set.Icc (0 : ℝ) 1)
    (hsub : SInc ⊆ @Finset.filter _ (fun P ↦ lamInc P = 1) (Classical.decPred _) Finset.univ)
    (hlb : SatisfiesLocalBranching lamInc lam k) : SatisfiesCrfIneq SInc lam k := by
  classical
  rw [satisfiesLocalBranching_def] at hlb; rw [satisfiesCrfIneq_def]
  have h0 : 0 ≤ ∑ P ∈ @Finset.filter _ (fun P ↦ lamInc P = 0)
      (Classical.decPred _) Finset.univ, lam P := Finset.sum_nonneg fun P _ ↦ (hbin P).1
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun P _ _ ↦ sub_nonneg.mpr (hbin P).2
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1 hlb; linarith
/-- CRF `(16)` is strictly weaker than Local Branching `(15)` at `k = 1`. -/
theorem crf_strictly_weaker_than_localBranching :
    ∃ (inst : CspInstance (Fin 3))
      (SInc : Finset (ValidPattern inst (ConflictSpec.empty (Fin 3))))
      (lamInc lam : ValidPattern inst (ConflictSpec.empty (Fin 3)) → ℝ),
      IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 3)) ∅ lamInc ∧
      IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 3)) ∅ lam ∧
      (∀ P, lamInc P = 0 ∨ lamInc P = 1) ∧ (∀ P, lam P = 0 ∨ lam P = 1) ∧
      SInc = @Finset.filter _ (fun P ↦ lamInc P = 1) (Classical.decPred _) Finset.univ ∧
      SatisfiesCrfIneq SInc lam 1 ∧ ¬ SatisfiesLocalBranching lamInc lam 1 := by
  classical
  let inst : CspInstance (Fin 3) :=
    ⟨4, fun _ ↦ 2, fun _ ↦ 1, by decide, fun _ ↦ by decide, fun _ ↦ by decide⟩
  let C := ConflictSpec.empty (Fin 3)
  let mk (c : Fin 3 → ℕ) (h : ∑ i, c i * 2 ≤ 4 ∧ ∀ i, c i ≤ 1) :=
    emptyValidPat inst c (by simpa [inst] using h.1) h.2
  let P01 := mk ![1, 1, 0] (by decide); let P2 := mk ![0, 0, 1] (by decide)
  let P0 := mk ![1, 0, 0] (by decide); let P1 := mk ![0, 1, 0] (by decide)
  have neq (i : Fin 3) {a b : ValidPattern inst C} (h : a.1.count i ≠ b.1.count i) : a ≠ b :=
    fun e ↦ h (congrArg (·.1.count i) e)
  have hneP : P01 ≠ P2 ∧ P01 ≠ P0 ∧ P01 ≠ P1 ∧ P2 ≠ P0 :=
    ⟨neq 0 (by simp [P01, P2, mk, emptyValidPat]), neq 1 (by simp [P01, P0, mk, emptyValidPat]),
     neq 0 (by simp [P01, P1, mk, emptyValidPat]), neq 0 (by simp [P2, P0, mk, emptyValidPat])⟩
  let lamInc : ValidPattern inst C → ℝ := fun P ↦ if P = P01 ∨ P = P2 then 1 else 0
  let lam : ValidPattern inst C → ℝ := fun P ↦ if P = P2 ∨ P = P0 ∨ P = P1 then 1 else 0
  let SInc := @Finset.filter _ (fun P ↦ lamInc P = 1) (Classical.decPred _) Finset.univ
  have hbinI : ∀ P, lamInc P = 0 ∨ lamInc P = 1 := fun P ↦ by dsimp [lamInc]; split_ifs <;> simp
  have hbinL : ∀ P, lam P = 0 ∨ lam P = 1 := fun P ↦ by dsimp [lam]; split_ifs <;> simp
  have feas (f : ValidPattern inst C → ℝ) (hf : ∀ P, f P = 0 ∨ f P = 1)
      (hd : ∀ i, ∃ P, (P.1.count i : ℝ) * f P = 1) : IsLmPrimalFeasible inst C ∅ f := by
    have hnn : ∀ P, 0 ≤ f P := fun P ↦ (hf P).elim (· ▸ le_rfl) (· ▸ zero_le_one)
    rw [isLmPrimalFeasible_def]
    refine ⟨hnn, fun i ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    obtain ⟨P, hP⟩ := hd i
    exact (le_of_eq (by simp [inst, hP] : (inst.demand i : ℝ) = (P.1.count i : ℝ) * f P)).trans
      (Finset.single_le_sum (f := fun Q : ValidPattern inst C ↦ (Q.1.count i : ℝ) * f Q)
        (fun Q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hnn Q)) (Finset.mem_univ P))
  refine ⟨inst, SInc, lamInc, lam, feas lamInc hbinI fun i ↦ by fin_cases i; exacts
      [⟨P01, by simp only [lamInc, true_or, ↓reduceIte, mul_one]
                simp [P01, mk, emptyValidPat]⟩,
       ⟨P01, by simp only [lamInc, true_or, ↓reduceIte, mul_one]
                simp [P01, mk, emptyValidPat]⟩,
       ⟨P2, by simp only [lamInc, or_true, ↓reduceIte, mul_one]
               simp [P2, mk, emptyValidPat]⟩],
    feas lam hbinL fun i ↦ by fin_cases i; exacts
      [⟨P0, by simp only [lam, true_or, or_true, ↓reduceIte, mul_one]
               simp [P0, mk, emptyValidPat]⟩,
       ⟨P1, by simp only [lam, or_true, ↓reduceIte, mul_one]
               simp [P1, mk, emptyValidPat]⟩,
       ⟨P2, by simp only [lam, true_or, ↓reduceIte, mul_one]
               simp [P2, mk, emptyValidPat]⟩], hbinI, hbinL, rfl, ?_, ?_⟩
  · have hSInc : SInc = {P01, P2} := by
      ext P; simp only [SInc, Finset.mem_filter, Finset.mem_univ, true_and, lamInc]
      split_ifs with h <;> simp [h]
    rw [satisfiesCrfIneq_def, hSInc, Finset.card_pair hneP.1, Finset.sum_pair hneP.1]
    simp [lam, hneP.1, hneP.2.1, hneP.2.2.1]; norm_num
  · rw [satisfiesLocalBranching_def]; intro hlb
    have hm0 := Finset.single_le_sum (s := @Finset.filter _ (fun P ↦ lamInc P = 0)
        (Classical.decPred _) Finset.univ) (f := lam) (fun P _ ↦ (hbinL P).elim (· ▸ le_rfl)
      (· ▸ zero_le_one)) (Finset.mem_filter.mpr ⟨Finset.mem_univ P0,
        by simp [lamInc, hneP.2.1.symm, hneP.2.2.2.symm]⟩)
    have hm1 := Finset.single_le_sum (s := SInc) (f := fun P ↦ 1 - lam P)
      (fun P _ ↦ sub_nonneg.mpr ((hbinL P).elim (· ▸ zero_le_one) (· ▸ le_rfl)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ P01, by simp [lamInc]⟩)
    have hP0 : lam P0 = 1 := by simp [lam]
    have hP01 : lam P01 = 0 := by simp [lam, hneP.1, hneP.2.1, hneP.2.2.1]
    linarith
end RelaxAndFixAndCrf

/-! ### 4. Historic Branching Rule (`sec::historic_rule`, `article.tex:428-435`) -/
section HistoricBranching
variable {ι : Type*} [DecidableEq ι]
/-- Branching outcome determining how historic priority list `s` updates (`article.tex:432`). -/
inductive BranchOutcome | bothPruned | leftOpen | other deriving DecidableEq
/-- Swap adjacent entries at indices `k` and `k + 1` in `s`. -/
def swapAdjacent {α : Type*} : List α → ℕ → List α
  | a :: b :: t, 0 => b :: a :: t | a :: t, k + 1 => a :: swapAdjacent t k | s, _ => s
@[simp] lemma swapAdjacent_length {α : Type*} (s : List α) (k : ℕ) :
    (swapAdjacent s k).length = s.length := by
  induction s generalizing k with
  | nil => cases k <;> rfl
  | cons _ t ih => cases k with | zero => cases t <;> rfl | succ k => simp [swapAdjacent, ih]
theorem swapAdjacent_perm {α : Type*} (s : List α) (k : ℕ) : (swapAdjacent s k).Perm s := by
  induction s generalizing k with
  | nil => cases k <;> exact .refl _
  | cons a t ih =>
    cases k with
    | succ k => simpa [swapAdjacent] using (ih k).cons a
    | zero => cases t with | nil => exact .refl _ | cons b u => exact (List.Perm.swap b a u).symm
theorem swapAdjacent_nodup {α : Type*} {s : List α} (hs : s.Nodup) (k : ℕ) :
    (swapAdjacent s k).Nodup := (swapAdjacent_perm s k).nodup_iff.mpr hs
private lemma swapAdjacent_idxOf_pair {α : Type*} [DecidableEq α] :
    ∀ (s : List α) (k : ℕ), s.Nodup → (hk : k + 1 < s.length) →
      (swapAdjacent s k).idxOf s[k] = k + 1 ∧ (swapAdjacent s k).idxOf s[k + 1] = k
  | a :: b :: _, 0, hs, _ => by
      have hba : b ≠ a := fun h ↦ (List.nodup_cons.mp hs).1 (by simp [h])
      simp [swapAdjacent, List.idxOf_cons_ne _ hba]
  | a :: b :: t, k + 1, hs, hk => by
      have hlt : k + 1 < (b :: t).length := by simp only [List.length_cons] at hk ⊢; omega
      have hne0 : a ≠ (b :: t)[k] := fun h ↦ (List.nodup_cons.mp hs).1 (h ▸ List.getElem_mem _)
      have hne1 : a ≠ (b :: t)[k + 1] :=
        fun h ↦ (List.nodup_cons.mp hs).1 (h ▸ List.getElem_mem _)
      obtain ⟨h1, h2⟩ := swapAdjacent_idxOf_pair (b :: t) k (List.nodup_cons.mp hs).2 hlt
      exact ⟨by
          change (a :: swapAdjacent (b :: t) k).idxOf (b :: t)[k] = k + 2
          rw [List.idxOf_cons_ne _ hne0, h1],
        by
          change (a :: swapAdjacent (b :: t) k).idxOf (b :: t)[k + 1] = k + 1
          rw [List.idxOf_cons_ne _ hne1, h2]⟩
/-- Historic rank `r_{ij}`: index in `s`, or `⊤` (`∞`) when `(i, j) ∉ s`. -/
def historicRank (s : List (ι × ι)) (p : ι × ι) : WithTop ℕ :=
  if p ∈ s then (s.idxOf p : WithTop ℕ) else ⊤
lemma historicRank_def (s : List (ι × ι)) (p : ι × ι) :
    historicRank s p = if p ∈ s then (s.idxOf p : WithTop ℕ) else ⊤ := by rfl
/-- Negated historic rank `-r_{ij}` (`WithBot ℤ`), with `⊥` for `-∞` when `(i, j) ∉ s`. -/
def historicNegRank (s : List (ι × ι)) (p : ι × ι) : WithBot ℤ :=
  if p ∈ s then WithBot.some (-(s.idxOf p : ℤ)) else ⊥
lemma historicNegRank_def (s : List (ι × ι)) (p : ι × ι) :
    historicNegRank s p = if p ∈ s then WithBot.some (-(s.idxOf p : ℤ)) else ⊥ := by rfl
/-- Lexicographic priority key `(-r_{ij}, w_i + w_j)` (`article.tex:430`). -/
def historicKey (inst : CspInstance ι) (s : List (ι × ι)) (p : ι × ι) : WithBot ℤ ×ₗ ℕ :=
  toLex (historicNegRank s p, inst.size p.1 + inst.size p.2)
lemma historicKey_def (inst : CspInstance ι) (s : List (ι × ι)) (p : ι × ι) :
    historicKey inst s p = toLex (historicNegRank s p, inst.size p.1 + inst.size p.2) := by rfl
/-- List update rule for `s` after branching on pair `p` (`article.tex:432`). -/
def historicUpdate (s : List (ι × ι)) (p : ι × ι) (out : BranchOutcome) : List (ι × ι) :=
  match out with
  | .bothPruned =>
      if p ∈ s then if 0 < s.idxOf p then swapAdjacent s (s.idxOf p - 1) else s else s ++ [p]
  | .leftOpen => if p ∈ s then swapAdjacent s (s.idxOf p) else s
  | .other => s
/-- `historicUpdate` preserves `s.Nodup` across all outcomes. -/
theorem historicUpdate_nodup {s : List (ι × ι)} (hs : s.Nodup) (p : ι × ι)
    (out : BranchOutcome) : (historicUpdate s p out).Nodup := by
  cases out with
  | other => exact hs
  | leftOpen => simp only [historicUpdate]; split_ifs; exacts [swapAdjacent_nodup hs _, hs]
  | bothPruned => simp only [historicUpdate]; split_ifs with hmem _; exacts
      [swapAdjacent_nodup hs _, hs, hs.append (List.nodup_singleton p) (by simpa using hmem)]
/-- `historicUpdate` length increases by `1` iff `out = .bothPruned ∧ p ∉ s`. -/
theorem historicUpdate_length (s : List (ι × ι)) (p : ι × ι) (out : BranchOutcome) :
    (historicUpdate s p out).length =
      if out = .bothPruned ∧ p ∉ s then s.length + 1 else s.length := by
  cases out <;> simp [historicUpdate] <;> split_ifs <;> simp
/-- When both branches are pruned on `p ∉ s`, `-r_{ij}` strictly increases from `⊥`. -/
theorem historicNegRank_bothPruned_notMem_lt {s : List (ι × ι)} {p : ι × ι} (hp : p ∉ s) :
    historicNegRank s p < historicNegRank (historicUpdate s p .bothPruned) p := by
  simp [historicNegRank_def, historicUpdate, hp, WithBot.bot_lt_coe]
/-- When both branches are pruned on `p ∈ s` with index `> 0`, `-r_{ij}` strictly increases. -/
theorem historicNegRank_bothPruned_mem_lt {s : List (ι × ι)} (hs : s.Nodup) {p : ι × ι}
    (hp : p ∈ s) (hpos : 0 < s.idxOf p) :
    historicNegRank s p < historicNegRank (historicUpdate s p .bothPruned) p := by
  have hlt : s.idxOf p - 1 + 1 < s.length := by have := List.idxOf_lt_length_of_mem hp; omega
  have hget : s[s.idxOf p - 1 + 1] = p := by
    simp [show s.idxOf p - 1 + 1 = s.idxOf p by omega]
  have hidx' : (swapAdjacent s (s.idxOf p - 1)).idxOf p = s.idxOf p - 1 := by
    simpa [hget] using (swapAdjacent_idxOf_pair s (s.idxOf p - 1) hs hlt).2
  simp only [historicUpdate, hp, hpos, ↓reduceIte, historicNegRank_def,
    (swapAdjacent_perm s _).mem_iff.mpr hp, hidx']; rw [WithBot.coe_lt_coe]; omega
/-- When the left branch stays open on `p ∈ s` before the last entry, `-r_{ij}` decreases. -/
theorem historicNegRank_leftOpen_lt {s : List (ι × ι)} (hs : s.Nodup) {p : ι × ι}
    (hp : p ∈ s) (hlt : s.idxOf p + 1 < s.length) :
    historicNegRank (historicUpdate s p .leftOpen) p < historicNegRank s p := by
  have hidx' : (swapAdjacent s (s.idxOf p)).idxOf p = s.idxOf p + 1 := by
    simpa [List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)] using
      (swapAdjacent_idxOf_pair s (s.idxOf p) hs hlt).1
  simp only [historicUpdate, hp, ↓reduceIte, historicNegRank_def,
    (swapAdjacent_perm s _).mem_iff.mpr hp, hidx']; rw [WithBot.coe_lt_coe]; omega
/-- Every nonempty finite set of candidate pairs has a `historicKey inst s` maximizer. -/
theorem exists_max_historicKey (inst : CspInstance ι) (s : List (ι × ι))
    {cands : Finset (ι × ι)} (hne : cands.Nonempty) :
    ∃ p ∈ cands, ∀ q ∈ cands, historicKey inst s q ≤ historicKey inst s p :=
  Finset.exists_max_image cands (historicKey inst s) hne
end HistoricBranching

/-! ### 5. Splay Operation, Completeness, and Figures 1a/1b (`article.tex:436-464`) -/
section SplayOperation
/-- Branch direction along an active B&B path (`L` = left merge, `R` = right conflict). -/
inductive SplayBranchDir | L | R deriving DecidableEq
/-- A branching step `(u, v)` along the active path with direction `dir` and flag `fixed`. -/
@[ext] structure SplayStep where
  /-- First item size in the branching pair. -/ u : ℕ
  /-- Second item size in the branching pair. -/ v : ℕ
  /-- Branching direction (`L` or `R`). -/ dir : SplayBranchDir
  /-- Whether this node is marked fixed (non-removable). -/ fixed : Bool
  deriving DecidableEq
/-- Single-step demand transition on size-indexed demands `d : ℕ → ℤ`. -/
def demandStep (dir : SplayBranchDir) (u v : ℕ) (d : ℕ → ℤ) : ℕ → ℤ :=
  match dir with
  | .L => fun w ↦
      d w - (if w = u then 1 else 0) - (if w = v then 1 else 0) + (if w = u + v then 1 else 0)
  | .R => d
@[simp] lemma demandStep_L_apply (u v : ℕ) (d : ℕ → ℤ) (w : ℕ) :
    demandStep .L u v d w = d w - (if w = u then 1 else 0) - (if w = v then 1 else 0) +
      (if w = u + v then 1 else 0) := by rfl
@[simp] lemma demandStep_R_apply (u v : ℕ) (d : ℕ → ℤ) (w : ℕ) :
    demandStep .R u v d w = d w := by rfl
/-- Demand vector after executing all steps of `path` starting from `d₀`. -/
def demandsAfter (d₀ : ℕ → ℤ) (path : List SplayStep) : ℕ → ℤ :=
  path.foldl (fun d st ↦ demandStep st.dir st.u st.v d) d₀
lemma demandsAfter_cons (d₀ : ℕ → ℤ) (st : SplayStep) (rest : List SplayStep) :
    demandsAfter d₀ (st :: rest) = demandsAfter (demandStep st.dir st.u st.v d₀) rest := by rfl
/-- Demand consistency (`article.tex:461`): every prefix keeps nonnegative item demands. -/
def IsDemandConsistent (d₀ : ℕ → ℤ) (path : List SplayStep) : Prop :=
  ∀ k ≤ path.length, ∀ w : ℕ, 0 ≤ demandsAfter d₀ (path.take k) w
lemma isDemandConsistent_def (d₀ : ℕ → ℤ) (path : List SplayStep) : IsDemandConsistent d₀ path =
    (∀ k ≤ path.length, ∀ w : ℕ, 0 ≤ demandsAfter d₀ (path.take k) w) := by rfl
/-- Maximal suffix `V_suff` of `path` consisting exclusively of `L` steps (`article.tex:442`). -/
def maximalLSuffix (path : List SplayStep) : List SplayStep :=
  (path.reverse.takeWhile fun st ↦ decide (st.dir = .L)).reverse
private lemma mem_takeWhile_prop {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | _ :: _, _, h => by
      simp only [List.takeWhile_cons] at h; split at h
      exacts [(List.mem_cons.mp h).elim (fun e ↦ e ▸ ‹_›) (mem_takeWhile_prop p), by simp at h]
lemma maximalLSuffix_isSuffix (path : List SplayStep) :
    List.IsSuffix (maximalLSuffix path) path := by
  rw [maximalLSuffix, ← List.reverse_prefix]; simpa using List.takeWhile_prefix _
theorem maximalLSuffix_all_L {path : List SplayStep} {st : SplayStep}
    (hst : st ∈ maximalLSuffix path) : st.dir = .L := by
  rw [maximalLSuffix, List.mem_reverse] at hst
  exact of_decide_eq_true (mem_takeWhile_prop (fun st' : SplayStep ↦ decide (st'.dir = .L)) hst)
/-- Right-to-left splay scan over `V_suff` (`|V_suff| - 1` down to `1`, `article.tex:461`). -/
noncomputable def splayKeepAux (d₀ : ℕ → ℤ) (prefixPath : List SplayStep)
    (curr : ℕ × ℕ) : List SplayStep → List SplayStep → List SplayStep
  | [], keepTail => keepTail
  | st :: revFront, keepTail => let _ := Classical.propDecidable
      let cand := prefixPath ++ revFront.reverse ++ keepTail ++ [⟨curr.1, curr.2, .L, true⟩]
      if st.fixed = false ∧ IsDemandConsistent d₀ cand then
        splayKeepAux d₀ prefixPath curr revFront keepTail
      else splayKeepAux d₀ prefixPath curr revFront (st :: keepTail)
/-- Splay keep-list `V_suff \ V_r` for active path `prefixPath ++ lSuff` ending at `curr`. -/
noncomputable def splayKeep (d₀ : ℕ → ℤ) (prefixPath lSuff : List SplayStep)
    (curr : ℕ × ℕ) : List SplayStep := splayKeepAux d₀ prefixPath curr lSuff.reverse []
private lemma splayKeepAux_invariant (d₀ : ℕ → ℤ) (prefixPath : List SplayStep) (curr : ℕ × ℕ)
    (revFront keepTail : List SplayStep) (hcons : IsDemandConsistent d₀
      (prefixPath ++ revFront.reverse ++ keepTail ++ [⟨curr.1, curr.2, .L, true⟩])) :
    let keep := splayKeepAux d₀ prefixPath curr revFront keepTail
    List.Sublist keep (revFront.reverse ++ keepTail) ∧
      IsDemandConsistent d₀ (prefixPath ++ keep ++ [⟨curr.1, curr.2, .L, true⟩]) := by
  classical
  induction revFront generalizing keepTail with
  | nil => exact ⟨by simp [splayKeepAux], by simpa [splayKeepAux] using hcons⟩
  | cons st rest ih =>
      simp only [splayKeepAux]; split_ifs with hcond
      · obtain ⟨hs, hd⟩ := ih keepTail (by simpa [List.append_assoc] using hcond.2)
        exact ⟨hs.trans (by simp only [List.reverse_cons, List.append_assoc]; exact
          (List.Sublist.refl rest.reverse).append (List.sublist_cons_self st keepTail)), hd⟩
      · obtain ⟨hs, hd⟩ := ih (st :: keepTail)
          (by simpa [List.reverse_cons, List.append_assoc] using hcons)
        exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hs, hd⟩
/-- `splayKeep` returns a sublist of `lSuff` preserving `IsDemandConsistent`. -/
theorem splayKeep_sublist_and_consistent (d₀ : ℕ → ℤ) (prefixPath lSuff : List SplayStep)
    (curr : ℕ × ℕ) (hcons : IsDemandConsistent d₀
      (prefixPath ++ lSuff ++ [⟨curr.1, curr.2, .L, true⟩])) :
    let keep := splayKeep d₀ prefixPath lSuff curr
    List.Sublist keep lSuff ∧
      IsDemandConsistent d₀ (prefixPath ++ keep ++ [⟨curr.1, curr.2, .L, true⟩]) := by
  simpa [splayKeep, List.append_assoc] using splayKeepAux_invariant d₀ prefixPath curr
    lSuff.reverse [] (by simpa [List.append_assoc] using hcons)
/-- Concrete CSP bin packing: list of bins (multisets of sizes) with weight `≤ W`, demands `d`. -/
def ValidPacking (W : ℕ) (d : ℕ → ℤ) (P : List (Multiset ℕ)) : Prop :=
  (∀ b ∈ P, b.sum ≤ W) ∧ ∀ w : ℕ, ((P.map (Multiset.count w)).sum : ℤ) = d w
/-- No bin in packing `P` contains a pair of items of sizes `u` and `v` (`R(u, v)`). -/
def NoPairInBins (u v : ℕ) (P : List (Multiset ℕ)) : Prop := ∀ b ∈ P, ¬ (u ::ₘ {v} ≤ b)
private lemma merge_pair_in_list (W u v : ℕ) :
    ∀ (P : List (Multiset ℕ)), (∀ b ∈ P, b.sum ≤ W) → (∃ b ∈ P, u ::ₘ {v} ≤ b) →
      ∃ P' : List (Multiset ℕ), P'.length = P.length ∧ (∀ b ∈ P', b.sum ≤ W) ∧
        ∀ w : ℕ, ((P'.map (Multiset.count w)).sum : ℤ) =
          demandStep .L u v (fun w' ↦ ((P.map (Multiset.count w')).sum : ℤ)) w
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | b :: rest, hcap, hpair => by
      by_cases hb : u ::ₘ {v} ≤ b
      · let b' : Multiset ℕ := (b - (u ::ₘ {v})) + {u + v}
        have hadd : (b - (u ::ₘ {v})) + (u ::ₘ {v}) = b := tsub_add_cancel_of_le hb
        have hsum_eq : b'.sum = b.sum := by
          have hs := congrArg Multiset.sum hadd
          simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton] at hs
          simp only [b', Multiset.sum_add, Multiset.sum_singleton]; omega
        refine ⟨b' :: rest, by simp, fun c hc ↦ (List.mem_cons.mp hc).elim
          (fun e ↦ e ▸ hsum_eq ▸ hcap _ List.mem_cons_self)
          (fun hr ↦ hcap c (List.mem_cons_of_mem _ hr)), fun w ↦ ?_⟩
        have hc1 := congrArg (Multiset.count w) hadd
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, demandStep_L_apply, b',
          Multiset.count_add, Multiset.count_cons, Multiset.count_singleton] at hc1 ⊢
        by_cases h1 : w = u <;> by_cases h2 : w = v <;> by_cases h3 : w = u + v <;>
          simp_all <;> omega
      · obtain ⟨c, hc, hle⟩ := hpair
        obtain ⟨rest', hlen, hcap', hcnt⟩ := merge_pair_in_list W u v rest
          (fun x hx ↦ hcap x (List.mem_cons_of_mem _ hx))
          ⟨c, (List.mem_cons.mp hc).resolve_left (fun e ↦ hb (e ▸ hle)), hle⟩
        refine ⟨b :: rest', by simp [hlen], fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun e ↦ e ▸ hcap _ List.mem_cons_self) (hcap' x), fun w ↦ by
          have hw := hcnt w
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, demandStep_L_apply] at hw ⊢
          linarith⟩
/-- Binary Ryan-Foster partition: `P` satisfies `NoPairInBins u v P` or merges for `L(u, v)`. -/
theorem exists_merge_or_noPair {W : ℕ} {d : ℕ → ℤ} {P : List (Multiset ℕ)}
    (hP : ValidPacking W d P) (u v : ℕ) : NoPairInBins u v P ∨
      ∃ P' : List (Multiset ℕ),
        ValidPacking W (demandStep .L u v d) P' ∧ P'.length = P.length := by
  by_cases hno : NoPairInBins u v P
  · exact Or.inl hno
  · obtain ⟨P', hlen, hcap', hcnt⟩ := merge_pair_in_list W u v P hP.1
      (by simp only [NoPairInBins] at hno; push Not at hno; exact hno)
    exact Or.inr ⟨P', ⟨hcap', fun w ↦ by simpa [demandStep_L_apply, hP.2] using hcnt w⟩, hlen⟩
/-- **Splay Completeness (`article.tex:436-464`)**: valid packings reach `R(VKeep[k])`/`curr`. -/
theorem splay_completeness (W target : ℕ) (dPre : ℕ → ℤ) (VKeep : List SplayStep)
    (hL : ∀ st ∈ VKeep, st.dir = .L) {P : List (Multiset ℕ)}
    (hP : ValidPacking W dPre P) (hlen : P.length ≤ target) :
    (∃ (k : ℕ) (_ : k < VKeep.length) (P' : List (Multiset ℕ)),
      ValidPacking W (demandsAfter dPre (VKeep.take k)) P' ∧
      P'.length = P.length ∧ P'.length ≤ target ∧ NoPairInBins VKeep[k].u VKeep[k].v P') ∨
    (∃ P' : List (Multiset ℕ), ValidPacking W (demandsAfter dPre VKeep) P' ∧
      P'.length = P.length ∧ P'.length ≤ target) := by
  induction VKeep generalizing dPre P with
  | nil => exact Or.inr ⟨P, hP, rfl, hlen⟩
  | cons st rest ih =>
      rcases exists_merge_or_noPair hP st.u st.v with hno | ⟨P1, hP1, hlen1⟩
      · exact Or.inl ⟨0, by simp, P, hP, rfl, hlen, hno⟩
      · rcases ih (demandStep st.dir st.u st.v dPre)
            (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
            (by simpa [hL st List.mem_cons_self] using hP1) (hlen1 ▸ hlen) with
            ⟨k, hk, P', hP', hlen', htar', hno'⟩ | ⟨P', hP', hlen', htar'⟩ <;>
          [exact Or.inl ⟨k + 1, by simpa using hk, P', by simpa [demandsAfter_cons] using hP',
            hlen'.trans hlen1, htar', hno'⟩;
           exact Or.inr ⟨P', by simpa [demandsAfter_cons] using hP', hlen'.trans hlen1, htar'⟩]
/-- End-to-end **Splay Completeness** applied to `splayKeep` on `maximalLSuffix path`. -/
theorem splayKeep_completeness (W target : ℕ) (d₀ : ℕ → ℤ) (prefixPath path : List SplayStep)
    (curr : ℕ × ℕ) (hcons : IsDemandConsistent d₀
      (prefixPath ++ maximalLSuffix path ++ [⟨curr.1, curr.2, .L, true⟩]))
    {P : List (Multiset ℕ)} (hP : ValidPacking W (demandsAfter d₀ prefixPath) P)
    (hlen : P.length ≤ target) :
    let keep := splayKeep d₀ prefixPath (maximalLSuffix path) curr
    (∃ (k : ℕ) (_ : k < keep.length) (P' : List (Multiset ℕ)),
      ValidPacking W (demandsAfter (demandsAfter d₀ prefixPath) (keep.take k)) P' ∧
      P'.length = P.length ∧ P'.length ≤ target ∧ NoPairInBins keep[k].u keep[k].v P') ∨
    (∃ P' : List (Multiset ℕ),
      ValidPacking W (demandsAfter (demandsAfter d₀ prefixPath) keep) P' ∧
      P'.length = P.length ∧ P'.length ≤ target) :=
  splay_completeness W target (demandsAfter d₀ prefixPath) _ (fun _ h ↦ maximalLSuffix_all_L
    ((splayKeep_sublist_and_consistent d₀ prefixPath _ curr hcons).1.subset h)) hP hlen
/-- Initial demands for the `Fig1a.tex` / `Fig1b.tex` tree example (`w_i ∈ {2, 3, 4, 7}`). -/
def fig1InitDemands (w : ℕ) : ℤ :=
  if w = 2 then 10 else if w = 3 then 2 else if w = 7 then 1 else 0
/-- Active path in `Fig1a.tex`: `C = (v(2,2), L, v(3,7), R, v(3,4), L, v(2,2), L, v(3,4))`. -/
def fig1aPath : List SplayStep :=
  [⟨2, 2, .L, false⟩, ⟨3, 7, .R, false⟩, ⟨3, 4, .L, false⟩, ⟨2, 2, .L, false⟩]
/-- Reduced path in `Fig1b.tex` after deleting `v_4 = v(2, 2)`. -/
def fig1bPath : List SplayStep :=
  [⟨2, 2, .L, false⟩, ⟨3, 7, .R, false⟩, ⟨3, 4, .L, false⟩]
/-- Concrete witness for `Fig1a.tex`: consistent active path matching all node demand tables. -/
theorem fig1a_isDemandConsistent :
    IsDemandConsistent fig1InitDemands (fig1aPath ++ [⟨3, 4, .L, false⟩]) ∧
      demandsAfter fig1InitDemands (fig1aPath.take 1) 2 = 8 ∧
      demandsAfter fig1InitDemands (fig1aPath.take 1) 4 = 1 ∧
      demandsAfter fig1InitDemands (fig1aPath.take 3) 3 = 1 ∧
      demandsAfter fig1InitDemands (fig1aPath.take 3) 4 = 0 ∧
      demandsAfter fig1InitDemands (fig1aPath.take 3) 7 = 2 ∧
      demandsAfter fig1InitDemands fig1aPath 2 = 6 ∧
      demandsAfter fig1InitDemands fig1aPath 4 = 1 := by
  refine ⟨fun k hk w ↦ ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  have hk_le : k ≤ 5 := by simpa [fig1aPath] using hk
  rcases lt_or_ge w 8 with hw | hw
  · interval_cases k <;> interval_cases w <;> decide
  · have hne : w ≠ 2 ∧ w ≠ 3 ∧ w ≠ 4 ∧ w ≠ 7 := ⟨by omega, by omega, by omega, by omega⟩
    interval_cases k <;> simp [demandsAfter, fig1aPath, demandStep, fig1InitDemands, hne]
/-- Concrete witness for `Fig1b.tex`: removing `v(2, 2)` yields demand `-1` on item size `4`. -/
theorem fig1b_inconsistent_item4 :
    demandsAfter fig1InitDemands fig1bPath 4 = 0 ∧
      demandsAfter fig1InitDemands (fig1bPath ++ [⟨3, 4, .L, false⟩]) 4 = -1 ∧
      ¬ IsDemandConsistent fig1InitDemands (fig1bPath ++ [⟨3, 4, .L, false⟩]) := by
  refine ⟨by decide, by decide, fun hcons ↦ ?_⟩
  let ext : List SplayStep := fig1bPath ++ [⟨3, 4, .L, false⟩]
  have hneg : 0 ≤ demandsAfter fig1InitDemands (ext.take 4) 4 := hcons 4 (by decide) 4
  have hval : demandsAfter fig1InitDemands (ext.take 4) 4 = -1 := by decide
  omega

/-- Unconditional non-degenerate joint witness for `ValidPacking`, `IsDemandConsistent`, and
`splayKeep_completeness` on `fig1InitDemands` (`W = 7`, `prefixPath = []`,
`path = [⟨2, 2, .L, false⟩]`, `curr = (3, 4)`,
`P = [{2, 2, 2}, {2, 2, 2}, {2, 2, 3}, {2, 2, 3}, {7}]`, `target = 5`). -/
theorem splay_validPacking_joint_witness :
    ∃ (prefixPath path : List SplayStep) (curr : ℕ × ℕ)
      (P : List (Multiset ℕ)) (target : ℕ),
      prefixPath = [] ∧ path = [⟨2, 2, .L, false⟩] ∧ curr = (3, 4) ∧
      P = [{2, 2, 2}, {2, 2, 2}, {2, 2, 3}, {2, 2, 3}, {7}] ∧ target = 5 ∧ 0 < P.length ∧
      IsDemandConsistent fig1InitDemands
        (prefixPath ++ maximalLSuffix path ++ [⟨curr.1, curr.2, .L, true⟩]) ∧
      ValidPacking 7 (demandsAfter fig1InitDemands prefixPath) P ∧ P.length ≤ target ∧
      ((∃ (k : ℕ) (_ : k <
            (splayKeep fig1InitDemands prefixPath (maximalLSuffix path) curr).length)
          (P' : List (Multiset ℕ)),
          ValidPacking 7 (demandsAfter (demandsAfter fig1InitDemands prefixPath)
            ((splayKeep fig1InitDemands prefixPath (maximalLSuffix path) curr).take k)) P' ∧
          P'.length = P.length ∧ P'.length ≤ target ∧
          NoPairInBins (splayKeep fig1InitDemands prefixPath (maximalLSuffix path) curr)[k].u
            (splayKeep fig1InitDemands prefixPath (maximalLSuffix path) curr)[k].v P') ∨
        (∃ P' : List (Multiset ℕ),
          ValidPacking 7 (demandsAfter (demandsAfter fig1InitDemands prefixPath)
            (splayKeep fig1InitDemands prefixPath (maximalLSuffix path) curr)) P' ∧
          P'.length = P.length ∧ P'.length ≤ target)) := by
  let path : List SplayStep := [⟨2, 2, .L, false⟩]
  let P : List (Multiset ℕ) := [{2, 2, 2}, {2, 2, 2}, {2, 2, 3}, {2, 2, 3}, {7}]
  have hcons : IsDemandConsistent fig1InitDemands
      ([] ++ maximalLSuffix path ++ [⟨3, 4, .L, true⟩]) := by
    intro k hk w
    have hk_le : k ≤ 2 := by simpa [path, maximalLSuffix] using hk
    rcases lt_or_ge w 8 with hw | hw
    · interval_cases k <;> interval_cases w <;> decide
    · have hne : w ≠ 2 ∧ w ≠ 3 ∧ w ≠ 4 ∧ w ≠ 7 := ⟨by omega, by omega, by omega, by omega⟩
      interval_cases k <;>
        simp [demandsAfter, path, maximalLSuffix, demandStep, fig1InitDemands, hne]
  have hP : ValidPacking 7 (demandsAfter fig1InitDemands []) P := by
    refine ⟨fun b hb ↦ ?_, fun w ↦ ?_⟩
    · simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases lt_or_ge w 8 with hw | hw
      · interval_cases w <;> decide
      · have hne : w ≠ 2 ∧ w ≠ 3 ∧ w ≠ 7 := ⟨by omega, by omega, by omega⟩
        simp [P, demandsAfter, fig1InitDemands, hne]
  exact ⟨[], path, (3, 4), P, 5, rfl, rfl, rfl, rfl, rfl, by decide, hcons, hP, by decide,
    splayKeep_completeness 7 5 fig1InitDemands [] path (3, 4) hcons hP (by decide)⟩

end SplayOperation

/-! ### 6. Dual Inequalities `(17)` (`article.tex:465-476`) -/
section DualInequalities17
variable {ι : Type*}
/-- Unit-size dual value `γ = z(π) / W_sum` (`article.tex:472`). -/
noncomputable def dualUnitValue [Fintype ι] (inst : CspInstance ι) (pi : ι → ℝ) : ℝ :=
  lmDualObj inst ∅ pi (fun _ ↦ 0) / (totalSize inst : ℝ)
lemma dualUnitValue_def [Fintype ι] (inst : CspInstance ι) (pi : ι → ℝ) :
    dualUnitValue inst pi = lmDualObj inst ∅ pi (fun _ ↦ 0) / (totalSize inst : ℝ) := by rfl
/-- Membership in `D(γ) = {π | ∀ i, π_i ≤ γ w_i}` `(17)` (`article.tex:470`). -/
def SatisfiesDualIneq17 (inst : CspInstance ι) (gamma : ℝ) (pi : ι → ℝ) : Prop :=
  ∀ i : ι, pi i ≤ gamma * (inst.size i : ℝ)
lemma satisfiesDualIneq17_def (inst : CspInstance ι) (gamma : ℝ) (pi : ι → ℝ) :
    SatisfiesDualIneq17 inst gamma pi = (∀ i : ι, pi i ≤ gamma * (inst.size i : ℝ)) := by rfl
/-- Under `d_i > 0`, satisfying `(17)` at `γ = z(π) / W_sum` forces `π_i = γ w_i` for all `i`. -/
theorem dualIneq17_eq_of_forall_demand_pos [Fintype ι] [Nonempty ι] {inst : CspInstance ι}
    (hdem : ∀ i, 0 < inst.demand i) {pi : ι → ℝ}
    (h17 : SatisfiesDualIneq17 inst (dualUnitValue inst pi) pi) :
    ∀ i : ι, pi i = dualUnitValue inst pi * (inst.size i : ℝ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hts_pos : (0 : ℝ) < totalSize inst := by
    exact_mod_cast show 0 < totalSize inst by
      rw [totalSize_def]; exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨i₀, Finset.mem_univ i₀, Nat.mul_pos (hdem i₀) (inst.size_pos i₀)⟩
  have hrew : (∑ i : ι, (inst.demand i : ℝ) * (dualUnitValue inst pi * (inst.size i : ℝ) -
      pi i)) = dualUnitValue inst pi * totalSize inst - lmDualObj inst ∅ pi (fun _ ↦ 0) := by
    rw [totalSize_def, lmDualObj_def, Finset.sum_empty, add_zero]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [dualUnitValue_def, div_mul_cancel₀ _ hts_pos.ne', sub_self] at hrew
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h17 i))).mp hrew
  intro i; have hd : (0 : ℝ) < inst.demand i := Nat.cast_pos.mpr (hdem i)
  rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hd0 | _ <;> linarith
/-- Counterexample showing `(17)` strictly weakens LM (`article.tex:472`). -/
theorem dualIneq17_strictly_weakens_lm :
    ∃ (inst : CspInstance (Fin 2)) (piOpt : Fin 2 → ℝ),
      IsLmDualFeasible inst (ConflictSpec.empty (Fin 2)) ∅ piOpt (fun _ ↦ 0) ∧
      lmDualObj inst ∅ piOpt (fun _ ↦ 0) = 2 ∧
      (∀ pi' rho', IsLmDualFeasible inst (ConflictSpec.empty (Fin 2)) ∅ pi' rho' →
        lmDualObj inst ∅ pi' rho' ≤ 2) ∧
      ¬ SatisfiesDualIneq17 inst (dualUnitValue inst piOpt) piOpt ∧
      (∀ pi' rho', IsLmDualFeasible inst (ConflictSpec.empty (Fin 2)) ∅ pi' rho' →
        SatisfiesDualIneq17 inst (dualUnitValue inst piOpt) pi' →
        lmDualObj inst ∅ pi' rho' ≤ 9 / 5) ∧
      (∀ pi' rho', IsLmDualFeasible inst (ConflictSpec.empty (Fin 2)) ∅ pi' rho' →
        SatisfiesDualIneq17 inst (dualUnitValue inst pi') pi' →
        lmDualObj inst ∅ pi' rho' ≤ 5 / 3) := by
  let inst : CspInstance (Fin 2) := ⟨4, ![2, 3], ![1, 1], by decide, by decide, by decide⟩
  let C := ConflictSpec.empty (Fin 2); let piOpt : Fin 2 → ℝ := ![1, 1]
  let P0 := emptyValidPat inst ![1, 0] (by decide) (by decide)
  let P1 := emptyValidPat inst ![0, 1] (by decide) (by decide)
  have hle {pi' rho'} (hD : IsLmDualFeasible inst C ∅ pi' rho') : pi' 0 ≤ 1 ∧ pi' 1 ≤ 1 := by
    rw [isLmDualFeasible_def] at hD; exact ⟨by simpa [P0, emptyValidPat] using hD.2.2 P0,
      by simpa [P1, emptyValidPat] using hD.2.2 P1⟩
  have hobj_eq (pi' rho') : lmDualObj inst ∅ pi' rho' = pi' 0 + pi' 1 := by
    simp [lmDualObj_def, inst, Fin.sum_univ_two]
  have hgam : dualUnitValue inst piOpt = 2 / 5 := by
    rw [dualUnitValue_def, hobj_eq, totalSize_def, Fin.sum_univ_two]
    simp [piOpt, inst]; norm_num
  have hopt : IsLmDualFeasible inst C ∅ piOpt (fun _ ↦ 0) := by
    rw [isLmDualFeasible_def]; refine ⟨fun i ↦ by fin_cases i <;> norm_num [piOpt],
      fun _ h ↦ absurd h (Finset.notMem_empty _), fun P ↦ ?_⟩
    rcases isValidPattern_iff.mp P.2 with ⟨hw, hd, -⟩
    have hw' : P.1.count 0 * 2 + P.1.count 1 * 3 ≤ 4 := by
      simpa [patternWeight_def, Fin.sum_univ_two, inst] using hw
    have hc0 : P.1.count 0 ≤ 1 := by simpa [inst] using hd 0
    have hc1 : P.1.count 1 ≤ 1 := by simpa [inst] using hd 1
    simp only [Fin.sum_univ_two, Finset.sum_empty, add_zero, piOpt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    exact_mod_cast show P.1.count 0 + P.1.count 1 ≤ 1 by omega
  refine ⟨inst, piOpt, hopt, by rw [hobj_eq]; simp [piOpt]; norm_num,
    fun pi' rho' hD ↦ by rw [hobj_eq]; linarith [(hle hD).1, (hle hD).2], fun h17 ↦ ?_,
    fun pi' rho' hD h17 ↦ ?_, fun pi' rho' hD h17 ↦ ?_⟩
  · have h0 := h17 0; rw [hgam] at h0; norm_num [piOpt, inst] at h0
  · have h0 := h17 0; rw [hgam] at h0; simp only [inst, Matrix.cons_val_zero] at h0
    have := (hle hD).2; rw [hobj_eq]; linarith
  · have h1eq : pi' 1 = dualUnitValue inst pi' * 3 := by
      simpa [inst] using dualIneq17_eq_of_forall_demand_pos
        (fun i ↦ by fin_cases i <;> decide) h17 1
    have hobj : lmDualObj inst ∅ pi' rho' = 5 * dualUnitValue inst pi' := by
      simp only [dualUnitValue_def, totalSize_def, Fin.sum_univ_two, lmDualObj_def, inst,
        Finset.sum_empty, add_zero]; norm_num; ring
    have := (hle hD).2; rw [hobj]; linarith
end DualInequalities17

/-! ### 7. General B&B Waste Bound & MCRC (`article.tex:478-487`) -/
section WasteAndMcrc
variable {ι : Type*} [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
/-- **Waste Optimization (`article.tex:479`)**: used patterns (`x P ≥ 1`) have `R_P ≤ R^t_max`. -/
theorem patternWaste_le_maxWasteBudget_of_pos {x : ValidPattern inst C → ℕ} {zInc : ℕ}
    (hdem : ∀ i, inst.demand i ≤ ∑ Q : ValidPattern inst C, Q.1.count i * x Q)
    (himp : scfIntObj x + 1 ≤ zInc) {P : ValidPattern inst C} (hpos : 1 ≤ x P) :
    (patternWaste inst P.1 : ℤ) ≤ maxWasteBudget inst zInc := by
  refine (Int.ofNat_le.mpr ?_).trans
    (totalPatternWaste_le_maxWasteBudget_of_improving hdem himp).2.1
  rw [totalPatternWaste_def]; exact (Nat.le_mul_of_pos_right _ hpos).trans (Finset.single_le_sum
    (f := fun Q : ValidPattern inst C ↦ patternWaste inst Q.1 * x Q)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ P))
/-- Subtree **MCRC (`article.tex:482-486`)**: `z(π, ρ) + c_P > zInc - 1` implies `x P = 0`. -/
theorem mcrc_eq_zero_on_allowed {cuts : Finset (Finset ι)} {allowed : Set (ValidPattern inst C)}
    {x : ValidPattern inst C → ℕ} {pi : ι → ℝ} {rho : Finset ι → ℝ} {zInc : ℝ}
    (hx : IsScfIntFeasible inst C cuts x) (hsupp : ∀ Q, Q ∉ allowed → x Q = 0)
    (hxObj : (scfIntObj x : ℝ) ≤ zInc - 1) (hpi : ∀ i, 0 ≤ pi i) (hrho : ∀ T ∈ cuts, rho T ≤ 0)
    (hD_allowed : ∀ Q ∈ allowed, (∑ i : ι, (Q.1.count i : ℝ) * pi i) +
      (∑ T ∈ cuts, if sriPatterns T Q.1 then rho T else 0) ≤ 1)
    {P : ValidPattern inst C} (hP : P ∈ allowed)
    (hGap : zInc - 1 < lmDualObj inst cuts pi rho + reducedCost inst C cuts pi rho 1 P) :
    x P = 0 := by
  classical
  rw [isScfIntFeasible_def] at hx
  let SubPat := {Q : ValidPattern inst C // Q ∈ allowed}
  let xSub : SubPat → ℝ := fun Q ↦ x Q.1; let b' := scfRhs inst cuts
  let y' : ι ⊕ cuts → ℝ := Sum.elim pi (fun T ↦ -rho T.1)
  let c' : SubPat ⊕ (ι ⊕ cuts) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let A_sub : Matrix (ι ⊕ cuts) SubPat ℝ := Matrix.of fun r Q ↦ scfMatrix inst C cuts r Q.1
  let A' : Matrix (ι ⊕ cuts) (SubPat ⊕ (ι ⊕ cuts)) ℝ :=
    Matrix.of fun r ↦ Sum.elim (A_sub r) fun r' ↦ if r = r' then (-1 : ℝ) else 0
  let x' := Sum.elim xSub (fun r ↦ (A_sub *ᵥ xSub) r - b' r)
  have hsum_sub (f : ValidPattern inst C → ℝ) (hf : ∀ Q ∉ allowed, f Q = 0) :
      (∑ Q : ValidPattern inst C, f Q) = ∑ Q : SubPat, f Q.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ allowed)) (by simp)]
    exact (Finset.sum_subset (Finset.filter_subset _ _)
      fun Q _ hQ ↦ hf Q (by simpa using hQ)).symm
  have hcol (Q : SubPat) : (A'ᵀ *ᵥ y') (.inl Q) = (∑ i : ι, (Q.1.1.count i : ℝ) * pi i) +
      (∑ T ∈ cuts, if sriPatterns T Q.1.1 then rho T else 0) := by
    simp only [A', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Sum.elim_inl, Fintype.sum_sum_type, A_sub, scfMatrix_inl, scfMatrix_inr]; congr 1
    rw [← Finset.sum_attach (s := cuts)]
    exact Finset.sum_congr rfl fun T _ ↦ by dsimp [y']; split_ifs <;> ring
  have hx' : LinearProgramming.IsPrimalFeasible A' b' x' := by
    rw [LinearProgramming.isPrimalFeasible_iff]; refine ⟨funext fun r ↦ ?_, ?_⟩
    · simp only [A', x', Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]; ring
    · rintro (Q | (i | T))
      · exact Nat.cast_nonneg _
      · dsimp [x']; rw [sub_nonneg]
        have h1 : (inst.demand i : ℝ) ≤ ∑ Q, (Q.1.count i : ℝ) * x Q := by exact_mod_cast hx.1 i
        rw [hsum_sub _ fun Q hQ ↦ by simp [hsupp Q hQ]] at h1
        simpa [A_sub, Matrix.mulVec, dotProduct, scfMatrix_inl, b'] using h1
      · dsimp [x']; rw [sub_nonneg]
        have h2 : (∑ Q, if sriPatterns T.1 Q.1 then (x Q : ℝ) else 0) ≤ 1 := by
          simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one] using
            (Nat.cast_le (α := ℝ)).mpr (hx.2 T.1 T.2)
        rw [hsum_sub _ fun Q hQ ↦ by split_ifs <;> simp [hsupp Q hQ]] at h2
        rw [show (A_sub *ᵥ xSub) (.inr T) = -∑ Q : SubPat, if sriPatterns T.1 Q.1.1 then xSub Q
            else 0 by simp only [A_sub, Matrix.mulVec, dotProduct, Matrix.of_apply, scfMatrix_inr,
          ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun Q _ ↦ by split_ifs <;> simp]
        simpa [b'] using neg_le_neg h2
  have hy' : LinearProgramming.IsDualFeasible A' c' y' := by
    rw [LinearProgramming.isDualFeasible_iff]; rintro (Q | (i | T))
    · rw [hcol Q]; simpa [c'] using hD_allowed Q.1 Q.2
    · simpa [A', Matrix.mulVec, dotProduct, c', y'] using neg_nonpos.mpr (hpi i)
    · simpa [A', Matrix.mulVec, dotProduct, c', y'] using hrho T.1 T.2
  have hobj_eq : c' ⬝ᵥ x' = (scfIntObj x : ℝ) := by
    simp only [dotProduct, Fintype.sum_sum_type, c', x', Sum.elim_inl, Sum.elim_inr, one_mul,
      zero_mul, Finset.sum_const_zero, add_zero, scfIntObj_def]; push_cast
    exact (hsum_sub (fun Q ↦ (x Q : ℝ)) fun Q hQ ↦ by simp [hsupp Q hQ]).symm
  have hdual_eq : b' ⬝ᵥ y' = lmDualObj inst cuts pi rho := by
    simp only [b', y', dotProduct, Fintype.sum_sum_type, scfRhs_inl, scfRhs_inr,
      Sum.elim_inl, Sum.elim_inr, neg_one_mul, neg_neg, lmDualObj_def]
    congr 1; exact Finset.sum_attach cuts (fun T ↦ rho T)
  have hslack_eq : LinearProgramming.dualSlack A' c' y' (.inl ⟨P, hP⟩) =
      reducedCost inst C cuts pi rho 1 P := by
    rw [LinearProgramming.dualSlack_apply, hcol ⟨P, hP⟩, reducedCost_def]; simp [c']; ring
  have h01 : x' (.inl ⟨P, hP⟩) = 0 ∨ 1 ≤ x' (.inl ⟨P, hP⟩) := by
    rcases Nat.eq_zero_or_pos (x P) with h0 | hpos <;> [exact Or.inl (by simp [x', xSub, h0]);
      exact Or.inr (by simpa [x', xSub] using (show (1 : ℝ) ≤ x P from by exact_mod_cast hpos))]
  simpa [x', xSub] using Optimization.eq_zero_of_isPrimalFeasible_of_lt_dualObj_add_dualSlack
    hx' hy' h01 (hobj_eq ▸ hxObj) (by rwa [hdual_eq, hslack_eq])
/-- Global **Model Cleaning by Reduced Cost (MCRC, `article.tex:482`)** on `ValidPattern`. -/
theorem mcrc_eq_zero_of_isScfIntFeasible {cuts : Finset (Finset ι)}
    {x : ValidPattern inst C → ℕ} {pi : ι → ℝ} {rho : Finset ι → ℝ} {zInc : ℝ}
    (hx : IsScfIntFeasible inst C cuts x) (hxObj : (scfIntObj x : ℝ) ≤ zInc - 1)
    (hD : IsLmDualFeasible inst C cuts pi rho) {P : ValidPattern inst C}
    (hGap : zInc - 1 < lmDualObj inst cuts pi rho + reducedCost inst C cuts pi rho 1 P) :
    x P = 0 := by
  rw [isLmDualFeasible_def] at hD
  exact mcrc_eq_zero_on_allowed hx (fun _ h ↦ absurd (Set.mem_univ _) h) hxObj hD.1 hD.2.1
    (fun Q _ ↦ hD.2.2 Q) (Set.mem_univ P) hGap
/-- Integer-incumbent specialization of MCRC (`scfIntObj x < zInc`). -/
theorem mcrc_eq_zero_of_lt_int {cuts : Finset (Finset ι)} {x : ValidPattern inst C → ℕ}
    {pi : ι → ℝ} {rho : Finset ι → ℝ} {zInc : ℕ}
    (hx : IsScfIntFeasible inst C cuts x) (hlt : scfIntObj x < zInc)
    (hD : IsLmDualFeasible inst C cuts pi rho) {P : ValidPattern inst C}
    (hGap : (zInc : ℝ) - 1 < lmDualObj inst cuts pi rho + reducedCost inst C cuts pi rho 1 P) :
    x P = 0 :=
  mcrc_eq_zero_of_isScfIntFeasible hx
    (by exact_mod_cast show (scfIntObj x : ℤ) ≤ zInc - 1 by omega) hD hGap
end WasteAndMcrc

end Papers.arxiv_2308_03595
