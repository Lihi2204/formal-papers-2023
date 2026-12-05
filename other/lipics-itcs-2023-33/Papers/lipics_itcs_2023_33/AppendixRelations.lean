module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Nikhil S. Mande,
   Swagato Sanyal, and Suhail Sherif, "Lifting to Parity Decision Trees via Stifling",
   lipics-itcs-2023-33, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_33.MainTheorems
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Appendix Model Relations (`Claims 22, 23, 24`)

This module formalizes the complexity-measure comparisons from Appendix A of "Lifting to Parity
Decision Trees via Stifling" (`lipics-itcs-2023-33`, DOI: `10.4230/LIPIcs.ITCS.2023.33`):

* `Papers.lipics_itcs_2023_33.claim23_counterexample`: refutation of the literal lower bound
  `log₂(PDTsize(F)) / log₂(n) ≤ sDT(F)` (`AND₂` at `n = 2` has `sDT = 1` and `PDTsize ≥ 3`).
* `Papers.lipics_itcs_2023_33.claim23_lower_repaired`: sharp repaired lower bound
  `log₂(PDTsize(F)) / log₂(n + 1) ≤ sDT(F)` for all `1 ≤ n` (yielding
  `log₂(PDTsize(F)) / (2 * log₂(n)) ≤ sDT(F)` for `n ≥ 2` in `claim23_lower_two_log`).
* `Papers.lipics_itcs_2023_33.claim23_upper`: centroid / shortcut-to-sibling simulation showing
  `sDT(F) ≤ 2 * log₂(PDTsize(F))`.
* `Papers.lipics_itcs_2023_33.claim22`: equivalence of Theorems 2 and 3 up to `2 * log₂ n`.
* `Papers.lipics_itcs_2023_33.claim24_publicCoin_upper`: `R_{1/3}^{cc}(F) = O(log s · log log s)`
  for `s = PDTsize(F)`.
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib Cslib.BitString Cslib.Communication Finset Module
open scoped ENNReal

/-! ### Sharpened Parity Constraint Representation (`1 ≤ Fintype.card ι`) -/

private theorem affineSubspace_eq_parity_constraints_le_card {ι : Type*} [Fintype ι]
    (hpos : 1 ≤ Fintype.card ι) (A : AffineSubspace Bool (ι → Bool)) :
    ∃ L : List ((ι → Bool) × Bool), L.length ≤ Fintype.card ι ∧
      ∀ x : ι → Bool, x ∈ A ↔ ∀ p ∈ L, p.1 ⬝ᵥ x = p.2 := by
  classical
  by_cases hne : (A : Set (ι → Bool)).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let W := submoduleZModIso ι (orthogonal A.direction)
    let b := Module.finBasis (ZMod 2) W
    let L : List ((ι → Bool) × Bool) := List.ofFn fun i : Fin (finrank (ZMod 2) W) =>
      let w : ι → Bool := (toZModSpace ι).symm (b i).1
      (w, w ⬝ᵥ p₀)
    have hlen : L.length ≤ Fintype.card ι := by
      have hle : finrank (ZMod 2) W ≤ finrank (ZMod 2) (ι → ZMod 2) := Submodule.finrank_le W
      rw [Module.finrank_fintype_fun_eq_card] at hle
      simpa [L] using hle
    refine ⟨L, hlen, fun x => ?_⟩
    have hdir : x ∈ A ↔ x - p₀ ∈ A.direction := by
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hp₀
      · simpa only [vadd_eq_add, sub_add_cancel] using
          AffineSubspace.vadd_mem_of_mem_direction hx hp₀
    have horth : x - p₀ ∈ A.direction ↔
        ∀ w ∈ orthogonal A.direction, w ⬝ᵥ (x - p₀) = false := by
      conv_lhs => rw [← orthogonal_orthogonal_bool A.direction]
      rw [mem_orthogonal]
      refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
      · simpa only [Bool.zero_eq_false] using h w hw
      · simpa only [Bool.zero_eq_false] using h w hw
    rw [hdir, horth]
    constructor
    · intro hx p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hw : (toZModSpace ι).symm (b i).1 ∈ orthogonal A.direction :=
        mem_submoduleZModIso.mp (b i).2
      have h0 := hx _ hw
      rw [dotProduct_sub] at h0
      have hsub : ∀ a c : Bool, a - c = false → a = c := by decide
      exact hsub _ _ h0
    · intro hx w hw
      have hwZ : toZModSpace ι w ∈ W := toZModSpace_mem_submoduleZModIso.mpr hw
      have hrepr : toZModSpace ι w = ∑ i, b.repr ⟨toZModSpace ι w, hwZ⟩ i • (b i).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (b.sum_repr ⟨toZModSpace ι w, hwZ⟩).symm
      have hw_eq : w = ∑ i, bitEquiv (b.repr ⟨toZModSpace ι w, hwZ⟩ i) •
          (toZModSpace ι).symm (b i).1 := by
        apply (toZModSpace ι).injective
        conv_lhs => rw [hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(toZModSpace ι).map_smulₛₗ]
        exact congrArg₂ (· • ·) (bitEquiv.symm_apply_apply _).symm
          ((toZModSpace ι).apply_symm_apply (b i).1).symm
      rw [hw_eq, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hx _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      dsimp only at hi
      rw [smul_dotProduct, dotProduct_sub, hi, sub_self, smul_zero]
  · refine ⟨[(0, true)], by simpa using hpos, fun x => ?_⟩
    constructor
    · intro hx
      exact absurd ⟨x, hx⟩ hne
    · intro h
      have h0 := h (0, true) (by simp)
      simp [dotProduct] at h0

/-! ### `Claim 23` Counterexample and Repaired Lower Bound -/

/-- **`Claim 23` counterexample**: on `n = 2`, `AND₂(x) = x₀ ∧ x₁` has `sDT(AND₂) ≤ 1` while
`PDTsize(AND₂) ≥ 3`, refuting `log₂(PDTsize(F)) / log₂(n) ≤ sDT(F)`. -/
theorem claim23_counterexample :
    ∃ (F : BitString 2 → Bool → Prop),
      (∀ x, ∃ r, F x r) ∧
      sdtDepth F ≤ 1 ∧
      3 ≤ pdtSize F ∧
      (sdtDepth F : ℝ) < Real.logb 2 (pdtSize F) / Real.logb 2 2 := by
  classical
  let F : BitString 2 → Bool → Prop := fun x r => r = (x 0 && x 1)
  have hf : ∀ x, ∃ r, F x r := fun x => ⟨x 0 && x 1, rfl⟩
  let A : AffineSubspace Bool (BitString 2) :=
    { carrier := { fun _ => true }
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        rw [Set.mem_singleton_iff] at hp₁ hp₂ hp₃ ⊢
        subst hp₁; subst hp₂; subst hp₃
        ext i
        simp [vsub_eq_sub, vadd_eq_add] }
  let tSDT : SubspaceDecisionTree (Fin 2) Bool := .node A (.leaf false) (.leaf true)
  have htSDT : tSDT.ComputesRel F := by
    intro x
    simp only [F, tSDT, SubspaceDecisionTree.eval_node, SubspaceDecisionTree.eval_leaf]
    have hiff : (x ∈ A) ↔ (x 0 = true ∧ x 1 = true) := by
      change (x = fun _ => true) ↔ (x 0 = true ∧ x 1 = true)
      constructor
      · intro h; simp [h]
      · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
    split_ifs with hmem
    · obtain ⟨h0, h1⟩ := hiff.mp hmem
      simp [h0, h1]
    · have hnot : ¬ (x 0 = true ∧ x 1 = true) := fun h => hmem (hiff.mpr h)
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all
  have hsdt_le : sdtDepth F ≤ 1 := (sdtDepth_le_depth htSDT).trans_eq rfl
  have hpdt_ge : 3 ≤ pdtSize F := by
    obtain ⟨t, ht, hts⟩ := exists_pdt_size_eq hf
    rw [← hts]
    by_contra hlt
    have hle : t.leafCount ≤ 2 := by omega
    cases t with
    | leaf r =>
      have h0 := ht (fun _ => false)
      have h1 := ht (fun _ => true)
      simp only [F, pdtEval_leaf] at h0 h1
      rw [h0] at h1
      cases h1
    | node P t₀ t₁ =>
      have hpos₀ := DecisionTree.leafCount_pos (t := t₀)
      have hpos₁ := DecisionTree.leafCount_pos (t := t₁)
      cases t₀ with
      | node _ c₀ c₁ =>
        have hc₀ := DecisionTree.leafCount_pos (t := c₀)
        have hc₁ := DecisionTree.leafCount_pos (t := c₁)
        simp only [DecisionTree.leafCount] at hle
        omega
      | leaf r₀ =>
        cases t₁ with
        | node _ c₀ c₁ =>
          have hc₀ := DecisionTree.leafCount_pos (t := c₀)
          have hc₁ := DecisionTree.leafCount_pos (t := c₁)
          simp only [DecisionTree.leafCount] at hle
          omega
        | leaf r₁ =>
          have h00 := ht ![false, false]
          have h01 := ht ![false, true]
          have h10 := ht ![true, false]
          have h11 := ht ![true, true]
          simp only [F, pdtEval_node, pdtEval_leaf, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
          revert h00 h01 h10 h11
          cases P 0 <;> cases P 1 <;> cases r₀ <;> cases r₁ <;> decide
  refine ⟨F, hf, hsdt_le, hpdt_ge, ?_⟩
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [hlog2, div_one]
  have hsdt_real : (sdtDepth F : ℝ) ≤ 1 := by exact_mod_cast hsdt_le
  have hpdt_real : (3 : ℝ) ≤ pdtSize F := by exact_mod_cast hpdt_ge
  have h1_lt : (1 : ℝ) < Real.logb 2 3 := by
    have h2lt3 : (2 : ℝ) < 3 := by norm_num
    have hlog_lt : Real.logb 2 2 < Real.logb 2 3 :=
      (Real.logb_lt_logb_iff (b := 2) (by norm_num) (by norm_num) (by norm_num)).mpr h2lt3
    linarith
  have hlog_mono : Real.logb 2 3 ≤ Real.logb 2 (pdtSize F) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hpdt_real
  linarith

private def chainParityList {ι R : Type*} (L : List ((ι → Bool) × Bool))
    (tFalse tTrue : ParityDecisionTree ι R) : ParityDecisionTree ι R :=
  match L with
  | [] => tTrue
  | (P, true) :: rest => .node P tFalse (chainParityList rest tFalse tTrue)
  | (P, false) :: rest => .node P (chainParityList rest tFalse tTrue) tFalse

private theorem pdtEval_chainParityList {ι R : Type*} [Fintype ι]
    (L : List ((ι → Bool) × Bool)) (tFalse tTrue : ParityDecisionTree ι R) (x : ι → Bool) :
    pdtEval (chainParityList L tFalse tTrue) x =
      if ∀ p ∈ L, p.1 ⬝ᵥ x = p.2 then pdtEval tTrue x else pdtEval tFalse x := by
  classical
  induction L with
  | nil => simp [chainParityList]
  | cons p rest ih =>
    rcases p with ⟨P, _ | _⟩
    · simp only [chainParityList, pdtEval_node, ih]
      have hiff : (∀ q ∈ (P, false) :: rest, q.1 ⬝ᵥ x = q.2) ↔
          (P ⬝ᵥ x = false ∧ ∀ q ∈ rest, q.1 ⬝ᵥ x = q.2) := List.forall_mem_cons
      cases hP : P ⬝ᵥ x
      · rw [Bool.cond_false]
        split_ifs with hr hfull hfull2
        · rfl
        · exfalso; exact hfull (hiff.mpr ⟨hP, hr⟩)
        · exfalso; exact hr (hiff.mp hfull2).2
        · rfl
      · rw [Bool.cond_true]
        split_ifs with hfull
        · exfalso; exact absurd (hiff.mp hfull).1 (by simp [hP])
        · rfl
    · simp only [chainParityList, pdtEval_node, ih]
      have hiff : (∀ q ∈ (P, true) :: rest, q.1 ⬝ᵥ x = q.2) ↔
          (P ⬝ᵥ x = true ∧ ∀ q ∈ rest, q.1 ⬝ᵥ x = q.2) := List.forall_mem_cons
      cases hP : P ⬝ᵥ x
      · rw [Bool.cond_false]
        split_ifs with hfull
        · exfalso; exact absurd (hiff.mp hfull).1 (by simp [hP])
        · rfl
      · rw [Bool.cond_true]
        split_ifs with hr hfull hfull2
        · rfl
        · exfalso; exact hfull (hiff.mpr ⟨hP, hr⟩)
        · exfalso; exact hr (hiff.mp hfull2).2
        · rfl

private theorem leafCount_chainParityList {ι R : Type*} (L : List ((ι → Bool) × Bool))
    (tFalse tTrue : ParityDecisionTree ι R) :
    (chainParityList L tFalse tTrue).leafCount = tTrue.leafCount + L.length * tFalse.leafCount := by
  induction L with
  | nil => simp [chainParityList]
  | cons p rest ih =>
    rcases p with ⟨P, _ | _⟩ <;> simp [chainParityList, DecisionTree.leafCount, ih,
      Nat.succ_mul] <;>
      omega

private noncomputable def sdtToPDT {ι R : Type*} [Fintype ι] (hpos : 1 ≤ Fintype.card ι) :
    SubspaceDecisionTree ι R → ParityDecisionTree ι R
  | .leaf r => .leaf r
  | .node A t₀ t₁ =>
    let L := (affineSubspace_eq_parity_constraints_le_card hpos A).choose
    chainParityList L (sdtToPDT hpos t₀) (sdtToPDT hpos t₁)

private theorem pdtEval_sdtToPDT {ι R : Type*} [Fintype ι] (hpos : 1 ≤ Fintype.card ι)
    (t : SubspaceDecisionTree ι R) (x : ι → Bool) :
    pdtEval (sdtToPDT hpos t) x = t.eval x := by
  induction t with
  | leaf r => rfl
  | node A t₀ t₁ ih₀ ih₁ =>
    classical
    simp only [sdtToPDT, pdtEval_chainParityList, SubspaceDecisionTree.eval_node, ih₀, ih₁]
    have hspec := (affineSubspace_eq_parity_constraints_le_card hpos A).choose_spec.2 x
    split_ifs with hL hx hx2
    · rfl
    · exfalso; exact hx (hspec.mpr hL)
    · exfalso; exact hL (hspec.mp hx2)
    · rfl

private theorem leafCount_sdtToPDT_le {ι R : Type*} [Fintype ι] (hpos : 1 ≤ Fintype.card ι)
    (t : SubspaceDecisionTree ι R) :
    (sdtToPDT hpos t).leafCount ≤ (Fintype.card ι + 1) ^ t.depth := by
  induction t with
  | leaf r =>
    simp [sdtToPDT]
    rfl
  | node A t₀ t₁ ih₀ ih₁ =>
    let spec := (affineSubspace_eq_parity_constraints_le_card hpos A).choose_spec
    have hlen : (affineSubspace_eq_parity_constraints_le_card hpos A).choose.length ≤
        Fintype.card ι := spec.1
    simp only [sdtToPDT, leafCount_chainParityList, SubspaceDecisionTree.depth_node, pow_succ]
    let m := max t₀.depth t₁.depth
    have hc₀ : (sdtToPDT hpos t₀).leafCount ≤ (Fintype.card ι + 1) ^ m :=
      ih₀.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hc₁ : (sdtToPDT hpos t₁).leafCount ≤ (Fintype.card ι + 1) ^ m :=
      ih₁.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    calc
      (sdtToPDT hpos t₁).leafCount +
          (affineSubspace_eq_parity_constraints_le_card hpos A).choose.length *
            (sdtToPDT hpos t₀).leafCount
          ≤ (Fintype.card ι + 1) ^ m + Fintype.card ι * (Fintype.card ι + 1) ^ m := by
            gcongr
      _ = (Fintype.card ι + 1) ^ m * (Fintype.card ι + 1) := by ring

/-- **`Claim 23` (repaired sharp lower bound)**: for any `1 ≤ n` and total relation
`F : BitString n → R → Prop`, `log₂(PDTsize(F)) / log₂(n + 1) ≤ sDT(F)`. -/
theorem claim23_lower_repaired {n : ℕ} {R : Type*} (hn : 1 ≤ n)
    {F : BitString n → R → Prop} (hf : ∀ x, ∃ r, F x r) :
    Real.logb 2 (pdtSize F) / Real.logb 2 (n + 1 : ℝ) ≤ sdtDepth F := by
  obtain ⟨t, ht, htd⟩ := exists_sdt_depth_eq hf
  have hpos : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  let tPDT := sdtToPDT hpos t
  have htPDT : PDTComputesRel tPDT F := fun x => by
    rw [pdtEval_sdtToPDT]
    exact ht x
  have hpdt_le : pdtSize F ≤ (n + 1) ^ sdtDepth F := by
    refine (pdtSize_le_leafCount htPDT).trans ?_
    simpa [Fintype.card_fin, htd] using leafCount_sdtToPDT_le hpos t
  have hpdt_pos : 1 ≤ pdtSize F := one_le_pdtSize hf
  have hpdt_real : (pdtSize F : ℝ) ≤ ((n + 1 : ℝ)) ^ sdtDepth F := by
    exact_mod_cast hpdt_le
  have hlog_np1_pos : 0 < Real.logb 2 (n + 1 : ℝ) := by
    refine Real.logb_pos (by norm_num) ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hlog_np1_pos]
  have hlog_le : Real.logb 2 (pdtSize F) ≤ Real.logb 2 ((n + 1 : ℝ) ^ sdtDepth F) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hpdt_pos) hpdt_real
  rw [Real.logb_pow] at hlog_le
  exact hlog_le

/-- For `n ≥ 2`, `claim23_lower_repaired` yields `log₂(PDTsize(F)) / (2 * log₂(n)) ≤ sDT(F)`. -/
theorem claim23_lower_two_log {n : ℕ} {R : Type*} (hn : 2 ≤ n)
    {F : BitString n → R → Prop} (hf : ∀ x, ∃ r, F x r) :
    Real.logb 2 (pdtSize F) / (2 * Real.logb 2 n) ≤ sdtDepth F := by
  have hn1 : 1 ≤ n := by omega
  have hrep := claim23_lower_repaired hn1 hf
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_np1_pos : 0 < Real.logb 2 (n + 1 : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hnp1_le_sq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlog_np1_le : Real.logb 2 (n + 1 : ℝ) ≤ 2 * Real.logb 2 n := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hnp1_le_sq
    rw [Real.logb_pow] at hle
    exact hle
  have hnum_nn : 0 ≤ Real.logb 2 (pdtSize F) := by
    have h1 : (1 : ℝ) ≤ pdtSize F := by exact_mod_cast one_le_pdtSize hf
    exact Real.logb_nonneg (by norm_num) h1
  have hdiv_le : Real.logb 2 (pdtSize F) / (2 * Real.logb 2 n) ≤
      Real.logb 2 (pdtSize F) / Real.logb 2 (n + 1 : ℝ) :=
    div_le_div_of_nonneg_left hnum_nn hlog_np1_pos hlog_np1_le
  exact hdiv_le.trans hrep

/-! ### Centroid and Shortcut-to-Sibling Decomposition (`Claim 23` RHS & `Claim 24`) -/

private def findCentroid {ι R : Type*} (target : ℕ) :
    ParityDecisionTree ι R →
      List ((ι → Bool) × Bool) × ParityDecisionTree ι R × ParityDecisionTree ι R
  | .leaf r => ([], .leaf r, .leaf r)
  | .node P t₀ t₁ =>
    if t₀.leafCount ≤ t₁.leafCount then
      if 3 * t₁.leafCount ≤ 2 * target then
        ([(P, true)], t₁, t₀)
      else
        let res := findCentroid target t₁
        ((P, true) :: res.1, res.2.1, .node P t₀ res.2.2)
    else
      if 3 * t₀.leafCount ≤ 2 * target then
        ([(P, false)], t₀, t₁)
      else
        let res := findCentroid target t₀
        ((P, false) :: res.1, res.2.1, .node P res.2.2 t₁)

private theorem findCentroid_leafCount {ι R : Type*} (target : ℕ) (htarg : 2 ≤ target)
    (u : ParityDecisionTree ι R) (hu : 2 * target < 3 * u.leafCount) :
    (findCentroid target u).2.2.leafCount + (findCentroid target u).2.1.leafCount = u.leafCount ∧
      target ≤ 3 * (findCentroid target u).2.1.leafCount ∧
      3 * (findCentroid target u).2.1.leafCount ≤ 2 * target := by
  induction u with
  | leaf r =>
    simp only [DecisionTree.leafCount] at hu
    omega
  | node P t₀ t₁ ih₀ ih₁ =>
    simp only [findCentroid]
    split_ifs with hle hle1 hle0
    · simp only [DecisionTree.leafCount] at hu ⊢
      exact ⟨trivial, by omega, hle1⟩
    · have ih := ih₁ (by omega)
      simp only [DecisionTree.leafCount]
      exact ⟨by omega, ih.2.1, ih.2.2⟩
    · simp only [DecisionTree.leafCount] at hu ⊢
      exact ⟨add_comm _ _, by omega, hle0⟩
    · have ih := ih₀ (by omega)
      simp only [DecisionTree.leafCount]
      exact ⟨by omega, ih.2.1, ih.2.2⟩

private theorem findCentroid_eval {ι R : Type*} [Fintype ι] (target : ℕ)
    (u : ParityDecisionTree ι R) (x : ι → Bool) :
    pdtEval u x =
      if ∀ p ∈ (findCentroid target u).1, p.1 ⬝ᵥ x = p.2 then
        pdtEval (findCentroid target u).2.1 x
      else
        pdtEval (findCentroid target u).2.2 x := by
  classical
  induction u with
  | leaf r => simp [findCentroid]
  | node P t₀ t₁ ih₀ ih₁ =>
    by_cases hle : t₀.leafCount ≤ t₁.leafCount
    · by_cases hle1 : 3 * t₁.leafCount ≤ 2 * target
      · have hfc : findCentroid target (.node P t₀ t₁) = ([(P, true)], t₁, t₀) := by
          simp [findCentroid, hle, hle1]
        rw [hfc]
        dsimp only
        cases hP : P ⬝ᵥ x
        · rw [pdtEval_node, hP, Bool.cond_false]
          split_ifs with hsat
          · exfalso; simp [hP] at hsat
          · rfl
        · rw [pdtEval_node, hP, Bool.cond_true]
          split_ifs with hsat
          · rfl
          · exfalso; exact hsat (by simp [hP])
      · have hfc : findCentroid target (.node P t₀ t₁) =
            ((P, true) :: (findCentroid target t₁).1, (findCentroid target t₁).2.1,
              .node P t₀ (findCentroid target t₁).2.2) := by
          simp [findCentroid, hle, hle1]
        rw [hfc]
        dsimp only
        by_cases hP : P ⬝ᵥ x = true
        · have hiff : (∀ p ∈ (P, true) :: (findCentroid target t₁).1, p.1 ⬝ᵥ x = p.2) ↔
              (∀ q ∈ (findCentroid target t₁).1, q.1 ⬝ᵥ x = q.2) := by
            rw [List.forall_mem_cons]
            simp [hP]
          by_cases hr : ∀ q ∈ (findCentroid target t₁).1, q.1 ⬝ᵥ x = q.2
          · have hf : ∀ p ∈ (P, true) :: (findCentroid target t₁).1, p.1 ⬝ᵥ x = p.2 :=
              hiff.mpr hr
            rw [pdtEval_node, hP, Bool.cond_true, ih₁]
            split_ifs
            rfl
          · have hnf : ¬ ∀ p ∈ (P, true) :: (findCentroid target t₁).1, p.1 ⬝ᵥ x = p.2 :=
              fun h => hr (hiff.mp h)
            rw [pdtEval_node, hP, Bool.cond_true, ih₁]
            split_ifs
            rw [pdtEval_node, hP, Bool.cond_true]
        · have hPf : P ⬝ᵥ x = false := Bool.eq_false_iff.mpr hP
          rw [pdtEval_node, hPf, Bool.cond_false]
          split_ifs with hf
          · exfalso; exact absurd ((List.forall_mem_cons.mp hf).1) hP
          · rw [pdtEval_node, hPf, Bool.cond_false]
    · by_cases hle0 : 3 * t₀.leafCount ≤ 2 * target
      · have hfc : findCentroid target (.node P t₀ t₁) = ([(P, false)], t₀, t₁) := by
          simp [findCentroid, hle, hle0]
        rw [hfc]
        dsimp only
        cases hP : P ⬝ᵥ x
        · rw [pdtEval_node, hP, Bool.cond_false]
          split_ifs with hsat
          · rfl
          · exfalso; exact hsat (by simp [hP])
        · rw [pdtEval_node, hP, Bool.cond_true]
          split_ifs with hsat
          · exfalso; simp [hP] at hsat
          · rfl
      · have hfc : findCentroid target (.node P t₀ t₁) =
            ((P, false) :: (findCentroid target t₀).1, (findCentroid target t₀).2.1,
              .node P (findCentroid target t₀).2.2 t₁) := by
          simp [findCentroid, hle, hle0]
        rw [hfc]
        dsimp only
        by_cases hP : P ⬝ᵥ x = false
        · have hiff : (∀ p ∈ (P, false) :: (findCentroid target t₀).1, p.1 ⬝ᵥ x = p.2) ↔
              (∀ q ∈ (findCentroid target t₀).1, q.1 ⬝ᵥ x = q.2) := by
            rw [List.forall_mem_cons]
            simp [hP]
          by_cases hr : ∀ q ∈ (findCentroid target t₀).1, q.1 ⬝ᵥ x = q.2
          · have hf : ∀ p ∈ (P, false) :: (findCentroid target t₀).1, p.1 ⬝ᵥ x = p.2 :=
              hiff.mpr hr
            rw [pdtEval_node, hP, Bool.cond_false, ih₀]
            split_ifs
            rfl
          · have hnf : ¬ ∀ p ∈ (P, false) :: (findCentroid target t₀).1, p.1 ⬝ᵥ x = p.2 :=
              fun h => hr (hiff.mp h)
            rw [pdtEval_node, hP, Bool.cond_false, ih₀]
            split_ifs
            rw [pdtEval_node, hP, Bool.cond_false]
        · have hPt : P ⬝ᵥ x = true := Bool.eq_true_of_not_eq_false hP
          rw [pdtEval_node, hPt, Bool.cond_true]
          split_ifs with hf
          · exfalso; exact absurd ((List.forall_mem_cons.mp hf).1) hP
          · rw [pdtEval_node, hPt, Bool.cond_true]

private inductive BalancedPDT (ι R : Type*) where
  | leaf (r : R)
  | branch (L : List ((ι → Bool) × Bool)) (sub alt : BalancedPDT ι R)

namespace BalancedPDT

private def depth {ι R : Type*} : BalancedPDT ι R → ℕ
  | leaf _ => 0
  | branch _ sub alt => max sub.depth alt.depth + 1

private noncomputable def eval {ι R : Type*} [Fintype ι] :
    BalancedPDT ι R → (ι → Bool) → R
  | leaf r, _ => r
  | branch L sub alt, x => by
    classical
    exact if ∀ p ∈ L, p.1 ⬝ᵥ x = p.2 then sub.eval x else alt.eval x

private theorem eval_branch {ι R : Type*} [Fintype ι] (L : List ((ι → Bool) × Bool))
    (sub alt : BalancedPDT ι R) (x : ι → Bool) :
    (BalancedPDT.branch L sub alt).eval x = by
      classical
      exact if ∀ p ∈ L, p.1 ⬝ᵥ x = p.2 then sub.eval x else alt.eval x := rfl

private def defaultLeaf {ι R : Type*} : ParityDecisionTree ι R → R
  | .leaf r => r
  | .node _ t₀ _ => defaultLeaf t₀

private noncomputable def buildBalancedAux {ι R : Type*} :
    ℕ → ParityDecisionTree ι R → BalancedPDT ι R
  | 0, t => .leaf (defaultLeaf t)
  | n + 1, t =>
    if _h2 : 2 ≤ t.leafCount then
      let res := findCentroid t.leafCount t
      .branch res.1 (buildBalancedAux n res.2.1) (buildBalancedAux n res.2.2)
    else
      .leaf (defaultLeaf t)

private theorem buildBalancedAux_spec {ι R : Type*} [Fintype ι] :
    ∀ (N : ℕ) (t : ParityDecisionTree ι R), t.leafCount ≤ N →
      (∀ x, (buildBalancedAux N t).eval x = pdtEval t x) ∧
      3 ^ (buildBalancedAux N t).depth ≤ t.leafCount * 2 ^ (buildBalancedAux N t).depth
  | 0, t, hN => by
    have := t.leafCount_pos
    omega
  | N + 1, t, hN => by
    by_cases h2 : 2 ≤ t.leafCount
    · have hspec := findCentroid_leafCount t.leafCount h2 t (by omega)
      set res := findCentroid t.leafCount t
      have hsub_pos : 1 ≤ res.2.1.leafCount := res.2.1.leafCount_pos
      have halt_pos : 1 ≤ res.2.2.leafCount := res.2.2.leafCount_pos
      have hsub_le_N : res.2.1.leafCount ≤ N := by omega
      have halt_le_N : res.2.2.leafCount ≤ N := by omega
      obtain ⟨ihSub_ev, ihSub_dp⟩ := buildBalancedAux_spec N res.2.1 hsub_le_N
      obtain ⟨ihAlt_ev, ihAlt_dp⟩ := buildBalancedAux_spec N res.2.2 halt_le_N
      have hsub32 : 3 * res.2.1.leafCount ≤ 2 * t.leafCount := hspec.2.2
      have halt32 : 3 * res.2.2.leafCount ≤ 2 * t.leafCount := by omega
      have hbuild : buildBalancedAux (N + 1) t =
          .branch res.1 (buildBalancedAux N res.2.1) (buildBalancedAux N res.2.2) := by
        conv_lhs => unfold buildBalancedAux
        split_ifs
        rfl
      constructor
      · intro x
        rw [hbuild, eval_branch, findCentroid_eval t.leafCount t x]
        split_ifs
        · exact ihSub_ev x
        · exact ihAlt_ev x
      · rw [hbuild]
        simp only [depth, pow_succ]
        set bSub := buildBalancedAux N res.2.1
        set bAlt := buildBalancedAux N res.2.2
        have h1 : 3 ^ bSub.depth * 3 ≤ t.leafCount * (2 ^ max bSub.depth bAlt.depth * 2) := by
          have hpowL : 2 ^ bSub.depth ≤ 2 ^ max bSub.depth bAlt.depth :=
            Nat.pow_le_pow_right (by decide) (le_max_left _ _)
          have hmul1 : 3 ^ bSub.depth * 3 ≤ (3 * res.2.1.leafCount) * 2 ^ bSub.depth := by
            calc
              3 ^ bSub.depth * 3 ≤ (res.2.1.leafCount * 2 ^ bSub.depth) * 3 :=
                Nat.mul_le_mul_right 3 ihSub_dp
              _ = (3 * res.2.1.leafCount) * 2 ^ bSub.depth := by ring
          have hmul2 : (3 * res.2.1.leafCount) * 2 ^ bSub.depth ≤
              (2 * t.leafCount) * 2 ^ max bSub.depth bAlt.depth :=
            Nat.mul_le_mul hsub32 hpowL
          calc
            3 ^ bSub.depth * 3 ≤ (2 * t.leafCount) * 2 ^ max bSub.depth bAlt.depth :=
              hmul1.trans hmul2
            _ = t.leafCount * (2 ^ max bSub.depth bAlt.depth * 2) := by ring
        have h2' : 3 ^ bAlt.depth * 3 ≤ t.leafCount * (2 ^ max bSub.depth bAlt.depth * 2) := by
          have hpowR : 2 ^ bAlt.depth ≤ 2 ^ max bSub.depth bAlt.depth :=
            Nat.pow_le_pow_right (by decide) (le_max_right _ _)
          have hmul1 : 3 ^ bAlt.depth * 3 ≤ (3 * res.2.2.leafCount) * 2 ^ bAlt.depth := by
            calc
              3 ^ bAlt.depth * 3 ≤ (res.2.2.leafCount * 2 ^ bAlt.depth) * 3 :=
                Nat.mul_le_mul_right 3 ihAlt_dp
              _ = (3 * res.2.2.leafCount) * 2 ^ bAlt.depth := by ring
          have hmul2 : (3 * res.2.2.leafCount) * 2 ^ bAlt.depth ≤
              (2 * t.leafCount) * 2 ^ max bSub.depth bAlt.depth :=
            Nat.mul_le_mul halt32 hpowR
          calc
            3 ^ bAlt.depth * 3 ≤ (2 * t.leafCount) * 2 ^ max bSub.depth bAlt.depth :=
              hmul1.trans hmul2
            _ = t.leafCount * (2 ^ max bSub.depth bAlt.depth * 2) := by ring
        rcases le_total bSub.depth bAlt.depth with hle | hle
        · rw [max_eq_right hle]
          simpa [max_eq_right hle] using h2'
        · rw [max_eq_left hle]
          simpa [max_eq_left hle] using h1
    · have h1 : t.leafCount = 1 := by
        have := t.leafCount_pos
        omega
      cases t with
      | leaf r =>
        have hbuild :
            buildBalancedAux (N + 1) (.leaf r : ParityDecisionTree ι R) = .leaf r := by
          unfold buildBalancedAux
          split_ifs
          rfl
        simp [hbuild, eval, depth, h1]
      | node _ t₀ t₁ =>
        have hp₀ := t₀.leafCount_pos
        have hp₁ := t₁.leafCount_pos
        simp only [DecisionTree.leafCount] at h1
        omega

private noncomputable def toSDT {ι R : Type*} [Fintype ι] :
    BalancedPDT ι R → SubspaceDecisionTree ι R
  | .leaf r => .leaf r
  | .branch L sub alt =>
    let A : AffineSubspace Bool (ι → Bool) :=
      { carrier := { x | ∀ p ∈ L, p.1 ⬝ᵥ x = p.2 }
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ p hp => by
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
          have h1 := hp₁ p hp
          have h2 := hp₂ p hp
          have h3 := hp₃ p hp
          simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
            h1, h2, h3]
          cases c <;> cases p.2 <;> decide }
    .node A (toSDT alt) (toSDT sub)

private theorem eval_toSDT {ι R : Type*} [Fintype ι] (bt : BalancedPDT ι R) (x : ι → Bool) :
    (toSDT bt).eval x = bt.eval x := by
  induction bt with
  | leaf r => rfl
  | branch L sub alt ihSub ihAlt =>
    classical
    simp only [toSDT, SubspaceDecisionTree.eval_node, eval]
    split_ifs
    · exact ihSub
    · rename_i h1 h2; exact False.elim (h2 h1)
    · rename_i h1 h2; exact False.elim (h1 h2)
    · exact ihAlt

private theorem depth_toSDT {ι R : Type*} [Fintype ι] (bt : BalancedPDT ι R) :
    (toSDT bt).depth = bt.depth := by
  induction bt with
  | leaf r => rfl
  | branch L sub alt ihSub ihAlt => simp [toSDT, depth, ihSub, ihAlt, max_comm]

end BalancedPDT

/-- **`Claim 23` (upper bound)**: for every finite-domain total relation
`F : (ι → Bool) → R → Prop`, `sDT(F) ≤ 2 · log₂(PDTsize(F))`. -/
theorem claim23_upper {ι R : Type*} [Fintype ι] {F : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, F x r) :
    (sdtDepth F : ℝ) ≤ 2 * Real.logb 2 (pdtSize F) := by
  obtain ⟨t, ht, hts⟩ := exists_pdt_size_eq hf
  let bt := BalancedPDT.buildBalancedAux t.leafCount t
  obtain ⟨hev, hpow⟩ := BalancedPDT.buildBalancedAux_spec t.leafCount t le_rfl
  have hcomp : (BalancedPDT.toSDT bt).ComputesRel F := fun x => by
    rw [BalancedPDT.eval_toSDT, hev x]
    exact ht x
  have hsdt_le : sdtDepth F ≤ bt.depth :=
    (sdtDepth_le_depth hcomp).trans_eq (BalancedPDT.depth_toSDT bt)
  have hreal_pow : (3 / 2 : ℝ) ^ bt.depth ≤ (pdtSize F : ℝ) := by
    have hnat : ((3 ^ bt.depth : ℕ) : ℝ) ≤ ((t.leafCount * 2 ^ bt.depth : ℕ) : ℝ) := by
      exact_mod_cast hpow
    rw [hts] at hnat
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ bt.depth := by positivity
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow] at hnat
    push_cast at hnat
    rw [div_pow, div_le_iff₀ h2pos]
    linarith
  have hpdt_pos : (0 : ℝ) < pdtSize F := by exact_mod_cast one_le_pdtSize hf
  have hlog_pow : (bt.depth : ℝ) * Real.logb 2 (3 / 2 : ℝ) ≤ Real.logb 2 (pdtSize F) := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal_pow
    rwa [Real.logb_pow] at hle
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.logb 2 (3 / 2 : ℝ) := by
    have hrpow : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) := by
      have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (3 / 2 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hrpow
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hle
  have hdt_real : (sdtDepth F : ℝ) ≤ bt.depth := by exact_mod_cast hsdt_le
  have hbt_nonneg : (0 : ℝ) ≤ bt.depth := by positivity
  calc
    (sdtDepth F : ℝ) ≤ bt.depth := hdt_real
    _ = 2 * ((bt.depth : ℝ) * (1 / 2)) := by ring
    _ ≤ 2 * ((bt.depth : ℝ) * Real.logb 2 (3 / 2 : ℝ)) := by gcongr
    _ ≤ 2 * Real.logb 2 (pdtSize F) := by gcongr

/-! ### `Claim 22`: Equivalence Between Theorem 2 and Theorem 3 -/

/-- **`Claim 22` (Part 1)**: Theorem 2 (`2 ^ (DT(f) · k) ≤ PDTsize(f ∘ g)`) follows up to a
constant factor in the exponent (`1 / 2`) from Theorem 3 (`DT(f) · k ≤ sDT(f ∘ g)`). -/
theorem claim22_thm2_from_thm3 {n m k : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {g : BitString m → Bool} (_hg : Stifled k g)
    (h3 : dtDepth f * k ≤ sdtDepth (composeRelFin f g)) :
    (2 : ℝ) ^ (((dtDepth f * k : ℕ) : ℝ) / 2) ≤ pdtSize (composeRelFin f g) := by
  have htot : ∀ y, ∃ r, composeRelFin f g y r := fun y => hf (fun i => g (BitString.block y i))
  have hup := claim23_upper htot
  have h3r : ((dtDepth f * k : ℕ) : ℝ) ≤ sdtDepth (composeRelFin f g) := by exact_mod_cast h3
  have hexp : ((dtDepth f * k : ℕ) : ℝ) / 2 ≤ Real.logb 2 (pdtSize (composeRelFin f g)) := by
    linarith
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  rwa [Real.rpow_logb (by norm_num) (by norm_num)
    (by exact_mod_cast one_le_pdtSize htot)] at hmono

/-- **`Claim 22` (Part 2)**: Theorem 3 (`DT(f) · k ≤ sDT(f ∘ g)`) follows up to a
`2 · log₂(n · m)` factor from Theorem 2 (`2 ^ (DT(f) · k) ≤ PDTsize(f ∘ g)`). -/
theorem claim22_thm3_from_thm2 {n m k : ℕ} {R : Type*} (hnm : 2 ≤ n * m)
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {g : BitString m → Bool}
    (h2 : 2 ^ (dtDepth f * k) ≤ pdtSize (composeRelFin f g)) :
    ((dtDepth f * k : ℕ) : ℝ) / (2 * Real.logb 2 (n * m : ℕ)) ≤ sdtDepth (composeRelFin f g) := by
  have htot : ∀ y, ∃ r, composeRelFin f g y r := fun y => hf (fun i => g (BitString.block y i))
  have hlow := claim23_lower_two_log hnm htot
  have h2r : (2 : ℝ) ^ (dtDepth f * k) ≤ pdtSize (composeRelFin f g) := by exact_mod_cast h2
  have hlog : ((dtDepth f * k : ℕ) : ℝ) ≤ Real.logb 2 (pdtSize (composeRelFin f g)) := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2r
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  have hpos : 0 < 2 * Real.logb 2 (n * m : ℕ) := by
    have hlt : (1 : ℝ) < (n * m : ℕ) := by exact_mod_cast (by omega : 1 < n * m)
    linarith [Real.logb_pos (b := 2) (by norm_num) hlt]
  exact (div_le_div_of_nonneg_right hlog hpos.le).trans hlow

/-! ### `Claim 24`: Public-Coin Randomized Communication Upper Bound -/

private def aliceBit {n : ℕ} (p : (Fin n ⊕ Fin n → Bool) × Bool) (x : BitString n) : Bool :=
  (fun i => p.1 (Sum.inl i)) ⬝ᵥ x

private def bobBit {n : ℕ} (p : (Fin n ⊕ Fin n → Bool) × Bool) (y : BitString n) : Bool :=
  Bool.xor ((fun j => p.1 (Sum.inr j)) ⬝ᵥ y) p.2

private theorem dotProduct_sumElim_eq_iff {n : ℕ} (p : (Fin n ⊕ Fin n → Bool) × Bool)
    (x y : BitString n) :
    p.1 ⬝ᵥ Sum.elim x y = p.2 ↔ aliceBit p x = bobBit p y := by
  simp only [aliceBit, bobBit, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  change (∑ i : Fin n, p.1 (Sum.inl i) * x i) + (∑ j : Fin n, p.1 (Sum.inr j) * y j) = p.2 ↔
    (∑ i : Fin n, p.1 (Sum.inl i) * x i) = Bool.xor (∑ j : Fin n, p.1 (Sum.inr j) * y j) p.2
  cases (∑ i : Fin n, p.1 (Sum.inl i) * x i) <;>
    cases (∑ j : Fin n, p.1 (Sum.inr j) * y j) <;>
    cases p.2 <;> decide

private def hashBit {n : ℕ} (S : Finset ((Fin n ⊕ Fin n → Bool) × Bool))
    (w : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool) (f : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool) :
    Bool :=
  ∑ p ∈ S, if w p then f p else false

private theorem hashBit_update_toggle {n : ℕ} {S : Finset ((Fin n ⊕ Fin n → Bool) × Bool)}
    {p₀ : (Fin n ⊕ Fin n → Bool) × Bool} (hp₀ : p₀ ∈ S)
    (w : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool)
    {f g : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool} (hdiff : f p₀ ≠ g p₀) :
    decide (hashBit S (Function.update w p₀ (!(w p₀))) f =
        hashBit S (Function.update w p₀ (!(w p₀))) g) =
      !decide (hashBit S w f = hashBit S w g) := by
  classical
  let w' := Function.update w p₀ (!(w p₀))
  have split (h : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool) (u : _ → Bool) :
      hashBit S u h = (if u p₀ then h p₀ else false) +
        ∑ p ∈ S.erase p₀, if u p then h p else false :=
    (Finset.add_sum_erase S (fun p => if u p then h p else false) hp₀).symm
  have hrest_f : ∑ p ∈ S.erase p₀, (if w' p then f p else false) =
      ∑ p ∈ S.erase p₀, (if w p then f p else false) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [w', Finset.ne_of_mem_erase hp]
  have hrest_g : ∑ p ∈ S.erase p₀, (if w' p then g p else false) =
      ∑ p ∈ S.erase p₀, (if w p then g p else false) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [w', Finset.ne_of_mem_erase hp]
  rw [split f w', split g w', split f w, split g w, hrest_f, hrest_g]
  have hw'p : w' p₀ = !(w p₀) := by simp [w']
  rw [hw'p]
  generalize (∑ p ∈ S.erase p₀, if w p then f p else false) = rf
  generalize (∑ p ∈ S.erase p₀, if w p then g p else false) = rg
  revert hdiff
  cases w p₀ <;> cases f p₀ <;> cases g p₀ <;> cases rf <;> cases rg <;> decide

private theorem card_hashBit_eq_half {n : ℕ} {S : Finset ((Fin n ⊕ Fin n → Bool) × Bool)}
    {p₀ : (Fin n ⊕ Fin n → Bool) × Bool} (hp₀ : p₀ ∈ S)
    {f g : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool} (hdiff : f p₀ ≠ g p₀) :
    2 * Fintype.card { w : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool //
        hashBit S w f = hashBit S w g } =
      Fintype.card (((Fin n ⊕ Fin n → Bool) × Bool) → Bool) := by
  classical
  let P := { w : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool // hashBit S w f = hashBit S w g }
  let Q := { w : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool // hashBit S w f ≠ hashBit S w g }
  let swap : P ≃ Q :=
    { toFun := fun ⟨w, hw⟩ => ⟨Function.update w p₀ (!(w p₀)), by
        have h := hashBit_update_toggle hp₀ w hdiff
        have hdec : decide (hashBit S w f = hashBit S w g) = true := decide_eq_true hw
        rw [hdec, Bool.not_true] at h
        exact of_decide_eq_false h⟩
      invFun := fun ⟨w, hw⟩ => ⟨Function.update w p₀ (!(w p₀)), by
        have h := hashBit_update_toggle hp₀ w hdiff
        have hne : decide (hashBit S w f = hashBit S w g) = false := decide_eq_false hw
        rw [hne] at h
        exact of_decide_eq_true h⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (by ext p; by_cases hp : p = p₀ <;> simp [hp])
      right_inv := fun ⟨w, _⟩ => Subtype.ext (by ext p; by_cases hp : p = p₀ <;> simp [hp]) }
  have hsum : Fintype.card P + Fintype.card Q =
      Fintype.card (((Fin n ⊕ Fin n → Bool) × Bool) → Bool) := by
    dsimp only [P, Q]
    have hcomp : Fintype.card { w : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool //
          hashBit S w f ≠ hashBit S w g } =
        Fintype.card (((Fin n ⊕ Fin n → Bool) × Bool) → Bool) -
          Fintype.card { w : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool //
            hashBit S w f = hashBit S w g } :=
      Fintype.card_subtype_compl _
    have hle : Fintype.card { w : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool //
          hashBit S w f = hashBit S w g } ≤
        Fintype.card (((Fin n ⊕ Fin n → Bool) × Bool) → Bool) :=
      Fintype.card_subtype_le _
    omega
  rw [← Fintype.card_congr swap] at hsum
  change 2 * Fintype.card P = Fintype.card (((Fin n ⊕ Fin n → Bool) × Bool) → Bool)
  omega

private def aliceSendBits {X Y Z : Type*} : (j : ℕ) → (X → Fin j → Bool) →
    ((Fin j → Bool) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, cont => cont Fin.elim0
  | j + 1, bits, cont =>
    .alice (fun x => bits x 0)
      (aliceSendBits j (fun x i => bits x i.succ) (fun v => cont (Fin.cases false v)))
      (aliceSendBits j (fun x i => bits x i.succ) (fun v => cont (Fin.cases true v)))

private theorem run_aliceSendBits {X Y Z : Type*} :
    ∀ (j : ℕ) (bits : X → Fin j → Bool) (cont : (Fin j → Bool) → Protocol X Y Z)
      (x : X) (y : Y),
      (aliceSendBits j bits cont).run x y = (cont (bits x)).run x y
  | 0, bits, cont, x, y => by
    have h0 : bits x = Fin.elim0 := funext fun i => i.elim0
    simp [aliceSendBits, h0]
  | j + 1, bits, cont, x, y => by
    simp only [aliceSendBits, Protocol.run_alice]
    have hrec : ∀ b : Bool, (fun i => Fin.cases b (fun k => bits x k.succ) i) =
        fun i => if i = 0 then b else bits x i := fun b => by
      ext i; refine Fin.cases rfl (fun k => rfl) i
    cases hx : bits x 0
    · simp only [Bool.cond_false]
      rw [run_aliceSendBits j]
      congr 2
      ext i
      refine Fin.cases hx.symm (fun k => rfl) i
    · simp only [Bool.cond_true]
      rw [run_aliceSendBits j]
      congr 2
      ext i
      refine Fin.cases hx.symm (fun k => rfl) i

private theorem depth_aliceSendBits_le {X Y Z : Type*} :
    ∀ (j : ℕ) (bits : X → Fin j → Bool) (cont : (Fin j → Bool) → Protocol X Y Z)
      {d : ℕ}, (∀ v, (cont v).depth ≤ d) →
      (aliceSendBits j bits cont).depth ≤ j + d
  | 0, _, cont, _d, hd => by simpa [aliceSendBits] using hd Fin.elim0
  | j + 1, bits, cont, d, hd => by
    simp only [aliceSendBits, Protocol.depth_alice]
    have h0 := depth_aliceSendBits_le j (fun x i => bits x i.succ)
      (fun v => cont (Fin.cases false v)) (fun v => hd _)
    have h1 := depth_aliceSendBits_le j (fun x i => bits x i.succ)
      (fun v => cont (Fin.cases true v)) (fun v => hd _)
    omega

private def eqTestProto {n : ℕ} (S : Finset ((Fin n ⊕ Fin n → Bool) × Bool)) {r : ℕ}
    (w : Fin r → ((Fin n ⊕ Fin n → Bool) × Bool) → Bool)
    {R : Type*} (pAlt pSub : Protocol (BitString n) (BitString n) R) :
    Protocol (BitString n) (BitString n) R :=
  aliceSendBits r (fun x j => hashBit S (w j) (fun p => aliceBit p x)) fun msg =>
    .bob (fun y => decide (∀ j, msg j = hashBit S (w j) (fun p => bobBit p y))) pAlt pSub

private theorem run_eqTestProto {n : ℕ} (S : Finset ((Fin n ⊕ Fin n → Bool) × Bool)) {r : ℕ}
    (w : Fin r → ((Fin n ⊕ Fin n → Bool) × Bool) → Bool)
    {R : Type*} (pAlt pSub : Protocol (BitString n) (BitString n) R)
    (x y : BitString n) :
    (eqTestProto S w pAlt pSub).run x y =
      if ∀ j : Fin r, hashBit S (w j) (fun p => aliceBit p x) =
          hashBit S (w j) (fun p => bobBit p y)
      then pSub.run x y else pAlt.run x y := by
  simp only [eqTestProto, run_aliceSendBits, Protocol.run_bob]
  by_cases h : ∀ j : Fin r, hashBit S (w j) (fun p => aliceBit p x) =
      hashBit S (w j) (fun p => bobBit p y)
  · simp [h]
  · simp [h]

private theorem depth_eqTestProto_le {n : ℕ} (S : Finset ((Fin n ⊕ Fin n → Bool) × Bool)) {r : ℕ}
    (w : Fin r → ((Fin n ⊕ Fin n → Bool) × Bool) → Bool)
    {R : Type*} (pAlt pSub : Protocol (BitString n) (BitString n) R) :
    (eqTestProto S w pAlt pSub).depth ≤ r + (max pAlt.depth pSub.depth + 1) :=
  depth_aliceSendBits_le r _ _ fun _ => le_rfl

private noncomputable def balancedToPublicCoin {n : ℕ} {R : Type*} (r : ℕ) :
    BalancedPDT (Fin n ⊕ Fin n) R → PublicCoin (BitString n) (BitString n) R
  | .leaf out => PMF.pure (.output out)
  | .branch L sub alt =>
    (Cslib.Probability.PMF.uniformOfFintype
        (Fin r → ((Fin n ⊕ Fin n → Bool) × Bool) → Bool)).bind fun w =>
      (balancedToPublicCoin r sub).bind fun pSub =>
        (balancedToPublicCoin r alt).map fun pAlt =>
          eqTestProto L.toFinset w pAlt pSub

private theorem depth_balancedToPublicCoin_le {n : ℕ} {R : Type*} (r : ℕ) :
    ∀ (bt : BalancedPDT (Fin n ⊕ Fin n) R) (p : Protocol (BitString n) (BitString n) R),
      p ∈ (balancedToPublicCoin r bt).support → p.depth ≤ bt.depth * (r + 1)
  | .leaf out, p, hp => by
    rw [balancedToPublicCoin, PMF.mem_support_pure_iff] at hp
    simp [hp]
  | .branch L sub alt, p, hp => by
    simp only [balancedToPublicCoin, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨w, _, pSub, hpSub, pAlt, hpAlt, rfl⟩ := hp
    have hdSub := depth_balancedToPublicCoin_le r sub pSub hpSub
    have hdAlt := depth_balancedToPublicCoin_le r alt pAlt hpAlt
    have hmax : max pAlt.depth pSub.depth ≤ max sub.depth alt.depth * (r + 1) :=
      max_le (hdAlt.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
        (hdSub.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    have hstep := depth_eqTestProto_le L.toFinset w pAlt pSub
    simp only [BalancedPDT.depth, Nat.add_mul, Nat.one_mul]
    omega

private theorem prob_hashCollision_le {n : ℕ} {S : Finset ((Fin n ⊕ Fin n → Bool) × Bool)}
    {p₀ : (Fin n ⊕ Fin n → Bool) × Bool} (hp₀ : p₀ ∈ S) (r : ℕ)
    {f g : ((Fin n ⊕ Fin n → Bool) × Bool) → Bool} (hdiff : f p₀ ≠ g p₀) :
    ((Cslib.Probability.PMF.uniformOfFintype
        (Fin r → ((Fin n ⊕ Fin n → Bool) × Bool) → Bool)).toOuterMeasure
        { w | ∀ j : Fin r, hashBit S (w j) f = hashBit S (w j) g }).toReal =
      (1 / 2 : ℝ) ^ r := by
  classical
  let W := ((Fin n ⊕ Fin n → Bool) × Bool) → Bool
  let ev : Set (Fin r → W) := { w | ∀ j : Fin r, hashBit S (w j) f = hashBit S (w j) g }
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hconst : ∀ w : Fin r → W,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin r → W)) w).toReal =
        1 / (Fintype.card (Fin r → W) : ℝ) :=
    fun w => by simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  refine (Finset.sum_congr rfl fun w _ =>
    ite_congr rfl (fun _ => hconst w) (fun _ => rfl)).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  let GoodW := { w₁ : W // hashBit S w₁ f = hashBit S w₁ g }
  let eqv : { w : Fin r → W // w ∈ ev } ≃ (Fin r → GoodW) :=
    { toFun := fun ⟨w, hw⟩ j => ⟨w j, hw j⟩
      invFun := fun H => ⟨fun j => (H j).1, fun j => (H j).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hhalf := card_hashBit_eq_half hp₀ hdiff
  have hW_pos : (0 : ℝ) < Fintype.card W := by
    exact_mod_cast Fintype.card_pos (α := W)
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  have hdiv : (Fintype.card GoodW : ℝ) / (Fintype.card W : ℝ) = 1 / 2 := by
    have hreal : 2 * (Fintype.card GoodW : ℝ) = Fintype.card W := by exact_mod_cast hhalf
    field_simp [hW_pos.ne']
    linarith
  rw [hdiv]

private theorem errorProb_balancedToPublicCoin_le {n : ℕ} {R : Type*}
    {F : BitString n → BitString n → R → Prop} (r : ℕ) :
    ∀ (bt : BalancedPDT (Fin n ⊕ Fin n) R) (x y : BitString n),
      F x y (bt.eval (Sum.elim x y)) →
      (balancedToPublicCoin r bt).errorProb F x y ≤ (bt.depth : ℝ) * (1 / 2 : ℝ) ^ r
  | .leaf out, x, y, h => by
    classical
    simp only [balancedToPublicCoin, BalancedPDT.depth, Nat.cast_zero, zero_mul]
    have hout : F x y out := h
    simp [PublicCoin.errorProb_pure, hout]
  | .branch L sub alt, x, y, h => by
    classical
    let W := ((Fin n ⊕ Fin n → Bool) × Bool) → Bool
    let μW := Cslib.Probability.PMF.uniformOfFintype (Fin r → W)
    let failSet : Set (Protocol (BitString n) (BitString n) R) :=
      { p | ¬ F x y (p.run x y) }
    have hfail_eq : (balancedToPublicCoin r (.branch L sub alt)).errorProb F x y =
        ((balancedToPublicCoin r (.branch L sub alt)).toOuterMeasure failSet).toReal := rfl
    rw [hfail_eq, balancedToPublicCoin]
    by_cases hsat : ∀ p ∈ L, p.1 ⬝ᵥ Sum.elim x y = p.2
    · have hsub_eval : F x y (sub.eval (Sum.elim x y)) := by
        rw [BalancedPDT.eval] at h
        split_ifs at h
        exact h
      have ih := errorProb_balancedToPublicCoin_le r sub x y hsub_eval
      have hagree : ∀ (w : Fin r → W) (pSub pAlt : Protocol (BitString n) (BitString n) R),
          (eqTestProto L.toFinset w pAlt pSub).run x y = pSub.run x y := by
        intro w pSub pAlt
        rw [run_eqTestProto]
        refine ite_eq_left_iff.mpr fun hne => False.elim (hne fun j => ?_)
        simp only [hashBit]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpL : p ∈ L := List.mem_toFinset.mp hp
        have hbit := (dotProduct_sumElim_eq_iff p x y).mp (hsat p hpL)
        simp [hbit]
      have hle_sub : ∀ w : Fin r → W,
          ((balancedToPublicCoin r sub).bind fun pSub =>
            (balancedToPublicCoin r alt).map fun pAlt =>
              eqTestProto L.toFinset w pAlt pSub).toOuterMeasure failSet ≤
            (balancedToPublicCoin r sub).toOuterMeasure failSet := by
        intro w
        have hf := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
          (balancedToPublicCoin r sub)
          (fun pSub => (balancedToPublicCoin r alt).map fun pAlt =>
            eqTestProto L.toFinset w pAlt pSub)
          { pSub | F x y (pSub.run x y) } failSet 0 (fun pSub _ hpSub => by
            rw [PMF.toOuterMeasure_map_apply]
            have htrue : F x y (pSub.run x y) := hpSub
            have hemp : (fun pAlt => eqTestProto L.toFinset w pAlt pSub) ⁻¹' failSet = ∅ := by
              ext pAlt
              simp [failSet, hagree w pSub pAlt, htrue]
            simp [hemp])
        have hle0 : (balancedToPublicCoin r sub).toOuterMeasure { pSub | F x y (pSub.run x y) }ᶜ =
            (balancedToPublicCoin r sub).toOuterMeasure failSet := by
          rfl
        simpa [hle0] using hf
      have htot : (μW.bind fun w => (balancedToPublicCoin r sub).bind fun pSub =>
          (balancedToPublicCoin r alt).map fun pAlt =>
            eqTestProto L.toFinset w pAlt pSub).toOuterMeasure failSet ≤
          (balancedToPublicCoin r sub).toOuterMeasure failSet :=
        Cslib.Probability.PMF.toOuterMeasure_bind_le μW _ failSet hle_sub
      have hmono : ((μW.bind fun w => (balancedToPublicCoin r sub).bind fun pSub =>
          (balancedToPublicCoin r alt).map fun pAlt =>
            eqTestProto L.toFinset w pAlt pSub).toOuterMeasure failSet).toReal ≤
          ((balancedToPublicCoin r sub).toOuterMeasure failSet).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) htot
      have hstep : (sub.depth : ℝ) * (1 / 2 : ℝ) ^ r ≤
          ((BalancedPDT.branch L sub alt).depth : ℝ) * (1 / 2 : ℝ) ^ r := by
        have hd : sub.depth ≤ (BalancedPDT.branch L sub alt).depth := by
          simp [BalancedPDT.depth]
          omega
        gcongr
      exact hmono.trans ((show ((balancedToPublicCoin r sub).toOuterMeasure failSet).toReal ≤
        (sub.depth : ℝ) * (1 / 2 : ℝ) ^ r from ih).trans hstep)
    · have halt_eval : F x y (alt.eval (Sum.elim x y)) := by
        rw [BalancedPDT.eval] at h
        split_ifs at h
        exact h
      have ih := errorProb_balancedToPublicCoin_le r alt x y halt_eval
      push Not at hsat
      obtain ⟨p₀, hp₀L, hp₀_ne⟩ := hsat
      have hp₀S : p₀ ∈ L.toFinset := List.mem_toFinset.mpr hp₀L
      have hdiff : aliceBit p₀ x ≠ bobBit p₀ y := by
        intro heq
        exact hp₀_ne ((dotProduct_sumElim_eq_iff p₀ x y).mpr heq)
      let preW : Set (Fin r → W) :=
        { w | ¬ ∀ j : Fin r, hashBit L.toFinset (w j) (fun p => aliceBit p x) =
          hashBit L.toFinset (w j) (fun p => bobBit p y) }
      have hcompl_eq : preWᶜ =
          { w | ∀ j : Fin r, hashBit L.toFinset (w j) (fun p => aliceBit p x) =
            hashBit L.toFinset (w j) (fun p => bobBit p y) } := by
        ext w; simp [preW]
      have hcol_prob : (μW.toOuterMeasure preWᶜ).toReal = (1 / 2 : ℝ) ^ r := by
        rw [hcompl_eq]
        exact prob_hashCollision_le hp₀S r hdiff
      have hstep_w : ∀ w ∈ μW.support, w ∈ preW →
          (((balancedToPublicCoin r sub).bind fun pSub =>
              (balancedToPublicCoin r alt).map fun pAlt =>
                eqTestProto L.toFinset w pAlt pSub).toOuterMeasure failSet).toReal ≤
            (alt.depth : ℝ) * (1 / 2 : ℝ) ^ r := by
        intro w _ hw
        have hpt : ∀ pSub : Protocol (BitString n) (BitString n) R,
            ((balancedToPublicCoin r alt).map fun pAlt =>
              eqTestProto L.toFinset w pAlt pSub).toOuterMeasure failSet ≤
              (balancedToPublicCoin r alt).toOuterMeasure failSet := by
          intro pSub
          rw [PMF.toOuterMeasure_map_apply]
          have hpre : (fun pAlt => eqTestProto L.toFinset w pAlt pSub) ⁻¹' failSet = failSet := by
            ext pAlt
            have hw' : ¬ ∀ j : Fin r, hashBit L.toFinset (w j) (fun p => aliceBit p x) =
                hashBit L.toFinset (w j) (fun p => bobBit p y) := hw
            simp [failSet, run_eqTestProto, hw']
          rw [hpre]
        have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le
          (balancedToPublicCoin r sub) _ failSet hpt
        have hreal := ENNReal.toReal_mono
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hbind
        exact hreal.trans ih
      have hbd := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μW _ preW failSet
        (by positivity) hstep_w
      rw [hcol_prob] at hbd
      have hle_dp : (alt.depth + 1 : ℝ) * (1 / 2 : ℝ) ^ r ≤
          ((BalancedPDT.branch L sub alt).depth : ℝ) * (1 / 2 : ℝ) ^ r := by
        have hd_real : (alt.depth + 1 : ℝ) ≤ (BalancedPDT.branch L sub alt).depth := by
          exact_mod_cast (by simp [BalancedPDT.depth] :
            alt.depth + 1 ≤ (BalancedPDT.branch L sub alt).depth)
        gcongr
      calc
        ((μW.bind fun w => (balancedToPublicCoin r sub).bind fun pSub =>
            (balancedToPublicCoin r alt).map fun pAlt =>
              eqTestProto L.toFinset w pAlt pSub).toOuterMeasure failSet).toReal
            ≤ (1 / 2 : ℝ) ^ r + (alt.depth : ℝ) * (1 / 2 : ℝ) ^ r := hbd
        _ = (alt.depth + 1 : ℝ) * (1 / 2 : ℝ) ^ r := by ring
        _ ≤ ((BalancedPDT.branch L sub alt).depth : ℝ) * (1 / 2 : ℝ) ^ r := hle_dp

/-- **`Claim 24`**: for any total relation `F : BitString n → BitString n → R → Prop` with
`s := PDTsize(F)` on `Fin n ⊕ Fin n → Bool`, the `1/3`-error public-coin randomized communication
complexity satisfies `R_{1/3}^{cc}(F) ≤ 2 · ⌈log₂ s⌉ · (⌈log₂(6 · ⌈log₂ s⌉)⌉ + 1)`, which is
`O(log s · log log s)`. -/
theorem claim24_publicCoin_upper {n : ℕ} {R : Type*}
    {F : BitString n → BitString n → R → Prop} (hf : ∀ x y, ∃ r, F x y r) :
    let Fflat : (Fin n ⊕ Fin n → Bool) → R → Prop := fun z r =>
      F (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) r
    let s := pdtSize Fflat
    PublicCoin.ecomplexity (1 / 3 : ℝ) F Set.univ Set.univ ≤
      ((2 * Nat.clog 2 s) * (Nat.clog 2 (6 * Nat.clog 2 s) + 1) : ℕ) := by
  intro Fflat s
  have htot : ∀ z : Fin n ⊕ Fin n → Bool, ∃ r, Fflat z r := fun z =>
    hf (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j))
  obtain ⟨t, ht, hts⟩ := exists_pdt_size_eq htot
  let bt := BalancedPDT.buildBalancedAux t.leafCount t
  obtain ⟨hev, hpow⟩ := BalancedPDT.buildBalancedAux_spec t.leafCount t le_rfl
  by_cases hbt0 : bt.depth = 0
  · let r := 1
    let μ := balancedToPublicCoin r bt
    have hsol : μ.Solves (1 / 3 : ℝ) F Set.univ Set.univ := by
      intro x _ y _
      have hev_xy : F x y (bt.eval (Sum.elim x y)) := by
        have := ht (Sum.elim x y)
        rw [← hev (Sum.elim x y)] at this
        simpa [Fflat] using this
      have herr := errorProb_balancedToPublicCoin_le r bt x y hev_xy
      rw [hbt0, Nat.cast_zero, zero_mul] at herr
      linarith
    have hdep : μ.depth ≤ (0 : ℕ) := by
      refine PublicCoin.depth_le_iff.mpr fun p hp => ?_
      have := depth_balancedToPublicCoin_le r bt p hp
      rw [hbt0, zero_mul] at this
      exact_mod_cast this
    exact (PublicCoin.ecomplexity_le_depth hsol).trans (hdep.trans (by simp))
  · have hbt_pos : 0 < bt.depth := Nat.pos_of_ne_zero hbt0
    have hbt_le_2clog : bt.depth ≤ 2 * Nat.clog 2 s := by
      have hreal_pow : (3 / 2 : ℝ) ^ bt.depth ≤ (s : ℝ) := by
        have hnat : ((3 ^ bt.depth : ℕ) : ℝ) ≤ ((t.leafCount * 2 ^ bt.depth : ℕ) : ℝ) := by
          exact_mod_cast hpow
        rw [hts] at hnat
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ bt.depth := by positivity
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow] at hnat
        push_cast at hnat
        rw [div_pow, div_le_iff₀ h2pos]
        linarith
      have hlog_pow : (bt.depth : ℝ) * Real.logb 2 (3 / 2 : ℝ) ≤ Real.logb 2 s := by
        have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal_pow
        rwa [Real.logb_pow] at hle
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.logb 2 (3 / 2 : ℝ) := by
        have hrpow : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) := by
          have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (3 / 2 : ℝ) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
        have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hrpow
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hle
      have hs_pos : 1 ≤ s := one_le_pdtSize htot
      have hs_le_pow : (s : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 s := by
        exact_mod_cast Nat.le_pow_clog (by decide) s
      have hlog_le_clog : Real.logb 2 s ≤ Nat.clog 2 s := by
        have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num)
          (by exact_mod_cast hs_pos) hs_le_pow
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
      have hreal_bd : (bt.depth : ℝ) ≤ 2 * Nat.clog 2 s := by
        have h1 : (bt.depth : ℝ) * (1 / 2 : ℝ) ≤ (bt.depth : ℝ) * Real.logb 2 (3 / 2 : ℝ) := by
          gcongr
        linarith
      exact_mod_cast hreal_bd
    let r := Nat.clog 2 (6 * Nat.clog 2 s)
    let μ := balancedToPublicCoin r bt
    have hr_pow : 3 * bt.depth ≤ 2 ^ r := by
      have h6 : 6 * Nat.clog 2 s ≤ 2 ^ r := Nat.le_pow_clog (by decide) _
      omega
    have hsol : μ.Solves (1 / 3 : ℝ) F Set.univ Set.univ := by
      intro x _ y _
      have hev_xy : F x y (bt.eval (Sum.elim x y)) := by
        have := ht (Sum.elim x y)
        rw [← hev (Sum.elim x y)] at this
        simpa [Fflat] using this
      have herr := errorProb_balancedToPublicCoin_le r bt x y hev_xy
      have hr_real : (3 * bt.depth : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hr_pow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hfrac : (bt.depth : ℝ) * (1 / 2 : ℝ) ^ r ≤ 1 / 3 := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2pos]
        linarith
      exact herr.trans hfrac
    have hdep : μ.depth ≤ ((2 * Nat.clog 2 s) * (r + 1) : ℕ) := by
      refine PublicCoin.depth_le_iff.mpr fun p hp => ?_
      have hd := depth_balancedToPublicCoin_le r bt p hp
      have hmul : bt.depth * (r + 1) ≤ (2 * Nat.clog 2 s) * (r + 1) :=
        Nat.mul_le_mul_right _ hbt_le_2clog
      exact_mod_cast hd.trans hmul
    exact (PublicCoin.ecomplexity_le_depth hsol).trans hdep

end Papers.lipics_itcs_2023_33
