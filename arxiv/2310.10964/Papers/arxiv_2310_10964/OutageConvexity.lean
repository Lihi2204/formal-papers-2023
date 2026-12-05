module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Yaru Fu, Hong Wang,
   Guanghua Yang, Shaodan Ma, "Spectral-Efficiency and Energy-Efficiency of Variable-Length
   XP-HARQ", arXiv:2310.10964 (v1), https://arxiv.org/abs/2310.10964. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2310_10964.AsymptoticOutage
public import Papers.arxiv_2310_10964.RenewalThroughput

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate Outage Convexity, Punctured Outage Volume, and SE Optimization for VL-XP-HARQ

This module formalizes the 1D Fubini slice calculus and coordinate monotonicity/convexity of $f_K$
and $\tilde{p}_{\mathrm{out}, K}$ in each round allocation $b_r$, the punctured outage volume
$f_{K/r}$ with its Fubini slice identity, $(K - 1)$-round reductions, $K = 1, 2$ closed forms,
general-$K$ partial derivative identities (`Eqs. \eqref{out_convex5}`–`\eqref{out_convex7}`),
and the Dinkelbach transform and SCA subproblems for SE maximization from `arXiv:2310.10964v1`
under standard Lean axioms.

## Main Declarations

* `outageSliceLen`, `puncturedSliceInd`, `hasDerivAt_outageSliceLen`, `convexOn_outageVol_update`,
  `convexOn_asympOutageProb_update_bits`: Fubini slice calculus and coordinate convexity.
* `puncturedSnrOutageSet`, `puncturedOutageVol`, `puncturedOutageVol_update_last`,
  `puncturedOutageVol_update_of_lt`, `hasDerivAt_outageVol_update`, `deriv_outageVol_update_eq`,
  `deriv_puncturedOutageVol_update_nonneg`, `deriv_deriv_outageVol_update`,
  `deriv_deriv_outageVol_update_nonneg`: punctured outage volume and general-$K$ derivatives.
* `seDinkelbachObj`, `seDinkelbachParam`, `seCoordFeasibleSet`, `seScaRewardSurrogate`,
  `hasDerivAt_seScaRewardSurrogate`, `seScaSubproblemObj`, `concaveOn_seScaSubproblemObj`:
  Dinkelbach SE transform, Taylor tangency, and SCA concavity.

## Source Correspondence

* Section III-B (`\label{sec:max_se}`): Eqs. `\eqref{MAX_LTAT}`–`\eqref{LTAT_MAX_FUN3}`, Theorem 3.
* Appendix D (`\label{outage_convex_proof}`): Eqs. `\eqref{f_z}`–`\eqref{eqn:fKsubr}`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2310_10964

/-! ### One-Dimensional Fubini Slice Calculus and Coordinate Outage Convexity -/

@[local fun_prop] private theorem measurable_logb (b : ℝ) : Measurable (Real.logb b) := by
  change Measurable fun x ↦ Real.log x / Real.log b; fun_prop
/-- One-dimensional Fubini slice length $\max(0, 2^{(b_r + M)/N_r} - 1)$ along coordinate $x_r$. -/
def outageSliceLen (N_r M br : ℝ) : ℝ := max 0 ((2 : ℝ) ^ ((br + M) / N_r) - 1)
/-- Definitional expansion of `outageSliceLen`. -/
theorem outageSliceLen_def (N_r M br : ℝ) :
    outageSliceLen N_r M br = max 0 ((2 : ℝ) ^ ((br + M) / N_r) - 1) := by rfl
/-- Non-negativity of `outageSliceLen`. -/
theorem outageSliceLen_nonneg (N_r M br : ℝ) : 0 ≤ outageSliceLen N_r M br := le_max_left 0 _
private theorem outageSliceLen_eq_zero_of_nonpos {N_r M x : ℝ} (hNr : 0 < N_r) (hx : x + M ≤ 0) :
    outageSliceLen N_r M x = 0 := (outageSliceLen_def N_r M x).trans <| max_eq_left <|
  sub_nonpos.mpr <| (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg hx hNr.le)).trans_eq (Real.rpow_zero 2)
private theorem outageSliceLen_eq_of_nonneg {N_r M x : ℝ} (hNr : 0 < N_r) (hx : 0 ≤ x + M) :
    outageSliceLen N_r M x = (2 : ℝ) ^ ((x + M) / N_r) - 1 :=
  (outageSliceLen_def N_r M x).trans <| max_eq_right <|
    sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hx hNr.le))
/-- The one-dimensional Fubini slice length `outageSliceLen N_r M` is monotone when `0 < N_r`. -/
theorem monotone_outageSliceLen {N_r : ℝ} (hNr : 0 < N_r) (M : ℝ) :
    Monotone (outageSliceLen N_r M) := fun _ _ hxy ↦
  max_le_max_left 0 (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by linarith) hNr.le)) 1)
/-- The one-dimensional Fubini slice length `outageSliceLen N_r M` is convex on `ℝ`. -/
theorem convexOn_outageSliceLen (N_r M : ℝ) : ConvexOn ℝ Set.univ (outageSliceLen N_r M) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [outageSliceLen_def, smul_eq_mul]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _))) ?_
  let u₁ := Real.log 2 * ((x + M) / N_r); let u₂ := Real.log 2 * ((y + M) / N_r)
  have hexp := convexOn_exp.2 (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
  simp only [smul_eq_mul] at hexp
  have hcomb : a * u₁ + b * u₂ = Real.log 2 * ((a * x + b * y + M) / N_r) := by
    dsimp only [u₁, u₂]
    rw [show a * x + b * y + M = a * x + b * y + (a + b) * M by rw [hab, one_mul]]; ring
  have hrpow : (2 : ℝ) ^ ((a * x + b * y + M) / N_r) ≤
      a * (2 : ℝ) ^ ((x + M) / N_r) + b * (2 : ℝ) ^ ((y + M) / N_r) := by
    simpa only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← hcomb] using hexp
  exact (by linarith : (2 : ℝ) ^ ((a * x + b * y + M) / N_r) - 1 ≤
      a * ((2 : ℝ) ^ ((x + M) / N_r) - 1) + b * ((2 : ℝ) ^ ((y + M) / N_r) - 1)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb))
/-- Indicator $\mathbf{1}_{\{b_r + M > 0\}}$ of the punctured one-dimensional Fubini slice. -/
def puncturedSliceInd (M br : ℝ) : ℝ := if 0 < br + M then 1 else 0
/-- Definitional expansion of `puncturedSliceInd`. -/
theorem puncturedSliceInd_def (M br : ℝ) :
    puncturedSliceInd M br = if 0 < br + M then 1 else 0 := rfl
/-- First derivative of `outageSliceLen N_r M` away from `br + M = 0`. -/
theorem hasDerivAt_outageSliceLen {N_r M br : ℝ} (hNr : 0 < N_r) (hne : br + M ≠ 0) :
    HasDerivAt (outageSliceLen N_r M)
      ((Real.log 2 / N_r) * (puncturedSliceInd M br + outageSliceLen N_r M br)) br := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h_ev : outageSliceLen N_r M =ᶠ[𝓝 br] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt (continuous_id.add continuous_const) continuous_const).mem_nhds
        hlt] with x (hx : x + M < 0) using outageSliceLen_eq_zero_of_nonpos hNr hx.le
    rw [puncturedSliceInd_def, ite_eq_right (not_lt.mpr hlt.le), zero_add, h_ev.eq_of_nhds,
      mul_zero]; exact (hasDerivAt_const br (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have h_ev : outageSliceLen N_r M =ᶠ[𝓝 br] fun x ↦ (2 : ℝ) ^ ((x + M) / N_r) - 1 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds
        hgt] with x (hx : 0 < x + M) using outageSliceLen_eq_of_nonneg hNr hx.le
    have hlin : HasDerivAt (fun x : ℝ ↦ (x + M) / N_r) (1 / N_r) br := by
      simpa using ((hasDerivAt_id br).add_const M).div_const N_r
    rw [show (Real.log 2 / N_r) * (puncturedSliceInd M br + outageSliceLen N_r M br) =
      Real.log 2 * (1 / N_r) * (2 : ℝ) ^ ((br + M) / N_r) by
        rw [puncturedSliceInd_def, ite_eq_left hgt, h_ev.eq_of_nhds]; ring]
    exact ((hlin.const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1).congr_of_eventuallyEq h_ev
/-- Second derivative and non-negativity of `outageSliceLen N_r M` away from `br + M = 0`. -/
theorem hasDerivAt_deriv_outageSliceLen {N_r M br : ℝ} (hNr : 0 < N_r) (hne : br + M ≠ 0) :
    HasDerivAt (deriv (outageSliceLen N_r M))
      ((Real.log 2 / N_r) ^ 2 * (puncturedSliceInd M br + outageSliceLen N_r M br)) br ∧
    0 ≤ (Real.log 2 / N_r) ^ 2 * (puncturedSliceInd M br + outageSliceLen N_r M br) := by
  refine ⟨?_, mul_nonneg (sq_nonneg _) (add_nonneg
    (by rw [puncturedSliceInd_def]; split_ifs <;> norm_num) (outageSliceLen_nonneg N_r M br))⟩
  have hderiv_ev : deriv (outageSliceLen N_r M) =ᶠ[𝓝 br]
      fun x ↦ (Real.log 2 / N_r) * (puncturedSliceInd M x + outageSliceLen N_r M x) := by
    filter_upwards [(isOpen_ne_fun (continuous_id.add continuous_const) continuous_const).mem_nhds
      hne] with x hx using (hasDerivAt_outageSliceLen hNr hx).deriv
  have hind_ev : puncturedSliceInd M =ᶠ[𝓝 br] fun _ ↦ puncturedSliceInd M br := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [eventually_lt_nhds (by linarith : br < -M)] with x hx
      simp [puncturedSliceInd_def, not_lt.mpr (by linarith : x + M ≤ 0), not_lt.mpr hlt.le]
    · filter_upwards [eventually_gt_nhds (by linarith : -M < br)] with x hx
      simp [puncturedSliceInd_def, show 0 < x + M by linarith, hgt]
  have hsum := (((hasDerivAt_const br (puncturedSliceInd M br)).congr_of_eventuallyEq hind_ev).add
    (hasDerivAt_outageSliceLen hNr hne)).const_mul (Real.log 2 / N_r)
  rw [zero_add, ← mul_assoc, ← sq] at hsum; exact hsum.congr_of_eventuallyEq hderiv_ev
private abbrev insertCoord {k : ℕ} (i : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  i.insertNth (α := fun _ ↦ ℝ) t y
private theorem insertCoord_apply_of_ne {k : ℕ} (i l : Fin (k + 1)) (hl : l ≠ i)
    (t₁ t₂ : ℝ) (y : Fin k → ℝ) : insertCoord i t₁ y l = insertCoord i t₂ y l := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl; simp [insertCoord]
private theorem accumBits_update_eq_add {b : ℕ → ℝ} {r n : ℕ} (hrn : r < n) (br : ℝ) :
    accumBits (Function.update b r br) n = br + accumBits (Function.update b r 0) n := by
  have hr : r ∈ Finset.range n := Finset.mem_range.mpr hrn
  rw [accumBits_def, accumBits_def, ← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hr,
    Function.update_self, Function.update_self, zero_add]
  exact congrArg (br + ·) (Finset.sum_congr rfl fun l hl ↦ by
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
private theorem accumBits_update_eq_of_le {b : ℕ → ℝ} {r n : ℕ} (hnr : n ≤ r) (br : ℝ) :
    accumBits (Function.update b r br) n = accumBits b n := by
  rw [accumBits_def, accumBits_def]; exact Finset.sum_congr rfl fun l hl ↦
    Function.update_of_ne (Nat.ne_of_lt ((Finset.mem_range.mp hl).trans_le hnr)) _ _
private theorem prefixSum_insertCoord_of_lt {k : ℕ} (N : ℕ → ℝ) (i m : Fin (k + 1))
    (hmi : (m : ℕ) < (i : ℕ)) (t₁ t₂ : ℝ) (y : Fin k → ℝ) : (∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i t₁ y l) else 0) =
    ∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i t₂ y l) else 0 :=
  Finset.sum_congr rfl fun l _ ↦ by
    split_ifs with hlm <;> [exact congrArg _ (congrArg _ (congrArg _
      (insertCoord_apply_of_ne i l (Fin.ne_of_val_ne (Nat.ne_of_lt (hlm.trans_lt hmi))) t₁ t₂ y)));
      rfl]
private theorem prefixSum_insertCoord_of_le {k : ℕ} (N : ℕ → ℝ) (i m : Fin (k + 1))
    (him : (i : ℕ) ≤ (m : ℕ)) (t : ℝ) (y : Fin k → ℝ) : (∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i t y l) else 0) =
    N i * Real.logb 2 (1 + t) + ∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0 := by
  have hi : i ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ i
  rw [← Finset.add_sum_erase Finset.univ _ hi, ← Finset.add_sum_erase (a := i) Finset.univ
    (fun l : Fin (k + 1) ↦ if (l : ℕ) ≤ (m : ℕ) then
      N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0) hi]
  have h0 : insertCoord i 0 y i = 0 := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i 0 y
  have ht : insertCoord i t y i = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i t y
  simp only [ite_eq_left him, h0, ht, add_zero, Real.logb_one, mul_zero, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun l hl ↦
    by rw [insertCoord_apply_of_ne i l (Finset.ne_of_mem_erase hl) t 0 y])
/-- Residual mutual-information slack across rounds `m ≥ i` on the cross-section `y : Fin k → ℝ`. -/
def sliceSlack {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (y : Fin k → ℝ) : ℝ :=
  (Finset.univ.filter (fun m : Fin (k + 1) ↦ (i : ℕ) ≤ (m : ℕ))).inf'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
    (fun m ↦ accumBits (Function.update b i 0) ((m : ℕ) + 1) - ∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + i.insertNth (α := fun _ ↦ ℝ) 0 y l) else 0)
/-- Definitional expansion of `sliceSlack`. -/
theorem sliceSlack_def {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (y : Fin k → ℝ) :
    sliceSlack b N i y = (Finset.univ.filter (fun m : Fin (k + 1) ↦ (i : ℕ) ≤ (m : ℕ))).inf'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
      (fun m ↦ accumBits (Function.update b i 0) ((m : ℕ) + 1) - ∑ l : Fin (k + 1),
        if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + i.insertNth (α := fun _ ↦ ℝ) 0 y l)
        else 0) := by rfl
private theorem sliceSlack_le {k : ℕ} (b N : ℕ → ℝ) (i m : Fin (k + 1)) (him : (i : ℕ) ≤ (m : ℕ))
    (y : Fin k → ℝ) : sliceSlack b N i y ≤ accumBits (Function.update b i 0) ((m : ℕ) + 1) -
      ∑ l : Fin (k + 1), if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l)
        else 0 := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, him⟩)
/-- Cross-sectional positivity and pre-round-`i` outage condition on `y : Fin k → ℝ`. -/
def sliceBaseCond {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (y : Fin k → ℝ) : Prop :=
  (∀ l : Fin (k + 1), 0 < i.insertNth (α := fun _ ↦ ℝ) 1 y l) ∧ ∀ m : Fin (k + 1),
    (m : ℕ) < (i : ℕ) → (∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + i.insertNth (α := fun _ ↦ ℝ) 0 y l) else 0)
      < accumBits b ((m : ℕ) + 1)
/-- Definitional expansion of `sliceBaseCond`. -/
theorem sliceBaseCond_def {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (y : Fin k → ℝ) :
    sliceBaseCond b N i y ↔ (∀ l : Fin (k + 1), 0 < i.insertNth (α := fun _ ↦ ℝ) 1 y l) ∧
      ∀ m : Fin (k + 1), (m : ℕ) < (i : ℕ) → (∑ l : Fin (k + 1),
        if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + i.insertNth (α := fun _ ↦ ℝ) 0 y l)
        else 0) < accumBits b ((m : ℕ) + 1) := Iff.rfl
private theorem insertCoord_pos_iff {k : ℕ} (i : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ) :
    (∀ l : Fin (k + 1), 0 < insertCoord i t y l) ↔
      (∀ l : Fin (k + 1), 0 < insertCoord i 1 y l) ∧ 0 < t := by
  refine ⟨fun h ↦ ⟨fun l ↦ ?_, by simpa [insertCoord] using h i⟩, fun ⟨h1, ht⟩ l ↦ ?_⟩
  · by_cases hli : l = i <;> [subst hli; rw [insertCoord_apply_of_ne i l hli 1 t y]]
    exacts [by simp [insertCoord], h l]
  · by_cases hli : l = i <;> [subst hli; rw [insertCoord_apply_of_ne i l hli t 1 y]]
    exacts [by simpa [insertCoord] using ht, h1 l]
private theorem mem_snrOutageSet_insertCoord_iff {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1))
    (hNi : 0 < N i) (br t : ℝ) (y : Fin k → ℝ) :
    insertCoord i t y ∈ snrOutageSet (Function.update b i br) N (k + 1) ↔ sliceBaseCond b N i y ∧
      t ∈ Set.Ioo 0 ((2 : ℝ) ^ ((br + sliceSlack b N i y) / N i) - 1) := by
  rw [mem_snrOutageSet_iff, sliceBaseCond_def, Set.mem_Ioo, insertCoord_pos_iff]; constructor
  · rintro ⟨⟨hpos1, ht⟩, hsum⟩; refine ⟨⟨hpos1, fun m hmi ↦ ?_⟩, ht, ?_⟩
    · have hm := hsum m; rwa [prefixSum_insertCoord_of_lt N i m hmi t 0 y,
        accumBits_update_eq_of_le (Nat.succ_le_of_lt hmi) br] at hm
    · have h_ge : N i * Real.logb 2 (1 + t) - br < sliceSlack b N i y := by
        rw [sliceSlack_def]; refine (Finset.lt_inf'_iff _).mpr fun m hm ↦ ?_
        have him := (Finset.mem_filter.mp hm).2; have h_m := hsum m
        rw [prefixSum_insertCoord_of_le N i m him t y,
          accumBits_update_eq_add (by omega : (i : ℕ) < (m : ℕ) + 1) br] at h_m; linarith
      have h1t : 1 + t < (2 : ℝ) ^ ((br + sliceSlack b N i y) / N i) := by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by linarith : 0 < 1 + t)]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((lt_div_iff₀' hNi).mpr (by linarith))
      linarith
  · rintro ⟨⟨hpos1, hlt_i⟩, ht, ht_upper⟩; refine ⟨⟨hpos1, ht⟩, fun m ↦ ?_⟩
    rcases lt_or_ge (m : ℕ) (i : ℕ) with hmi | him
    · rw [prefixSum_insertCoord_of_lt N i m hmi t 0 y,
        accumBits_update_eq_of_le (Nat.succ_le_of_lt hmi) br]; exact hlt_i m hmi
    · rw [prefixSum_insertCoord_of_le N i m him t y,
        accumBits_update_eq_add (by omega : (i : ℕ) < (m : ℕ) + 1) br]
      have hlog : Real.logb 2 (1 + t) < (br + sliceSlack b N i y) / N i := by
        rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (x := (br + sliceSlack b N i y) / N i)]
        exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
      linarith [(lt_div_iff₀' hNi).mp hlog, sliceSlack_le b N i m him y]
private theorem volume_slice_snrOutageSet_eq {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1))
    (hNi : 0 < N i) (br : ℝ) (y : Fin k → ℝ) :
    volume {t : ℝ | insertCoord i t y ∈ snrOutageSet (Function.update b i br) N (k + 1)} =
      {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
        (fun z ↦ ENNReal.ofReal (outageSliceLen (N i) (sliceSlack b N i z) br)) y := by
  by_cases hbase : sliceBaseCond b N i y
  · rw [Set.indicator_of_mem hbase, show {t : ℝ |
        insertCoord i t y ∈ snrOutageSet (Function.update b i br) N (k + 1)} =
        Set.Ioo 0 ((2 : ℝ) ^ ((br + sliceSlack b N i y) / N i) - 1) by
      ext t; rw [Set.mem_ofPred_eq, mem_snrOutageSet_insertCoord_iff b N i hNi br t y]
      exact and_iff_right hbase, Real.volume_Ioo, sub_zero, outageSliceLen_def, ENNReal.ofReal_max,
      ENNReal.ofReal_zero, zero_max]
  · rw [Set.indicator_of_notMem hbase, show {t : ℝ |
        insertCoord i t y ∈ snrOutageSet (Function.update b i br) N (k + 1)} = ∅ by
      ext t; rw [Set.mem_ofPred_eq, mem_snrOutageSet_insertCoord_iff _ _ _ hNi]; simp [hbase],
      measure_empty]
private theorem volume_snrOutageSet_update_eq_lintegral (b N : ℕ → ℝ) {k : ℕ}
    (i : Fin (k + 1)) (hNi : 0 < N i) (br : ℝ) :
    volume (snrOutageSet (Function.update b i br) N (k + 1)) =
      ∫⁻ y : Fin k → ℝ, {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
        (fun z ↦ ENNReal.ofReal (outageSliceLen (N i) (sliceSlack b N i z) br)) y ∂volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
  rw [← hmp.measure_preimage (measurableSet_snrOutageSet _ N (k + 1)).nullMeasurableSet,
    Measure.volume_eq_prod,
    Measure.prod_apply_symm ((measurableSet_snrOutageSet _ N (k + 1)).preimage e.measurable)]
  exact lintegral_congr (volume_slice_snrOutageSet_eq b N i hNi br)
/-- Exact Fubini cross-section representation of `outageVol` along coordinate `i`. -/
theorem outageVol_update_eq_lintegral_outageSliceLen (b N : ℕ → ℝ) {k : ℕ}
    (i : Fin (k + 1)) (hNi : 0 < N i) (br : ℝ) :
    outageVol (Function.update b i br) N (k + 1) =
      (∫⁻ y : Fin k → ℝ, {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
        (fun z ↦ ENNReal.ofReal (outageSliceLen (N i) (sliceSlack b N i z) br)) y ∂volume).toReal
    := by rw [outageVol_def, volume_snrOutageSet_update_eq_lintegral b N i hNi br]
/-- Updating `b r` for a round index `r ≥ K` leaves `outageVol` after `K` rounds unchanged. -/
theorem outageVol_update_of_le (b N : ℕ → ℝ) {K r : ℕ} (hKr : K ≤ r) (br : ℝ) :
    outageVol (Function.update b r br) N K = outageVol b N K := by
  have hset : snrOutageSet (Function.update b r br) N K = snrOutageSet b N K := by
    ext x; simp only [mem_snrOutageSet_iff]; refine and_congr_right' (forall_congr' fun m ↦ ?_)
    rw [accumBits_update_eq_of_le (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le m.isLt hKr)) br]
  rw [outageVol_def, outageVol_def, hset]
/-- Updating `b r` for a round index `r ≥ K` leaves `asympOutageProb` after `K` rounds unchanged. -/
theorem asympOutageProb_update_of_le (b N P : ℕ → ℝ) (σ_sq : ℝ) {K r : ℕ} (hKr : K ≤ r) (br : ℝ) :
    asympOutageProb (Function.update b r br) N P σ_sq K = asympOutageProb b N P σ_sq K := by
  rw [asympOutageProb_def, asympOutageProb_def, outageVol_update_of_le b N hKr br]
private theorem update_nonneg_of_ne {b : ℕ → ℝ} {K r : ℕ} (hb : ∀ l < K, l ≠ r → 0 ≤ b l)
    {t : ℝ} (ht : 0 ≤ t) : ∀ l < K, 0 ≤ Function.update b r t l := fun l hl ↦ by
  by_cases hlr : l = r <;> [subst hlr; rw [Function.update_of_ne hlr]]
  exacts [by simpa using ht, hb l hl hlr]
/-- Coordinate monotonicity of `outageVol` with respect to `b r` on `[0, ∞)`. -/
theorem monotoneOn_outageVol_update {b N : ℕ → ℝ} (K r : ℕ)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) :
    MonotoneOn (fun br : ℝ ↦ outageVol (Function.update b r br) N K) (Set.Ici 0) := by
  intro br₁ _ br₂ hbr₂ hle; refine outageVol_mono_b (fun l _ ↦ ?_) hN (update_nonneg_of_ne hb hbr₂)
  by_cases hlr : l = r <;> [subst hlr; skip] <;> simp [*, Function.update_of_ne]
/-- Coordinate convexity of `outageVol` with respect to `b r` on `[0, ∞)`. -/
theorem convexOn_outageVol_update {b N : ℕ → ℝ} (K r : ℕ)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) :
    ConvexOn ℝ (Set.Ici 0) (fun br : ℝ ↦ outageVol (Function.update b r br) N K) := by
  rcases le_or_gt K r with hKr | hrK
  · rw [show (fun br : ℝ ↦ outageVol (Function.update b r br) N K) = fun _ ↦ outageVol b N K from
      funext (outageVol_update_of_le b N hKr)]; exact convexOn_const _ (convex_Ici 0)
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hrK).ne'
    let i : Fin (k + 1) := ⟨r, hrK⟩; have hNi : 0 < N i := hN r hrK
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
    let sl (br : ℝ) (y : Fin k → ℝ) : ℝ≥0∞ := {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
      (fun z ↦ ENNReal.ofReal (outageSliceLen (N i) (sliceSlack b N i z) br)) y
    have hmeas : ∀ br : ℝ, Measurable (sl br) := fun br ↦ by
      rw [show sl br = fun y ↦ volume
        ((Prod.mk · y) ⁻¹' (e ⁻¹' snrOutageSet (Function.update b i br) N (k + 1))) from
        funext fun y ↦ (volume_slice_snrOutageSet_eq b N i hNi br y).symm]
      exact measurable_measure_prodMk_right
        ((measurableSet_snrOutageSet _ N (k + 1)).preimage e.measurable)
    refine ⟨convex_Ici 0, fun br₁ hbr₁ br₂ hbr₂ a c ha hc hac ↦ ?_⟩; simp only [smul_eq_mul]
    have h_fin : ∀ {br : ℝ}, 0 ≤ br →
        volume (snrOutageSet (Function.update b i br) N (k + 1)) ≠ ⊤ := fun {br} hbr ↦
      (snrOutageSet_volume_lt_top hN (update_nonneg_of_ne hb hbr)).ne
    have hlintegral_le : volume (snrOutageSet (Function.update b i (a * br₁ + c * br₂)) N (k + 1)) ≤
        ENNReal.ofReal a * volume (snrOutageSet (Function.update b i br₁) N (k + 1)) +
          ENNReal.ofReal c * volume (snrOutageSet (Function.update b i br₂) N (k + 1)) := by
      rw [volume_snrOutageSet_update_eq_lintegral b N i hNi (a * br₁ + c * br₂),
        volume_snrOutageSet_update_eq_lintegral b N i hNi br₁,
        volume_snrOutageSet_update_eq_lintegral b N i hNi br₂,
        ← lintegral_const_mul _ (hmeas br₁), ← lintegral_const_mul (ENNReal.ofReal c) (hmeas br₂),
        ← lintegral_add_left ((hmeas br₁).const_mul _)]
      refine lintegral_mono fun y ↦ ?_; dsimp only [sl]
      by_cases hbase : sliceBaseCond b N i y
      · rw [Set.indicator_of_mem hbase, Set.indicator_of_mem hbase, Set.indicator_of_mem hbase,
          ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc,
          ← ENNReal.ofReal_add (mul_nonneg ha (outageSliceLen_nonneg _ _ _))
            (mul_nonneg hc (outageSliceLen_nonneg _ _ _))]
        exact ENNReal.ofReal_le_ofReal ((convexOn_outageSliceLen (N i) (sliceSlack b N i y)).2
          (Set.mem_univ br₁) (Set.mem_univ br₂) ha hc hac)
      · simp [hbase]
    have hfin₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := a)) (h_fin hbr₁)
    have hfin₂ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (h_fin hbr₂)
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) hlintegral_le
    rw [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hc] at htoReal
    rw [outageVol_def, outageVol_def, outageVol_def]; exact htoReal
/-- Coordinate monotonicity of `asympOutageProb` with respect to `b r` on `[0, ∞)`. -/
theorem monotoneOn_asympOutageProb_update_bits {b N P : ℕ → ℝ} {σ_sq : ℝ} (K r : ℕ)
    (hN : ∀ l < K, 0 < N l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq)
    (hb : ∀ l < K, l ≠ r → 0 ≤ b l) :
    MonotoneOn (fun br : ℝ ↦ asympOutageProb (Function.update b r br) N P σ_sq K) (Set.Ici 0) := by
  intro br₁ hbr₁ br₂ hbr₂ hle; dsimp only; rw [asympOutageProb_def, asympOutageProb_def]
  exact mul_le_mul_of_nonneg_left (monotoneOn_outageVol_update K r hN hb hbr₁ hbr₂ hle)
    (Finset.prod_nonneg fun l hl ↦ (div_pos hσ (hP l (Finset.mem_range.mp hl))).le)
/-- Coordinate convexity of `asympOutageProb` with respect to `b r` on `[0, ∞)`. -/
theorem convexOn_asympOutageProb_update_bits {b N P : ℕ → ℝ} {σ_sq : ℝ} (K r : ℕ)
    (hN : ∀ l < K, 0 < N l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq)
    (hb : ∀ l < K, l ≠ r → 0 ≤ b l) :
    ConvexOn ℝ (Set.Ici 0) (fun br : ℝ ↦ asympOutageProb (Function.update b r br) N P σ_sq K) := by
  rw [show (fun br : ℝ ↦ asympOutageProb (Function.update b r br) N P σ_sq K) = fun br : ℝ ↦
    (∏ l ∈ Finset.range K, (σ_sq / P l)) • outageVol (Function.update b r br) N K from
    funext fun _ ↦ by rw [asympOutageProb_def, smul_eq_mul]]
  exact (convexOn_outageVol_update K r hN hb).smul
    (Finset.prod_nonneg fun l hl ↦ (div_pos hσ (hP l (Finset.mem_range.mp hl))).le)

/-! ### Punctured Outage Volume $f_{K/r}$, Fubini Slice Identity, and $(K - 1)$-Round Reduction -/

/-- Punctured SNR outage domain in `Fin k → ℝ` defining $f_{K/r}(b_1, \dots, b_K)$ ($P_r = 0$). -/
def puncturedSnrOutageSet (b N : ℕ → ℝ) (k r : ℕ) : Set (Fin k → ℝ) :=
  {x | (∀ l : Fin k, 0 < x l) ∧ ∀ m : Fin k,
    (∑ l : Fin k, if (l : ℕ) ≤ (m : ℕ) ∧ (l : ℕ) ≠ r then N l * Real.logb 2 (1 + x l) else 0) <
      accumBits b ((m : ℕ) + 1)}
/-- Membership characterization of `puncturedSnrOutageSet`. -/
@[simp, grind =] theorem mem_puncturedSnrOutageSet_iff (b N : ℕ → ℝ) (k r : ℕ) (x : Fin k → ℝ) :
    x ∈ puncturedSnrOutageSet b N k r ↔ (∀ l : Fin k, 0 < x l) ∧ ∀ m : Fin k,
      (∑ l : Fin k, if (l : ℕ) ≤ (m : ℕ) ∧ (l : ℕ) ≠ r then N l * Real.logb 2 (1 + x l) else 0) <
        accumBits b ((m : ℕ) + 1) := Iff.rfl
private theorem measurableSet_puncturedSnrOutageSet (b N : ℕ → ℝ) (k r : ℕ) :
    MeasurableSet (puncturedSnrOutageSet b N k r) := by
  rw [show puncturedSnrOutageSet b N k r = (⋂ l : Fin k, {x : Fin k → ℝ | 0 < x l}) ∩
      (⋂ m : Fin k, {x : Fin k → ℝ | (∑ l : Fin k,
        if (l : ℕ) ≤ (m : ℕ) ∧ (l : ℕ) ≠ r then N l * Real.logb 2 (1 + x l) else 0) <
        accumBits b ((m : ℕ) + 1)}) by ext x; simp [puncturedSnrOutageSet]]
  exact (MeasurableSet.iInter fun l ↦ measurableSet_lt measurable_const (measurable_pi_apply l)
    ).inter (MeasurableSet.iInter fun m ↦ measurableSet_lt
      (Finset.measurable_sum Finset.univ fun l _ ↦ by split_ifs <;> fun_prop) measurable_const)
/-- Monotonicity of `puncturedSnrOutageSet` with respect to per-round bit allocations. -/
theorem puncturedSnrOutageSet_mono_b {b₁ b₂ : ℕ → ℝ} (N : ℕ → ℝ) {k r : ℕ}
    (hb : ∀ l < k, b₁ l ≤ b₂ l) : puncturedSnrOutageSet b₁ N k r ⊆ puncturedSnrOutageSet b₂ N k r :=
  fun _ hx ↦ ⟨hx.1, fun m ↦ (hx.2 m).trans_le (by
    rw [accumBits_def, accumBits_def]; exact Finset.sum_le_sum fun l hl ↦
      hb l ((Finset.mem_range.mp hl).trans_le (Nat.succ_le_of_lt m.isLt)))⟩
/-- Product measure on `Fin k → ℝ` with `expMeasure 1` on coordinate `r` and `volume` elsewhere. -/
def puncturedOutageMeasure (k r : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun l : Fin k ↦ if (l : ℕ) = r then expMeasure 1 else volume)
/-- Definitional expansion of `puncturedOutageMeasure`. -/
theorem puncturedOutageMeasure_def (k r : ℕ) : puncturedOutageMeasure k r =
    Measure.pi (fun l : Fin k ↦ if (l : ℕ) = r then expMeasure 1 else volume) := rfl
/-- Punctured outage volume functional $f_{K/r}(b_1, \dots, b_K)$. -/
def puncturedOutageVol (b N : ℕ → ℝ) (k r : ℕ) : ℝ :=
  (puncturedOutageMeasure k r (puncturedSnrOutageSet b N k r)).toReal
/-- Definitional expansion of `puncturedOutageVol`. -/
theorem puncturedOutageVol_def (b N : ℕ → ℝ) (k r : ℕ) : puncturedOutageVol b N k r =
    (puncturedOutageMeasure k r (puncturedSnrOutageSet b N k r)).toReal := rfl
/-- Non-negativity of `puncturedOutageVol`. -/
theorem puncturedOutageVol_nonneg (b N : ℕ → ℝ) (k r : ℕ) : 0 ≤ puncturedOutageVol b N k r :=
  ENNReal.toReal_nonneg
/-- Finiteness of `puncturedOutageMeasure` on `puncturedSnrOutageSet b N k r`. -/
theorem puncturedSnrOutageSet_measure_lt_top {b N : ℕ → ℝ} {k r : ℕ}
    (hN : ∀ l < k, 0 < N l) (hb : ∀ l < k, 0 ≤ b l) :
    puncturedOutageMeasure k r (puncturedSnrOutageSet b N k r) < ⊤ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ l : Fin k, SigmaFinite (if (l : ℕ) = r then expMeasure 1 else volume) :=
    fun l ↦ by split_ifs <;> infer_instance
  let B : Fin k → Set ℝ := fun l ↦
    if (l : ℕ) = r then Set.univ else Set.Ioo 0 ((2 : ℝ) ^ (accumBits b k / N l) - 1)
  have hsub : puncturedSnrOutageSet b N k r ⊆ Set.pi Set.univ B := fun x hx l _ ↦ by
    dsimp only [B]; split_ifs with hlr <;> [exact Set.mem_univ _; refine ⟨hx.1 l, ?_⟩]
    have hterm_le : N l * Real.logb 2 (1 + x l) ≤ ∑ i : Fin k,
        if (i : ℕ) ≤ (l : ℕ) ∧ (i : ℕ) ≠ r then N i * Real.logb 2 (1 + x i) else 0 := by
      simpa [hlr] using Finset.single_le_sum (f := fun i : Fin k ↦
          if (i : ℕ) ≤ (l : ℕ) ∧ (i : ℕ) ≠ r then N i * Real.logb 2 (1 + x i) else 0)
        (fun i _ ↦ by
          split_ifs <;> [exact mul_nonneg (hN i i.isLt).le
            (Real.logb_nonneg (by norm_num) (by linarith [hx.1 i])); exact le_rfl])
        (Finset.mem_univ l)
    have hlog_lt := (lt_div_iff₀' (hN l l.isLt)).mpr (hterm_le.trans_lt ((hx.2 l).trans_le
      (accumBits_le_accumBits (Nat.succ_le_of_lt l.isLt) hb)))
    have h1x : 1 + x l < (2 : ℝ) ^ (accumBits b k / N l) := by
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
        (show 0 < 1 + x l by linarith [hx.1 l])]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_lt
    linarith
  refine (measure_mono hsub).trans_lt ?_
  rw [puncturedOutageMeasure_def, Measure.pi_pi]; refine ENNReal.prod_lt_top fun l _ ↦ ?_
  dsimp only [B]; split_ifs <;> simp [Real.volume_Ioo]
/-- Coordinate monotonicity of `puncturedOutageVol` with respect to `b r` on `[0, ∞)`. -/
theorem monotoneOn_puncturedOutageVol_update {b N : ℕ → ℝ} (K r : ℕ)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) :
    MonotoneOn (fun br : ℝ ↦ puncturedOutageVol (Function.update b r br) N K r) (Set.Ici 0) := by
  intro br₁ _ br₂ hbr₂ hle; dsimp only; rw [puncturedOutageVol_def, puncturedOutageVol_def]
  refine ENNReal.toReal_mono (puncturedSnrOutageSet_measure_lt_top hN
    (update_nonneg_of_ne hb hbr₂)).ne (measure_mono (puncturedSnrOutageSet_mono_b N fun l _ ↦ ?_))
  by_cases hlr : l = r <;> [subst hlr; skip] <;> simp [*, Function.update_of_ne]
private theorem expMeasure_one_Ioi_zero : expMeasure 1 (Set.Ioi (0 : ℝ)) = 1 := by
  rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one 0, ite_eq_left le_rfl]; simp
private theorem puncturedPrefixSum_insertCoord_eq {k : ℕ} (N : ℕ → ℝ) (i m : Fin (k + 1))
    (t : ℝ) (y : Fin k → ℝ) :
    (∑ l : Fin (k + 1), if (l : ℕ) ≤ (m : ℕ) ∧ (l : ℕ) ≠ (i : ℕ) then
      N l * Real.logb 2 (1 + insertCoord i t y l) else 0) =
    ∑ l : Fin (k + 1), if (l : ℕ) ≤ (m : ℕ) then
      N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0 := Finset.sum_congr rfl fun l _ ↦ by
    by_cases hli : l = i <;> [subst hli; rw [insertCoord_apply_of_ne i l hli t 0 y]]
    exacts [by simp [insertCoord], by simp [Fin.val_ne_of_ne hli]]
private theorem mem_puncturedSnrOutageSet_insertCoord_iff {k : ℕ} (b N : ℕ → ℝ)
    (i : Fin (k + 1)) (br t : ℝ) (y : Fin k → ℝ) :
    insertCoord i t y ∈ puncturedSnrOutageSet (Function.update b i br) N (k + 1) i ↔
      sliceBaseCond b N i y ∧ 0 < br + sliceSlack b N i y ∧ t ∈ Set.Ioi (0 : ℝ) := by
  rw [mem_puncturedSnrOutageSet_iff, sliceBaseCond_def, Set.mem_Ioi, insertCoord_pos_iff]
  constructor
  · rintro ⟨⟨hpos1, ht⟩, hsum⟩; refine ⟨⟨hpos1, fun m hmi ↦ ?_⟩, ?_, ht⟩
    · have hm := hsum m; rwa [puncturedPrefixSum_insertCoord_eq N i m t y,
        accumBits_update_eq_of_le (Nat.succ_le_of_lt hmi) br] at hm
    · suffices h_ge : -br < sliceSlack b N i y by linarith
      rw [sliceSlack_def]; refine (Finset.lt_inf'_iff _).mpr fun m hm ↦ ?_
      have him := (Finset.mem_filter.mp hm).2; have h_m := hsum m
      rw [puncturedPrefixSum_insertCoord_eq N i m t y,
        accumBits_update_eq_add (by omega : (i : ℕ) < (m : ℕ) + 1) br] at h_m; linarith
  · rintro ⟨⟨hpos1, hlt_i⟩, hpos_sl, ht⟩; refine ⟨⟨hpos1, ht⟩, fun m ↦ ?_⟩
    rw [puncturedPrefixSum_insertCoord_eq N i m t y]
    rcases lt_or_ge (m : ℕ) (i : ℕ) with hmi | him
    · rw [accumBits_update_eq_of_le (Nat.succ_le_of_lt hmi) br]; exact hlt_i m hmi
    · rw [accumBits_update_eq_add (by omega : (i : ℕ) < (m : ℕ) + 1) br]
      linarith [sliceSlack_le b N i m him y, hpos_sl]
private theorem expMeasure_slice_puncturedSnrOutageSet_eq {k : ℕ} (b N : ℕ → ℝ)
    (i : Fin (k + 1)) (br : ℝ) (y : Fin k → ℝ) : expMeasure 1
      {t : ℝ | insertCoord i t y ∈ puncturedSnrOutageSet (Function.update b i br) N (k + 1) i} =
      {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
        (fun z ↦ ENNReal.ofReal (puncturedSliceInd (sliceSlack b N i z) br)) y := by
  by_cases hbase : sliceBaseCond b N i y
  · rw [Set.indicator_of_mem hbase, puncturedSliceInd_def]
    by_cases hsl : 0 < br + sliceSlack b N i y
    · rw [ite_eq_left hsl, show {t : ℝ | insertCoord i t y ∈
          puncturedSnrOutageSet (Function.update b i br) N (k + 1) i} = Set.Ioi 0 by
        ext t; rw [Set.mem_ofPred_eq, mem_puncturedSnrOutageSet_insertCoord_iff]; tauto,
        expMeasure_one_Ioi_zero, ENNReal.ofReal_one]
    · rw [ite_eq_right hsl, show {t : ℝ | insertCoord i t y ∈
          puncturedSnrOutageSet (Function.update b i br) N (k + 1) i} = ∅ by
        ext t; rw [Set.mem_ofPred_eq, mem_puncturedSnrOutageSet_insertCoord_iff]; simp [hbase, hsl],
        measure_empty, ENNReal.ofReal_zero]
  · rw [Set.indicator_of_notMem hbase, show {t : ℝ | insertCoord i t y ∈
        puncturedSnrOutageSet (Function.update b i br) N (k + 1) i} = ∅ by
      ext t; rw [Set.mem_ofPred_eq, mem_puncturedSnrOutageSet_insertCoord_iff]; simp [hbase],
      measure_empty]
private theorem puncturedOutageMeasure_update_eq_lintegral (b N : ℕ → ℝ) {k : ℕ}
    (i : Fin (k + 1)) (br : ℝ) :
    puncturedOutageMeasure (k + 1) i (puncturedSnrOutageSet (Function.update b i br) N (k + 1) i) =
      ∫⁻ y : Fin k → ℝ, {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
        (fun z ↦ ENNReal.ofReal (puncturedSliceInd (sliceSlack b N i z) br)) y ∂volume := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Fin (k + 1) → Measure ℝ := fun l ↦ if (l : ℕ) = (i : ℕ) then expMeasure 1 else volume
  have : ∀ l : Fin (k + 1), SigmaFinite (μ l) := fun l ↦ by dsimp [μ]; split_ifs <;> infer_instance
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
  have hμ_succ : (Measure.pi fun j : Fin k ↦ μ (i.succAbove j)) = volume := by
    rw [show (fun j : Fin k ↦ μ (i.succAbove j)) = fun _ ↦ (volume : Measure ℝ) from
      funext fun j ↦ by simp [μ, Fin.val_ne_of_ne (Fin.succAbove_ne i j)], ← volume_pi]
  have hmp : MeasurePreserving e ((expMeasure 1).prod volume) (puncturedOutageMeasure (k + 1) i) :=
    by have h := (measurePreserving_piFinSuccAbove μ i).symm
       rwa [show μ i = expMeasure 1 by simp [μ], hμ_succ, ← puncturedOutageMeasure_def] at h
  rw [← hmp.measure_preimage
    (measurableSet_puncturedSnrOutageSet _ N (k + 1) i).nullMeasurableSet, Measure.prod_apply_symm
      ((measurableSet_puncturedSnrOutageSet _ N (k + 1) i).preimage e.measurable)]
  exact lintegral_congr (expMeasure_slice_puncturedSnrOutageSet_eq b N i br)
/-- Exact Fubini cross-section representation of `puncturedOutageVol` along coordinate `i`. -/
theorem puncturedOutageVol_update_eq_lintegral_puncturedSliceInd (b N : ℕ → ℝ) {k : ℕ}
    (i : Fin (k + 1)) (br : ℝ) :
    puncturedOutageVol (Function.update b i br) N (k + 1) i =
      (∫⁻ y : Fin k → ℝ, {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
        (fun z ↦ ENNReal.ofReal (puncturedSliceInd (sliceSlack b N i z) br)) y ∂volume).toReal
    := by rw [puncturedOutageVol_def, puncturedOutageMeasure_update_eq_lintegral]
/-- Single-round punctured outage volume: for `0 < b 0`, `puncturedOutageVol b N 1 0 = 1`. -/
theorem puncturedOutageVol_one {b N : ℕ → ℝ} (hb0 : 0 < b 0) : puncturedOutageVol b N 1 0 = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ l : Fin 1, SigmaFinite (if (l : ℕ) = 0 then expMeasure 1 else volume) :=
    fun l ↦ by split_ifs <;> infer_instance
  have hset : puncturedSnrOutageSet b N 1 0 = Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioi 0) := by
    ext x; simp [mem_puncturedSnrOutageSet_iff, Fin.forall_fin_one, accumBits_one, hb0]
  rw [puncturedOutageVol_def, puncturedOutageMeasure_def, hset, Measure.pi_pi]; simp
private theorem val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j : ℕ) = if (j : ℕ) < (p : ℕ) then (j : ℕ) else (j : ℕ) + 1 := by
  by_cases h : j.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p j h, ite_eq_left (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc p j (not_lt.mp h),
      ite_eq_right (by simpa [Fin.lt_def] using h)]; rfl
private theorem puncturedOutageVol_eq_outageVol_of_iff {k : ℕ} (b N b_red N' : ℕ → ℝ)
    (i : Fin (k + 1)) (br : ℝ) (hiff : ∀ y : Fin k → ℝ,
      (sliceBaseCond b N i y ∧ 0 < br + sliceSlack b N i y) ↔ y ∈ snrOutageSet b_red N' k) :
    puncturedOutageVol (Function.update b i br) N (k + 1) i = outageVol b_red N' k := by
  rw [puncturedOutageVol_update_eq_lintegral_puncturedSliceInd b N i br, outageVol_def,
    ← lintegral_indicator_one (measurableSet_snrOutageSet b_red N' k)]
  congr 1; refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ snrOutageSet b_red N' k
  · obtain ⟨hbase, hsl⟩ := (hiff y).mpr hy
    have hmem : y ∈ {z : Fin k → ℝ | sliceBaseCond b N i z} := hbase
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy, puncturedSliceInd_def,
      ite_eq_left hsl, ENNReal.ofReal_one, Pi.one_apply]
  · rw [Set.indicator_of_notMem hy]; by_cases hmem : y ∈ {z : Fin k → ℝ | sliceBaseCond b N i z}
    · rw [Set.indicator_of_mem hmem, puncturedSliceInd_def,
        ite_eq_right (fun h ↦ hy ((hiff y).mp ⟨hmem, h⟩)), ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hmem]
/-- Terminal-round reduction of `puncturedOutageVol` (`r = k` on `k + 1` rounds, `0 < br`). -/
theorem puncturedOutageVol_update_last (b N : ℕ → ℝ) (k : ℕ) {br : ℝ} (hbr : 0 < br) :
    puncturedOutageVol (Function.update b k br) N (k + 1) k = outageVol b N k := by
  let i : Fin (k + 1) := Fin.last k
  have hsum_eq : ∀ (m : Fin (k + 1)) (y : Fin k → ℝ), (∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0) =
      ∑ j : Fin k, if (j : ℕ) ≤ (m : ℕ) then N j * Real.logb 2 (1 + y j) else 0 := fun m y ↦ by
    rw [Fin.sum_univ_castSucc]; simp [i, insertCoord]
  refine puncturedOutageVol_eq_outageVol_of_iff b N b N i br fun y ↦ ?_
  rw [sliceBaseCond_def, mem_snrOutageSet_iff]; constructor
  · rintro ⟨⟨hpos, hpre⟩, _⟩
    refine ⟨fun j ↦ by simpa [i, Fin.succAbove_last] using hpos ((Fin.last k).succAbove j),
      fun m₀ ↦ ?_⟩
    have hm := hpre m₀.castSucc m₀.isLt; rwa [hsum_eq m₀.castSucc y, Fin.val_castSucc] at hm
  · rintro ⟨hpos, hsum⟩
    refine ⟨⟨fun l ↦ ?_, fun m hm ↦ by rw [hsum_eq m y]; exact hsum ⟨m, hm⟩⟩, ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last l with ⟨j, rfl⟩ | rfl <;>
        [simpa [i, Fin.succAbove_last] using hpos j; simp [i]]
    · suffices h_lt : -br < sliceSlack b N i y by linarith
      rw [sliceSlack_def]; refine (Finset.lt_inf'_iff _).mpr fun m hmF ↦ ?_
      have hmk : (m : ℕ) = k := by have := (Finset.mem_filter.mp hmF).2; dsimp [i] at this; omega
      have hacc : accumBits (Function.update b k 0) ((m : ℕ) + 1) = accumBits b k := by
        rw [hmk, accumBits_succ, accumBits_update_eq_of_le le_rfl 0, Function.update_self, add_zero]
      rw [show (i : ℕ) = k from rfl, hacc, hsum_eq m y]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · simp [hbr]
      have hm' := hsum ⟨k - 1, by omega⟩; dsimp at hm'; rw [Nat.sub_add_cancel hk_pos] at hm'
      have hsum_k : (∑ j : Fin k, if (j : ℕ) ≤ (m : ℕ) then N j * Real.logb 2 (1 + y j) else 0) =
          ∑ j : Fin k, if (j : ℕ) ≤ k - 1 then N j * Real.logb 2 (1 + y j) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp [show (j : ℕ) ≤ (m : ℕ) by omega, show (j : ℕ) ≤ k - 1 by omega]
      rw [hsum_k]; linarith
private abbrev punctRedBits (b : ℕ → ℝ) (r : ℕ) (u : ℝ) : ℕ → ℝ :=
  Function.update (fun j ↦ if j < r then b j else if j = r then 0 else b (j + 1)) r u
private theorem accumBits_punctRedBits_of_le (b : ℕ → ℝ) {r n : ℕ} (hnr : n ≤ r) (u : ℝ) :
    accumBits (punctRedBits b r u) n = accumBits b n := by
  rw [accumBits_def, accumBits_def]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlr : l < r := (Finset.mem_range.mp hl).trans_le hnr
  rw [punctRedBits, Function.update_of_ne hlr.ne, ite_eq_left hlr]
private theorem accumBits_punctRedBits_add (b : ℕ → ℝ) (r : ℕ) (t : ℝ) :
    ∀ d : ℕ, accumBits (punctRedBits b r (t + b (r + 1))) (r + d + 1) =
      t + accumBits (Function.update b r 0) (r + d + 2)
  | 0 => by
      rw [Nat.add_zero, accumBits_succ, accumBits_punctRedBits_of_le b le_rfl, punctRedBits,
        Function.update_self, show r + 0 + 2 = (r + 1) + 1 by omega, accumBits_succ, accumBits_succ,
        accumBits_update_eq_of_le le_rfl 0, Function.update_self,
        Function.update_of_ne (by omega : r + 1 ≠ r)]; ring
  | d + 1 => by
      have hih := accumBits_punctRedBits_add b r t d
      rw [show r + (d + 1) + 1 = (r + d + 1) + 1 by omega,
        show r + (d + 1) + 2 = (r + d + 2) + 1 by omega,
        accumBits_succ (k := r + d + 1), accumBits_succ (k := r + d + 2), hih,
        punctRedBits, Function.update_of_ne (by omega : r + d + 1 ≠ r),
        ite_eq_right (by omega : ¬ (r + d + 1 < r)), ite_eq_right (by omega : ¬ (r + d + 1 = r)),
        Function.update_of_ne (by omega : r + d + 2 ≠ r)]; ring
/-- Non-terminal $(K - 1)$-round reduction of `puncturedOutageVol` (`r + 1 < K`, `0 < br`). -/
theorem puncturedOutageVol_update_of_lt (b N : ℕ → ℝ) {K r : ℕ} (hr : r + 1 < K)
    {br : ℝ} (hbr : 0 < br) :
    puncturedOutageVol (Function.update b r br) N K r =
      outageVol (Function.update (fun j ↦ if j < r then b j else if j = r then 0 else b (j + 1))
        r (br + b (r + 1))) (fun j ↦ if j < r then N j else N (j + 1)) (K - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let i : Fin (k + 1) := ⟨r, by omega⟩; let N' : ℕ → ℝ := fun j ↦ if j < r then N j else N (j + 1)
  let b_red : ℕ → ℝ := punctRedBits b r (br + b (r + 1))
  have hsum_eq (m : Fin (k + 1)) (y : Fin k → ℝ) : (∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0) =
      ∑ j : Fin k, if (i.succAbove j : ℕ) ≤ (m : ℕ) then N' j * Real.logb 2 (1 + y j) else 0 := by
    rw [Fin.sum_univ_succAbove _ i,
      show insertCoord i 0 y i = 0 from Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i 0 y,
      add_zero, Real.logb_one, mul_zero, ite_self, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show insertCoord i 0 y (i.succAbove j) = y j from
        Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i 0 y j,
      show N (i.succAbove j) = N' j by dsimp [N']; rw [val_succAbove_eq i j]; split_ifs <;> rfl]
  have hsum_lt : ∀ {m : ℕ} (hmr : m < r) (y : Fin k → ℝ),
      (∑ j : Fin k, if (i.succAbove j : ℕ) ≤ m then N' j * Real.logb 2 (1 + y j) else 0) =
      ∑ j : Fin k, if (j : ℕ) ≤ m then N' j * Real.logb 2 (1 + y j) else 0 := fun hmr y ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [val_succAbove_eq i j]; by_cases hjr : (j : ℕ) < r <;> [rw [ite_eq_left hjr];
        rw [ite_eq_right hjr, ite_eq_right (by omega), ite_eq_right (by omega)]]
  have hsum_ge : ∀ {m : ℕ} (hrm : r ≤ m) (hm1 : 1 ≤ m) (y : Fin k → ℝ),
      (∑ j : Fin k, if (i.succAbove j : ℕ) ≤ m then N' j * Real.logb 2 (1 + y j) else 0) =
      ∑ j : Fin k, if (j : ℕ) ≤ m - 1 then N' j * Real.logb 2 (1 + y j) else 0 :=
    fun {m} hrm hm1 y ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [val_succAbove_eq i j]; by_cases hjr : (j : ℕ) < r
      · rw [ite_eq_left hjr, ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right hjr]; by_cases hjm : (j : ℕ) + 1 ≤ m <;>
          [rw [ite_eq_left hjm, ite_eq_left (by omega)];
           rw [ite_eq_right hjm, ite_eq_right (by omega)]]
  rw [Nat.add_sub_cancel]
  refine puncturedOutageVol_eq_outageVol_of_iff b N b_red N' i br fun y ↦ ?_
  rw [sliceBaseCond_def, mem_snrOutageSet_iff]; constructor
  · rintro ⟨⟨hpos, hpre⟩, hsl⟩
    refine ⟨fun j ↦ by simpa using hpos (i.succAbove j), fun q ↦ ?_⟩
    rcases lt_or_ge (q : ℕ) r with hqr | hrq
    · have hm := hpre ⟨q, by omega⟩ hqr
      rwa [hsum_eq ⟨q, by omega⟩ y, hsum_lt hqr y,
        ← accumBits_punctRedBits_of_le b (Nat.succ_le_of_lt hqr) (br + b (r + 1))] at hm
    · let m : Fin (k + 1) := ⟨(q : ℕ) + 1, by omega⟩
      have hm_le := sliceSlack_le b N i m (by dsimp [i, m]; omega) y
      rw [hsum_eq m y, show (m : ℕ) = (q : ℕ) + 1 from rfl,
        hsum_ge (m := (q : ℕ) + 1) (by omega) (by omega) y, Nat.add_sub_cancel] at hm_le
      have hacc := accumBits_punctRedBits_add b r br ((q : ℕ) - r)
      rw [show r + ((q : ℕ) - r) + 1 = (q : ℕ) + 1 by omega,
        show r + ((q : ℕ) - r) + 2 = (q : ℕ) + 2 by omega] at hacc
      dsimp [b_red]; rw [hacc]; dsimp [i] at hm_le; linarith
  · rintro ⟨hpos, hsum⟩; refine ⟨⟨fun l ↦ ?_, fun m hmr ↦ ?_⟩, ?_⟩
    · rcases eq_or_ne l i with rfl | hli; · simp
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hli; simpa using hpos j
    · rw [hsum_eq m y, hsum_lt hmr y,
        ← accumBits_punctRedBits_of_le b (Nat.succ_le_of_lt hmr) (br + b (r + 1))]
      exact hsum ⟨m, by omega⟩
    · suffices h_lt : -br < sliceSlack b N i y by linarith
      rw [sliceSlack_def]; refine (Finset.lt_inf'_iff _).mpr fun m hmF ↦ ?_
      have hrm : r ≤ (m : ℕ) := (Finset.mem_filter.mp hmF).2; rw [hsum_eq m y]
      rcases eq_or_lt_of_le hrm with hmr_eq | hrm_lt
      · rw [← hmr_eq, show (i : ℕ) = r from rfl, accumBits_succ,
          accumBits_update_eq_of_le le_rfl 0, Function.update_self, add_zero]
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · rw [Finset.sum_eq_zero fun j _ ↦ by rw [val_succAbove_eq i j]; simp [i, hr0],
            hr0, accumBits_zero]; linarith
        · have hq := hsum ⟨r - 1, by omega⟩; dsimp at hq
          rw [accumBits_punctRedBits_of_le b (by omega : (r - 1) + 1 ≤ r) (br + b (r + 1)),
            show r - 1 + 1 = r by omega] at hq
          rw [hsum_ge le_rfl hr_pos y]; linarith
      · let q : Fin k := ⟨(m : ℕ) - 1, by omega⟩; have hq := hsum q
        have hacc := accumBits_punctRedBits_add b r br ((q : ℕ) - r)
        rw [show r + ((q : ℕ) - r) + 1 = (q : ℕ) + 1 by dsimp [q]; omega,
          show r + ((q : ℕ) - r) + 2 = (q : ℕ) + 1 + 1 by dsimp [q]; omega] at hacc
        rw [hsum_ge hrm (by omega) y, show (m : ℕ) - 1 = (q : ℕ) from rfl,
          show (m : ℕ) = (q : ℕ) + 1 by dsimp [q]; omega,
          show (i : ℕ) = r from rfl]; dsimp [b_red] at hq; linarith
/-- Two-round punctured outage volume at `r = 0` (`0 < b 0`, `0 ≤ b 1`, `0 < N 1`). -/
theorem puncturedOutageVol_two_zero {b N : ℕ → ℝ} (hb0 : 0 < b 0) (hb1 : 0 ≤ b 1) (hN1 : 0 < N 1) :
    puncturedOutageVol b N 2 0 = (2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1 := by
  have h := puncturedOutageVol_update_of_lt b N (by decide : 0 + 1 < 2) hb0
  rw [Function.update_eq_self] at h
  rw [h, outageVol_one (by simpa using hN1) (by simpa using add_nonneg hb0.le hb1)]; simp
/-- Two-round punctured outage volume at `r = 1` (`0 ≤ b 0`, `0 < b 1`, `0 < N 0`). -/
theorem puncturedOutageVol_two_one {b N : ℕ → ℝ} (hb0 : 0 ≤ b 0) (hb1 : 0 < b 1) (hN0 : 0 < N 0) :
    puncturedOutageVol b N 2 1 = (2 : ℝ) ^ (b 0 / N 0) - 1 := by
  have h := puncturedOutageVol_update_last b N 1 hb1
  rwa [Function.update_eq_self, outageVol_one hN0 hb0] at h

/-! ### General-$K$ First- and Second-Order Partial Derivatives (Appendix D) -/

private theorem lipschitzOnWith_outageSliceLen_Iic {N_r : ℝ} (hNr : 0 < N_r) (M B : ℝ) :
    LipschitzOnWith
      (Real.nnabs ((Real.log 2 / N_r) * (puncturedSliceInd M B + outageSliceLen N_r M B)))
      (outageSliceLen N_r M) (Set.Iic B) := by
  let C := (Real.log 2 / N_r) * (puncturedSliceInd M B + outageSliceLen N_r M B)
  have hlog : 0 ≤ Real.log 2 / N_r := div_nonneg (Real.log_nonneg (by norm_num)) hNr.le
  have hC : 0 ≤ C := mul_nonneg hlog (add_nonneg
    (by rw [puncturedSliceInd_def]; split_ifs <;> norm_num) (outageSliceLen_nonneg N_r M B))
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  rw [Real.coe_nnabs, abs_of_nonneg hC, dist_comm, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (monotone_outageSliceLen hNr M hxy)),
    dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
  rcases le_or_gt (y + M) 0 with hy0 | hy_pos
  · rw [outageSliceLen_eq_zero_of_nonpos hNr hy0,
      outageSliceLen_eq_zero_of_nonpos hNr (by linarith), sub_zero]
    exact mul_nonneg hC (sub_nonneg.mpr hxy)
  · have hBM : 0 < B + M := by linarith [Set.mem_Iic.mp hy]
    have hC_eq : C = (Real.log 2 / N_r) * (2 : ℝ) ^ ((B + M) / N_r) := by
      dsimp [C]
      rw [puncturedSliceInd_def, ite_eq_left hBM, outageSliceLen_eq_of_nonneg hNr hBM.le]; ring
    let a := max x (-M); have hay : a ≤ y := max_le hxy (by linarith)
    have hx_eq : outageSliceLen N_r M x = outageSliceLen N_r M a := by
      rcases le_or_gt x (-M) with hxM | hxM
      · rw [show a = -M from max_eq_right hxM, outageSliceLen_eq_zero_of_nonpos hNr (by linarith),
          outageSliceLen_eq_zero_of_nonpos hNr (by linarith)]
      · rw [show a = x from max_eq_left hxM.le]
    let g (t : ℝ) : ℝ := (2 : ℝ) ^ ((t + M) / N_r) - 1
    let g' (t : ℝ) : ℝ := (Real.log 2 / N_r) * (2 : ℝ) ^ ((t + M) / N_r)
    have hg_deriv : ∀ t ∈ Set.Iic B, HasDerivWithinAt g (g' t) (Set.Iic B) t := fun t _ ↦
      (((((hasDerivAt_id t).add_const M).div_const N_r).const_rpow (by norm_num : (0 : ℝ) < 2)
        ).sub_const 1 |>.congr_deriv (by dsimp [g']; ring)).hasDerivWithinAt
    have hg_bound : ∀ t ∈ Set.Iic B, ‖g' t‖ ≤ C := fun t (htB : t ≤ B) ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hlog (Real.rpow_nonneg (by norm_num) _)), hC_eq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (by linarith) hNr.le)) hlog
    have hmvt := (convex_Iic B).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (hay.trans hy) hy
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr hay)] at hmvt
    rw [hx_eq, outageSliceLen_eq_of_nonneg (x := y) hNr hy_pos.le,
      outageSliceLen_eq_of_nonneg (x := a) hNr (by have := le_max_right x (-M); linarith)]
    exact (le_abs_self _).trans (hmvt.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left x (-M)) y) hC))
private theorem measurable_insertCoord {k : ℕ} (i : Fin (k + 1)) (c : ℝ) (l : Fin (k + 1)) :
    Measurable (fun y : Fin k → ℝ ↦ insertCoord i c y l) := by
  rcases eq_or_ne l i with rfl | hli; · simp [insertCoord]
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hli; simpa [insertCoord] using measurable_pi_apply j
private theorem measurable_slicePrefixSum {k : ℕ} (N : ℕ → ℝ) (i m : Fin (k + 1)) :
    Measurable (fun y : Fin k → ℝ ↦ ∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0) :=
  Finset.measurable_sum Finset.univ fun l _ ↦ by
    split_ifs; exacts [measurable_const.mul ((measurable_logb 2).comp
      (measurable_const.add (measurable_insertCoord i 0 l))), measurable_const]
private theorem measurable_finset_inf' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ m ∈ s, Measurable (f m)) :
    Measurable (fun y ↦ s.inf' hs (fun m ↦ f m y)) := by classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton m => simpa using hf m (Finset.mem_singleton_self m)
  | cons m t _ ht ih => simp only [Finset.inf'_cons ht]; exact (hf m
      (Finset.mem_cons_self m t)).inf (ih fun q hq ↦ hf q (Finset.mem_cons_of_mem hq))
private theorem measurable_sliceSlack {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) :
    Measurable (sliceSlack b N i) := by
  rw [funext (sliceSlack_def b N i)]; exact measurable_finset_inf' _ _ fun m _ ↦
    measurable_const.sub (measurable_slicePrefixSum N i m)
private theorem measurableSet_sliceBaseCond {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) :
    MeasurableSet {y : Fin k → ℝ | sliceBaseCond b N i y} := by
  rw [show {y : Fin k → ℝ | sliceBaseCond b N i y} =
    (⋂ l : Fin (k + 1), {y : Fin k → ℝ | 0 < insertCoord i 1 y l}) ∩
    (⋂ (m : Fin (k + 1)) (_ : (m : ℕ) < (i : ℕ)), {y : Fin k → ℝ | (∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0) <
        accumBits b ((m : ℕ) + 1)}) by ext y; simp [sliceBaseCond_def]]
  exact (MeasurableSet.iInter fun l ↦
    measurableSet_lt measurable_const (measurable_insertCoord i 1 l)).inter
    (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_slicePrefixSum N i m) measurable_const)
private def sliceLevelSet {k : ℕ} (b N : ℕ → ℝ) (i m : Fin (k + 1)) (br : ℝ) : Set (Fin k → ℝ) :=
  {y | (∀ j : Fin k, 0 < y j) ∧ accumBits (Function.update b i 0) ((m : ℕ) + 1) -
    (∑ l : Fin (k + 1), if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l)
      else 0) = -br}
private theorem volume_sliceLevelSet_eq_zero {k : ℕ} (b N : ℕ → ℝ) (i m : Fin (k + 1))
    (him : (i : ℕ) ≤ (m : ℕ)) (hN : ∀ l < k + 1, 0 < N l) {br : ℝ} (hbr : 0 < br) :
    volume (sliceLevelSet b N i m br) = 0 := by
  rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hm_pos
  · have hi0 : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (him.trans hm0.le)
    suffices hempty : sliceLevelSet b N i m br = ∅ by rw [hempty, measure_empty]
    ext y; simp only [sliceLevelSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, heq⟩
    have hacc : accumBits (Function.update b i 0) ((m : ℕ) + 1) = 0 := by
      rw [hm0, zero_add, accumBits_one, hi0, Function.update_self]
    have hsum : (∑ l : Fin (k + 1),
        if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        split_ifs with hlm; · obtain rfl : l = i := Fin.ext (by omega); simp [insertCoord]
        · rfl
    linarith
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let j : Fin (k' + 1) := ⟨0, Nat.succ_pos k'⟩; let l₀ : Fin (k' + 1 + 1) := i.succAbove j
    have hl₀m : (l₀ : ℕ) ≤ (m : ℕ) := by
      rw [show (l₀ : ℕ) = (i.succAbove j : ℕ) from rfl, val_succAbove_eq]
      change (if 0 < (i : ℕ) then 0 else 1) ≤ (m : ℕ); split_ifs <;> omega
    have hS_meas : MeasurableSet (sliceLevelSet b N i m br) := by
      rw [show sliceLevelSet b N i m br = (⋂ q : Fin (k' + 1), {y : Fin (k' + 1) → ℝ | 0 < y q}) ∩
        {y | accumBits (Function.update b i 0) ((m : ℕ) + 1) - (∑ l : Fin (k' + 1 + 1),
          if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0) = -br} by
        ext y; simp [sliceLevelSet, Set.mem_iInter]]
      exact (MeasurableSet.iInter fun q ↦
        measurableSet_lt measurable_const (measurable_pi_apply q)).inter
        (measurableSet_eq_fun (measurable_const.sub (measurable_slicePrefixSum N i m))
          measurable_const)
    let e_j := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) j).symm
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) j).symm
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm (hS_meas.preimage e_j.measurable)]
    refine (lintegral_congr fun z : Fin k' → ℝ ↦ ?_).trans lintegral_zero
    change volume {t : ℝ | j.insertNth (α := fun _ ↦ ℝ) t z ∈ sliceLevelSet b N i m br} = 0
    have hsub : {t : ℝ | j.insertNth (α := fun _ ↦ ℝ) t z ∈ sliceLevelSet b N i m br}.Subsingleton
        := fun t₁ ⟨hpos₁, heq₁⟩ t₂ ⟨hpos₂, heq₂⟩ ↦ by
      have ht₁_pos : 0 < t₁ := by simpa using hpos₁ j
      have ht₂_pos : 0 < t₂ := by simpa using hpos₂ j
      have hsum_split : ∀ t : ℝ, (∑ l : Fin (k' + 1 + 1), if (l : ℕ) ≤ (m : ℕ) then
            N l * Real.logb 2 (1 + insertCoord i 0 (j.insertNth (α := fun _ ↦ ℝ) t z) l) else 0) =
          N l₀ * Real.logb 2 (1 + t) + ∑ l ∈ Finset.univ.erase l₀,
            if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2
              (1 + insertCoord i 0 (j.insertNth (α := fun _ ↦ ℝ) 0 z) l) else 0 := fun t ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀), ite_eq_left hl₀m,
          show insertCoord i 0 (j.insertNth (α := fun _ ↦ ℝ) t z) l₀ = t by simp [l₀, insertCoord]]
        refine congrArg (N l₀ * Real.logb 2 (1 + t) + ·) (Finset.sum_congr rfl fun l hl ↦ ?_)
        have hne_l₀ : l ≠ l₀ := Finset.ne_of_mem_erase hl
        rcases eq_or_ne l i with rfl | hli; · simp [insertCoord]
        obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hli
        obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq (fun h : q = j ↦ hne_l₀ (by subst h; rfl))
        simp [insertCoord]
      rw [hsum_split t₁] at heq₁; rw [hsum_split t₂] at heq₂
      have hlog_eq : Real.logb 2 (1 + t₁) = Real.logb 2 (1 + t₂) :=
        mul_left_cancel₀ (hN l₀ l₀.isLt).ne' (by linarith)
      have h1t : 1 + t₁ = 1 + t₂ := by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by linarith : 0 < 1 + t₁),
          ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by linarith : 0 < 1 + t₂),
          hlog_eq]
      linarith
    rcases hsub.eq_empty_or_singleton with h0 | ⟨c, h0⟩ <;>
      [rw [h0, measure_empty]; rw [h0, Real.volume_singleton]]
private theorem volume_sliceKinkSet_eq_zero {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1))
    (hN : ∀ l < k + 1, 0 < N l) {br : ℝ} (hbr : 0 < br) :
    volume {y : Fin k → ℝ | sliceBaseCond b N i y ∧ br + sliceSlack b N i y = 0} = 0 := by
  let F := Finset.univ.filter (fun m : Fin (k + 1) ↦ (i : ℕ) ≤ (m : ℕ))
  refine measure_mono_null (t := ⋃ m ∈ F, sliceLevelSet b N i m br) (fun y ⟨hbase, hsl⟩ ↦ ?_)
    ((measure_biUnion_null_iff F.countable_toSet).mpr fun m hm ↦
      volume_sliceLevelSet_eq_zero b N i m (Finset.mem_filter.mp hm).2 hN hbr)
  rw [sliceSlack_def] at hsl
  obtain ⟨m, hmF, hm_eq⟩ := Finset.exists_mem_eq_inf'
    (⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ : F.Nonempty)
    (fun m ↦ accumBits (Function.update b i 0) ((m : ℕ) + 1) - ∑ l : Fin (k + 1),
      if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + insertCoord i 0 y l) else 0)
  exact Set.mem_biUnion hmF ⟨fun j ↦ by simpa using hbase.1 (i.succAbove j), by linarith⟩
private def sliceLenFunc {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ) : ℝ :=
  {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
    (fun z ↦ outageSliceLen (N i) (sliceSlack b N i z) t) y
private def sliceIndFunc {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ) : ℝ :=
  {z : Fin k → ℝ | sliceBaseCond b N i z}.indicator
    (fun z ↦ puncturedSliceInd (sliceSlack b N i z) t) y
private theorem measurable_sliceLenFunc {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (t : ℝ) :
    Measurable (sliceLenFunc b N i t) :=
  ((continuous_const.max (((Real.continuous_const_rpow (by norm_num)).comp
    ((continuous_const.add continuous_id).div_const (N i))).sub continuous_const)).measurable.comp
    (measurable_sliceSlack b N i)).indicator (measurableSet_sliceBaseCond b N i)
private theorem measurable_sliceIndFunc {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (t : ℝ) :
    Measurable (sliceIndFunc b N i t) :=
  ((Measurable.ite (measurableSet_lt measurable_const (measurable_const.add measurable_id))
    measurable_const measurable_const).comp (measurable_sliceSlack b N i)).indicator
    (measurableSet_sliceBaseCond b N i)
private theorem lintegral_ofReal_sliceLenFunc {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1))
    (hNi : 0 < N i) (t : ℝ) : (∫⁻ y : Fin k → ℝ, ENNReal.ofReal (sliceLenFunc b N i t y) ∂volume) =
      volume (snrOutageSet (Function.update b i t) N (k + 1)) := by
  rw [volume_snrOutageSet_update_eq_lintegral b N i hNi t]
  exact lintegral_congr fun y ↦ by by_cases hy : sliceBaseCond b N i y <;> simp [sliceLenFunc, hy]
private theorem lintegral_ofReal_sliceIndFunc {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (t : ℝ) :
    (∫⁻ y : Fin k → ℝ, ENNReal.ofReal (sliceIndFunc b N i t y) ∂volume) =
      puncturedOutageMeasure (k + 1) i (puncturedSnrOutageSet (Function.update b i t) N (k + 1) i)
    := by rw [puncturedOutageMeasure_update_eq_lintegral b N i t]; exact lintegral_congr fun y ↦ by
            by_cases hy : sliceBaseCond b N i y <;> simp [sliceIndFunc, hy]
private theorem integral_sliceLenFunc_eq {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1))
    (hNi : 0 < N i) (t : ℝ) : ∫ y : Fin k → ℝ, sliceLenFunc b N i t y ∂volume =
      outageVol (Function.update b i t) N (k + 1) := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := sliceLenFunc b N i t)
      (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ outageSliceLen_nonneg _ _ _) y)
      (measurable_sliceLenFunc b N i t).aestronglyMeasurable,
    lintegral_ofReal_sliceLenFunc b N i hNi t, outageVol_def]
private theorem integral_sliceIndFunc_eq {k : ℕ} (b N : ℕ → ℝ) (i : Fin (k + 1)) (t : ℝ) :
    ∫ y : Fin k → ℝ, sliceIndFunc b N i t y ∂volume =
      puncturedOutageVol (Function.update b i t) N (k + 1) i := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := sliceIndFunc b N i t)
      (ae_of_all _ fun y ↦ Set.indicator_nonneg
        (fun _ _ ↦ by rw [puncturedSliceInd_def]; split_ifs <;> norm_num) y)
      (measurable_sliceIndFunc b N i t).aestronglyMeasurable,
    lintegral_ofReal_sliceIndFunc b N i t, puncturedOutageVol_def]
private theorem integrable_sliceLenFunc {k : ℕ} {b N : ℕ → ℝ} (i : Fin (k + 1))
    (hN : ∀ l < k + 1, 0 < N l) (hb : ∀ l < k + 1, l ≠ (i : ℕ) → 0 ≤ b l) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (sliceLenFunc b N i t) volume :=
  ⟨(measurable_sliceLenFunc b N i t).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (f := sliceLenFunc b N i t) (ae_of_all _ fun y ↦
      Set.indicator_nonneg (fun _ _ ↦ outageSliceLen_nonneg _ _ _) y)).mpr <|
      (lintegral_ofReal_sliceLenFunc b N i (hN i i.isLt) t).trans_lt
        (snrOutageSet_volume_lt_top hN (update_nonneg_of_ne hb ht))⟩
private theorem integrable_sliceIndFunc {k : ℕ} {b N : ℕ → ℝ} (i : Fin (k + 1))
    (hN : ∀ l < k + 1, 0 < N l) (hb : ∀ l < k + 1, l ≠ (i : ℕ) → 0 ≤ b l) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (sliceIndFunc b N i t) volume :=
  ⟨(measurable_sliceIndFunc b N i t).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (f := sliceIndFunc b N i t) (ae_of_all _ fun y ↦
      Set.indicator_nonneg (fun _ _ ↦ by rw [puncturedSliceInd_def]; split_ifs <;> norm_num) y)).mpr
      <| (lintegral_ofReal_sliceIndFunc b N i t).trans_lt
        (puncturedSnrOutageSet_measure_lt_top hN (update_nonneg_of_ne hb ht))⟩
/-- General-$K$ first-order partial derivative of `outageVol` (Eq. `\eqref{out_convex5}`). -/
theorem hasDerivAt_outageVol_update {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    HasDerivAt (fun t ↦ outageVol (Function.update b r t) N K)
      ((Real.log 2 / N r) * (puncturedOutageVol (Function.update b r br) N K r +
        outageVol (Function.update b r br) N K)) br := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hr).ne'
  let i : Fin (k + 1) := ⟨r, hr⟩; have hNi : 0 < N i := hN r hr
  let F : ℝ → (Fin k → ℝ) → ℝ := sliceLenFunc b N i
  let F' (y : Fin k → ℝ) : ℝ := (Real.log 2 / N i) *
    (sliceIndFunc b N i br y + sliceLenFunc b N i br y)
  let bound (y : Fin k → ℝ) : ℝ := (Real.log 2 / N i) *
    (sliceIndFunc b N i (br + 1) y + sliceLenFunc b N i (br + 1) y)
  have hs : Set.Iic (br + 1) ∈ 𝓝 br :=
    mem_of_superset (isOpen_Iio.mem_nhds (by linarith : br < br + 1)) Set.Iio_subset_Iic_self
  have h_lip : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
      LipschitzOnWith (Real.nnabs (bound y)) (F · y) (Set.Iic (br + 1)) := ae_of_all _ fun y ↦ by
    by_cases hy : y ∈ {z : Fin k → ℝ | sliceBaseCond b N i z}
    · simpa only [F, bound, sliceLenFunc, sliceIndFunc, Set.indicator_of_mem hy] using
        lipschitzOnWith_outageSliceLen_Iic hNi (sliceSlack b N i y) (br + 1)
    · simpa only [F, bound, sliceLenFunc, sliceIndFunc, Set.indicator_of_notMem hy,
        add_zero, mul_zero] using LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
  have h_diff : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), HasDerivAt (F · y) (F' y) br := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_sliceKinkSet_eq_zero b N i hN hbr)] with y hy
    by_cases hbase : y ∈ {z : Fin k → ℝ | sliceBaseCond b N i z}
    · simpa only [F, F', sliceLenFunc, sliceIndFunc, Set.indicator_of_mem hbase] using
        hasDerivAt_outageSliceLen hNi (fun h0 ↦ hy ⟨hbase, h0⟩)
    · simpa only [F, F', sliceLenFunc, sliceIndFunc, Set.indicator_of_notMem hbase,
        add_zero, mul_zero] using hasDerivAt_const br (0 : ℝ)
  have hint_ind := integrable_sliceIndFunc i hN hb hbr.le
  have hint_len := integrable_sliceLenFunc i hN hb hbr.le
  have h_bound : Integrable bound volume :=
    ((integrable_sliceIndFunc i hN hb (by linarith : 0 ≤ br + 1)).add
      (integrable_sliceLenFunc i hN hb (by linarith : 0 ≤ br + 1))).const_mul (Real.log 2 / N i)
  have hd : HasDerivAt (fun t ↦ ∫ y, F t y ∂volume) (∫ y, F' y ∂volume) br :=
    (hasDerivAt_integral_of_dominated_loc_of_lip (F' := F') hs
      (Eventually.of_forall fun t ↦ (measurable_sliceLenFunc b N i t).aestronglyMeasurable)
      hint_len (((hint_ind.add hint_len).const_mul _).aestronglyMeasurable) h_lip h_bound h_diff).2
  rwa [show (fun t ↦ ∫ y, F t y ∂volume) = fun t ↦ outageVol (Function.update b r t) N (k + 1) from
      funext (integral_sliceLenFunc_eq b N i hNi), show (∫ y, F' y ∂volume) = (Real.log 2 / N r) *
      (puncturedOutageVol (Function.update b r br) N (k + 1) r +
        outageVol (Function.update b r br) N (k + 1)) by
      dsimp [F', i]; rw [integral_const_mul, integral_add hint_ind hint_len,
        integral_sliceIndFunc_eq b N ⟨r, hr⟩ br, integral_sliceLenFunc_eq b N ⟨r, hr⟩ hNi br]] at hd
/-- Differentiability of `t ↦ outageVol (Function.update b r t) N K` at `br > 0` for `r < K`. -/
theorem differentiableAt_outageVol_update {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    DifferentiableAt ℝ (fun t ↦ outageVol (Function.update b r t) N K) br :=
  (hasDerivAt_outageVol_update hr hN hb hbr).differentiableAt
/-- Differentiability of `t ↦ asympOutageProb (Function.update b r t) N P σ_sq K` at `br > 0`. -/
theorem differentiableAt_asympOutageProb_update_bits {b N P : ℕ → ℝ} (σ_sq : ℝ) {K r : ℕ}
    (hN : ∀ j < K, 0 < N j) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    DifferentiableAt ℝ (fun t : ℝ ↦ asympOutageProb (Function.update b r t) N P σ_sq K) br := by
  rcases lt_or_ge r K with hrK | hKr
  · simp_rw [asympOutageProb_def]
    exact (differentiableAt_outageVol_update hrK hN hb hbr).const_mul _
  · simp_rw [asympOutageProb_update_of_le b N P σ_sq hKr]; exact differentiableAt_const _
/-- General-$K$ `deriv` identity for `outageVol` at `br > 0` (Eq. `\eqref{out_convex5}`). -/
theorem deriv_outageVol_update_eq {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    deriv (fun t ↦ outageVol (Function.update b r t) N K) br =
      (Real.log 2 / N r) * (puncturedOutageVol (Function.update b r br) N K r +
        outageVol (Function.update b r br) N K) := (hasDerivAt_outageVol_update hr hN hb hbr).deriv
/-- Non-negativity of $\partial_{b_r} f_K \ge 0$ at `br > 0` (Eq. `\eqref{out_convex5}`). -/
theorem deriv_outageVol_update_nonneg {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    0 ≤ deriv (fun t ↦ outageVol (Function.update b r t) N K) br := by
  rw [deriv_outageVol_update_eq hr hN hb hbr]
  exact mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (hN r hr).le)
    (add_nonneg (puncturedOutageVol_nonneg _ _ _ _) (outageVol_nonneg _ _ _))
private theorem exists_hasDerivAt_puncturedOutageVol_update {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) : ∃ d : ℝ,
      0 ≤ d ∧ HasDerivAt (fun t ↦ puncturedOutageVol (Function.update b r t) N K r) d br := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hr).ne'
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hrk
  · refine ⟨0, le_rfl, (hasDerivAt_const br (outageVol b N r)).congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds hbr] with t ht using puncturedOutageVol_update_last b N r ht
  · let b' : ℕ → ℝ := fun j ↦ if j < r then b j else if j = r then 0 else b (j + 1)
    let N' : ℕ → ℝ := fun j ↦ if j < r then N j else N (j + 1)
    have hN' : ∀ l < k, 0 < N' l := fun l _ ↦ by
      dsimp [N']; split_ifs <;> [exact hN l (by omega); exact hN (l + 1) (by omega)]
    have hb' : ∀ l < k, l ≠ r → 0 ≤ b' l := fun l _ hne ↦ by
      dsimp [b']; split_ifs <;> [exact hb l (by omega) hne; exact hb (l + 1) (by omega) (by omega)]
    have hbr' : 0 < br + b (r + 1) := by linarith [hb (r + 1) (by omega) (by omega)]
    have hd_shift : HasDerivAt (fun t : ℝ ↦ t + b (r + 1)) 1 br := by
      simpa using (hasDerivAt_id br).add_const (b (r + 1))
    have hd_comp := ((hasDerivAt_outageVol_update hrk hN' hb' hbr').comp br hd_shift).congr_deriv
      (mul_one _)
    refine ⟨_, mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (hN' r hrk).le)
      (add_nonneg (puncturedOutageVol_nonneg _ _ _ _) (outageVol_nonneg _ _ _)),
      hd_comp.congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds hbr] with t ht
      using puncturedOutageVol_update_of_lt b N (by omega : r + 1 < k + 1) ht
/-- Differentiability of `t ↦ puncturedOutageVol (Function.update b r t) N K r` at `br > 0`. -/
theorem differentiableAt_puncturedOutageVol_update {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    DifferentiableAt ℝ (fun t ↦ puncturedOutageVol (Function.update b r t) N K r) br :=
  let ⟨_, _, hd⟩ := exists_hasDerivAt_puncturedOutageVol_update hr hN hb hbr; hd.differentiableAt
/-- Non-negativity of $\partial_{b_r} f_{K/r} \ge 0$ at `br > 0` (Eq. `\eqref{out_convex7}`). -/
theorem deriv_puncturedOutageVol_update_nonneg {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    0 ≤ deriv (fun t ↦ puncturedOutageVol (Function.update b r t) N K r) br := by
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_puncturedOutageVol_update hr hN hb hbr; rwa [hd.deriv]
/-- General-$K$ `HasDerivAt` second-derivative decomposition (Eq. `\eqref{out_convex6}`). -/
theorem hasDerivAt_deriv_outageVol_update {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    HasDerivAt (deriv (fun t ↦ outageVol (Function.update b r t) N K))
      ((Real.log 2 / N r) * deriv (fun t ↦ puncturedOutageVol (Function.update b r t) N K r) br +
        (Real.log 2 / N r) * deriv (fun t ↦ outageVol (Function.update b r t) N K) br) br := by
  have h_ev : deriv (fun t ↦ outageVol (Function.update b r t) N K) =ᶠ[𝓝 br]
      fun t ↦ (Real.log 2 / N r) * puncturedOutageVol (Function.update b r t) N K r +
        (Real.log 2 / N r) * outageVol (Function.update b r t) N K := by
    filter_upwards [eventually_gt_nhds hbr] with t ht
    rw [deriv_outageVol_update_eq hr hN hb ht, mul_add]
  exact (((differentiableAt_puncturedOutageVol_update hr hN hb hbr).hasDerivAt.const_mul _).add
    ((differentiableAt_outageVol_update hr hN hb hbr).hasDerivAt.const_mul _)).congr_of_eventuallyEq
      h_ev
/-- General-$K$ second partial derivative identity for `outageVol` (Eq. `\eqref{out_convex6}`). -/
theorem deriv_deriv_outageVol_update {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    deriv (deriv (fun t ↦ outageVol (Function.update b r t) N K)) br =
      (Real.log 2 / N r) * deriv (fun t ↦ puncturedOutageVol (Function.update b r t) N K r) br +
        (Real.log 2 / N r) * deriv (fun t ↦ outageVol (Function.update b r t) N K) br :=
  (hasDerivAt_deriv_outageVol_update hr hN hb hbr).deriv
/-- Non-negativity of $\partial_{b_r}^2 f_K \ge 0$ at `br > 0` (Eq. `\eqref{out_convex6}`). -/
theorem deriv_deriv_outageVol_update_nonneg {b N : ℕ → ℝ} {K r : ℕ} (hr : r < K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, l ≠ r → 0 ≤ b l) {br : ℝ} (hbr : 0 < br) :
    0 ≤ deriv (deriv (fun t ↦ outageVol (Function.update b r t) N K)) br := by
  rw [deriv_deriv_outageVol_update hr hN hb hbr]
  have hc : 0 ≤ Real.log 2 / N r := div_nonneg (Real.log_nonneg (by norm_num)) (hN r hr).le
  exact add_nonneg (mul_nonneg hc (deriv_puncturedOutageVol_update_nonneg hr hN hb hbr))
    (mul_nonneg hc (deriv_outageVol_update_nonneg hr hN hb hbr))
/-- Second-derivative identity for `outageVol` at $K = 1, r = 0$ and `0 < br`. -/
theorem deriv_deriv_outageVol_one {b N : ℕ → ℝ} {br : ℝ} (hN0 : 0 < N 0) (hbr : 0 < br) :
    deriv (deriv (fun t ↦ outageVol (Function.update b 0 t) N 1)) br =
      (Real.log 2 / N 0) * deriv (fun t ↦ puncturedOutageVol (Function.update b 0 t) N 1 0) br +
      (Real.log 2 / N 0) * deriv (fun t ↦ outageVol (Function.update b 0 t) N 1) br :=
  deriv_deriv_outageVol_update Nat.zero_lt_one (fun _ hl ↦ (Nat.lt_one_iff.mp hl) ▸ hN0)
    (fun _ hl hne ↦ absurd (Nat.lt_one_iff.mp hl) hne) hbr
private def twoRpowCombo (A N₁ B N₂ C t : ℝ) : ℝ :=
  A * (2 : ℝ) ^ (t / N₁) + B * (2 : ℝ) ^ (t / N₂) + C
private theorem hasDerivAt_const_mul_rpow (A N₁ x : ℝ) :
    HasDerivAt (fun t ↦ A * (2 : ℝ) ^ (t / N₁)) (A * (Real.log 2 / N₁) * (2 : ℝ) ^ (x / N₁)) x :=
  ((((hasDerivAt_id' x).div_const N₁).const_rpow
    (by norm_num : (0 : ℝ) < 2)).const_mul A).congr_deriv (by ring)
private theorem deriv_twoRpowCombo (A N₁ B N₂ C : ℝ) : deriv (twoRpowCombo A N₁ B N₂ C) =
    twoRpowCombo (A * (Real.log 2 / N₁)) N₁ (B * (Real.log 2 / N₂)) N₂ 0 := by
  ext x; exact (((hasDerivAt_const_mul_rpow A N₁ x).fun_add
    (hasDerivAt_const_mul_rpow B N₂ x)).add_const C).deriv.trans (by simp [twoRpowCombo])
/-- Second-derivative identity for `outageVol` at $K = 2, r = 0$. -/
theorem deriv_deriv_outageVol_two_zero {b N : ℕ → ℝ}
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hne : N 0 ≠ N 1) (hb0 : 0 < b 0) (hb1 : 0 < b 1) :
    deriv (deriv (fun t ↦ outageVol (Function.update b 0 t) N 2)) (b 0) =
      (Real.log 2 / N 0) * deriv (fun t ↦ puncturedOutageVol (Function.update b 0 t) N 2 0) (b 0) +
      (Real.log 2 / N 0) * deriv (fun t ↦ outageVol (Function.update b 0 t) N 2) (b 0) := by
  let E₂ : ℝ := (2 : ℝ) ^ (b 1 / N 1)
  have hf : (fun t ↦ outageVol (Function.update b 0 t) N 2) =ᶠ[𝓝 (b 0)]
      twoRpowCombo ((N 1 / (N 1 - N 0)) * E₂ - 1) (N 0) (-(N 1 / (N 1 - N 0)) * E₂) (N 1) 1 := by
    filter_upwards [eventually_gt_nhds hb0] with t ht
    rw [outageVol_two hN0 hN1 hne (by simpa using ht.le) (by simpa using hb1.le),
      Function.update_self, Function.update_of_ne one_ne_zero, add_div,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    dsimp [twoRpowCombo, E₂]; ring
  have hg : (fun t ↦ puncturedOutageVol (Function.update b 0 t) N 2 0) =ᶠ[𝓝 (b 0)]
      twoRpowCombo 0 (N 0) E₂ (N 1) (-1) := by
    filter_upwards [eventually_gt_nhds hb0] with t ht
    rw [puncturedOutageVol_two_zero (by simpa using ht) (by simpa using hb1.le) hN1,
      Function.update_self, Function.update_of_ne one_ne_zero, add_div,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; dsimp [twoRpowCombo, E₂]; ring
  rw [(hf.deriv).deriv_eq, hg.deriv_eq, hf.deriv_eq, deriv_twoRpowCombo, deriv_twoRpowCombo,
    deriv_twoRpowCombo]; dsimp [twoRpowCombo]
  field_simp [hN0.ne', hN1.ne', sub_ne_zero.mpr hne.symm]; ring
/-- Second-derivative identity for `outageVol` at $K = 2, r = 1$. -/
theorem deriv_deriv_outageVol_two_one {b N : ℕ → ℝ}
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hne : N 0 ≠ N 1) (hb0 : 0 < b 0) (hb1 : 0 < b 1) :
    deriv (deriv (fun t ↦ outageVol (Function.update b 1 t) N 2)) (b 1) =
      (Real.log 2 / N 1) * deriv (fun t ↦ puncturedOutageVol (Function.update b 1 t) N 2 1) (b 1) +
      (Real.log 2 / N 1) * deriv (fun t ↦ outageVol (Function.update b 1 t) N 2) (b 1) := by
  let E₁ : ℝ := (2 : ℝ) ^ (b 0 / N 0); let E₀₁ : ℝ := (2 : ℝ) ^ (b 0 / N 1)
  have hf : (fun t ↦ outageVol (Function.update b 1 t) N 2) =ᶠ[𝓝 (b 1)]
      twoRpowCombo ((N 1 / (N 1 - N 0)) * (E₁ - E₀₁)) (N 1) 0 (N 1) (1 - E₁) := by
    filter_upwards [eventually_gt_nhds hb1] with t ht
    rw [outageVol_two hN0 hN1 hne (by simpa using hb0.le) (by simpa using ht.le),
      Function.update_self, Function.update_of_ne zero_ne_one, add_div,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    dsimp [twoRpowCombo, E₁, E₀₁]; ring
  have hg : (fun t ↦ puncturedOutageVol (Function.update b 1 t) N 2 1) =ᶠ[𝓝 (b 1)]
      twoRpowCombo 0 (N 1) 0 (N 1) (E₁ - 1) := by
    filter_upwards [eventually_gt_nhds hb1] with t ht
    rw [puncturedOutageVol_two_one (by simpa using hb0.le) (by simpa using ht) hN0,
      Function.update_of_ne zero_ne_one]; dsimp [twoRpowCombo, E₁]; ring
  rw [(hf.deriv).deriv_eq, hg.deriv_eq, hf.deriv_eq, deriv_twoRpowCombo, deriv_twoRpowCombo,
    deriv_twoRpowCombo]; dsimp [twoRpowCombo]; ring

/-! ### Spectral Efficiency Maximization via Dinkelbach Transform and SCA -/

/-- Dinkelbach objective $\tilde{\mathcal{R}}(\mathbf{b}) - \alpha \tilde{T}(\mathbf{b})$ for SE. -/
def seDinkelbachObj (b N P : ℕ → ℝ) (σ_sq α : ℝ) (K : ℕ) : ℝ :=
  expectedReward b (asympOutageProb b N P σ_sq) K -
    α * expectedTime N (asympOutageProb b N P σ_sq) K
/-- Definitional expansion of `seDinkelbachObj`. -/
theorem seDinkelbachObj_def (b N P : ℕ → ℝ) (σ_sq α : ℝ) (K : ℕ) :
    seDinkelbachObj b N P σ_sq α K = expectedReward b (asympOutageProb b N P σ_sq) K -
      α * expectedTime N (asympOutageProb b N P σ_sq) K := rfl
/-- Dinkelbach ratio $\alpha = \tilde{\mathcal{R}}(\mathbf{b}) / \tilde{T}(\mathbf{b})$. -/
def seDinkelbachParam (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) : ℝ :=
  expectedReward b (asympOutageProb b N P σ_sq) K / expectedTime N (asympOutageProb b N P σ_sq) K
/-- Definitional expansion of `seDinkelbachParam`. -/
theorem seDinkelbachParam_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    seDinkelbachParam b N P σ_sq K = expectedReward b (asympOutageProb b N P σ_sq) K /
      expectedTime N (asympOutageProb b N P σ_sq) K := rfl
/-- At `α = seDinkelbachParam b N P σ_sq K`, the Dinkelbach SE objective vanishes. -/
theorem seDinkelbachObj_self_eq_zero {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hT : expectedTime N (asympOutageProb b N P σ_sq) K ≠ 0) :
    seDinkelbachObj b N P σ_sq (seDinkelbachParam b N P σ_sq K) K = 0 := by
  rw [seDinkelbachObj_def, seDinkelbachParam_def, div_mul_cancel₀ _ hT, sub_self]
/-- Fractional-programming sign equivalence `0 ≤ seDinkelbachObj ↔ α ≤ seDinkelbachParam`. -/
theorem nonneg_seDinkelbachObj_iff {b N P : ℕ → ℝ} {σ_sq α : ℝ} {K : ℕ}
    (hT : 0 < expectedTime N (asympOutageProb b N P σ_sq) K) :
    0 ≤ seDinkelbachObj b N P σ_sq α K ↔ α ≤ seDinkelbachParam b N P σ_sq K := by
  rw [seDinkelbachObj_def, seDinkelbachParam_def, sub_nonneg, le_div_iff₀ hT]
/-- Coordinate feasible set $\{b_r \ge 0 \mid \tilde{p}_{\mathrm{out}, K} \le \varepsilon\}$. -/
def seCoordFeasibleSet (b N P : ℕ → ℝ) (σ_sq ε : ℝ) (K r : ℕ) : Set ℝ :=
  {br ∈ Set.Ici 0 | asympOutageProb (Function.update b r br) N P σ_sq K ≤ ε}
/-- Definitional expansion of `seCoordFeasibleSet`. -/
theorem seCoordFeasibleSet_def (b N P : ℕ → ℝ) (σ_sq ε : ℝ) (K r : ℕ) :
    seCoordFeasibleSet b N P σ_sq ε K r =
      {br ∈ Set.Ici 0 | asympOutageProb (Function.update b r br) N P σ_sq K ≤ ε} := rfl
/-- Convexity of the coordinate feasible region `seCoordFeasibleSet`. -/
theorem convex_seCoordFeasibleSet {b N P : ℕ → ℝ} {σ_sq : ℝ} (ε : ℝ) (K r : ℕ)
    (hN : ∀ l < K, 0 < N l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq)
    (hb : ∀ l < K, l ≠ r → 0 ≤ b l) : Convex ℝ (seCoordFeasibleSet b N P σ_sq ε K r) :=
  (convexOn_asympOutageProb_update_bits K r hN hP hσ hb).convex_le ε
/-- Characterization of `0 ∈ seCoordFeasibleSet`. -/
@[simp] theorem zero_mem_seCoordFeasibleSet_iff (b N P : ℕ → ℝ) (σ_sq ε : ℝ) (K r : ℕ) :
    (0 : ℝ) ∈ seCoordFeasibleSet b N P σ_sq ε K r ↔
      asympOutageProb (Function.update b r 0) N P σ_sq K ≤ ε := by simp [seCoordFeasibleSet_def]
/-- Non-emptiness of `seCoordFeasibleSet` whenever `asympOutageProb` at `b_r = 0` is at most `ε`. -/
theorem seCoordFeasibleSet_nonempty_of_zero_le (b N P : ℕ → ℝ) (σ_sq ε : ℝ) (K r : ℕ)
    (h0 : asympOutageProb (Function.update b r 0) N P σ_sq K ≤ ε) :
    (seCoordFeasibleSet b N P σ_sq ε K r).Nonempty := ⟨0, le_rfl, h0⟩
/-- Zero is in `seCoordFeasibleSet` when `0 < K`, `0 ≤ N 0`, `0 ≤ ε`, and `b l = 0` (`l ≠ r`). -/
theorem zero_mem_seCoordFeasibleSet {b N P : ℕ → ℝ} {σ_sq ε : ℝ} {K r : ℕ}
    (hK : 0 < K) (hN0 : 0 ≤ N 0) (hb : ∀ l < K, l ≠ r → b l = 0) (hε : 0 ≤ ε) :
    (0 : ℝ) ∈ seCoordFeasibleSet b N P σ_sq ε K r := by
  rw [zero_mem_seCoordFeasibleSet_iff]; have hb0 : Function.update b r 0 0 = 0 := by
    rcases eq_or_ne 0 r with rfl | hr0 <;>
      [simp; simpa [Function.update_of_ne hr0] using hb 0 hK hr0]
  have hempty : snrOutageSet (Function.update b r 0) N K = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false, mem_snrOutageSet_iff]; rintro ⟨hpos, hsum⟩
    let m0 : Fin K := ⟨0, hK⟩; have hm0 := hsum m0
    rw [Finset.sum_eq_single m0 (fun l _ hne ↦ ite_eq_right
        (fun h0 : (l : ℕ) ≤ 0 ↦ hne (Fin.ext (Nat.eq_zero_of_le_zero h0))))
      (fun h ↦ absurd (Finset.mem_univ m0) h), ite_eq_left le_rfl, accumBits_one, hb0] at hm0
    linarith [mul_nonneg hN0 (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by linarith [hpos m0] : 1 ≤ 1 + x m0))]
  rw [asympOutageProb_def, outageVol_def, hempty, measure_empty, ENNReal.toReal_zero, mul_zero]
  exact hε
private theorem convexOn_finset_sum {ι : Type*} (s : Finset ι) {D : Set ℝ}
    (hD : Convex ℝ D) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x ↦ ∑ i ∈ s, f i x) := by classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hD
  | insert j t hj ih =>
    convert (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1; ext x; exact Finset.sum_insert hj
private theorem concaveOn_affine {D : Set ℝ} (hD : Convex ℝ D) (c₁ c₀ : ℝ) :
    ConcaveOn ℝ D (fun x : ℝ ↦ c₁ * x + c₀) := ⟨hD, fun x _ y _ a b _ _ hab ↦ by
  simp only [smul_eq_mul]
  have h : a * (c₁ * x + c₀) + b * (c₁ * y + c₀) = c₁ * (a * x + b * y) + (a + b) * c₀ := by ring
  rw [hab, one_mul] at h; linarith⟩
/-- Coordinate convexity of asymptotic expected cycle duration on `[0, ∞)`. -/
theorem convexOn_expectedTime_asympOutageProb {b N P : ℕ → ℝ} {σ_sq : ℝ} (K r : ℕ)
    (hN : ∀ l < K, 0 < N l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq)
    (hb : ∀ l < K, l ≠ r → 0 ≤ b l) : ConvexOn ℝ (Set.Ici 0) (fun br : ℝ ↦
      expectedTime N (asympOutageProb (Function.update b r br) N P σ_sq) K) := by
  rw [show (fun br : ℝ ↦ expectedTime N (asympOutageProb (Function.update b r br) N P σ_sq) K) =
      fun br ↦ ∑ k ∈ Finset.range K, N k • asympOutageProb (Function.update b r br) N P σ_sq k from
    funext fun _ ↦ by rw [expectedTime_def]; simp only [smul_eq_mul]]
  refine convexOn_finset_sum (Finset.range K) (convex_Ici 0) fun k hk ↦ ?_
  have hkK := Finset.mem_range.mp hk
  exact (convexOn_asympOutageProb_update_bits k r (fun l hl ↦ hN l (hl.trans hkK))
    (fun l hl ↦ hP l (hl.trans hkK)) hσ (fun l hl ↦ hb l (hl.trans hkK))).smul (hN k hkK).le
/-- First-order Taylor SCA reward surrogate $\hat{\mathcal{R}}(\mathbf{b}_r^{(n+1)})$ for SE. -/
def seScaRewardSurrogate (b_cur N P : ℕ → ℝ) (σ_sq : ℝ) (K r : ℕ) (br : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (min (r + 1) K),
    Function.update b_cur r br k * asympOutageProb b_cur N P σ_sq k) -
  (∑ k ∈ Finset.range K, Function.update b_cur r br k * asympOutageProb b_cur N P σ_sq K) +
  (∑ k ∈ Finset.Ico (r + 1) K, b_cur k * (asympOutageProb b_cur N P σ_sq k +
    deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r) *
      (br - b_cur r)))
/-- Definitional expansion of `seScaRewardSurrogate`. -/
theorem seScaRewardSurrogate_def (b_cur N P : ℕ → ℝ) (σ_sq : ℝ) (K r : ℕ) (br : ℝ) :
    seScaRewardSurrogate b_cur N P σ_sq K r br = (∑ k ∈ Finset.range (min (r + 1) K),
        Function.update b_cur r br k * asympOutageProb b_cur N P σ_sq k) -
      (∑ k ∈ Finset.range K, Function.update b_cur r br k * asympOutageProb b_cur N P σ_sq K) +
      (∑ k ∈ Finset.Ico (r + 1) K, b_cur k * (asympOutageProb b_cur N P σ_sq k +
        deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r) *
          (br - b_cur r))) := by rfl
/-- At `br = b_cur r`, `seScaRewardSurrogate` equals the asymptotic expected cycle reward. -/
theorem seScaRewardSurrogate_self (b_cur N P : ℕ → ℝ) (σ_sq : ℝ) (K r : ℕ) :
    seScaRewardSurrogate b_cur N P σ_sq K r (b_cur r) =
      expectedReward b_cur (asympOutageProb b_cur N P σ_sq) K := by
  rw [seScaRewardSurrogate_def, Function.update_eq_self]; simp only [sub_self, mul_zero, add_zero]
  rcases le_or_gt (r + 1) K with hrK | hKr
  · rw [min_eq_left hrK, sub_add_eq_add_sub, Finset.sum_range_add_sum_Ico _ hrK,
      expectedReward_def, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [min_eq_right hKr.le, Finset.Ico_eq_empty (not_lt.mpr hKr.le), Finset.sum_empty,
      add_zero, expectedReward_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem sum_update_mul_affine (b_cur : ℕ → ℝ) (r n : ℕ) (w : ℕ → ℝ) :
    (fun br : ℝ ↦ ∑ k ∈ Finset.range n, Function.update b_cur r br k * w k) =
      fun br ↦ (if r < n then w r else 0) * br + ∑ k ∈ (Finset.range n).erase r, b_cur k * w k := by
  ext br; by_cases hrn : r < n
  · rw [ite_eq_left hrn, ← Finset.add_sum_erase (Finset.range n) _ (Finset.mem_range.mpr hrn),
      Function.update_self, mul_comm br (w r)]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  · rw [ite_eq_right hrn, zero_mul, zero_add,
      Finset.erase_eq_of_notMem (fun h ↦ hrn (Finset.mem_range.mp h))]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Nat.ne_of_lt ((Finset.mem_range.mp hk).trans_le (not_lt.mp hrn)))]
private theorem hasDerivAt_sum_update_mul (b_cur : ℕ → ℝ) (r n : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun br : ℝ ↦ ∑ k ∈ Finset.range n, Function.update b_cur r br k * w k)
      (if r < n then w r else 0) x := by rw [sum_update_mul_affine]; exact
  (((hasDerivAt_id' x).const_mul (if r < n then w r else 0)).add_const
    (∑ k ∈ (Finset.range n).erase r, b_cur k * w k)).congr_deriv (mul_one _)
/-- Concavity of the affine SE SCA reward surrogate `seScaRewardSurrogate` on `[0, ∞)`. -/
theorem concaveOn_seScaRewardSurrogate (b_cur N P : ℕ → ℝ) (σ_sq : ℝ) (K r : ℕ) :
    ConcaveOn ℝ (Set.Ici 0) (seScaRewardSurrogate b_cur N P σ_sq K r) := by
  have ha := sum_update_mul_affine b_cur r (min (r + 1) K) (asympOutageProb b_cur N P σ_sq)
  have hd := sum_update_mul_affine b_cur r K (fun _ ↦ asympOutageProb b_cur N P σ_sq K)
  let e₁ := ∑ k ∈ Finset.Ico (r + 1) K,
    b_cur k * deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r)
  let e₀ := ∑ k ∈ Finset.Ico (r + 1) K, b_cur k * (asympOutageProb b_cur N P σ_sq k -
    deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r) * b_cur r)
  have he : (fun br : ℝ ↦ ∑ k ∈ Finset.Ico (r + 1) K, b_cur k * (asympOutageProb b_cur N P σ_sq k +
      deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r) *
        (br - b_cur r))) = fun br : ℝ ↦ e₁ * br + e₀ := by
    ext br; dsimp only [e₁, e₀]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show seScaRewardSurrogate b_cur N P σ_sq K r = fun br : ℝ ↦
      ((if r < min (r + 1) K then asympOutageProb b_cur N P σ_sq r else 0) -
        (if r < K then asympOutageProb b_cur N P σ_sq K else 0) + e₁) * br +
      ((∑ k ∈ (Finset.range (min (r + 1) K)).erase r, b_cur k * asympOutageProb b_cur N P σ_sq k) -
        (∑ k ∈ (Finset.range K).erase r, b_cur k * asympOutageProb b_cur N P σ_sq K) + e₀) from
    funext fun br ↦ by
      rw [seScaRewardSurrogate_def, congrFun ha br, congrFun hd br, congrFun he br]; ring]
  exact concaveOn_affine (convex_Ici 0) _ _
/-- Derivative of the frozen-terminal asymptotic reward functional with respect to `b_r`. -/
theorem hasDerivAt_seFrozenReward (b_cur N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (r : ℕ)
    (hN : ∀ j < K, 0 < N j) (hb : ∀ l < K, 0 < b_cur l) : HasDerivAt (fun br ↦
      (∑ k ∈ Finset.range K, Function.update b_cur r br k *
        asympOutageProb (Function.update b_cur r br) N P σ_sq k) -
      (∑ k ∈ Finset.range K, Function.update b_cur r br k * asympOutageProb b_cur N P σ_sq K))
    ((if r < K then asympOutageProb b_cur N P σ_sq r - asympOutageProb b_cur N P σ_sq K else 0) +
      ∑ k ∈ Finset.Ico (r + 1) K, b_cur k *
        deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r))
    (b_cur r) := by
  have hd2 := hasDerivAt_sum_update_mul b_cur r K (fun _ ↦ asympOutageProb b_cur N P σ_sq K)
    (b_cur r); rcases lt_or_ge r K with hrK | hKr
  · have hd1_head := hasDerivAt_sum_update_mul b_cur r (r + 1) (asympOutageProb b_cur N P σ_sq)
      (b_cur r)
    have hd1_tail : HasDerivAt (fun br : ℝ ↦ ∑ k ∈ Finset.Ico (r + 1) K,
          b_cur k * asympOutageProb (Function.update b_cur r br) N P σ_sq k)
        (∑ k ∈ Finset.Ico (r + 1) K, b_cur k *
          deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r))
        (b_cur r) := HasDerivAt.fun_sum fun k hk ↦ by
      have hkI := Finset.mem_Ico.mp hk
      exact (differentiableAt_asympOutageProb_update_bits (b := b_cur) (N := N) (P := P) (K := k)
        (r := r) σ_sq (fun j hj ↦ hN j (hj.trans hkI.2))
        (fun l hl _ ↦ (hb l (hl.trans hkI.2)).le) (hb r hrK)).hasDerivAt.const_mul (b_cur k)
    have hd1 : HasDerivAt (fun br : ℝ ↦ ∑ k ∈ Finset.range K,
        Function.update b_cur r br k * asympOutageProb (Function.update b_cur r br) N P σ_sq k) _
        (b_cur r) := (hd1_head.add hd1_tail).congr_of_eventuallyEq (Eventually.of_forall fun br ↦ by
      dsimp only [Pi.add_apply]; rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hrK)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ by
        rw [asympOutageProb_update_of_le _ N P σ_sq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))])
        (Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1))]))
    exact (hd1.sub hd2).congr_deriv (by simp [hrK]; ring)
  · have hd1 : HasDerivAt (fun br : ℝ ↦ ∑ k ∈ Finset.range K,
        Function.update b_cur r br k * asympOutageProb (Function.update b_cur r br) N P σ_sq k) 0
        (b_cur r) := (hasDerivAt_const (b_cur r)
      (∑ k ∈ Finset.range K, b_cur k * asympOutageProb b_cur N P σ_sq k)).congr_of_eventuallyEq
      (Eventually.of_forall fun br ↦ Finset.sum_congr rfl fun k hk ↦ by
        have hkK := Finset.mem_range.mp hk
        rw [Function.update_of_ne (Nat.ne_of_lt (hkK.trans_le hKr)),
          asympOutageProb_update_of_le _ N P σ_sq (hkK.le.trans hKr)])
    refine (hd1.sub hd2).congr_deriv ?_
    rw [Finset.Ico_eq_empty (not_lt.mpr (hKr.trans (Nat.le_succ r)))]; simp [not_lt.mpr hKr]
/-- First-order Taylor tangency of `seScaRewardSurrogate` at `b_cur r`. -/
theorem hasDerivAt_seScaRewardSurrogate (b_cur N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (r : ℕ)
    (hN : ∀ j < K, 0 < N j) (hb : ∀ l < K, 0 < b_cur l) :
    HasDerivAt (seScaRewardSurrogate b_cur N P σ_sq K r)
      (deriv (fun br ↦ (∑ k ∈ Finset.range K, Function.update b_cur r br k *
          asympOutageProb (Function.update b_cur r br) N P σ_sq k) -
        (∑ k ∈ Finset.range K, Function.update b_cur r br k * asympOutageProb b_cur N P σ_sq K))
        (b_cur r)) (b_cur r) := by
  rw [(hasDerivAt_seFrozenReward b_cur N P σ_sq r hN hb).deriv]
  have hd1 := hasDerivAt_sum_update_mul b_cur r (min (r + 1) K) (asympOutageProb b_cur N P σ_sq)
    (b_cur r)
  have hd2 := hasDerivAt_sum_update_mul b_cur r K (fun _ ↦ asympOutageProb b_cur N P σ_sq K)
    (b_cur r)
  have hd3 : HasDerivAt (fun br : ℝ ↦ ∑ k ∈ Finset.Ico (r + 1) K, b_cur k *
        (asympOutageProb b_cur N P σ_sq k +
          deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r) *
            (br - b_cur r))) (∑ k ∈ Finset.Ico (r + 1) K, b_cur k *
        deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r))
      (b_cur r) := HasDerivAt.fun_sum fun k _ ↦ by
    let d := deriv (fun x ↦ asympOutageProb (Function.update b_cur r x) N P σ_sq k) (b_cur r)
    exact ((((hasDerivAt_id' (b_cur r)).sub_const (b_cur r)).const_mul d).const_add
      (asympOutageProb b_cur N P σ_sq k) |>.congr_deriv (mul_one d)).const_mul (b_cur k)
  refine (((hd1.sub hd2).add hd3).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [show (r < min (r + 1) K) ↔ r < K by omega]; split_ifs <;> ring
/-- SCA subproblem objective $\hat{\mathcal{R}}(\mathbf{b}_r) - \alpha \tilde{T}(\mathbf{b}_r)$. -/
def seScaSubproblemObj (b_cur N P : ℕ → ℝ) (σ_sq α : ℝ) (K r : ℕ) (br : ℝ) : ℝ :=
  seScaRewardSurrogate b_cur N P σ_sq K r br -
    α * expectedTime N (asympOutageProb (Function.update b_cur r br) N P σ_sq) K
/-- Definitional expansion of `seScaSubproblemObj`. -/
theorem seScaSubproblemObj_def (b_cur N P : ℕ → ℝ) (σ_sq α : ℝ) (K r : ℕ) (br : ℝ) :
    seScaSubproblemObj b_cur N P σ_sq α K r br = seScaRewardSurrogate b_cur N P σ_sq K r br -
      α * expectedTime N (asympOutageProb (Function.update b_cur r br) N P σ_sq) K := by rfl
/-- At `br = b_cur r`, `seScaSubproblemObj` coincides with `seDinkelbachObj`. -/
theorem seScaSubproblemObj_self (b_cur N P : ℕ → ℝ) (σ_sq α : ℝ) (K r : ℕ) :
    seScaSubproblemObj b_cur N P σ_sq α K r (b_cur r) = seDinkelbachObj b_cur N P σ_sq α K := by
  rw [seScaSubproblemObj_def, seScaRewardSurrogate_self, Function.update_eq_self,
    seDinkelbachObj_def]
/-- Concavity of the SE SCA subproblem objective `seScaSubproblemObj` on `[0, ∞)` for `0 ≤ α`. -/
theorem concaveOn_seScaSubproblemObj {b_cur N P : ℕ → ℝ} {σ_sq α : ℝ} (K r : ℕ)
    (hN : ∀ l < K, 0 < N l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq)
    (hb : ∀ l < K, l ≠ r → 0 ≤ b_cur l) (hα : 0 ≤ α) :
    ConcaveOn ℝ (Set.Ici 0) (seScaSubproblemObj b_cur N P σ_sq α K r) := by
  rw [show seScaSubproblemObj b_cur N P σ_sq α K r = fun br ↦
    seScaRewardSurrogate b_cur N P σ_sq K r br -
      α • expectedTime N (asympOutageProb (Function.update b_cur r br) N P σ_sq) K from
    funext fun _ ↦ by rw [seScaSubproblemObj_def, smul_eq_mul]]
  exact (concaveOn_seScaRewardSurrogate b_cur N P σ_sq K r).sub
    ((convexOn_expectedTime_asympOutageProb K r hN hP hσ hb).smul hα)

end Papers.arxiv_2310_10964
