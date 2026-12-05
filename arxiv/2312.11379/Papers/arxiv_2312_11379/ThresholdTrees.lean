module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2312_11379.LambertAsymptotics
public import Papers.arxiv_2312_11379.SubthresholdTrees
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lambert $W$ Threshold LFOR-`i`-Trees and Universal Power-Growth Profiles

$\Theta(h^{\lambda(T_h)})$ bounds and Lambert $W$ leaf-growth asymptotics for threshold
LFOR-`i`-trees, together with the open power-growth
profile class from Section 3.1 of Agnarsson, Alhajjar, and Dawkins
(`arXiv:2312.11379v1`), proved under standard Lean axioms.

## Main declarations

- In `Papers.arxiv_2312_11379.ORTree.IsLFORITree`:
  `isTheta_subtreeCount_of_isThresholdFunctionWith`,
  `exists_pos_forall_subtreeCount_of_isThresholdFunctionWith`, `lambert_threshold_asymptotics`
- `Papers.arxiv_2312_11379.exists_isLFORITree_lambert_threshold_witness`
- `Papers.arxiv_2312_11379.universalPowerGrowthProfiles`,
  `Papers.arxiv_2312_11379.const_mem_universalPowerGrowthProfiles`,
  `Papers.arxiv_2312_11379.two_pow_notMem_universalPowerGrowthProfiles`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`), Section 3.1:
- `\label{obs:alpha}`, `\label{cor:Lambert}` (lines 1458–1464, 1687–1699):
  `ORTree.IsLFORITree.isTheta_subtreeCount_of_isThresholdFunctionWith`,
  `ORTree.IsLFORITree.exists_pos_forall_subtreeCount_of_isThresholdFunctionWith`,
  `ORTree.IsLFORITree.lambert_threshold_asymptotics`,
  `exists_isLFORITree_lambert_threshold_witness`.
- `\label{qst:which-function}` (lines 1709–1715): `universalPowerGrowthProfiles`,
  `const_mem_universalPowerGrowthProfiles`, `two_pow_notMem_universalPowerGrowthProfiles`.

## Formalization Notes

`arxiv_ver1.tex`, `\label{cor:Lambert}`(ii) (lines 1693–1698): $\lfloor g_c^{-1}(n) \rfloor \sim
\lfloor \ln n / \ln(\ln n) \rfloor$ without $e^{-1}$ (`LambertAsymptotics.lean`); see
`ORTree.IsLFORITree.lambert_threshold_asymptotics`.
-/

public section

namespace Papers.arxiv_2312_11379

open Asymptotics Filter Real Set SimpleGraph
open scoped Topology

/-! ### Threshold Functions and Lambert $W$ Tree Asymptotics -/

namespace ORTree

/-- For any LFOR-`i`-tree `T` whose truncation leaf count satisfies $\lambda(T_h) = f^*(h)$ for
a threshold function $f$ with parameter $\alpha > 0$, the subtree count along jump predecessors
$h_i = f(i + 1) - 1$ satisfies $s(T_{h_i}) = \Theta(h_i^{\lambda(T_{h_i})})$, with the natural
lower-to-upper bound ratio converging to $e^{-\alpha}$. -/
theorem IsLFORITree.isTheta_subtreeCount_of_isThresholdFunctionWith {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) {f : ℕ → ℕ} {α : ℝ} (hf : IsThresholdFunctionWith f α)
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = mockInverse f h) :
    ((fun i : ℕ ↦ ((T.trunc (f (i + 1) - 1)).subtreeCount : ℝ)) =Θ[atTop]
      (fun i : ℕ ↦ ((f (i + 1) - 1 : ℕ) : ℝ) ^ (T.trunc (f (i + 1) - 1)).leafCount)) ∧
      Tendsto (fun i : ℕ ↦ (1 - (f i : ℝ) / (f (i + 1) : ℝ)) ^ i) atTop (𝓝 (Real.exp (-α))) := by
  obtain ⟨I, hI, hf_mono⟩ := hf.exists_strictMonoOn_Ici; rcases hf with ⟨hfpos, hα, htend⟩
  have hfi_lt : ∀ i ≥ I, f i < f (i + 1) := fun i hi ↦
    hf_mono hi (mem_Ici.mpr (by omega)) (by omega)
  have htend_atTop : Tendsto f atTop atTop := tendsto_atTop_of_strictMonoOn_Ici hf_mono
  have hdiv_zero : Tendsto (fun i : ℕ ↦ (f i : ℝ) / (f (i + 1) : ℝ)) atTop (𝓝 0) :=
    (htend.div_atTop tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 1).mono fun i hi ↦ by
        have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hi0])
  have hlog_ratio : Tendsto (fun i : ℕ ↦ (i : ℝ) * Real.log (1 - (f i : ℝ) / (f (i + 1) : ℝ)))
      atTop (𝓝 (-α)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Real.log_one, sub_zero, div_eq_inv_mul] using hd.tendsto_slope_zero
    have hneg : Tendsto (fun i : ℕ ↦ -((f i : ℝ) / (f (i + 1) : ℝ))) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hdiv_zero.neg,
        (eventually_ge_atTop 1).mono fun i hi ↦ neg_ne_zero.mpr
          (div_pos (Nat.cast_pos.mpr (hfpos i hi))
            (Nat.cast_pos.mpr (hfpos (i + 1) (by omega)))).ne'⟩
    have hcomp := (hslope.comp hneg).mul htend.neg; rw [one_mul] at hcomp
    refine hcomp.congr' ((eventually_ge_atTop 1).mono fun i hi ↦ ?_)
    have hfi0 : (f i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hfpos i hi))
    have hfi1_0 : (f (i + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hfpos (i + 1) (by omega)))
    dsimp only [Function.comp_def, Pi.neg_apply]; rw [← sub_eq_add_neg]; field_simp [hfi0, hfi1_0]
  have hpow_exp : Tendsto (fun i : ℕ ↦ (1 - (f i : ℝ) / (f (i + 1) : ℝ)) ^ i)
      atTop (𝓝 (Real.exp (-α))) :=
    ((Real.continuous_exp.tendsto (-α)).comp hlog_ratio).congr'
      ((hdiv_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun i hi ↦ by
        have hpos : 0 < 1 - (f i : ℝ) / (f (i + 1) : ℝ) := by linarith
        dsimp only [Function.comp_def]
        rw [← Real.log_rpow hpos, Real.exp_log (rpow_pos_of_pos hpos _), Real.rpow_natCast])
  have hlam_ev : ∀ᶠ i : ℕ in atTop,
      mockInverse f (f i) = i ∧ mockInverse f (f (i + 1) - 1) = i := by
    let M : ℕ := max (f 1) ((Finset.range (I + 1)).sup f)
    filter_upwards [eventually_ge_atTop I, htend_atTop.eventually_gt_atTop M] with i hiI hfiM
    have hlt := hfi_lt i hiI
    have h_eq : ∀ {h : ℕ}, f i ≤ h → h < f (i + 1) → mockInverse f h = i := fun {h} hlo hhi ↦ by
      have hf1_le : f 1 ≤ h := ((le_max_left _ _).trans hfiM.le).trans hlo
      rw [mockInverse_def, ite_eq_right_iff.mpr fun hlt1 ↦ absurd hlt1 (not_lt.mpr hf1_le)]
      have hub : ∀ j ∈ {j : ℕ | 1 ≤ j ∧ f j ≤ h}, j ≤ i := by
        rintro j ⟨_, hfj_le⟩; by_contra hgt; push Not at hgt
        have := hf_mono.monotoneOn (mem_Ici.mpr (by omega : I ≤ i + 1))
          (mem_Ici.mpr (by omega : I ≤ j)) (by omega); omega
      exact le_antisymm (csSup_le ⟨i, by omega, hlo⟩ hub) (le_csSup ⟨i, hub⟩ ⟨by omega, hlo⟩)
    exact ⟨h_eq le_rfl hlt, h_eq (by omega) (by omega)⟩
  have h1_mul : Tendsto (fun i : ℕ ↦ (i : ℝ) * (1 / (f (i + 1) : ℝ))) atTop (𝓝 0) :=
    (htend.div_atTop (tendsto_natCast_atTop_atTop.comp htend_atTop)).congr'
      ((eventually_ge_atTop 1).mono fun i hi ↦ by
        dsimp only [Function.comp_def]
        rw [div_right_comm, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hfpos i hi)).ne',
          mul_one_div])
  have hh_div_f := tendsto_pred_pow_div_pow_one
    ((eventually_ge_atTop 1).mono fun i hi ↦ hfpos (i + 1) (by omega)) h1_mul
  have hbounds := eventually_subtreeCount_div_fsucc_bounds hT
    ((eventually_ge_atTop I).mono hfi_lt) hlam_ev hL
  have hth_f : (fun i : ℕ ↦ ((T.trunc (f (i + 1) - 1)).subtreeCount : ℝ)) =Θ[atTop]
      (fun i : ℕ ↦ (f (i + 1) : ℝ) ^ i) := by
    refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound (Real.exp (-α) / 2)⁻¹ ?_⟩
    · filter_upwards [hbounds, eventually_ge_atTop 1] with i ⟨_, hhi⟩ _
      have hf1_pos : (0 : ℝ) < (f (i + 1) : ℝ) ^ i :=
        pow_pos (Nat.cast_pos.mpr (hfpos _ (by omega))) i
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hf1_pos.le, one_mul]
      exact (div_le_one hf1_pos).mp hhi
    · filter_upwards [hbounds, hpow_exp.eventually (lt_mem_nhds (half_lt_self (Real.exp_pos (-α)))),
        eventually_ge_atTop 1] with i ⟨hlo, _⟩ hexp_lo _
      have hf1_pos : (0 : ℝ) < (f (i + 1) : ℝ) ^ i :=
        pow_pos (Nat.cast_pos.mpr (hfpos _ (by omega))) i
      rw [Real.norm_of_nonneg hf1_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (le_inv_mul_iff₀ (half_pos (Real.exp_pos (-α)))).mpr
        ((le_div_iff₀ hf1_pos).mp (hexp_lo.le.trans hlo))
  refine ⟨hth_f.trans ((isEquivalent_of_tendsto_one hh_div_f).congr_left
    (hlam_ev.mono fun i ⟨_, hlam₂⟩ ↦ by
      dsimp only; rw [hL (f (i + 1) - 1), hlam₂])).symm.isTheta, hpow_exp⟩

/-- Explicit global positive constant bounds along every $i \ge 1$ when $f$ is strictly
increasing on $\{1, 2, \dots\}$ and satisfies `IsThresholdFunctionWith f α`. -/
theorem IsLFORITree.exists_pos_forall_subtreeCount_of_isThresholdFunctionWith {V : Type*}
    {T : ORTree V} (hT : T.IsLFORITree) {f : ℕ → ℕ} {α : ℝ}
    (hf : IsThresholdFunctionWith f α) (hmono : StrictMonoOn f (Ici 1))
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = mockInverse f h) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i ≥ 1,
      A * (((f (i + 1) - 1 : ℕ) : ℝ) ^ (T.trunc (f (i + 1) - 1)).leafCount) ≤
        ((T.trunc (f (i + 1) - 1)).subtreeCount : ℝ) ∧
      ((T.trunc (f (i + 1) - 1)).subtreeCount : ℝ) ≤
        B * (((f (i + 1) - 1 : ℕ) : ℝ) ^ (T.trunc (f (i + 1) - 1)).leafCount) := by
  classical
  have hf2 : 2 ≤ f 2 := by
    have h1 := hf.1 1 le_rfl
    have h12 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega : 1 ≤ 2)) (by omega : 1 < 2)
    omega
  obtain ⟨⟨hO₁, hO₂⟩, _⟩ := hT.isTheta_subtreeCount_of_isThresholdFunctionWith hf hL
  obtain ⟨B₀, hB₀, hB₀_ev⟩ := hO₁.exists_pos; obtain ⟨C₀, hC₀, hC₀_ev⟩ := hO₂.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB₀_ev.bound.and hC₀_ev.bound)
  let r : ℕ → ℝ := fun i ↦ ((T.trunc (f (i + 1) - 1)).subtreeCount : ℝ) /
    (((f (i + 1) - 1 : ℕ) : ℝ) ^ (T.trunc (f (i + 1) - 1)).leafCount)
  have hden_pos : ∀ i ≥ 1,
      0 < (((f (i + 1) - 1 : ℕ) : ℝ) ^ (T.trunc (f (i + 1) - 1)).leafCount) := fun i hi ↦ by
    have := hf2.trans (hmono.monotoneOn (mem_Ici.mpr (by omega : 1 ≤ 2))
      (mem_Ici.mpr (by omega : 1 ≤ i + 1)) (by omega : 2 ≤ i + 1))
    exact pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hr_pos : ∀ i ≥ 1, 0 < r i := fun i hi ↦ by
    have : Finite {v : V // T.level v ≤ f (i + 1) - 1} := hT.1.finite_level_le _
    exact div_pos (Nat.cast_pos.mpr (T.trunc (f (i + 1) - 1)).subtreeCount_pos) (hden_pos i hi)
  let SA : Finset ℝ := insert C₀⁻¹ ((Finset.Ico 1 N).image r)
  let SB : Finset ℝ := insert B₀ ((Finset.Ico 1 N).image r)
  let A : ℝ := SA.min' (Finset.insert_nonempty _ _)
  let B : ℝ := SB.max' (Finset.insert_nonempty _ _)
  have hA_pos : 0 < A := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx_im; · exact inv_pos.mpr hC₀
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx_im; exact hr_pos j (Finset.mem_Ico.mp hj).1
  refine ⟨A, B, hA_pos, hB₀.trans_le (Finset.le_max' SB B₀ (Finset.mem_insert_self _ _)),
    fun i hi ↦ ?_⟩
  by_cases hiN : N ≤ i
  · obtain ⟨h1, h2⟩ := hN i hiN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at h1 h2
    exact ⟨(mul_le_mul_of_nonneg_right (Finset.min'_le SA C₀⁻¹ (Finset.mem_insert_self _ _))
        (hden_pos i hi).le).trans ((inv_mul_le_iff₀ hC₀).mpr h2),
      h1.trans (mul_le_mul_of_nonneg_right (Finset.le_max' SB B₀ (Finset.mem_insert_self _ _))
        (hden_pos i hi).le)⟩
  · have hmem := Finset.mem_image_of_mem r (Finset.mem_Ico.mpr ⟨hi, not_le.mp hiN⟩)
    exact ⟨(le_div_iff₀ (hden_pos i hi)).mp
        (Finset.min'_le SA (r i) (Finset.mem_insert_of_mem hmem)),
      (div_le_iff₀ (hden_pos i hi)).mp
        (Finset.le_max' SB (r i) (Finset.mem_insert_of_mem hmem))⟩

/-- Combined Lambert $W$ threshold-tree asymptotics: for any LFOR-`i`-tree `T` with
$\lambda(T_h) = f^*(h)$ where $f$ is a threshold function, `T.width = ⊤`,
$s(T_h) = \Theta(h^{\lambda(T_h)})$ for infinitely many $h$, and for every $c > 0$,
$\lambda(T_n) \sim \lfloor g_c^{-1}(n) \rfloor \sim \lfloor \ln n / \ln(\ln n) \rfloor$. -/
theorem IsLFORITree.lambert_threshold_asymptotics {V : Type*} {T : ORTree V} (hT : T.IsLFORITree)
    {f : ℕ → ℕ} (hf : IsThresholdFunction f)
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = mockInverse f h) :
    T.width = ⊤ ∧
      IsThetaInfinitelyOften (fun h ↦ ((T.trunc h).subtreeCount : ℝ))
        (fun h ↦ (h : ℝ) ^ (T.trunc h).leafCount) ∧
      ∀ {c : ℝ}, 0 < c →
        ((fun n : ℕ ↦ ((T.trunc n).leafCount : ℝ)) ~[atTop]
          (fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ))) ∧
        ((fun n : ℕ ↦ ((T.trunc n).leafCount : ℝ)) ~[atTop]
          (fun n : ℕ ↦ (Int.floor (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) : ℝ))) := by
  refine ⟨hT.width_eq_top_of_tendsto_trunc_leafCount
      ((tendsto_mockInverse_atTop hf.tendsto_atTop).congr fun h ↦ (hL h).symm),
    ?_, fun hc ↦ ⟨(hf.isEquivalent_mockInverse_floor_stirlingExtInv hc).congr_left
        (Eventually.of_forall fun n ↦ by dsimp only; rw [hL n]),
      (hf.isEquivalent_mockInverse_floor_log_div_log_log).congr_left
        (Eventually.of_forall fun n ↦ by dsimp only; rw [hL n])⟩⟩
  rcases hf with ⟨α, hfα⟩
  obtain ⟨hth, _⟩ := hT.isTheta_subtreeCount_of_isThresholdFunctionWith hfα hL
  obtain ⟨I, _, hf_mono⟩ := hfα.exists_strictMonoOn_Ici
  rw [isThetaInfinitelyOften_iff]
  refine ⟨fun k ↦ f (k + (I + 1)) - 1, fun k₁ k₂ hlt ↦ ?_,
    hth.comp_tendsto (tendsto_add_atTop_nat I)⟩
  have h1 := hf_mono (mem_Ici.mpr (by omega : I ≤ k₁ + (I + 1)))
    (mem_Ici.mpr (by omega : I ≤ k₂ + (I + 1))) (by omega)
  have := hfα.1 (k₁ + (I + 1)) (by omega); dsimp only; omega

end ORTree

/-- Joint non-vacuity witness for `IsLFORITree.lambert_threshold_asymptotics`: the spine-attached
LFOR-`i`-tree `realizeLFORITree (mockInverse Nat.factorial)` satisfies all hypotheses and
conclusions with $f(n) = n!$. -/
theorem exists_isLFORITree_lambert_threshold_witness :
    ∃ (V : Type) (T : ORTree V),
      T.IsLFORITree ∧ (∀ h : ℕ, (T.trunc h).leafCount = mockInverse Nat.factorial h) ∧
        T.width = ⊤ ∧ IsThetaInfinitelyOften (fun h ↦ ((T.trunc h).subtreeCount : ℝ))
          (fun h ↦ (h : ℝ) ^ (T.trunc h).leafCount) ∧
        ∀ {c : ℝ}, 0 < c →
          ((fun n : ℕ ↦ ((T.trunc n).leafCount : ℝ)) ~[atTop]
            (fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ))) ∧
          ((fun n : ℕ ↦ ((T.trunc n).leafCount : ℝ)) ~[atTop]
            (fun n : ℕ ↦ (Int.floor (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) : ℝ))) := by
  let L : ℕ → ℕ := mockInverse Nat.factorial
  have hL0 : L 0 = 1 := mockInverse_zero strictMonoOn_factorial_Ici_one
  have hLmono : Monotone L := monotone_mockInverse strictMonoOn_factorial_Ici_one
  have hT := isLFORITree_realizeLFORITree L hL0 hLmono
  have hL := trunc_realizeLFORITree_leafCount L hL0 hLmono
  obtain ⟨hw, hth, hlam⟩ := hT.lambert_threshold_asymptotics isThresholdFunction_factorial hL
  exact ⟨_, _, hT, hL, hw, hth, hlam⟩

/-! ### Open Characterization Class for Universal Subsequence Power Growth -/

/-- Class of growth functions $g : \mathbb{N} \to \mathbb{R}$ such that every LFOR-`i`-tree `T`
with $\lambda(T_h) = \Theta(g(h))$ satisfies $s(T_h) \sim h^{\lambda(T_h)}$ for infinitely many
$h \in \mathbb{N}$. -/
def universalPowerGrowthProfiles : Set (ℕ → ℝ) :=
  {g | ∀ (V : Type) (T : ORTree V), T.IsLFORITree →
    ((fun h : ℕ ↦ ((T.trunc h).leafCount : ℝ)) =Θ[atTop] g) →
    AsymptoticallyEquivalentInfinitelyOften (fun h ↦ ((T.trunc h).subtreeCount : ℝ))
      (fun h ↦ (h : ℝ) ^ (T.trunc h).leafCount)}

/-- Unfolding equation for `universalPowerGrowthProfiles`. -/
theorem universalPowerGrowthProfiles_def :
    universalPowerGrowthProfiles =
      {g | ∀ (V : Type) (T : ORTree V), T.IsLFORITree →
        ((fun h : ℕ ↦ ((T.trunc h).leafCount : ℝ)) =Θ[atTop] g) →
        AsymptoticallyEquivalentInfinitelyOften (fun h ↦ ((T.trunc h).subtreeCount : ℝ))
          (fun h ↦ (h : ℝ) ^ (T.trunc h).leafCount)} := by rfl

/-- Membership characterization for `universalPowerGrowthProfiles`. -/
@[simp, grind =] theorem mem_universalPowerGrowthProfiles_iff {g : ℕ → ℝ} :
    g ∈ universalPowerGrowthProfiles ↔
      ∀ (V : Type) (T : ORTree V), T.IsLFORITree →
        ((fun h : ℕ ↦ ((T.trunc h).leafCount : ℝ)) =Θ[atTop] g) →
        AsymptoticallyEquivalentInfinitelyOften (fun h ↦ ((T.trunc h).subtreeCount : ℝ))
          (fun h ↦ (h : ℝ) ^ (T.trunc h).leafCount) := by rfl

/-- Every constant profile $h \mapsto c$ belongs to `universalPowerGrowthProfiles`. -/
theorem const_mem_universalPowerGrowthProfiles (c : ℝ) :
    (fun _ : ℕ ↦ c) ∈ universalPowerGrowthProfiles := by
  rw [mem_universalPowerGrowthProfiles_iff]
  intro V T hT hΘ
  obtain ⟨B, hB⟩ := hΘ.1.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB
  let M : ℕ := Nat.floor (B * ‖c‖)
  have hle_M : ∀ h : ℕ, (T.trunc h).leafCount ≤ M := fun h ↦ by
    have h1 := hN₀ (max h N₀) (le_max_right h N₀)
    rw [Real.norm_natCast] at h1
    exact (hT.monotone_trunc_leafCount (le_max_left h N₀)).trans (Nat.le_floor h1)
  classical
  let S : Finset ℕ := (Finset.Iic M).filter fun m ↦ ∃ h : ℕ, (T.trunc h).leafCount = m
  have hS0 : (T.trunc 0).leafCount ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hle_M 0), 0, rfl⟩
  let m : ℕ := S.max' ⟨_, hS0⟩
  obtain ⟨_, N, hN⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨_, hS0⟩)
  have hstab : ∀ h ≥ N, (T.trunc h).leafCount = m := fun h hh ↦ le_antisymm
    (Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hle_M h), h, rfl⟩))
    (by dsimp only [m]; rw [← hN]; exact hT.monotone_trunc_leafCount hh)
  rw [asymptoticallyEquivalentInfinitelyOften_iff]
  refine ⟨id, strictMono_id, ?_⟩
  have hbase_lo : Tendsto (fun h : ℕ ↦ ((h : ℝ) - (N : ℝ) + 1) / (h : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun h : ℕ ↦ 1 - ((N : ℝ) - 1) * ((h : ℝ))⁻¹) atTop
        (𝓝 (1 - ((N : ℝ) - 1) * 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    rw [mul_zero, sub_zero] at h1
    exact h1.congr' ((eventually_ge_atTop 1).mono fun h hh ↦ by
      have : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; field_simp; ring)
  have hlo : Tendsto (fun h : ℕ ↦ (((h : ℝ) - (N : ℝ) + 1) / (h : ℝ)) ^ m) atTop (𝓝 1) := by
    simpa only [one_pow] using hbase_lo.pow m
  have hbase_hi : Tendsto (fun h : ℕ ↦ ((h : ℝ) + 1) / (h : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun h : ℕ ↦ 1 + ((h : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    exact h1.congr' ((eventually_ge_atTop 1).mono fun h hh ↦ by
      have : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; field_simp)
  have hhi : Tendsto (fun h : ℕ ↦ (((h : ℝ) + 1) / (h : ℝ)) ^ m) atTop (𝓝 1) := by
    simpa only [one_pow] using hbase_hi.pow m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_ge_atTop (N + 1)).mono fun h hh ↦ ?_)
    ((eventually_ge_atTop (N + 1)).mono fun h hh ↦ ?_)
  · dsimp only [id]; rw [hstab h (by omega), div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnat := hT.pow_trunc_leafCount_le_subtreeCount (by omega : N ≤ h)
    rw [hN] at hnat
    have hsub : (h : ℝ) - (N : ℝ) + 1 = ((h - N + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : N ≤ h)]; push_cast; ring
    rw [hsub]; exact_mod_cast hnat
  · dsimp only [id]; rw [hstab h (by omega), div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnat := hT.subtreeCount_le_pow_trunc_leafCount h
    rw [hstab h (by omega)] at hnat
    exact_mod_cast hnat

private lemma karySubtreeCount_two_add_two_le (h : ℕ) :
    karySubtreeCount 2 h + 2 ≤ 4 ^ (2 ^ h) := by
  induction h with
  | zero => simp [karySubtreeCount_zero]
  | succ h ih =>
    rw [karySubtreeCount_succ, show 4 ^ (2 ^ (h + 1)) = (4 ^ (2 ^ h)) ^ 2 by rw [pow_succ, pow_mul]]
    have h4 : 4 ≤ 4 ^ (2 ^ h) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 4) (Nat.one_le_two_pow (n := h))
    have hle : karySubtreeCount 2 h + 1 ≤ 4 ^ (2 ^ h) - 1 := by omega
    have hsq : (karySubtreeCount 2 h + 1) ^ 2 + 2 ≤ (4 ^ (2 ^ h) - 1) ^ 2 + 2 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left hle 2) 2
    refine hsq.trans ?_
    obtain ⟨d, hd⟩ : ∃ d, 4 ^ (2 ^ h) = d + 4 := ⟨4 ^ (2 ^ h) - 4, by omega⟩
    rw [hd, Nat.add_sub_assoc (by omega : 1 ≤ 4)]
    nlinarith

/-- Exponential growth $h \mapsto 2^h$ does not belong to `universalPowerGrowthProfiles`, as
witnessed by the infinite binary tree `infiniteKaryORTree 2`. -/
theorem two_pow_notMem_universalPowerGrowthProfiles :
    (fun h : ℕ ↦ (2 : ℝ) ^ h) ∉ universalPowerGrowthProfiles := by
  rw [mem_universalPowerGrowthProfiles_iff]
  intro hmem
  let T := infiniteKaryORTree 2
  have hT : T.IsLFORITree := isLFORITree_infiniteKaryORTree (k := 2) (by decide)
  have hleaf : ∀ h : ℕ, (T.trunc h).leafCount = 2 ^ h := fun h ↦ by
    let e : T.levelSet h ≃ (perfectKaryORTree 2 h).levelSet h :=
      ⟨fun x ↦ ⟨⟨x.1, by
          have hx := x.2; rw [ORTree.mem_levelSet_iff, level_infiniteKaryORTree] at hx
          exact hx.le⟩, by
          have hx := x.2; rw [ORTree.mem_levelSet_iff, level_infiniteKaryORTree] at hx
          rw [ORTree.mem_levelSet_iff, level_perfectKaryORTree]; exact hx⟩,
        fun y ↦ ⟨y.1.1, by
          have hy := y.2; rw [ORTree.mem_levelSet_iff, level_perfectKaryORTree] at hy
          rw [ORTree.mem_levelSet_iff]; dsimp only [T]; rw [level_infiniteKaryORTree]; exact hy⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
    rw [hT.trunc_leafCount_eq h, Nat.card_congr e, natCard_levelSet_perfectKaryORTree 2 le_rfl]
  have hΘ : (fun h : ℕ ↦ ((T.trunc h).leafCount : ℝ)) =Θ[atTop] (fun h : ℕ ↦ (2 : ℝ) ^ h) :=
    EventuallyEq.isTheta (Eventually.of_forall fun h ↦ by
      simp only [hleaf h, Nat.cast_pow, Nat.cast_ofNat])
  obtain ⟨n, hn, ht⟩ := (asymptoticallyEquivalentInfinitelyOften_iff).mp (hmem _ T hT hΘ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
  let i := max N 8
  have hi8 : 8 ≤ n i := (le_max_right N 8).trans (hn.id_le i)
  have hgt : (3 / 4 : ℝ) < ((T.trunc (n i)).subtreeCount : ℝ) /
      (n i : ℝ) ^ (T.trunc (n i)).leafCount := hN i (le_max_left N 8)
  have hle : ((T.trunc (n i)).subtreeCount : ℝ) /
      (n i : ℝ) ^ (T.trunc (n i)).leafCount ≤ 1 / 2 := by
    rw [trunc_infiniteKaryORTree_subtreeCount, hleaf (n i)]
    have h1 : (karySubtreeCount 2 (n i) : ℝ) ≤ (4 : ℝ) ^ (2 ^ n i) := by
      exact_mod_cast (Nat.le_add_right _ 2).trans (karySubtreeCount_two_add_two_le (n i))
    have h2 : (4 : ℝ) ^ (2 ^ n i) / (n i : ℝ) ^ (2 ^ n i) ≤ (1 / 2 : ℝ) ^ (2 ^ n i) := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : (8 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hi8
      rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : (1 / 2 : ℝ) ^ (2 ^ n i) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_two_pow (n := n i))
    exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans h2).trans (by simpa using h3)
  linarith

end Papers.arxiv_2312_11379
