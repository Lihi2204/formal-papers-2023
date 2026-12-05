module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.ExplicitFrequency

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Endpoint Analysis

This module completes the formalization of Dajani and Sanderson (arXiv:2301.08623) by combining all
previous components into the main theorems of the paper and the remaining Subsection 3.3 results:
- `main_measure_thm`: Theorem 1.1 (`main_measure_thm`), giving uniqueness, ergodicity, and Lebesgue
  equivalence of `μ_α` for `α ∈ (1, β]`, the countable disjoint open cover `{I_d}_{d ∈ ℳ}` of
  `[1, β]` of full measure, and the step-function density representation for `g_α` on each `I_d`
  with uniformly bounded number of jump points `≤ 4 * d.length`.
- `freq_func_bdd_lem`: Lemma 3.6 (`freq_func_bdd_lem`), showing `f_S(α) ≤ 4 / 5` when `𝔫(d) = 1`
  with equality if and only if `d ≺ 1 (w_2 w_0)^∞`.
- `matchingInterval_subset_gt_threshold`, `matchingInterval_subset_lt_threshold`, and
  `not_hasSMatching_half_add_inv_β`: threshold separation around the non-matching parameter
  `1 / 2 + 1 / β`.
- `max_of_freq_funcs`: Theorem 3.7 (`max_of_freq_funcs`), proving that `f_S` and `f_T` attain their
  global maxima `4 / 5` and `3 / 4` on the maximal interval `[1 / 2 + 1 / β, 1 + 1 / β^2]`.
- `main_freq_thm`: Theorem 1.2 (`main_freq_thm`), combining Birkhoff's ergodic theorem for generic
  `T_α`-expansions, continuity of `f_T`, maximal frequency `3 / 4` on the maximal interval
  `[1 / 2 + 1 / β, 1 + 1 / β^2]`, and the monotonicity trichotomy on every matching interval `I_d`.
- `erratum_psiWord_1001_not_propertyM`: boundary counterexample documenting the scope typo in the
  second sentence of Proposition 2.23 (`cacscades_preserve_prop_M`, line 772).

## Source correspondence
Compiled LaTeX lines 78–84 (`main_measure_thm`, `main_freq_thm`), lines 765–773
(`cacscades_preserve_prop_M`), lines 909–916 (proof of `main_measure_thm`), and lines 1111–1328
(`freq_func_bdd_lem`, `max_of_freq_funcs`, proof of `main_freq_thm`) of
`arXiv:2301.08623`
`ergodic_properties_of_a_parameterised_family_of_symmetric_golden_maps.tex` (arXiv:2301.08623v1).

## Formalization notes
See `README.md` (`## Formalization Notes`) for Proposition 2.23 boundary scope
(`erratum_psiWord_1001_not_propertyM`), Corollary 2.4 at `α = β`
(`erratum_S_alpha_matching_hole_beta`), and the signed-word valuation order remark
(`wordVal_signed_counterexample`).
-/

public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Theorem 1.1 (`main_measure_thm`): Invariant measures and step-function densities -/

private lemma sum_fin_two_mul (m : ℕ) (g : ℕ → ℝ) :
    (∑ i : Fin (2 * m), g i.1) = ∑ t ∈ Finset.range m, (g (2 * t) + g (2 * t + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : ∑ i : Fin (2 * (m + 1)), g i.1 = ∑ i : Fin (2 * m + 1 + 1), g i.1 :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
    rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ih' : ∑ i : Fin (2 * m), g i.1 = ∑ t ∈ Finset.range m, (g (2 * t) + g (2 * t + 1)) :=
      ih
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih', Finset.sum_range_succ]
    ring

private lemma indicator_Ico_div_β (a b x : ℝ) :
    (Ico a b).indicator (1 : ℝ → ℝ) (x / β) = (Ico (β * a) (β * b)).indicator (1 : ℝ → ℝ) x := by
  have hiff : x / β ∈ Ico a b ↔ x ∈ Ico (β * a) (β * b) := by
    simp only [mem_Ico, le_div_iff₀' β_pos, div_lt_iff₀' β_pos]
  by_cases hx : x ∈ Ico (β * a) (β * b)
  · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]; rfl
  · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx]

private lemma gDensity_step_rep {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) :
    ∃ (coeffs lefts rights : Fin (2 * d.length) → ℝ),
      (∀ x : ℝ, gDensity α x =
        ∑ i : Fin (2 * d.length), coeffs i * (Ico (lefts i) (rights i)).indicator 1 x) ∧
      (∃ pts : Finset ℝ, pts.card ≤ 4 * d.length ∧
        ∀ x ∉ (pts : Set ℝ), ∀ᶠ y in 𝓝 x, gDensity α y = gDensity α x) := by
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hαIoc.1.le, hαIoc.2⟩
  have hα1 : α ≠ 1 := ne_of_gt hαIoc.1
  obtain ⟨_, _, _, hm⟩ := I_d_determines_expansions hd hα
  let k : ℝ := 1 / (normConst α * (β * (nuMeasure α).real J_zero))
  let c : ℕ → ℝ := fun i => k * (1 / β ^ (i / 2 + 1))
  let l : ℕ → ℝ := fun i => if i % 2 = 0 then β * (S α)^[i / 2] (-1) else β * (S α)^[i / 2] (1 - α)
  let r : ℕ → ℝ := fun i => if i % 2 = 0 then β * (S α)^[i / 2] (α - 1) else β * (S α)^[i / 2] 1
  let coeffs : Fin (2 * d.length) → ℝ := fun i => c i.1
  let lefts : Fin (2 * d.length) → ℝ := fun i => l i.1
  let rights : Fin (2 * d.length) → ℝ := fun i => r i.1
  have hrep : ∀ x : ℝ, gDensity α x =
      ∑ i : Fin (2 * d.length), coeffs i * (Ico (lefts i) (rights i)).indicator 1 x := by
    intro x
    have hsum : ∑ i : Fin (2 * d.length), coeffs i * (Ico (lefts i) (rights i)).indicator 1 x =
        ∑ t ∈ Finset.range d.length,
          (c (2 * t) * (Ico (l (2 * t)) (r (2 * t))).indicator 1 x +
            c (2 * t + 1) * (Ico (l (2 * t + 1)) (r (2 * t + 1))).indicator 1 x) :=
      sum_fin_two_mul d.length (fun i => c i * (Ico (l i) (r i)).indicator 1 x)
    rw [hsum, gDensity_def, ite_eq_right hα1, fDensity_def, ite_eq_right hα1,
      fUnnorm_eq_finset_sum_of_matching hαIcc hm (x / β)]
    have hconst : (1 / normConst α) *
        (∑ t ∈ Finset.range d.length, (1 / β ^ (t + 1)) * hTerm α t (x / β)) /
          (β * (nuMeasure α).real J_zero) =
        k * ∑ t ∈ Finset.range d.length, (1 / β ^ (t + 1)) * hTerm α t (x / β) := by
      dsimp only [k]; ring
    rw [hconst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h2t_div : (2 * t) / 2 = t := by omega
    have h2t_mod : (2 * t) % 2 = 0 := by omega
    have h2t1_div : (2 * t + 1) / 2 = t := by omega
    have h2t1_mod : (2 * t + 1) % 2 ≠ 0 := by omega
    simp only [c, l, r, h2t_div, h2t_mod, h2t1_div, ite_eq_right h2t1_mod, ↓reduceIte]
    rw [hTerm_def, indicator_Ico_div_β, indicator_Ico_div_β]
    ring
  let pts : Finset ℝ := Finset.univ.image lefts ∪ Finset.univ.image rights
  have hcard : pts.card ≤ 4 * d.length := by
    calc pts.card ≤ (Finset.univ.image lefts).card + (Finset.univ.image rights).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin (2 * d.length))).card +
            (Finset.univ : Finset (Fin (2 * d.length))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 4 * d.length := by simp; omega
  refine ⟨coeffs, lefts, rights, hrep, pts, hcard, fun x hx => ?_⟩
  have hx_ne (i : Fin (2 * d.length)) : x ≠ lefts i ∧ x ≠ rights i := by
    simp only [pts, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range, not_or, not_exists] at hx
    exact ⟨fun h => hx.1 i h.symm, fun h => hx.2 i h.symm⟩
  let U : Fin (2 * d.length) → Set ℝ := fun i =>
    if x < lefts i then Iio (lefts i)
    else if x < rights i then Ioo (lefts i) (rights i)
    else Ioi (rights i)
  have hU_open (i : Fin (2 * d.length)) : IsOpen (U i) := by
    dsimp only [U]; split_ifs
    · exact isOpen_Iio
    · exact isOpen_Ioo
    · exact isOpen_Ioi
  have hU_mem (i : Fin (2 * d.length)) : x ∈ U i := by
    dsimp only [U]
    have hne := hx_ne i
    by_cases h1 : x < lefts i
    · simp only [h1, ↓reduceIte]; exact h1
    · push Not at h1
      have hgt1 : lefts i < x := lt_of_le_of_ne h1 hne.1.symm
      by_cases h2 : x < rights i
      · simp only [not_lt.mpr h1, ↓reduceIte, h2]; exact ⟨hgt1, h2⟩
      · push Not at h2
        have hgt2 : rights i < x := lt_of_le_of_ne h2 hne.2.symm
        simp only [not_lt.mpr h1, not_lt.mpr h2, ↓reduceIte]; exact hgt2
  have hU_const (i : Fin (2 * d.length)) {y : ℝ} (hy : y ∈ U i) :
      (Ico (lefts i) (rights i)).indicator (1 : ℝ → ℝ) y =
        (Ico (lefts i) (rights i)).indicator (1 : ℝ → ℝ) x := by
    dsimp only [U] at hy
    by_cases h1 : x < lefts i
    · simp only [h1, ↓reduceIte, mem_Iio] at hy
      rw [indicator_of_notMem (fun (h : x ∈ Ico (lefts i) (rights i)) => h1.not_ge h.1),
        indicator_of_notMem (fun (h : y ∈ Ico (lefts i) (rights i)) => hy.not_ge h.1)]
    · push Not at h1
      by_cases h2 : x < rights i
      · simp only [not_lt.mpr h1, ↓reduceIte, h2, mem_Ioo] at hy
        rw [indicator_of_mem (show x ∈ Ico (lefts i) (rights i) from ⟨h1, h2⟩),
          indicator_of_mem (show y ∈ Ico (lefts i) (rights i) from ⟨hy.1.le, hy.2⟩)]; rfl
      · push Not at h2
        simp only [not_lt.mpr h1, not_lt.mpr h2, ↓reduceIte, mem_Ioi] at hy
        rw [indicator_of_notMem (fun (h : x ∈ Ico (lefts i) (rights i)) => h2.not_gt h.2),
          indicator_of_notMem (fun (h : y ∈ Ico (lefts i) (rights i)) => hy.le.not_gt h.2)]
  have hV_open : IsOpen (⋂ i : Fin (2 * d.length), U i) :=
    isOpen_iInter_of_finite hU_open
  have hV_mem : x ∈ ⋂ i : Fin (2 * d.length), U i := mem_iInter.mpr hU_mem
  filter_upwards [hV_open.mem_nhds hV_mem] with y hy
  rw [hrep y, hrep x]
  exact Finset.sum_congr rfl fun i _ => congrArg (coeffs i * ·) (hU_const i (mem_iInter.mp hy i))

private lemma matchingInterval_subset_Icc' {d : List ℤ} (hd : HasPropertyM d) :
    matchingInterval d ⊆ Icc (1 : ℝ) β :=
  fun _ h => let h' := (I_delta_nonempty_etc hd).2 h; ⟨h'.1.le, h'.2⟩

/-- (`main_measure_thm`): for every `α ∈ (1, β]`, `μ_α` is the unique (hence ergodic) absolutely
continuous `T_α`-invariant probability measure and is equivalent to Lebesgue measure on `[-1, 1]`;
moreover, `{I_d}_{d ∈ ℳ}` is a countable collection of pairwise disjoint open subintervals of
`[1, β]` of full Lebesgue measure such that for fixed `d ∈ ℳ`, every `g_α` with `α ∈ I_d` is a
step function of at most `2 * d.length` intervals (`≤ 4 * d.length` jump points). -/
theorem main_measure_thm :
    (∀ α ∈ Ioc (1 : ℝ) β,
      IsProbabilityMeasure (muMeasure α) ∧
      MeasurePreserving (T α) (muMeasure α) (muMeasure α) ∧
      Ergodic (T α) (muMeasure α) ∧
      (muMeasure α ≪ volume.restrict (Icc (-1 : ℝ) 1) ∧
        volume.restrict (Icc (-1 : ℝ) 1) ≪ muMeasure α) ∧
      (∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
        MeasurePreserving (T α) ρ ρ → ρ ≪ volume.restrict (Icc (-1 : ℝ) 1) →
        ρ = muMeasure α)) ∧
    {d : List ℤ | HasPropertyM d}.Countable ∧
    {d : List ℤ | HasPropertyM d}.PairwiseDisjoint matchingInterval ∧
    (∀ d : List ℤ, HasPropertyM d →
      IsOpen (((↑) : Icc (1 : ℝ) β → ℝ) ⁻¹' matchingInterval d) ∧
        matchingInterval d ⊆ Icc (1 : ℝ) β) ∧
    volume (Icc (1 : ℝ) β \ ⋃ (d : List ℤ) (_ : HasPropertyM d), matchingInterval d) = 0 ∧
    (∀ d : List ℤ, HasPropertyM d → ∀ α ∈ matchingInterval d,
      ∃ (coeffs lefts rights : Fin (2 * d.length) → ℝ),
        (∀ x : ℝ, gDensity α x =
          ∑ i : Fin (2 * d.length), coeffs i * (Ico (lefts i) (rights i)).indicator 1 x) ∧
        (∃ pts : Finset ℝ, pts.card ≤ 4 * d.length ∧
          ∀ x ∉ (pts : Set ℝ), ∀ᶠ y in 𝓝 x, gDensity α y = gDensity α x)) :=
  ⟨fun _ hα => mu_alpha_thm hα, countable_propertyM, pairwiseDisjoint_matchingInterval,
    fun _ hd => ⟨isOpen_subspace_matchingInterval hd,
      fun _ hα => matchingInterval_subset_Icc' hd hα⟩,
    volume_Icc_diff_biUnion_matchingInterval, fun _ hd _ hα => gDensity_step_rep hd hα⟩

/-! ### Lemma 3.6 (`freq_func_bdd_lem`) and threshold separation around `1/2 + 1/β` -/

/-- (`freq_func_bdd_lem`): if `d ∈ ℳ` satisfies `𝔫(d) = 1` and `α ∈ I_d`, then `f_S(α) ≤ 4 / 5`,
with equality if and only if `d ≺ 1 (w_2 w_0)^∞`. -/
theorem freq_func_bdd_lem {d : List ℤ} (hd : HasPropertyM d) (hn : nCount d = 1) {α : ℝ}
    (hα : α ∈ matchingInterval d) :
    freqS α ≤ 4 / 5 ∧ (freqS α = 4 / 5 ↔ seqLt (padZero d) altW2W0Seq) := by
  rw [(freq_const_of_nCount_eq_one hd hn hα).1]
  exact ⟨freq_formula_le_four_fifths hd hn, freq_formula_eq_four_fifths_iff hd hn⟩

private lemma seqLt_one_zero_altW2W0Seq : seqLt (padZero [1, 0]) altW2W0Seq := by
  refine ⟨2, fun j hj => ?_, by decide⟩
  interval_cases j <;> rfl

/-- Threshold separation (above): if `d ∈ ℳ` and `d ≺ 1 (w_2 w_0)^∞`, then
`1 / 2 + 1 / β < α_d^-` and `I_d ⊆ (1 / 2 + 1 / β, ∞)`. -/
theorem matchingInterval_subset_gt_threshold {d : List ℤ} (hd : HasPropertyM d)
    (hlt : seqLt (padZero d) altW2W0Seq) :
    1 / 2 + 1 / β < alphaMinus d ∧ matchingInterval d ⊆ Ioi (1 / 2 + 1 / β) := by
  by_cases h10 : d = [1, 0]
  · subst h10
    have hlt' : 1 / 2 + 1 / β < alphaMinus [1, 0] := by
      rw [alphaMinus_def]; simp only [↓reduceIte]
      exact half_add_inv_β_lt.trans (one_add_inv_β_pow_four_lt.trans one_add_inv_β_cube_lt)
    refine ⟨hlt', fun α hα => ?_⟩
    rw [matchingInterval_one_zero] at hα
    exact hlt'.trans (by simpa [alphaMinus_def] using hα.1)
  · obtain ⟨n, hn, _, hv_lt, hthresh_lt, hinv_lt⟩ := exists_witnessWord_of_seqLt hd hlt
    let w := witnessWord n
    have hw : HasPropertyM w := hasPropertyM_witnessWord hn
    have hw_ne : w ≠ [1, 0] := (isUnexceptionalM_witnessWord hn).2.1
    have hdw : d ≠ w := fun h => by rw [h] at hv_lt; exact lt_irrefl _ hv_lt
    have hw_mem : 1 / wordVal w ∈ matchingInterval w := by
      rw [matchingInterval_def, ite_eq_right hw_ne]
      exact alphaMinus_lt_inv_wordVal_lt_alphaPlus hw.1 hw_ne
    have hd_mem : 1 / wordVal d ∈ matchingInterval d := by
      rw [matchingInterval_def, ite_eq_right h10]
      exact alphaMinus_lt_inv_wordVal_lt_alphaPlus hd.1 h10
    have hdisj := pairwiseDisjoint_matchingInterval hw hd hdw.symm
    have hle_am : 1 / wordVal w ≤ alphaMinus d := by
      by_contra hgt; push Not at hgt
      have hmem_d : 1 / wordVal w ∈ matchingInterval d := by
        rw [matchingInterval_def, ite_eq_right h10, mem_Ioo]
        exact ⟨hgt, hinv_lt.trans (by
          rw [matchingInterval_def, ite_eq_right h10, mem_Ioo] at hd_mem; exact hd_mem.2)⟩
      exact (Set.disjoint_left.mp hdisj hw_mem) hmem_d
    have ham_gt : 1 / 2 + 1 / β < alphaMinus d := hthresh_lt.trans_le hle_am
    refine ⟨ham_gt, fun α hα => ?_⟩
    rw [matchingInterval_def, ite_eq_right h10, mem_Ioo] at hα
    exact ham_gt.trans hα.1

/-- Threshold separation (below): if `d ∈ ℳ` and `¬(d ≺ 1 (w_2 w_0)^∞)`, then `d ≠ [1, 0]`,
`α_d^+ ≤ 1 / 2 + 1 / β`, and `I_d ⊆ (-∞, 1 / 2 + 1 / β)`. -/
theorem matchingInterval_subset_lt_threshold {d : List ℤ} (hd : HasPropertyM d)
    (hge : ¬seqLt (padZero d) altW2W0Seq) :
    d ≠ [1, 0] ∧ alphaPlus d ≤ 1 / 2 + 1 / β ∧ matchingInterval d ⊆ Iio (1 / 2 + 1 / β) := by
  have hd_ne : d ≠ [1, 0] := fun h => hge (h ▸ seqLt_one_zero_altW2W0Seq)
  have hthresh := (threshold_gt_of_not_seqLt hd hge).2
  have hd_mem : 1 / wordVal d ∈ matchingInterval d := by
    rw [matchingInterval_def, ite_eq_right hd_ne]
    exact alphaMinus_lt_inv_wordVal_lt_alphaPlus hd.1 hd_ne
  have hle_w (n : ℕ) : alphaPlus d ≤ 1 / wordVal (witnessWord (n + 1)) := by
    let w := witnessWord (n + 1)
    have hw : HasPropertyM w := hasPropertyM_witnessWord (by omega)
    have hw_ne : w ≠ [1, 0] := (isUnexceptionalM_witnessWord (by omega)).2.1
    have hdw : d ≠ w := fun h => hge (h ▸ seqLt_witnessWord_altW2W0Seq (n + 1))
    have hw_mem : 1 / wordVal w ∈ matchingInterval w := by
      rw [matchingInterval_def, ite_eq_right hw_ne]
      exact alphaMinus_lt_inv_wordVal_lt_alphaPlus hw.1 hw_ne
    have hdisj := pairwiseDisjoint_matchingInterval hd hw hdw
    have hv_w : 1 / 2 + 1 / β < 1 / wordVal w := by
      rw [← inv_seqVal_altW2W0Seq]
      have hw_pos : 0 < wordVal w := by
        linarith [wordVal_ge_inv_β_add_end hw.1 hw_ne, inv_β_pos,
          div_pos (pow_pos β_pos (1 - (w.getLastD 0).toNat)) (pow_pos β_pos w.length)]
      exact one_div_lt_one_div_of_lt hw_pos (wordVal_witnessWord_lt (n + 1))
    by_contra hlt; push Not at hlt
    have hmem_d : 1 / wordVal w ∈ matchingInterval d := by
      rw [matchingInterval_def, ite_eq_right hd_ne, mem_Ioo]
      exact ⟨by
        rw [matchingInterval_def, ite_eq_right hd_ne, mem_Ioo] at hd_mem
        exact hd_mem.1.trans (hthresh.trans hv_w), hlt⟩
    exact (Set.disjoint_left.mp hdisj hmem_d) hw_mem
  have htend : Tendsto (fun n : ℕ => 1 / wordVal (witnessWord (n + 1))) atTop
      (𝓝 (1 / 2 + 1 / β)) :=
    tendsto_inv_wordVal_witnessWord.comp (tendsto_add_atTop_nat 1)
  have hap_le : alphaPlus d ≤ 1 / 2 + 1 / β :=
    ge_of_tendsto htend (Eventually.of_forall hle_w)
  refine ⟨hd_ne, hap_le, fun α hα => ?_⟩
  rw [matchingInterval_def, ite_eq_right hd_ne, mem_Ioo] at hα
  exact hα.2.trans_le hap_le

/-- The threshold parameter `1 / 2 + 1 / β` is a non-matching parameter. -/
theorem not_hasSMatching_half_add_inv_β : ¬HasSMatching (1 / 2 + 1 / β) := by
  intro hm
  have hmem : 1 / 2 + 1 / β ∈ {α ∈ Icc (1 : ℝ) β | HasSMatching α} :=
    ⟨⟨one_lt_half_add_inv_β.le, (half_add_inv_β_lt.trans
      (one_add_inv_β_pow_four_lt.trans (one_add_inv_β_cube_lt.trans
        one_add_inv_β_sq_lt_β))).le⟩, hm⟩
  rw [matching_set_eq_biUnion, mem_iUnion] at hmem
  obtain ⟨d, hd_mem⟩ := hmem
  rw [mem_iUnion] at hd_mem
  obtain ⟨hd, hαd⟩ := hd_mem
  by_cases hlt : seqLt (padZero d) altW2W0Seq
  · exact absurd ((matchingInterval_subset_gt_threshold hd hlt).2 hαd) (lt_irrefl _)
  · exact absurd ((matchingInterval_subset_lt_threshold hd hlt).2.2 hαd) (lt_irrefl _)

/-! ### Theorem 3.7 (`max_of_freq_funcs`) and Theorem 1.2 (`main_freq_thm`) -/

private lemma freqT_le_three_fourths_iff {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    freqT α ≤ 3 / 4 ↔ freqS α ≤ 4 / 5 := by
  have hs := freqS_pos hα
  rw [freqT_eq hα]
  constructor
  · intro h
    have hdiv : 5 / 4 ≤ 1 / freqS α := by linarith
    have hmul := (le_div_iff₀ hs).mp hdiv
    linarith
  · intro h
    have hdiv : 5 / 4 ≤ 1 / freqS α := (le_div_iff₀ hs).mpr (by linarith)
    linarith

private lemma freqT_eq_three_fourths_iff {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    freqT α = 3 / 4 ↔ freqS α = 4 / 5 := by
  have hs := freqS_pos hα
  rw [freqT_eq hα]
  constructor
  · intro h
    have hdiv : 1 / freqS α = 5 / 4 := by linarith
    have hmul := (div_eq_iff hs.ne').mp hdiv
    linarith
  · intro h; rw [h]; norm_num

private lemma freqT_lt_three_fourths_iff {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    freqT α < 3 / 4 ↔ freqS α < 4 / 5 := by
  simp only [lt_iff_le_and_ne, ne_eq, freqT_le_three_fourths_iff hα, freqT_eq_three_fourths_iff hα]

private lemma eq_const_on_Icc_of_continuousOn_Ioo' {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hIoo : ∀ x ∈ Ioo a b, f x = c) :
    ∀ x ∈ Icc a b, f x = c := by
  have hlim_a : f a = c := by
    let u : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 2)
    have hu_mem (n : ℕ) : u n ∈ Ioo a b := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hn
      exact ⟨by linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < (n : ℝ) + 2)],
        by linarith⟩
    have hu_tend : Tendsto u atTop (𝓝 a) := by
      have hdiv : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add hdiv
    have hfa := (hcont a ⟨le_rfl, hab.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))
    exact tendsto_nhds_unique hfa
      (tendsto_const_nhds.congr fun n => (hIoo (u n) (hu_mem n)).symm)
  have hlim_b : f b = c := by
    let v : ℕ → ℝ := fun n => b - (b - a) / ((n : ℝ) + 2)
    have hv_mem (n : ℕ) : v n ∈ Ioo a b := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hn
      exact ⟨by linarith,
        by linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hv_tend : Tendsto v atTop (𝓝 b) := by
      have hdiv : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [v] using tendsto_const_nhds.sub hdiv
    have hfb := (hcont b ⟨hab.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_tend
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hv_mem n)))
    exact tendsto_nhds_unique hfb
      (tendsto_const_nhds.congr fun n => (hIoo (v n) (hv_mem n)).symm)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact hlim_a
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact hlim_b
    · exact hIoo x ⟨hax, hxb⟩

private lemma le_max_on_Ioo_of_continuous_mono {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hmono : (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = f y) ∨
      StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b))
    (hfa : f a ≤ c) (hfb : f b ≤ c) :
    ∀ x ∈ Ioo a b, f x ≤ c := by
  intro x hx
  rcases hmono with hconst | hinc | hdec
  · let u : ℕ → ℝ := fun n => a + (x - a) / ((n : ℝ) + 2)
    have hu_mem (n : ℕ) : u n ∈ Ioo a b := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (x - a) / ((n : ℝ) + 2) < x - a := div_lt_self (sub_pos.mpr hx.1) hn
      exact ⟨by linarith [div_pos (sub_pos.mpr hx.1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)],
        by linarith [hx.2]⟩
    have hu_tend : Tendsto u atTop (𝓝 a) := by
      have hdiv : Tendsto (fun n : ℕ => (x - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add hdiv
    have htend := (hcont a ⟨le_rfl, hab.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))
    have hfx := tendsto_nhds_unique htend
      (tendsto_const_nhds.congr fun n => hconst x hx (u n) (hu_mem n))
    linarith
  · let v : ℕ → ℝ := fun n => b - (b - x) / ((n : ℝ) + 2)
    have hv_mem (n : ℕ) : v n ∈ Ioo a b := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - x) / ((n : ℝ) + 2) < b - x := div_lt_self (sub_pos.mpr hx.2) hn
      exact ⟨by linarith [hx.1],
        by linarith [div_pos (sub_pos.mpr hx.2) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hv_x (n : ℕ) : x < v n := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - x) / ((n : ℝ) + 2) < b - x := div_lt_self (sub_pos.mpr hx.2) hn
      linarith
    have hv_tend : Tendsto v atTop (𝓝 b) := by
      have hdiv : Tendsto (fun n : ℕ => (b - x) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [v] using tendsto_const_nhds.sub hdiv
    have htend := (hcont b ⟨hab.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_tend
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hv_mem n)))
    have hle : f x ≤ f b :=
      ge_of_tendsto htend (Eventually.of_forall fun n => (hinc hx (hv_mem n) (hv_x n)).le)
    exact hle.trans hfb
  · let u : ℕ → ℝ := fun n => a + (x - a) / ((n : ℝ) + 2)
    have hu_mem (n : ℕ) : u n ∈ Ioo a b := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (x - a) / ((n : ℝ) + 2) < x - a := div_lt_self (sub_pos.mpr hx.1) hn
      exact ⟨by linarith [div_pos (sub_pos.mpr hx.1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)],
        by linarith [hx.2]⟩
    have hu_x (n : ℕ) : u n < x := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (x - a) / ((n : ℝ) + 2) < x - a := div_lt_self (sub_pos.mpr hx.1) hn
      linarith
    have hu_tend : Tendsto u atTop (𝓝 a) := by
      have hdiv : Tendsto (fun n : ℕ => (x - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add hdiv
    have htend := (hcont a ⟨le_rfl, hab.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))
    have hle : f x ≤ f a :=
      ge_of_tendsto htend (Eventually.of_forall fun n => (hdec (hu_mem n) hx (hu_x n)).le)
    exact hle.trans hfa

private lemma freqS_eq_four_fifths_on_pow4_to_sq :
    ∀ α ∈ Icc (1 + 1 / β ^ 4) (1 + 1 / β ^ 2), freqS α = 4 / 5 := by
  have hsub1 : Icc (1 + 1 / β ^ 4) (1 + 1 / β ^ 3) ⊆ Icc (1 : ℝ) β := fun α hα =>
    ⟨by linarith [hα.1, div_pos zero_lt_one (pow_pos β_pos 4)],
      hα.2.trans (one_add_inv_β_cube_lt.le.trans one_add_inv_β_sq_lt_β.le)⟩
  have hsub2 : Icc (1 + 1 / β ^ 3) (1 + 1 / β ^ 2) ⊆ Icc (1 : ℝ) β := fun α hα =>
    ⟨by linarith [hα.1, div_pos zero_lt_one (pow_pos β_pos 3)],
      hα.2.trans one_add_inv_β_sq_lt_β.le⟩
  have h1 := eq_const_on_Icc_of_continuousOn_Ioo' one_add_inv_β_pow_four_lt
    (freq_funcs_continuous.1.mono hsub1) fun α hα =>
      (example_freq_S_T_1010 (matchingInterval_one_zero_one_zero ▸ hα)).1
  have h2 := eq_const_on_Icc_of_continuousOn_Ioo' one_add_inv_β_cube_lt
    (freq_funcs_continuous.1.mono hsub2) fun α hα =>
      (example_freq_S_T_1001 (matchingInterval_one_zero_zero_one ▸ hα)).1
  intro α hα
  rcases le_total α (1 + 1 / β ^ 3) with hle | hge
  · exact h1 α ⟨hα.1, hle⟩
  · exact h2 α ⟨hge, hα.2⟩

private lemma freqS_lt_four_fifths_of_gt_inv_β_sq {α : ℝ}
    (hα : α ∈ Ioc (1 + 1 / β ^ 2) β) : freqS α < 4 / 5 := by
  let m := (1 + 1 / β ^ 2 + α) / 2
  have hm_lt : m < α := by dsimp only [m]; linarith [hα.1]
  have hm_gt : 1 + 1 / β ^ 2 < m := by dsimp only [m]; linarith [hα.1]
  have hm_mem : m ∈ matchingInterval [1, 0] := by
    rw [matchingInterval_one_zero]; exact ⟨hm_gt, hm_lt.le.trans hα.2⟩
  have hα_mem : α ∈ matchingInterval [1, 0] := by
    rw [matchingInterval_one_zero]; exact hα
  have hanti : StrictAntiOn freqS (matchingInterval [1, 0]) :=
    (freq_strictAntiOn_of_nCount_lt_one hasPropertyM_one_zero (by rw [nCount_one_zero]; omega)).1
  have hlt_m : freqS α < freqS m := hanti hm_mem hα_mem hm_lt
  let u : ℕ → ℝ := fun n => (1 + 1 / β ^ 2) + (m - (1 + 1 / β ^ 2)) / ((n : ℝ) + 2)
  have hu_mem (n : ℕ) : u n ∈ Ioo (1 + 1 / β ^ 2) m := by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : (m - (1 + 1 / β ^ 2)) / ((n : ℝ) + 2) < m - (1 + 1 / β ^ 2) :=
      div_lt_self (sub_pos.mpr hm_gt) hn
    exact ⟨by linarith [div_pos (sub_pos.mpr hm_gt) (by positivity : (0 : ℝ) < (n : ℝ) + 2)],
      by linarith⟩
  have hu_Icc (n : ℕ) : u n ∈ Icc (1 : ℝ) β := by
    have hu := hu_mem n
    exact ⟨by linarith [hu.1, div_pos zero_lt_one (pow_pos β_pos 2)],
      hu.2.le.trans hm_lt.le |>.trans hα.2⟩
  have hu_tend : Tendsto u atTop (𝓝 (1 + 1 / β ^ 2)) := by
    have hdiv : Tendsto (fun n : ℕ => (m - (1 + 1 / β ^ 2)) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.add hdiv
  have hend_mem : 1 + 1 / β ^ 2 ∈ Icc (1 : ℝ) β :=
    ⟨by linarith [div_pos zero_lt_one (pow_pos β_pos 2)], one_add_inv_β_sq_lt_β.le⟩
  have htend := (freq_funcs_continuous.1 (1 + 1 / β ^ 2) hend_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
      (Eventually.of_forall hu_Icc))
  have hm_le : freqS m ≤ freqS (1 + 1 / β ^ 2) := by
    refine ge_of_tendsto htend (Eventually.of_forall fun n => ?_)
    have hu := hu_mem n
    have hu_m : u n ∈ matchingInterval [1, 0] := by
      rw [matchingInterval_one_zero]
      exact ⟨hu.1, hu.2.le.trans (hm_lt.le.trans hα.2)⟩
    exact (hanti hu_m hm_mem hu.2).le
  have h_end_eq : freqS (1 + 1 / β ^ 2) = 4 / 5 :=
    freqS_eq_four_fifths_on_pow4_to_sq (1 + 1 / β ^ 2)
      ⟨(one_add_inv_β_pow_four_lt.trans one_add_inv_β_cube_lt).le, le_rfl⟩
  linarith

private lemma isUnexceptionalM_of_lt_pow4 {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (hlt : α < 1 + 1 / β ^ 4) : IsUnexceptionalM d := by
  refine ⟨hd, ?_, ?_⟩
  · rintro rfl; rw [matchingInterval_one_zero] at hα
    linarith [hα.1, one_add_inv_β_pow_four_lt, one_add_inv_β_cube_lt]
  · rintro rfl; rw [matchingInterval_one_zero_zero_one] at hα
    linarith [hα.1, one_add_inv_β_pow_four_lt]

private lemma alphaPlus_le_pow4_of_ne {d : List ℤ} (hd : IsUnexceptionalM d)
    (hne : d ≠ [1, 0, 1, 0]) : alphaPlus d ≤ 1 + 1 / β ^ 4 := by
  by_contra hgt; push Not at hgt
  have hap := alphaPlus_le_one_add_inv_β_cube hd
  let lo := max (1 + 1 / β ^ 4) (alphaMinus d)
  have hlo_lt_ap : lo < alphaPlus d := by
    have hlt_d : alphaMinus d < alphaPlus d := by
      obtain ⟨α, hα⟩ := (I_delta_nonempty_etc hd.1).1
      rw [matchingInterval_def, ite_eq_right hd.2.1, mem_Ioo] at hα
      exact hα.1.trans hα.2
    exact max_lt hgt hlt_d
  let x := (lo + alphaPlus d) / 2
  have hlo_x : lo < x := by dsimp only [x]; linarith
  have hx_ap : x < alphaPlus d := by dsimp only [x]; linarith
  have hx_d : x ∈ matchingInterval d := by
    rw [matchingInterval_def, ite_eq_right hd.2.1, mem_Ioo]
    exact ⟨(le_max_right _ _).trans_lt hlo_x, hx_ap⟩
  have hx_1010 : x ∈ matchingInterval [1, 0, 1, 0] := by
    rw [matchingInterval_one_zero_one_zero, mem_Ioo]
    exact ⟨(le_max_left _ _).trans_lt hlo_x, hx_ap.trans_le hap⟩
  exact (Set.disjoint_left.mp
    (pairwiseDisjoint_matchingInterval hd.1 hasPropertyM_one_zero_one_zero hne) hx_d) hx_1010

private lemma freqS_alphaMinus_unexceptional {d : List ℤ} (hd : IsUnexceptionalM d) :
    freqS (alphaMinus d) ≤ 4 / 5 ∧
      (1 / 2 + 1 / β < alphaMinus d → freqS (alphaMinus d) = 4 / 5) := by
  obtain ⟨hn1, _, _, _, _, _, hγ, _⟩ := freq_func_on_cascades hd
  have hpsi : IsUnexceptionalM (psiWord d) := (cascades_preserve_prop_M hd).1
  obtain ⟨γ, hγ_mem⟩ := (I_delta_nonempty_etc hpsi.1).1
  have hbdd := freq_func_bdd_lem hpsi.1 hn1 hγ_mem
  rw [hγ γ hγ_mem] at hbdd
  refine ⟨hbdd.1, fun hgt => ?_⟩
  apply hbdd.2.mpr
  by_contra hnot
  have hap := (matchingInterval_subset_lt_threshold hpsi.1 hnot).2.1
  rw [← (cascades_preserve_prop_M hd).2] at hap
  linarith

private lemma freqS_alphaPlus_unexceptional {d : List ℤ} (hd : IsUnexceptionalM d) :
    freqS (alphaPlus d) ≤ 4 / 5 ∧
      (1 / 2 + 1 / β < alphaPlus d → freqS (alphaPlus d) = 4 / 5) := by
  by_cases h1010 : d = [1, 0, 1, 0]
  · subst h1010
    have hap : alphaPlus [1, 0, 1, 0] = 1 + 1 / β ^ 3 := by
      have hβ := β_ne_zero
      have hv : wordVal [1, 0, 1, 0] = 1 / β + 1 / β ^ 3 := by
        simp [wordVal_cons, wordVal_nil]; field_simp
      have hne : ([1, 0, 1, 0] : List ℤ) ≠ [1, 0] := by decide
      simp only [alphaPlus_def, hne, ↓reduceIte, hv, List.length_cons, List.length_nil,
        List.getLastD_cons, List.getLastD_nil, Int.toNat_zero, Nat.sub_zero, pow_one]
      have hden : β ^ 4 * (1 / β + 1 / β ^ 3) - β ≠ 0 := by
        have : β ^ 4 * (1 / β + 1 / β ^ 3) - β = β ^ 3 := by field_simp; ring
        rw [this]; exact pow_ne_zero 3 hβ
      rw [div_eq_iff hden, inv_β_cube_eq, β_pow_four, inv_β_eq]
      nlinarith [β_sq]
    have h45 : freqS (alphaPlus [1, 0, 1, 0]) = 4 / 5 := by
      rw [hap]
      exact freqS_eq_four_fifths_on_pow4_to_sq (1 + 1 / β ^ 3)
        ⟨one_add_inv_β_pow_four_lt.le, one_add_inv_β_cube_lt.le⟩
    exact ⟨h45.le, fun _ => h45⟩
  · have hap_le := alphaPlus_le_pow4_of_ne hd h1010
    rcases eq_or_lt_of_le hap_le with hap_eq | hap_lt
    · have h45 : freqS (alphaPlus d) = 4 / 5 := by
        rw [hap_eq]
        exact freqS_eq_four_fifths_on_pow4_to_sq (1 + 1 / β ^ 4)
          ⟨le_rfl, (one_add_inv_β_pow_four_lt.trans one_add_inv_β_cube_lt).le⟩
      exact ⟨h45.le, fun _ => h45⟩
    · have hap_bounds := one_lt_alphaMinus_and_alphaPlus_lt_β hd.1.1 hd.2.1
      have hap_gt1 : 1 < alphaPlus d := by
        obtain ⟨α, hα⟩ := (I_delta_nonempty_etc hd.1).1
        rw [matchingInterval_def, ite_eq_right hd.2.1, mem_Ioo] at hα
        exact hap_bounds.1.trans (hα.1.trans hα.2)
      have hap_Icc : alphaPlus d ∈ Icc (1 : ℝ) β := ⟨hap_gt1.le, hap_bounds.2.le⟩
      have hex (n : ℕ) :
          ∃ α' ∈ Ioo (alphaPlus d) (min (1 + 1 / β ^ 4) (alphaPlus d + 1 / ((n : ℝ) + 1))),
          ∃ d' : List ℤ, IsUnexceptionalM d' ∧ α' ∈ matchingInterval d' := by
        have hlt_b : alphaPlus d < min (1 + 1 / β ^ 4) (alphaPlus d + 1 / ((n : ℝ) + 1)) :=
          lt_min hap_lt (lt_add_of_pos_right _ (by positivity))
        have hb_le : min (1 + 1 / β ^ 4) (alphaPlus d + 1 / ((n : ℝ) + 1)) ≤ β :=
          (min_le_left _ _).trans
            ((one_add_inv_β_pow_four_lt.trans
              (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le)
        obtain ⟨α', hα', d', hd', hα'd'⟩ :=
          exists_mem_Ioo_matchingInterval hap_gt1.le hlt_b hb_le
        have hd'U := isUnexceptionalM_of_lt_pow4 hd' hα'd'
          (lt_of_lt_of_le hα'.2 (min_le_left _ _))
        exact ⟨α', hα', d', hd'U, hα'd'⟩
      choose α' hα' d' hd' hα'd' using hex
      have ham_between (n : ℕ) : alphaPlus d ≤ alphaMinus (d' n) ∧
          alphaMinus (d' n) < alphaPlus d + 1 / ((n : ℝ) + 1) := by
        have hα'd'_Ioo := hα'd' n
        rw [matchingInterval_def, ite_eq_right (hd' n).2.1, mem_Ioo] at hα'd'_Ioo
        have hne_dd' : d ≠ d' n := fun h => by
          have := (hα' n).1
          rw [← h] at hα'd'_Ioo
          linarith [hα'd'_Ioo.2]
        have hdisj := pairwiseDisjoint_matchingInterval hd.1 (hd' n).1 hne_dd'
        have hle_am : alphaPlus d ≤ alphaMinus (d' n) := by
          by_contra hlt_am; push Not at hlt_am
          have hmid_mem : (max (alphaMinus d) (alphaMinus (d' n)) + alphaPlus d) / 2 ∈
              matchingInterval d ∩ matchingInterval (d' n) := by
            have hmam : alphaMinus d < alphaPlus d := by
              obtain ⟨x, hx⟩ := (I_delta_nonempty_etc hd.1).1
              rw [matchingInterval_def, ite_eq_right hd.2.1, mem_Ioo] at hx; exact hx.1.trans hx.2
            have hlt_m : max (alphaMinus d) (alphaMinus (d' n)) < alphaPlus d :=
              max_lt hmam hlt_am
            have hmid_gt : max (alphaMinus d) (alphaMinus (d' n)) <
                (max (alphaMinus d) (alphaMinus (d' n)) + alphaPlus d) / 2 := by linarith
            have hmid_lt : (max (alphaMinus d) (alphaMinus (d' n)) + alphaPlus d) / 2 <
                alphaPlus d := by linarith
            refine ⟨?_, ?_⟩
            · rw [matchingInterval_def, ite_eq_right hd.2.1, mem_Ioo]
              exact ⟨(le_max_left _ _).trans_lt hmid_gt, hmid_lt⟩
            · rw [matchingInterval_def, ite_eq_right (hd' n).2.1, mem_Ioo]
              exact ⟨(le_max_right _ _).trans_lt hmid_gt,
                hmid_lt.trans ((hα' n).1.trans hα'd'_Ioo.2)⟩
          exact (Set.disjoint_left.mp hdisj hmid_mem.1) hmid_mem.2
        exact ⟨hle_am, hα'd'_Ioo.1.trans (lt_of_lt_of_le (hα' n).2 (min_le_right _ _))⟩
      have ham_Icc (n : ℕ) : alphaMinus (d' n) ∈ Icc (1 : ℝ) β := by
        have hb := one_lt_alphaMinus_and_alphaPlus_lt_β (hd' n).1.1 (hd' n).2.1
        have hlt_d : alphaMinus (d' n) < alphaPlus (d' n) := by
          obtain ⟨x, hx⟩ := (I_delta_nonempty_etc (hd' n).1).1
          rw [matchingInterval_def, ite_eq_right (hd' n).2.1, mem_Ioo] at hx; exact hx.1.trans hx.2
        exact ⟨hb.1.le, (hlt_d.trans hb.2).le⟩
      have ham_tend : Tendsto (fun n => alphaMinus (d' n)) atTop (𝓝 (alphaPlus d)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (ham_between n).1)]
        linarith [(ham_between n).2]
      have hfreq_tend :
          Tendsto (fun n => freqS (alphaMinus (d' n))) atTop (𝓝 (freqS (alphaPlus d))) :=
        (freq_funcs_continuous.1 (alphaPlus d) hap_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ham_tend
            (Eventually.of_forall ham_Icc))
      refine ⟨le_of_tendsto hfreq_tend (Eventually.of_forall fun n =>
        (freqS_alphaMinus_unexceptional (hd' n)).1), fun hgt => ?_⟩
      have hconst (n : ℕ) : freqS (alphaMinus (d' n)) = 4 / 5 :=
        (freqS_alphaMinus_unexceptional (hd' n)).2 (hgt.trans_le (ham_between n).1)
      exact tendsto_nhds_unique hfreq_tend (tendsto_const_nhds.congr fun n => (hconst n).symm)

private lemma freqS_mem_matching_unexceptional {d : List ℤ} (hd : IsUnexceptionalM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) :
    freqS α ≤ 4 / 5 ∧ (1 / 2 + 1 / β < α → freqS α = 4 / 5) := by
  have hIoo : matchingInterval d = Ioo (alphaMinus d) (alphaPlus d) := by
    rw [matchingInterval_def, ite_eq_right hd.2.1]
  have hαIoo : α ∈ Ioo (alphaMinus d) (alphaPlus d) := hIoo ▸ hα
  have hab : alphaMinus d < alphaPlus d := hαIoo.1.trans hαIoo.2
  have hb := one_lt_alphaMinus_and_alphaPlus_lt_β hd.1.1 hd.2.1
  have hsub : Icc (alphaMinus d) (alphaPlus d) ⊆ Icc (1 : ℝ) β := fun x hx =>
    ⟨hb.1.le.trans hx.1, hx.2.trans hb.2.le⟩
  have hmono : (∀ x ∈ Ioo (alphaMinus d) (alphaPlus d),
      ∀ y ∈ Ioo (alphaMinus d) (alphaPlus d), freqS x = freqS y) ∨
      StrictMonoOn freqS (Ioo (alphaMinus d) (alphaPlus d)) ∨
      StrictAntiOn freqS (Ioo (alphaMinus d) (alphaPlus d)) := by
    rcases freq_monotonicity_on_matchingInterval hd.1 with h | h | h
    · exact Or.inl fun x hx y hy => (h x (hIoo ▸ hx) y (hIoo ▸ hy)).1
    · exact Or.inr (Or.inl (by simpa only [hIoo] using h.1))
    · exact Or.inr (Or.inr (by simpa only [hIoo] using h.1))
  have hm := freqS_alphaMinus_unexceptional hd
  have hp := freqS_alphaPlus_unexceptional hd
  refine ⟨le_max_on_Ioo_of_continuous_mono hab (freq_funcs_continuous.1.mono hsub) hmono
    hm.1 hp.1 α hαIoo, fun hgt => ?_⟩
  have hlt_seq : seqLt (padZero d) altW2W0Seq := by
    by_contra hnot
    have hlt_th : α < 1 / 2 + 1 / β := (matchingInterval_subset_lt_threshold hd.1 hnot).2.2 hα
    linarith
  have ham_gt := (matchingInterval_subset_gt_threshold hd.1 hlt_seq).1
  have hap_gt : 1 / 2 + 1 / β < alphaPlus d := ham_gt.trans hab
  exact eq_const_on_Icc_of_continuousOn_Ioo' hab (freq_funcs_continuous.1.mono hsub) (by
    have hconst_le := le_max_on_Ioo_of_continuous_mono hab (freq_funcs_continuous.1.mono hsub) hmono
      (hm.2 ham_gt).le (hp.2 hap_gt).le
    have hconst_ge : ∀ x ∈ Ioo (alphaMinus d) (alphaPlus d), 4 / 5 ≤ freqS x := by
      have hneg := le_max_on_Ioo_of_continuous_mono (c := -(4 / 5 : ℝ)) hab
        (freq_funcs_continuous.1.neg.mono hsub) (by
          rcases hmono with h | h | h
          · exact Or.inl fun x hx y hy => congrArg Neg.neg (h x hx y hy)
          · exact Or.inr (Or.inr fun x hx y hy hxy => neg_lt_neg (h hx hy hxy))
          · exact Or.inr (Or.inl fun x hx y hy hxy => neg_lt_neg (h hx hy hxy)))
        (by simp [hm.2 ham_gt]) (by simp [hp.2 hap_gt])
      intro x hx; linarith [show -freqS x ≤ -(4 / 5) from hneg x hx]
    intro x hx; exact le_antisymm (hconst_le x hx) (hconst_ge x hx)) α (Ioo_subset_Icc_self hαIoo)

private lemma freqS_le_four_fifths_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) : freqS α ≤ 4 / 5 := by
  rcases le_total α (1 + 1 / β ^ 4) with hle4 | hge4
  · let lo : ℕ → ℝ := fun n => max 1 (α - 1 / ((n : ℝ) + 2))
    let hi : ℕ → ℝ := fun n => min (1 + 1 / β ^ 4) (α + 1 / ((n : ℝ) + 2))
    have hmem (n : ℕ) :
        ∃ y ∈ Ioo (lo n) (hi n), ∃ d : List ℤ, IsUnexceptionalM d ∧ y ∈ matchingInterval d := by
      have hlt : lo n < hi n := by
        dsimp only [lo, hi]
        have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
        exact lt_min
          (max_lt (one_lt_half_add_inv_β.trans half_add_inv_β_lt) (by linarith [hle4, hp]))
          (max_lt (by linarith [hα.1, hp]) (by linarith [hp]))
      have hle_b : hi n ≤ β :=
        (min_le_left _ _).trans
          ((one_add_inv_β_pow_four_lt.trans
            (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le)
      obtain ⟨y, hy, d, hd, hyd⟩ := exists_mem_Ioo_matchingInterval (le_max_left 1 _) hlt hle_b
      exact ⟨y, hy, d, isUnexceptionalM_of_lt_pow4 hd hyd (lt_of_lt_of_le hy.2 (min_le_left _ _)),
        hyd⟩
    choose y hy d hd hyd using hmem
    have hy_Icc (n : ℕ) : y n ∈ Icc (1 : ℝ) β :=
      ⟨(le_max_left 1 _).trans (hy n).1.le,
        (hy n).2.le.trans ((min_le_left _ _).trans
          ((one_add_inv_β_pow_four_lt.trans
            (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le))⟩
    have hy_tend : Tendsto y atTop (𝓝 α) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_max_right (1 : ℝ) (α - 1 / ((n : ℝ) + 2)), (hy n).1],
        by linarith [min_le_right (1 + 1 / β ^ 4) (α + 1 / ((n : ℝ) + 2)), (hy n).2]⟩
    have htend := (freq_funcs_continuous.1 α hα).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tend
        (Eventually.of_forall hy_Icc))
    exact le_of_tendsto htend (Eventually.of_forall fun n =>
      (freqS_mem_matching_unexceptional (hd n) (hyd n)).1)
  · rcases le_total α (1 + 1 / β ^ 2) with hle2 | hgt2
    · exact (freqS_eq_four_fifths_on_pow4_to_sq α ⟨hge4, hle2⟩).le
    · rcases eq_or_lt_of_le hgt2 with rfl | hgt2'
      · exact (freqS_eq_four_fifths_on_pow4_to_sq (1 + 1 / β ^ 2)
          ⟨(one_add_inv_β_pow_four_lt.trans one_add_inv_β_cube_lt).le, le_rfl⟩).le
      · exact (freqS_lt_four_fifths_of_gt_inv_β_sq ⟨hgt2', hα.2⟩).le

private lemma freqS_eq_four_fifths_plateau {α : ℝ}
    (hα : α ∈ Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2)) : freqS α = 4 / 5 := by
  rcases le_total α (1 + 1 / β ^ 4) with hle4 | hge4
  · have hsub : Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 4) ⊆ Icc (1 : ℝ) β := fun x hx =>
      ⟨one_lt_half_add_inv_β.le.trans hx.1,
        hx.2.trans ((one_add_inv_β_pow_four_lt.trans
          (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le)⟩
    refine eq_const_on_Icc_of_continuousOn_Ioo' half_add_inv_β_lt
      (freq_funcs_continuous.1.mono hsub) (fun x hx => ?_) α ⟨hα.1, hle4⟩
    let lo : ℕ → ℝ := fun n => max (1 / 2 + 1 / β) (x - 1 / ((n : ℝ) + 2))
    let hi : ℕ → ℝ := fun n => min (1 + 1 / β ^ 4) (x + 1 / ((n : ℝ) + 2))
    have hmem (n : ℕ) :
        ∃ y ∈ Ioo (lo n) (hi n), ∃ d : List ℤ, IsUnexceptionalM d ∧ y ∈ matchingInterval d := by
      have hlt : lo n < hi n := by
        dsimp only [lo, hi]
        have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
        exact lt_min
          (max_lt half_add_inv_β_lt (by linarith [hx.2, hp]))
          (max_lt (by linarith [hx.1, hp]) (by linarith [hp]))
      have hle_b : hi n ≤ β :=
        (min_le_left _ _).trans
          ((one_add_inv_β_pow_four_lt.trans
            (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le)
      obtain ⟨y, hy, d, hd, hyd⟩ := exists_mem_Ioo_matchingInterval
        (one_lt_half_add_inv_β.le.trans (le_max_left _ _)) hlt hle_b
      exact ⟨y, hy, d, isUnexceptionalM_of_lt_pow4 hd hyd (lt_of_lt_of_le hy.2 (min_le_left _ _)),
        hyd⟩
    choose y hy d hd hyd using hmem
    have hy_Icc (n : ℕ) : y n ∈ Icc (1 : ℝ) β :=
      ⟨one_lt_half_add_inv_β.le.trans ((le_max_left _ _).trans (hy n).1.le),
        (hy n).2.le.trans ((min_le_left _ _).trans
          ((one_add_inv_β_pow_four_lt.trans
            (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le))⟩
    have hy_tend : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_max_right (1 / 2 + 1 / β) (x - 1 / ((n : ℝ) + 2)), (hy n).1],
        by linarith [min_le_right (1 + 1 / β ^ 4) (x + 1 / ((n : ℝ) + 2)), (hy n).2]⟩
    have htend := (freq_funcs_continuous.1 x (hsub (Ioo_subset_Icc_self hx))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tend
        (Eventually.of_forall hy_Icc))
    have hconst (n : ℕ) : freqS (y n) = 4 / 5 :=
      (freqS_mem_matching_unexceptional (hd n) (hyd n)).2
        (lt_of_le_of_lt (le_max_left _ _) (hy n).1)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n => (hconst n).symm)
  · exact freqS_eq_four_fifths_on_pow4_to_sq α ⟨hge4, hα.2⟩

/-- (`max_of_freq_funcs`): on `[1, β]`, `f_S` and `f_T` attain their global maxima `4 / 5` and
`3 / 4` on the maximal interval `[1 / 2 + 1 / β, 1 + 1 / β^2]`, with strict inequality on
`(1 + 1 / β^2, β]`, at `1`, and on every matching interval outside the plateau. -/
theorem max_of_freq_funcs :
    (∀ α ∈ Icc (1 : ℝ) β, freqS α ≤ 4 / 5 ∧ freqT α ≤ 3 / 4) ∧
    (∀ α ∈ Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2), freqS α = 4 / 5 ∧ freqT α = 3 / 4) ∧
    (∀ α ∈ Ioc (1 + 1 / β ^ 2) β, freqS α < 4 / 5 ∧ freqT α < 3 / 4) ∧
    (freqS 1 < 4 / 5 ∧ freqT 1 < 3 / 4) ∧
    (∀ d : List ℤ, HasPropertyM d → ∀ α ∈ matchingInterval d,
      α ∉ Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2) → freqS α < 4 / 5 ∧ freqT α < 3 / 4) ∧
    (∀ J : Set ℝ, J.OrdConnected → Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2) ⊆ J →
      J ⊆ Icc (1 : ℝ) β → ((∀ α ∈ J, freqS α = 4 / 5) ∨ (∀ α ∈ J, freqT α = 3 / 4)) →
      J = Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2)) := by
  have hle : ∀ α ∈ Icc (1 : ℝ) β, freqS α ≤ 4 / 5 ∧ freqT α ≤ 3 / 4 := fun α hα =>
    have hs := freqS_le_four_fifths_Icc hα
    ⟨hs, (freqT_le_three_fourths_iff hα).mpr hs⟩
  have heq : ∀ α ∈ Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2), freqS α = 4 / 5 ∧ freqT α = 3 / 4 := by
    intro α hα
    have hIcc : α ∈ Icc (1 : ℝ) β :=
      ⟨one_lt_half_add_inv_β.le.trans hα.1, hα.2.trans one_add_inv_β_sq_lt_β.le⟩
    have hs := freqS_eq_four_fifths_plateau hα
    exact ⟨hs, (freqT_eq_three_fourths_iff hIcc).mpr hs⟩
  have hgt_sq : ∀ α ∈ Ioc (1 + 1 / β ^ 2) β, freqS α < 4 / 5 ∧ freqT α < 3 / 4 := by
    intro α hα
    have hIcc : α ∈ Icc (1 : ℝ) β :=
      ⟨by linarith [hα.1, div_pos zero_lt_one (pow_pos β_pos 2)], hα.2⟩
    have hs := freqS_lt_four_fifths_of_gt_inv_β_sq hα
    exact ⟨hs, (freqT_lt_three_fourths_iff hIcc).mpr hs⟩
  have h1 : freqS 1 < 4 / 5 ∧ freqT 1 < 3 / 4 := by
    have h5 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs : freqS 1 < 4 / 5 := by rw [freqS_one]; linarith
    exact ⟨hs, (freqT_lt_three_fourths_iff ⟨le_rfl, one_lt_β.le⟩).mpr hs⟩
  have hmatch_out : ∀ d : List ℤ, HasPropertyM d → ∀ α ∈ matchingInterval d,
      α ∉ Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2) → freqS α < 4 / 5 ∧ freqT α < 3 / 4 := by
    intro d hd α hα hout
    have hIcc := matchingInterval_subset_Icc' hd hα
    refine ⟨?_, (freqT_lt_three_fourths_iff hIcc).mpr ?_⟩
    all_goals
      by_cases hgt : 1 + 1 / β ^ 2 < α
      · exact (hgt_sq α ⟨hgt, hIcc.2⟩).1
      · push Not at hgt
        have hlt : α < 1 / 2 + 1 / β := by
          by_contra hge; push Not at hge; exact hout ⟨hge, hgt⟩
        have hnot_seq : ¬seqLt (padZero d) altW2W0Seq := fun hs =>
          absurd ((matchingInterval_subset_gt_threshold hd hs).2 hα) (not_lt.mpr hlt.le)
        obtain ⟨hd_ne, _, hsub_lt⟩ := matchingInterval_subset_lt_threshold hd hnot_seq
        have hIoo : matchingInterval d = Ioo (alphaMinus d) (alphaPlus d) := by
          rw [matchingInterval_def, ite_eq_right hd_ne]
        have hαIoo : α ∈ Ioo (alphaMinus d) (alphaPlus d) := hIoo ▸ hα
        rcases lt_trichotomy (nCount d) 1 with hn_lt | hn_eq | hn_gt
        · have ha := (freq_strictAntiOn_of_nCount_lt_one hd hn_lt).1
          let γ := (alphaMinus d + α) / 2
          have hγ_mem : γ ∈ matchingInterval d := by
            rw [hIoo, mem_Ioo]; dsimp only [γ]
            exact ⟨by linarith [hαIoo.1], by linarith [hαIoo.1, hαIoo.2]⟩
          have hγ_le := (hle γ (matchingInterval_subset_Icc' hd hγ_mem)).1
          exact lt_of_lt_of_le (ha hγ_mem hα (by dsimp only [γ]; linarith [hαIoo.1])) hγ_le
        · have hle' := (freq_func_bdd_lem hd hn_eq hα).1
          have hne' : freqS α ≠ 4 / 5 := mt (freq_func_bdd_lem hd hn_eq hα).2.mp hnot_seq
          exact lt_of_le_of_ne hle' hne'
        · have hm := (freq_strictMonoOn_of_one_lt_nCount hd hn_gt).1
          let γ := (α + alphaPlus d) / 2
          have hγ_mem : γ ∈ matchingInterval d := by
            rw [hIoo, mem_Ioo]; dsimp only [γ]
            exact ⟨by linarith [hαIoo.1, hαIoo.2], by linarith [hαIoo.2]⟩
          have hγ_le := (hle γ (matchingInterval_subset_Icc' hd hγ_mem)).1
          exact lt_of_lt_of_le (hm hα hγ_mem (by dsimp only [γ]; linarith [hαIoo.2])) hγ_le
  have hmax : ∀ J : Set ℝ, J.OrdConnected → Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2) ⊆ J →
      J ⊆ Icc (1 : ℝ) β → ((∀ α ∈ J, freqS α = 4 / 5) ∨ (∀ α ∈ J, freqT α = 3 / 4)) →
      J = Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2) := by
    intro J hconn hsub_p hsub_Icc hconst
    have hS_const : ∀ α ∈ J, freqS α = 4 / 5 := by
      rcases hconst with hS | hT
      · exact hS
      · exact fun α hα => (freqT_eq_three_fourths_iff (hsub_Icc hα)).mp (hT α hα)
    refine Subset.antisymm (fun α₀ hα₀ => ?_) hsub_p
    by_contra hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · have hI_sub : Icc α₀ (1 / 2 + 1 / β) ⊆ J :=
        hconn.out hα₀ (hsub_p ⟨le_rfl, (half_add_inv_β_lt.trans
          (one_add_inv_β_pow_four_lt.trans one_add_inv_β_cube_lt)).le⟩)
      obtain ⟨γ, hγ_Ioo, d, hd, hγd⟩ := exists_mem_Ioo_matchingInterval
        (hsub_Icc hα₀).1 hlt (half_add_inv_β_lt.trans
          (one_add_inv_β_pow_four_lt.trans one_add_inv_β_cube_lt) |>.trans
            one_add_inv_β_sq_lt_β).le
      have hnot_seq : ¬seqLt (padZero d) altW2W0Seq := fun hs =>
        absurd ((matchingInterval_subset_gt_threshold hd hs).2 hγd) (not_lt.mpr hγ_Ioo.2.le)
      obtain ⟨hd_ne, _, _⟩ := matchingInterval_subset_lt_threshold hd hnot_seq
      have hIoo : matchingInterval d = Ioo (alphaMinus d) (alphaPlus d) := by
        rw [matchingInterval_def, ite_eq_right hd_ne]
      have hγ_d_Ioo : γ ∈ Ioo (alphaMinus d) (alphaPlus d) := hIoo ▸ hγd
      let a := max α₀ (alphaMinus d)
      let b := min (1 / 2 + 1 / β) (alphaPlus d)
      have hγa : a < γ := max_lt hγ_Ioo.1 hγ_d_Ioo.1
      have hγb : γ < b := lt_min hγ_Ioo.2 hγ_d_Ioo.2
      have hab : a < b := hγa.trans hγb
      have hsub_both (x : ℝ) (hx : x ∈ Ioo a b) : x ∈ J ∧ x ∈ matchingInterval d := by
        have hx1 : α₀ < x := lt_of_le_of_lt (le_max_left _ _) hx.1
        have hx2 : x < 1 / 2 + 1 / β := lt_of_lt_of_le hx.2 (min_le_left _ _)
        have hx3 : alphaMinus d < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        have hx4 : x < alphaPlus d := lt_of_lt_of_le hx.2 (min_le_right _ _)
        exact ⟨hI_sub ⟨hx1.le, hx2.le⟩, hIoo ▸ ⟨hx3, hx4⟩⟩
      let x₁ := (2 * a + b) / 3
      let x₂ := (a + 2 * b) / 3
      have hx₁ : x₁ ∈ Ioo a b := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
      have hx₂ : x₂ ∈ Ioo a b := ⟨by dsimp only [x₂]; linarith, by dsimp only [x₂]; linarith⟩
      have hx₁₂ : x₁ < x₂ := by dsimp only [x₁, x₂]; linarith
      have h12_eq : freqS x₁ = freqS x₂ := by
        rw [hS_const x₁ (hsub_both x₁ hx₁).1, hS_const x₂ (hsub_both x₂ hx₂).1]
      have hn1 : nCount d = 1 := by
        rcases lt_trichotomy (nCount d) 1 with hn_lt | hn_eq | hn_gt
        · exact absurd h12_eq ((freq_strictAntiOn_of_nCount_lt_one hd hn_lt).1
            (hsub_both x₁ hx₁).2 (hsub_both x₂ hx₂).2 hx₁₂).ne'
        · exact hn_eq
        · exact absurd h12_eq ((freq_strictMonoOn_of_one_lt_nCount hd hn_gt).1
            (hsub_both x₁ hx₁).2 (hsub_both x₂ hx₂).2 hx₁₂).ne
      exact hnot_seq ((freq_func_bdd_lem hd hn1 hγd).1.antisymm
        (le_of_eq (hS_const γ (hI_sub (Ioo_subset_Icc_self hγ_Ioo))).symm) |> fun h =>
          (freq_func_bdd_lem hd hn1 hγd).2.mp (hS_const γ (hI_sub (Ioo_subset_Icc_self hγ_Ioo))))
    · exact absurd (hS_const α₀ hα₀) (hgt_sq α₀ ⟨hgt, (hsub_Icc hα₀).2⟩).1.ne
  exact ⟨hle, heq, hgt_sq, h1, hmatch_out, hmax⟩

/-- (`main_freq_thm`): for every `α ∈ [1, β]`, the asymptotic relative frequency of `0` in
Lebesgue-a.e. `T_α`-expansion equals `f_T(α)`, `f_T` is continuous on `[1, β]`, attains its maximum
`3 / 4` on the maximal interval `[1 / 2 + 1 / β, 1 + 1 / β^2]`, and is simultaneously constant
(`𝔫(d) = 1`), strictly increasing (`𝔫(d) > 1`), or strictly decreasing (`𝔫(d) < 1`) on each
matching interval `I_d`. -/
theorem main_freq_thm :
    (∀ α ∈ Icc (1 : ℝ) β, ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      Tendsto (fun n : ℕ =>
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if tSeq α x i = 0 then (1 : ℝ) else 0)
        atTop (𝓝 (freqT α))) ∧
    ContinuousOn freqT (Icc (1 : ℝ) β) ∧
    (∀ α ∈ Icc (1 : ℝ) β, freqT α ≤ 3 / 4) ∧
    (∀ α ∈ Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2), freqT α = 3 / 4) ∧
    (∀ α ∈ Ioc (1 + 1 / β ^ 2) β, freqT α < 3 / 4) ∧
    freqT 1 < 3 / 4 ∧
    (∀ d : List ℤ, HasPropertyM d → ∀ α ∈ matchingInterval d,
      α ∉ Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2) → freqT α < 3 / 4) ∧
    (∀ J : Set ℝ, J.OrdConnected → Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2) ⊆ J →
      J ⊆ Icc (1 : ℝ) β → (∀ α ∈ J, freqT α = 3 / 4) →
      J = Icc (1 / 2 + 1 / β) (1 + 1 / β ^ 2)) ∧
    (∀ d : List ℤ, HasPropertyM d →
      (∀ α₁ ∈ matchingInterval d, ∀ α₂ ∈ matchingInterval d, freqT α₁ = freqT α₂) ∨
      StrictMonoOn freqT (matchingInterval d) ∨
      StrictAntiOn freqT (matchingInterval d)) := by
  refine ⟨fun _ hα => ae_tendsto_tSeq_zero_freqT hα, freq_funcs_continuous.2,
    fun α hα => (max_of_freq_funcs.1 α hα).2,
    fun α hα => (max_of_freq_funcs.2.1 α hα).2,
    fun α hα => (max_of_freq_funcs.2.2.1 α hα).2,
    max_of_freq_funcs.2.2.2.1.2,
    fun d hd α hα hout => (max_of_freq_funcs.2.2.2.2.1 d hd α hα hout).2,
    fun J hc hs1 hs2 hT => max_of_freq_funcs.2.2.2.2.2 J hc hs1 hs2 (Or.inr hT),
    fun d hd => ?_⟩
  rcases freq_monotonicity_on_matchingInterval hd with h | h | h
  · exact Or.inl fun α₁ hα₁ α₂ hα₂ => (h α₁ hα₁ α₂ hα₂).2
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)

/-! ### Proposition 2.23 boundary scope erratum counterexample -/

/-- Counterexample witnessing the scope typo in the second sentence of the cascades property
(`cacscades_preserve_prop_M`, compiled LaTeX line 772): the cascade map `ψ` fails to map the
exceptional matching words `10, 1001 ∈ ℳ \ ℳ_U` back into `ℳ_U` (and for `1001`,
`ψ(1001) = 1001010 = 1 w_1 w_2 0 ∉ ℬ` fails even Property `M`). -/
theorem erratum_psiWord_1001_not_propertyM :
    HasPropertyM [1, 0] ∧ psiWord [1, 0] = [1, 0, 0, 1] ∧ ¬IsUnexceptionalM (psiWord [1, 0]) ∧
    HasPropertyM [1, 0, 0, 1] ∧ psiWord [1, 0, 0, 1] = [1, 0, 0, 1, 0, 1, 0] ∧
      ¬IsAdmissibleBlockForm (psiWord [1, 0, 0, 1]) ∧
      ¬HasPropertyM (psiWord [1, 0, 0, 1]) ∧
      ¬IsUnexceptionalM (psiWord [1, 0, 0, 1]) := by
  have hpsi10 : psiWord [1, 0] = [1, 0, 0, 1] := by decide
  have hpsi1001 : psiWord [1, 0, 0, 1] = [1, 0, 0, 1, 0, 1, 0] := by decide
  have hnot_adm : ¬IsAdmissibleBlockForm (psiWord [1, 0, 0, 1]) := by
    rw [hpsi1001]
    rintro (h | ⟨bs, hbs, heq⟩)
    · simp at h
    · have hp := parseBlocks_blockWord hbs
      rw [← heq] at hp
      have hsome : parseBlocks [1, 0, 0, 1, 0, 1, 0] = some [1, 2] := by decide
      rw [hsome] at hp
      cases hp
      have hhead := hbs.2.2 (by decide)
      simp at hhead
  exact ⟨hasPropertyM_one_zero, hpsi10, fun h => h.2.2 hpsi10,
    hasPropertyM_one_zero_zero_one, hpsi1001, hnot_adm, fun h => hnot_adm h.1,
    fun h => hnot_adm h.1.1⟩

/-- Standing-hypothesis non-vacuity witness: the unexceptional matching word `d = [1, 0, 1, 0]`
(`d.length = 4`, `HasPropertyM d`, `IsUnexceptionalM d`, `nCount d = 1`) and midpoint parameter
`α = ((1 + 1 / β ^ 4) + (1 + 1 / β ^ 3)) / 2` jointly satisfy `α ∈ Ioc (1 : ℝ) β`,
`α ∈ matchingInterval d`, `HasSMatching α`, `matchingIndex α = 4`, `freqS α = 4 / 5`, and
`freqT α = 3 / 4`. -/
theorem nonvacuous_matching_regime :
    ∃ (α : ℝ) (d : List ℤ),
      α ∈ Ioc (1 : ℝ) β ∧ HasPropertyM d ∧ IsUnexceptionalM d ∧ nCount d = 1 ∧
      α ∈ matchingInterval d ∧ HasSMatching α ∧ matchingIndex α = (4 : ℕ∞) ∧
      freqS α = 4 / 5 ∧ freqT α = 3 / 4 := by
  let α : ℝ := ((1 + 1 / β ^ 4) + (1 + 1 / β ^ 3)) / 2
  have hlt : 1 + 1 / β ^ 4 < 1 + 1 / β ^ 3 := one_add_inv_β_pow_four_lt
  have hα_mem : α ∈ matchingInterval [1, 0, 1, 0] := by
    rw [matchingInterval_one_zero_one_zero, mem_Ioo]
    dsimp only [α]
    exact ⟨by linarith, by linarith⟩
  have hα_Ioc : α ∈ Ioc (1 : ℝ) β :=
    (I_delta_nonempty_etc hasPropertyM_one_zero_one_zero).2 hα_mem
  obtain ⟨_, _, hmatch, hidx⟩ :=
    I_d_determines_expansions hasPropertyM_one_zero_one_zero hα_mem
  obtain ⟨hn, _, _⟩ := example_freq_1010
  obtain ⟨hS, hT⟩ := example_freq_S_T_1010 hα_mem
  exact ⟨α, [1, 0, 1, 0], hα_Ioc, hasPropertyM_one_zero_one_zero,
    isUnexceptionalM_one_zero_one_zero, hn, hα_mem, hmatch, hidx, hS, hT⟩

end Papers.arxiv_2301_08623

