module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v2),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total Variation Distance, Empirical Distributions, and Time-Mixed Marginals

Total variation distance `pmfTVDist` on finite probability mass functions bridged to
`ProbabilityTheory.finTvDist`, `InformationTheory.pmfL1Dist`, and `MeasureTheory.tvDist`, together
with its set-probability supremum characterization (Definition 3), coupling/marginal/triangle/
convexity properties (Section III, Properties 1–4), bounded-expectation transfer (Yassaee–Aref–
Gohari Lemma 5), empirical distributions `empiricalPMF` and `jointEmpiricalPMF` (Eq. (1), bridged
to `TauCeti.Probability.empiricalMeasureOfFintype`), and time-mixed marginals `timeMixedMarginal`
(Section V) from Niu–Gündüz–Bai–Han (`arXiv:2305.09318v2`).

## Main declarations

- `Papers.arxiv_2305_09318.pmfTVDist`, `Papers.arxiv_2305_09318.pmfSetProb`,
  `Papers.arxiv_2305_09318.pmfTVDist_eq_half_pmfL1Dist`,
  `Papers.arxiv_2305_09318.pmfTVDist_eq_half_tvDist`,
  `Papers.arxiv_2305_09318.pmfTVDist_eq_iSup_abs_sub`,
  `Papers.arxiv_2305_09318.pmfTVDist_channelJointPMF`,
  `Papers.arxiv_2305_09318.pmfTVDist_map_le`, `Papers.arxiv_2305_09318.pmfTVDist_fst_le`,
  `Papers.arxiv_2305_09318.pmfTVDist_snd_le`,
  `Papers.arxiv_2305_09318.pmfTVDist_channelOutputPMF_le`,
  `Papers.arxiv_2305_09318.pmfTVDist_eval_le`,
  `Papers.arxiv_2305_09318.pmfTVDist_pi_ge_single`,
  `Papers.arxiv_2305_09318.pmfTVDist_triangle`,
  `Papers.arxiv_2305_09318.abs_pmfTVDist_sub_le`, `Papers.arxiv_2305_09318.pmfTVDist_bind_le`,
  `Papers.arxiv_2305_09318.pmfTVDist_bind_right_le`,
  `Papers.arxiv_2305_09318.abs_expect_sub_le_mul_pmfTVDist`.
- `Papers.arxiv_2305_09318.empiricalPMF`, `Papers.arxiv_2305_09318.jointEmpiricalPMF`,
  `Papers.arxiv_2305_09318.toMeasure_empiricalPMF`,
  `Papers.arxiv_2305_09318.toReal_empiricalPMF_apply`,
  `Papers.arxiv_2305_09318.timeMixedMarginal`,
  `Papers.arxiv_2305_09318.bind_empiricalPMF_eq_timeMixedMarginal`,
  `Papers.arxiv_2305_09318.timeMixedMarginal_pi`,
  `Papers.arxiv_2305_09318.pmfTVDist_timeMixedMarginal_le_expect_empirical`,
  `Papers.arxiv_2305_09318.pmfTVDist_timeMixedMarginal_le_block`.

## Source correspondence

In `main.tex` (`arXiv:2305.09318v2`):
- Section II, Eq. (1) (lines 180–184) & Section V, lines 595–603:
  `empiricalPMF` through `pmfTVDist_timeMixedMarginal_le_expect_empirical`.
- Section II, Definition 3 (lines 222–227) & Section III, Properties 1–4 (lines 340–355):
  `pmfTVDist` through `abs_expect_sub_le_mul_pmfTVDist`.
- Section II, unnumbered display after Definition 4 (lines 245–249):
  `pmfTVDist_timeMixedMarginal_le_block`, `pmfTVDist_eval_le`.

## Formalization Notes

None in this module (the finite-$n$ counterexample to line 247 is formalized in `Defs.lean`).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

/-! ### Total variation distance on finite probability mass functions (Def. 3 & Sec. III) -/

section TotalVariation
variable {α β ι X Y : Type*}

private lemma toReal_map_apply_fintype [Fintype α] [DecidableEq β] (P : PMF α) (f : α → β)
    (b : β) : (P.map f b).toReal = ∑ a : α, if b = f a then (P a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
    split_ifs <;> [exact P.apply_ne_top a; exact ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

private lemma toReal_bind_apply_fintype [Fintype ι] (μ : PMF ι) (P : ι → PMF α) (a : α) :
    (μ.bind P a).toReal = ∑ i : ι, (μ i).toReal * (P i a).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top i) ((P i).apply_ne_top a)]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_mul

private lemma map_eval_pi_const {n : ℕ} (P : PMF X) (i : Fin n) :
    (PMF.pi fun _ : Fin n ↦ P).map (fun x ↦ x i) = P := by
  classical
  ext a; rw [PMF.map_apply]
  let eqv : (X × (∀ j : {j : Fin n // j ≠ i}, X)) ≃ (Fin n → X) :=
    (Equiv.piSplitAt i (fun _ : Fin n ↦ X)).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : X) (g : ∀ j : {j : Fin n // j ≠ i}, X),
      PMF.pi (fun _ : Fin n ↦ P) (eqv (b, g)) =
        P b * PMF.pi (fun _ : {j : Fin n // j ≠ i} ↦ P) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
      ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
        fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.1 = g j := by simp [eqv, j.2]
    simpa [esub] using congrArg P hj
  have hrow : ∀ b : X, (∑' g : ∀ j : {j : Fin n // j ≠ i}, X,
      if a = eqv (b, g) i then PMF.pi (fun _ : Fin n ↦ P) (eqv (b, g)) else 0) =
      if a = b then P b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b <;>
      [simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]; simp [hab]]
  simp_rw [hrow]; rw [tsum_eq_single a] <;> [simp; (intro b hb; simp [hb.symm])]

/-- Total variation distance $d_{\mathrm{TV}}(P, Q) = \frac{1}{2} \sum_x |P(x) - Q(x)|$ on
finite probability mass functions, defined via `ProbabilityTheory.finTvDist`. -/
@[nolint defsWithUnderscore]
def pmfTVDist [Fintype α] (P Q : PMF α) : ℝ :=
  ProbabilityTheory.finTvDist P.toProbDist Q.toProbDist

/-- Definitional unfolding of `pmfTVDist`. -/
lemma pmfTVDist_def [Fintype α] (P Q : PMF α) :
    pmfTVDist P Q = ProbabilityTheory.finTvDist P.toProbDist Q.toProbDist := by rfl

/-- Explicit half-$\ell_1$ sum formula for `pmfTVDist`. -/
theorem pmfTVDist_eq_half_sum_abs [Fintype α] (P Q : PMF α) :
    pmfTVDist P Q = 2⁻¹ * ∑ x : α, |(P x).toReal - (Q x).toReal| := by
  rw [pmfTVDist_def, finTvDist_apply, one_div]
  simp only [PMF.toProbDist_apply]

/-- Bridge between `pmfTVDist` and `InformationTheory.pmfL1Dist`. -/
theorem pmfTVDist_eq_half_pmfL1Dist [Fintype α] (P Q : PMF α) :
    pmfTVDist P Q = 2⁻¹ * pmfL1Dist P Q := by
  rw [pmfTVDist_eq_half_sum_abs, pmfL1Dist_def]

/-- Bridge between `pmfTVDist` and `MeasureTheory.tvDist`. -/
theorem pmfTVDist_eq_half_tvDist [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P Q : PMF α) : pmfTVDist P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P.toMeasure Q.toMeasure :=
  finTvDist_toProbDist_eq_half_tvDist P Q

/-- The total variation distance from `P` to itself is zero. -/
@[simp, grind =]
theorem pmfTVDist_self [Fintype α] (P : PMF α) : pmfTVDist P P = 0 :=
  finTvDist_self P.toProbDist

/-- Symmetry of `pmfTVDist`. -/
theorem pmfTVDist_comm [Fintype α] (P Q : PMF α) : pmfTVDist P Q = pmfTVDist Q P :=
  finTvDist_comm P.toProbDist Q.toProbDist

/-- Nonnegativity of `pmfTVDist`. -/
theorem pmfTVDist_nonneg [Fintype α] (P Q : PMF α) : 0 ≤ pmfTVDist P Q :=
  finTvDist_nonneg P.toProbDist Q.toProbDist

/-- Upper bound `pmfTVDist P Q ≤ 1`. -/
theorem pmfTVDist_le_one [Fintype α] (P Q : PMF α) : pmfTVDist P Q ≤ 1 := by
  rw [pmfTVDist_eq_half_pmfL1Dist]; linarith [pmfL1Dist_le_two P Q]

/-- Identity of indiscernibles for `pmfTVDist`: `pmfTVDist P Q = 0 ↔ P = Q`. -/
@[simp, grind =]
theorem pmfTVDist_eq_zero_iff [Fintype α] {P Q : PMF α} : pmfTVDist P Q = 0 ↔ P = Q := by
  rw [pmfTVDist_eq_half_pmfL1Dist, mul_eq_zero,
    or_iff_right (by norm_num : (2⁻¹ : ℝ) ≠ 0), pmfL1Dist_eq_zero_iff]

/-- Probability assigned by `P : PMF α` to a subset `A : Set α`. -/
@[nolint defsWithUnderscore]
def pmfSetProb [Fintype α] (P : PMF α) (A : Set α) : ℝ :=
  ∑ x : α, A.indicator (fun a ↦ (P a).toReal) x

/-- Definitional unfolding of `pmfSetProb`. -/
lemma pmfSetProb_def [Fintype α] (P : PMF α) (A : Set α) :
    pmfSetProb P A = ∑ x : α, A.indicator (fun a ↦ (P a).toReal) x := by rfl

/-- Equivalence of `pmfTVDist` and Definition 3 ($d_{\mathrm{TV}}(P, Q) = \sup_A |P(A) - Q(A)|$). -/
theorem pmfTVDist_eq_iSup_abs_sub [Fintype α] (P Q : PMF α) :
    pmfTVDist P Q = ⨆ A : Set α, |pmfSetProb P A - pmfSetProb Q A| := by
  let d : α → ℝ := fun x ↦ (P x).toReal - (Q x).toReal
  have hd_sum : ∑ x : α, d x = 0 := by
    dsimp [d]; rw [Finset.sum_sub_distrib, P.sum_toReal_eq_one, Q.sum_toReal_eq_one, sub_self]
  have hsub : ∀ A : Set α, pmfSetProb P A - pmfSetProb Q A = ∑ x : α, A.indicator d x := fun A ↦ by
    rw [pmfSetProb_def, pmfSetProb_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx, d]
  have hle : ∀ A : Set α, |pmfSetProb P A - pmfSetProb Q A| ≤ pmfTVDist P Q := fun A ↦ by
    have hcompl : (∑ x : α, A.indicator d x) + ∑ x : α, Aᶜ.indicator d x = 0 := by
      rw [← Finset.sum_add_distrib, ← hd_sum]
      exact Finset.sum_congr rfl fun x _ ↦ congrFun (Set.indicator_self_add_compl A d) x
    have hneg : ∑ x : α, Aᶜ.indicator d x = -∑ x : α, A.indicator d x :=
      eq_neg_of_add_eq_zero_right hcompl
    have habs_c : |∑ x : α, A.indicator d x| = |∑ x : α, Aᶜ.indicator d x| := by rw [hneg, abs_neg]
    have h2 : 2 * |pmfSetProb P A - pmfSetProb Q A| ≤ pmfL1Dist P Q := by
      rw [hsub A, two_mul]
      calc |∑ x : α, A.indicator d x| + |∑ x : α, A.indicator d x|
          = |∑ x : α, A.indicator d x| + |∑ x : α, Aᶜ.indicator d x| := by congr 1
        _ ≤ (∑ x : α, |A.indicator d x|) + ∑ x : α, |Aᶜ.indicator d x| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ x : α, (|A.indicator d x| + |Aᶜ.indicator d x|) := (Finset.sum_add_distrib).symm
        _ = pmfL1Dist P Q := by
            rw [pmfL1Dist_def]
            exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx, d]
    rw [pmfTVDist_eq_half_pmfL1Dist]; linarith
  have hbdd : BddAbove (Set.range fun A : Set α ↦ |pmfSetProb P A - pmfSetProb Q A|) :=
    ⟨pmfTVDist P Q, by rintro _ ⟨A, rfl⟩; exact hle A⟩
  refine le_antisymm ?_ (ciSup_le hle)
  let Apos : Set α := {x : α | 0 ≤ d x}
  have hApos_pt : ∀ x : α, 2 * Apos.indicator d x = |d x| + d x := fun x ↦ by
    by_cases hx : 0 ≤ d x
    · have hmem : x ∈ Apos := hx; simp [hmem, abs_of_nonneg hx, two_mul]
    · have hmem : x ∉ Apos := hx; simp [hmem, abs_of_neg (lt_of_not_ge hx)]
  have hApos_eq : pmfSetProb P Apos - pmfSetProb Q Apos = pmfTVDist P Q := by
    have hsum2 : 2 * (pmfSetProb P Apos - pmfSetProb Q Apos) = pmfL1Dist P Q := by
      rw [hsub Apos, Finset.mul_sum]
      calc ∑ x : α, 2 * Apos.indicator d x
          = ∑ x : α, (|d x| + d x) := Finset.sum_congr rfl fun x _ ↦ hApos_pt x
        _ = (∑ x : α, |d x|) + ∑ x : α, d x := Finset.sum_add_distrib
        _ = pmfL1Dist P Q := by rw [hd_sum, add_zero, pmfL1Dist_def]
    rw [pmfTVDist_eq_half_pmfL1Dist]; linarith
  have hApos_abs : |pmfSetProb P Apos - pmfSetProb Q Apos| = pmfTVDist P Q := by
    rw [hApos_eq, abs_of_nonneg (pmfTVDist_nonneg P Q)]
  rw [← hApos_abs]; exact le_ciSup hbdd Apos

/-- **Property 1**:
$d_{\mathrm{TV}}(P_X W_{Y|X}, Q_X W_{Y|X}) = d_{\mathrm{TV}}(P_X, Q_X)$. -/
@[simp, grind =]
theorem pmfTVDist_channelJointPMF [Fintype X] [Fintype Y] (P Q : PMF X) (W : DiscreteChannel X Y) :
    pmfTVDist (channelJointPMF P W) (channelJointPMF Q W) = pmfTVDist P Q := by
  rw [pmfTVDist_eq_half_pmfL1Dist, pmfTVDist_eq_half_pmfL1Dist]; congr 1
  rw [pmfL1Dist_def, pmfL1Dist_def, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hrow : ∀ y : Y,
      |(channelJointPMF P W (x, y)).toReal - (channelJointPMF Q W (x, y)).toReal| =
        |(P x).toReal - (Q x).toReal| * (W x y).toReal := fun y ↦ by
    rw [channelJointPMF_apply, channelJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [hrow, ← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]

/-- **Property 2 (Pushforward data processing / marginal contraction)**: pushing two distributions
forward along any map `f : α → β` cannot increase `pmfTVDist`. -/
theorem pmfTVDist_map_le [Fintype α] [Fintype β] (P Q : PMF α) (f : α → β) :
    pmfTVDist (P.map f) (Q.map f) ≤ pmfTVDist P Q := by
  classical
  rw [pmfTVDist_eq_half_pmfL1Dist, pmfTVDist_eq_half_pmfL1Dist]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [pmfL1Dist_def, pmfL1Dist_def]
  calc ∑ b : β, |(P.map f b).toReal - (Q.map f b).toReal|
      = ∑ b : β, |∑ a : α, if b = f a then ((P a).toReal - (Q a).toReal) else 0| := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [toReal_map_apply_fintype, toReal_map_apply_fintype, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    _ ≤ ∑ b : β, ∑ a : α, |if b = f a then ((P a).toReal - (Q a).toReal) else 0| :=
        Finset.sum_le_sum fun b _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, ∑ b : β, (if b = f a then |(P a).toReal - (Q a).toReal| else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    _ = ∑ a : α, |(P a).toReal - (Q a).toReal| := Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.sum_ite_eq' Finset.univ (f a) (fun _ ↦ |(P a).toReal - (Q a).toReal|)]
        simp [Finset.mem_univ]

/-- **Property 2 (first marginal)**:
$d_{\mathrm{TV}}(P_X, Q_X) \le d_{\mathrm{TV}}(P_{XY}, Q_{XY})$. -/
theorem pmfTVDist_fst_le [Fintype X] [Fintype Y] (P Q : PMF (X × Y)) :
    pmfTVDist (P.map Prod.fst) (Q.map Prod.fst) ≤ pmfTVDist P Q := pmfTVDist_map_le P Q Prod.fst

/-- **Property 2 (second marginal)**:
$d_{\mathrm{TV}}(P_Y, Q_Y) \le d_{\mathrm{TV}}(P_{XY}, Q_{XY})$. -/
theorem pmfTVDist_snd_le [Fintype X] [Fintype Y] (P Q : PMF (X × Y)) :
    pmfTVDist (P.map Prod.snd) (Q.map Prod.snd) ≤ pmfTVDist P Q := pmfTVDist_map_le P Q Prod.snd

/-- Channel output contraction: $d_{\mathrm{TV}}(P W, Q W) \le d_{\mathrm{TV}}(P, Q)$. -/
theorem pmfTVDist_channelOutputPMF_le [Fintype X] [Fintype Y] (P Q : PMF X)
    (W : DiscreteChannel X Y) :
    pmfTVDist (channelOutputPMF P W) (channelOutputPMF Q W) ≤ pmfTVDist P Q := by
  rw [← map_snd_channelJointPMF P W, ← map_snd_channelJointPMF Q W]
  exact (pmfTVDist_snd_le _ _).trans_eq (pmfTVDist_channelJointPMF P Q W)

/-- Coordinate marginal contraction for $n$-tuple distributions. -/
theorem pmfTVDist_eval_le {n : ℕ} [Fintype X] (P Q : PMF (Fin n → X)) (i : Fin n) :
    pmfTVDist (P.map fun x ↦ x i) (Q.map fun x ↦ x i) ≤ pmfTVDist P Q :=
  pmfTVDist_map_le P Q (fun x ↦ x i)

/-- Single-letter total variation is at most $n$-fold product total variation ($n \ge 1$). -/
theorem pmfTVDist_pi_ge_single {n : ℕ} [NeZero n] [Fintype X] (P Q : PMF X) :
    pmfTVDist P Q ≤ pmfTVDist (PMF.pi fun _ : Fin n ↦ P) (PMF.pi fun _ : Fin n ↦ Q) := by
  have h := pmfTVDist_eval_le (PMF.pi fun _ : Fin n ↦ P) (PMF.pi fun _ : Fin n ↦ Q) (0 : Fin n)
  rwa [map_eval_pi_const P 0, map_eval_pi_const Q 0] at h

/-- **Property 3**: triangle inequality for `pmfTVDist`. -/
theorem pmfTVDist_triangle [Fintype α] (P R Q : PMF α) :
    pmfTVDist P Q ≤ pmfTVDist P R + pmfTVDist R Q :=
  finTvDist_triangle P.toProbDist R.toProbDist Q.toProbDist

/-- Reverse triangle inequality for `pmfTVDist` (Section IV, lines 497–498). -/
theorem abs_pmfTVDist_sub_le [Fintype α] (P Q R : PMF α) :
    |pmfTVDist P Q - pmfTVDist P R| ≤ pmfTVDist Q R :=
  abs_sub_le_iff.mpr ⟨by linarith [pmfTVDist_triangle P R Q, pmfTVDist_comm Q R],
    by linarith [pmfTVDist_triangle P Q R]⟩

/-- **Property 4 (Joint convexity of `pmfTVDist` under mixture `PMF.bind`)**. -/
theorem pmfTVDist_bind_le [Fintype ι] [Fintype α] (μ : PMF ι) (P Q : ι → PMF α) :
    pmfTVDist (μ.bind P) (μ.bind Q) ≤ ∑ i : ι, (μ i).toReal * pmfTVDist (P i) (Q i) := by
  rw [pmfTVDist_eq_half_sum_abs]
  simp_rw [pmfTVDist_eq_half_sum_abs, ← mul_left_comm (2⁻¹ : ℝ), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ a : α, |(μ.bind P a).toReal - (μ.bind Q a).toReal|
      = ∑ a : α, |∑ i : ι, (μ i).toReal * ((P i a).toReal - (Q i a).toReal)| := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [toReal_bind_apply_fintype, toReal_bind_apply_fintype, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ a : α, ∑ i : ι, |(μ i).toReal * ((P i a).toReal - (Q i a).toReal)| :=
        Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, (μ i).toReal * ∑ a : α, |(P i a).toReal - (Q i a).toReal| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- **Property 4**: convexity of `pmfTVDist` in its second argument. -/
theorem pmfTVDist_bind_right_le [Fintype ι] [Fintype α] (P : PMF α) (μ : PMF ι) (Q : ι → PMF α) :
    pmfTVDist P (μ.bind Q) ≤ ∑ i : ι, (μ i).toReal * pmfTVDist P (Q i) := by
  simpa only [PMF.bind_const] using pmfTVDist_bind_le μ (fun _ ↦ P) Q

/-- **Bounded expectation transfer (Yassaee–Aref–Gohari Lemma 5, used in line 526)**:
for $f : \alpha \to [0, d_{\max}]$,
$|\mathbb{E}_P[f] - \mathbb{E}_Q[f]| \le d_{\max} d_{\mathrm{TV}}(P, Q)$. -/
theorem abs_expect_sub_le_mul_pmfTVDist [Fintype α] (P Q : PMF α) (f : α → ℝ) {dMax : ℝ}
    (h0 : ∀ a, 0 ≤ f a) (hd : ∀ a, f a ≤ dMax) :
    |(∑ a : α, (P a).toReal * f a) - (∑ a : α, (Q a).toReal * f a)| ≤
      dMax * pmfTVDist P Q := by
  have hshift : (∑ a : α, (P a).toReal * f a) - (∑ a : α, (Q a).toReal * f a) =
      ∑ a : α, ((P a).toReal - (Q a).toReal) * (f a - dMax / 2) := by
    have hzero : ∑ a : α, ((P a).toReal - (Q a).toReal) * (dMax / 2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, P.sum_toReal_eq_one, Q.sum_toReal_eq_one,
        sub_self, zero_mul]
    rw [← Finset.sum_sub_distrib, ← sub_zero (∑ a : α, _), ← hzero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hshift, pmfTVDist_eq_half_sum_abs]
  calc |∑ a : α, ((P a).toReal - (Q a).toReal) * (f a - dMax / 2)|
      ≤ ∑ a : α, |((P a).toReal - (Q a).toReal) * (f a - dMax / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |(P a).toReal - (Q a).toReal| * |f a - dMax / 2| :=
        Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
    _ ≤ ∑ a : α, |(P a).toReal - (Q a).toReal| * (dMax / 2) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [h0 a], by linarith [hd a]⟩) (abs_nonneg _)
    _ = dMax * (2⁻¹ * ∑ a : α, |(P a).toReal - (Q a).toReal|) := by rw [← Finset.sum_mul]; ring

end TotalVariation

/-! ### Empirical distributions and time-mixed marginals (Eq. (1) & Converse time mixing) -/

section EmpiricalDistributions
variable {n : ℕ} [NeZero n] {X Y : Type*}

/-- Empirical distribution $\hat{P}_{x^n} = \frac{1}{n} \sum_{i=1}^n \delta_{x_i}$ (Eq. (1)). -/
@[nolint defsWithUnderscore]
def empiricalPMF (x : Fin n → X) : PMF X := (PMF.uniformFintype (Fin n)).map x

/-- Definitional unfolding of `empiricalPMF`. -/
lemma empiricalPMF_def (x : Fin n → X) :
    empiricalPMF x = (PMF.uniformFintype (Fin n)).map x := by rfl

/-- Bridge from `(empiricalPMF x).toMeasure` to
`TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem toMeasure_empiricalPMF [MeasurableSpace X] (x : Fin n → X) :
    (empiricalPMF x).toMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) := by
  ext s hs
  rw [empiricalPMF_def, ← PMF.toMeasure_map x (PMF.uniformFintype (Fin n)) Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete hs,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hs, Fintype.card_fin,
    PMF.toMeasure_apply_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i ∈ s
  · have hmem : i ∈ x ⁻¹' s := hxi
    simp [hmem, hxi, PMF.uniformFintype_apply]
  · have hnmem : i ∉ x ⁻¹' s := hxi
    simp [hnmem, hxi]

/-- Joint empirical distribution $\hat{P}_{x^n, y^n}$ of `x` and `y` (Eq. (1)). -/
@[nolint defsWithUnderscore]
def jointEmpiricalPMF (x : Fin n → X) (y : Fin n → Y) : PMF (X × Y) :=
  empiricalPMF (fun i ↦ (x i, y i))

/-- Definitional unfolding of `jointEmpiricalPMF`. -/
lemma jointEmpiricalPMF_def (x : Fin n → X) (y : Fin n → Y) :
    jointEmpiricalPMF x y = empiricalPMF (fun i ↦ (x i, y i)) := by rfl

/-- First marginal of `jointEmpiricalPMF x y` is `empiricalPMF x`. -/
@[simp, grind =]
theorem map_fst_jointEmpiricalPMF (x : Fin n → X) (y : Fin n → Y) :
    (jointEmpiricalPMF x y).map Prod.fst = empiricalPMF x := by
  rw [jointEmpiricalPMF_def, empiricalPMF_def, empiricalPMF_def, PMF.map_comp]; rfl

/-- Second marginal of `jointEmpiricalPMF x y` is `empiricalPMF y`. -/
@[simp, grind =]
theorem map_snd_jointEmpiricalPMF (x : Fin n → X) (y : Fin n → Y) :
    (jointEmpiricalPMF x y).map Prod.snd = empiricalPMF y := by
  rw [jointEmpiricalPMF_def, empiricalPMF_def, empiricalPMF_def, PMF.map_comp]; rfl

/-- Explicit relative-frequency formula for `(empiricalPMF x a).toReal` (Eq. (1)). -/
theorem toReal_empiricalPMF_apply [DecidableEq X] (x : Fin n → X) (a : X) :
    (empiricalPMF x a).toReal =
      ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / (n : ℝ) := by
  rw [empiricalPMF_def, toReal_map_apply_fintype]
  have hterm : ∀ i : Fin n,
      (if a = x i then (PMF.uniformFintype (Fin n) i).toReal else 0) =
        if x i = a then (n : ℝ)⁻¹ else 0 := fun i ↦ by
    by_cases hxi : x i = a <;> [simp [hxi, PMF.uniformFintype_apply]; simp [hxi, Ne.symm hxi]]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Time-mixed marginal $P_{X_T} = \frac{1}{n} \sum_{t=1}^n P_{X_t}$ (lines 554, 596). -/
@[nolint defsWithUnderscore]
def timeMixedMarginal (P : PMF (Fin n → X)) : PMF X :=
  (PMF.uniformFintype (Fin n)).bind (fun t ↦ P.map (fun x ↦ x t))

/-- Definitional unfolding of `timeMixedMarginal`. -/
lemma timeMixedMarginal_def (P : PMF (Fin n → X)) :
    timeMixedMarginal P = (PMF.uniformFintype (Fin n)).bind (fun t ↦ P.map (fun x ↦ x t)) := by rfl

/-- Expectation of the empirical distribution equals the time-mixed marginal (line 596). -/
theorem bind_empiricalPMF_eq_timeMixedMarginal (P : PMF (Fin n → X)) :
    P.bind empiricalPMF = timeMixedMarginal P := by
  rw [timeMixedMarginal_def]
  change P.bind (fun x ↦ (PMF.uniformFintype (Fin n)).bind (fun t ↦ PMF.pure (x t))) =
    (PMF.uniformFintype (Fin n)).bind (fun t ↦ P.bind (fun x ↦ PMF.pure (x t)))
  exact PMF.bind_comm P (PMF.uniformFintype (Fin n)) (fun x t ↦ PMF.pure (x t))

/-- The time-mixed marginal of an i.i.d. product distribution $P^{\otimes n}$ is $P$. -/
@[simp]
theorem timeMixedMarginal_pi (P : PMF X) :
    timeMixedMarginal (PMF.pi fun _ : Fin n ↦ P) = P := by
  rw [timeMixedMarginal_def]; simp_rw [map_eval_pi_const P]
  exact PMF.bind_const (PMF.uniformFintype (Fin n)) P

/-- Convexity bound $d_{\mathrm{TV}}(P_{X_T}, P_{Y_T}) \le \mathbb{E}[d_{\mathrm{TV}}(\hat{P}_{X^n},
\hat{P}_{Y^n})]$ (Section V, lines 601–602). -/
theorem pmfTVDist_timeMixedMarginal_le_expect_empirical [Fintype X]
    (P : PMF ((Fin n → X) × (Fin n → X))) :
    pmfTVDist (timeMixedMarginal (P.map Prod.fst)) (timeMixedMarginal (P.map Prod.snd)) ≤
      ∑ xy : (Fin n → X) × (Fin n → X),
        (P xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2) := by
  rw [← bind_empiricalPMF_eq_timeMixedMarginal (P.map Prod.fst),
    ← bind_empiricalPMF_eq_timeMixedMarginal (P.map Prod.snd), PMF.bind_map, PMF.bind_map]
  exact pmfTVDist_bind_le P (fun xy ↦ empiricalPMF xy.1) (fun xy ↦ empiricalPMF xy.2)

/-- Marginal bound $d_{\mathrm{TV}}(P_{X_T}, Q_{X_T}) \le d_{\mathrm{TV}}(P_{X^n}, Q_{X^n})$
corresponding to line 247. -/
theorem pmfTVDist_timeMixedMarginal_le_block [Fintype X] (P Q : PMF (Fin n → X)) :
    pmfTVDist (timeMixedMarginal P) (timeMixedMarginal Q) ≤ pmfTVDist P Q := by
  rw [timeMixedMarginal_def, timeMixedMarginal_def]
  calc pmfTVDist ((PMF.uniformFintype (Fin n)).bind fun t ↦ P.map fun x ↦ x t)
        ((PMF.uniformFintype (Fin n)).bind fun t ↦ Q.map fun x ↦ x t)
      ≤ ∑ t : Fin n, (PMF.uniformFintype (Fin n) t).toReal *
          pmfTVDist (P.map fun x ↦ x t) (Q.map fun x ↦ x t) := pmfTVDist_bind_le _ _ _
    _ ≤ ∑ t : Fin n, (PMF.uniformFintype (Fin n) t).toReal * pmfTVDist P Q :=
        Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (pmfTVDist_eval_le P Q t) ENNReal.toReal_nonneg
    _ = pmfTVDist P Q := by
        rw [← Finset.sum_mul, (PMF.uniformFintype (Fin n)).sum_toReal_eq_one, one_mul]

end EmpiricalDistributions

end Papers.arxiv_2305_09318
end
