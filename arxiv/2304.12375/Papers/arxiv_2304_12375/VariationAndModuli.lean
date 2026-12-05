module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena E. Berdysheva, Nira Dyn, Elza Farkhi,
   Alona Mokhov, "The pointwise limit of metric integral operators approximating set-valued
   functions", arXiv:2304.12375, https://arxiv.org/abs/2304.12375. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12375.MetricPairs

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Total Variation, One-Sided Continuity, and Local Quasi-Moduli

This module establishes the variation, one-sided continuity, and local quasi-modulus estimates
from Section 2.2 of Berdysheva, Dyn, Farkhi, and Mokhov:

- Partition variation bounds and monotonicity of the cumulative variation function $v_f$.
- Equivalence of one-sided continuity of $f \in \mathrm{BV}[a, b]$ and one-sided continuity of
  $v_f$ (`result_oneSidedCont_iff_varFunc_left`, `result_oneSidedCont_iff_varFunc_right`).
- Vanishing of left and right local quasi-moduli as $\delta \to 0^+$ and domination by the
  quasi-moduli of $v_f$ (`result_quasiMod_le_varFunc_left`, `result_quasiMod_le_varFunc_right`).

## Main declarations

- `Papers.«arxiv-2304.12375».partVar_le_totalVar`,
  `Papers.«arxiv-2304.12375».dist_le_varFunc_sub`,
  `Papers.«arxiv-2304.12375».varFunc_sub_eq_totalVar`,
  `Papers.«arxiv-2304.12375».varFunc_monotoneOn`,
  `Papers.«arxiv-2304.12375».boundedVariationOn_varFunc`
- `Papers.«arxiv-2304.12375».tendsto_leftLimOn`,
  `Papers.«arxiv-2304.12375».tendsto_rightLimOn`,
  `Papers.«arxiv-2304.12375».result_oneSidedCont_iff_varFunc_left`,
  `Papers.«arxiv-2304.12375».result_oneSidedCont_iff_varFunc_right`
- `Papers.«arxiv-2304.12375».tendsto_leftQuasiMod_zero`,
  `Papers.«arxiv-2304.12375».tendsto_rightQuasiMod_zero`,
  `Papers.«arxiv-2304.12375».result_quasiMod_le_varFunc_left`,
  `Papers.«arxiv-2304.12375».result_quasiMod_le_varFunc_right`

## Source correspondence

- `main.tex` (`arXiv:2304.12375`):
  - Section 2.2 (`\label{Sect_Prelim_Regularuty}`): `partVar_le_totalVar`, `dist_le_varFunc_sub`,
    `varFunc_sub_eq_totalVar`, `varFunc_monotoneOn`, `boundedVariationOn_varFunc`,
    `tendsto_leftLimOn`, `tendsto_rightLimOn`
  - Result (`\label{Result_f_OneSidedCont->v_f_OneSidedCont}`):
    `result_oneSidedCont_iff_varFunc_left`, `result_oneSidedCont_iff_varFunc_right`
  - Equation `\eqref{prop_quasi-moduli}`: `tendsto_leftQuasiMod_zero`, `tendsto_rightQuasiMod_zero`
  - Result (`\label{Lemma_QuasiMod_f<=QuasiMod_v_f}`):
    `result_quasiMod_le_varFunc_left`, `result_quasiMod_le_varFunc_right`
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_12375

/-! ### Partition Variation and Cumulative Variation Function -/

section BasicVariation

variable {X : Type*} [MetricSpace X]

/-- Partition variation $V(f, \chi)$ is bounded above by the total variation $V_a^b(f)$. -/
theorem partVar_le_totalVar {f : ℝ → X} {a b : ℝ} (hf : BoundedVariationOn f (Icc a b))
    (chi : Partition a b) :
    partVar f chi ≤ totalVar f a b := by
  rw [partVar_def, totalVar_def]
  let u : ℕ → ℝ := fun i ↦ if hi : i ≤ chi.n then chi.pts ⟨i, Nat.lt_succ_of_le hi⟩ else b
  have hu_mono : MonotoneOn u (Iic chi.n) := by
    intro i hi j hj hij
    dsimp only [u]
    rw [dite_eq_left (mem_Iic.mp hi), dite_eq_left (mem_Iic.mp hj)]
    exact chi.strictMono.monotone (Fin.mk_le_mk.mpr hij)
  have hu_mem : ∀ i ≤ chi.n, u i ∈ Icc a b := fun i hi ↦ by
    dsimp only [u]
    rw [dite_eq_left hi]
    refine ⟨?_, ?_⟩
    · have h0 := chi.strictMono.monotone (Fin.zero_le (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (chi.n + 1)))
      rwa [chi.left_eq] at h0
    · have h1 := chi.strictMono.monotone (Fin.le_last (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (chi.n + 1)))
      rwa [chi.right_eq] at h1
  have hsum_eq : (∑ i : Fin chi.n, dist (f (chi.pts i.succ)) (f (chi.pts i.castSucc))) =
      (∑ i ∈ Finset.range chi.n, edist (f (u (i + 1))) (f (u i))).toReal := by
    rw [ENNReal.toReal_sum (fun i _ ↦ edist_ne_top _ _), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi0 : i.1 ≤ chi.n := Nat.le_of_lt i.2
    have hi1 : i.1 + 1 ≤ chi.n := i.2
    simp only [u, dite_eq_left hi0, dite_eq_left hi1, ← dist_edist]
    rfl
  rw [hsum_eq]
  exact ENNReal.toReal_mono hf (eVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_mem)

/-- For $a \le x \le y \le b$, the distance $\rho(f(x), f(y))$ is bounded by the increment
$v_f(y) - v_f(x)$ of the cumulative variation function. -/
theorem dist_le_varFunc_sub {f : ℝ → X} {a b x y : ℝ} (hf : BoundedVariationOn f (Icc a b))
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    dist (f x) (f y) ≤ varFunc f a b y - varFunc f a b x := by
  have hxab : x ∈ Icc a b := ⟨hax, hxy.trans hyb⟩
  have hyab : y ∈ Icc a b := ⟨hax.trans hxy, hyb⟩
  have haab : a ∈ Icc a b := ⟨le_rfl, hax.trans (hxy.trans hyb)⟩
  rw [varFunc_def, varFunc_def,
    variationOnFromTo.sub_right hf.locallyBoundedVariationOn haab hyab hxab,
    variationOnFromTo.eq_of_le f (Icc a b) hxy, dist_edist]
  have hsub : Icc a b ∩ Icc x y = Icc x y :=
    inter_eq_right.mpr (Icc_subset_Icc hax hyb)
  rw [hsub]
  exact ENNReal.toReal_mono (hf.mono (Icc_subset_Icc hax hyb))
    (eVariationOn.edist_le f ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩)

/-- Increment of the cumulative variation function $v_f(y) - v_f(x) = V_x^y(f)$ for
$a \le x \le y \le b$. -/
theorem varFunc_sub_eq_totalVar {f : ℝ → X} {a b x y : ℝ} (hf : BoundedVariationOn f (Icc a b))
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    varFunc f a b y - varFunc f a b x = totalVar f x y := by
  have hxab : x ∈ Icc a b := ⟨hax, hxy.trans hyb⟩
  have hyab : y ∈ Icc a b := ⟨hax.trans hxy, hyb⟩
  have haab : a ∈ Icc a b := ⟨le_rfl, hax.trans (hxy.trans hyb)⟩
  rw [varFunc_def, varFunc_def, totalVar_def,
    variationOnFromTo.sub_right hf.locallyBoundedVariationOn haab hyab hxab,
    variationOnFromTo.eq_of_le f (Icc a b) hxy,
    inter_eq_right.mpr (Icc_subset_Icc hax hyb)]

/-- The cumulative variation function $v_f$ is monotone nondecreasing on $[a, b]$. -/
theorem varFunc_monotoneOn {f : ℝ → X} {a b : ℝ} (hf : BoundedVariationOn f (Icc a b))
    (hab : a ≤ b) :
    MonotoneOn (varFunc f a b) (Icc a b) :=
  variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn ⟨le_rfl, hab⟩

/-- The cumulative variation function $v_f$ has bounded variation on $[a, b]$. -/
theorem boundedVariationOn_varFunc {f : ℝ → X} {a b : ℝ} (hf : BoundedVariationOn f (Icc a b))
    (hab : a ≤ b) :
    BoundedVariationOn (varFunc f a b) (Icc a b) := by
  have hmono := varFunc_monotoneOn hf hab
  have hevar : eVariationOn (varFunc f a b) (Icc a b) ≤ ENNReal.ofReal (totalVar f a b) := by
    apply iSup_le
    rintro ⟨k, u, hu_mono, hu_mem⟩
    have hterm : ∀ i ∈ Finset.range k,
        edist (varFunc f a b (u (i + 1))) (varFunc f a b (u i)) =
          ENNReal.ofReal (varFunc f a b (u (i + 1)) - varFunc f a b (u i)) := fun i _ ↦ by
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (hmono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))))]
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr
        (hmono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i)))),
      Finset.sum_range_sub (fun i ↦ varFunc f a b (u i))]
    apply ENNReal.ofReal_le_ofReal
    have hv0 : 0 ≤ varFunc f a b (u 0) := by
      rw [varFunc_def, variationOnFromTo.eq_of_le _ _ (hu_mem 0).1]
      exact ENNReal.toReal_nonneg
    have hvk : varFunc f a b (u k) ≤ totalVar f a b := by
      rw [varFunc_def, totalVar_def, variationOnFromTo.eq_of_le _ _ (hu_mem k).1]
      exact ENNReal.toReal_mono hf (eVariationOn.mono _ inter_subset_left)
    linarith
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hevar

/-- If $f \in \mathrm{BV}[a, b]$ and $X$ is nonempty and complete, then $f(x) \to f(x^*-)$ as
$x \to x^{*-}$ for every $x^* \in (a, b]$. -/
theorem tendsto_leftLimOn [Nonempty X] [CompleteSpace X] {f : ℝ → X} {a b xstar : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hx : xstar ∈ Ioc a b) :
    Tendsto f (𝓝[<] xstar) (𝓝 (leftLimOn f xstar)) := by
  have hab : a ≤ b := hx.1.le.trans hx.2
  let g := IccExtend hab (f ∘ Subtype.val)
  have hg_bv : BoundedVariationOn g univ := hf.IccExtend hab
  have hg_lim : Tendsto g (𝓝[<] xstar) (𝓝 (g.leftLim xstar)) := hg_bv.tendsto_leftLim xstar
  have heq : g =ᶠ[𝓝[<] xstar] f := by
    filter_upwards [Ioo_mem_nhdsLT hx.1] with t ht
    exact IccExtend_of_mem hab (f ∘ Subtype.val) ⟨ht.1.le, ht.2.le.trans hx.2⟩
  have hf_lim : Tendsto f (𝓝[<] xstar) (𝓝 (g.leftLim xstar)) := hg_lim.congr' heq
  rw [leftLimOn_def]
  exact tendsto_nhds_limUnder ⟨g.leftLim xstar, hf_lim⟩

/-- If $f \in \mathrm{BV}[a, b]$ and $X$ is nonempty and complete, then $f(x) \to f(x^*+)$ as
$x \to x^{*+}$ for every $x^* \in [a, b)$. -/
theorem tendsto_rightLimOn [Nonempty X] [CompleteSpace X] {f : ℝ → X} {a b xstar : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hx : xstar ∈ Ico a b) :
    Tendsto f (𝓝[>] xstar) (𝓝 (rightLimOn f xstar)) := by
  have hab : a ≤ b := hx.1.trans hx.2.le
  let g := IccExtend hab (f ∘ Subtype.val)
  have hg_bv : BoundedVariationOn g univ := hf.IccExtend hab
  have hg_lim : Tendsto g (𝓝[>] xstar) (𝓝 (g.rightLim xstar)) := hg_bv.tendsto_rightLim xstar
  have heq : g =ᶠ[𝓝[>] xstar] f := by
    filter_upwards [Ioo_mem_nhdsGT hx.2] with t ht
    exact IccExtend_of_mem hab (f ∘ Subtype.val) ⟨hx.1.trans ht.1.le, ht.2.le⟩
  have hf_lim : Tendsto f (𝓝[>] xstar) (𝓝 (g.rightLim xstar)) := hg_lim.congr' heq
  rw [rightLimOn_def]
  exact tendsto_nhds_limUnder ⟨g.rightLim xstar, hf_lim⟩

/-- Equivalence of left continuity of $f \in \mathrm{BV}[a, b]$ and left continuity of $v_f$ at
$x^* \in (a, b]$ (`Result_f_OneSidedCont->v_f_OneSidedCont`, left case). -/
theorem result_oneSidedCont_iff_varFunc_left {f : ℝ → X} {a b xstar : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hx : xstar ∈ Ioc a b) :
    ContinuousWithinAt f (Iic xstar) xstar ↔
      ContinuousWithinAt (varFunc f a b) (Iic xstar) xstar := by
  have hab : a ≤ b := hx.1.le.trans hx.2
  have hnhds : 𝓝[Icc a b ∩ Iic xstar] xstar = 𝓝[Iic xstar] xstar := by
    refine le_antisymm (nhdsWithin_mono _ inter_subset_right) (nhdsWithin_le_iff.mpr ?_)
    exact mem_nhdsWithin.mpr
      ⟨Ioi a, isOpen_Ioi, hx.1, fun t ht ↦ ⟨⟨ht.1.le, ht.2.trans hx.2⟩, ht.2⟩⟩
  have hiff :=
    hf.continuousWithinAt_variationOnFromTo_inter_Iic_iff ⟨le_rfl, hab⟩ ⟨hx.1.le, hx.2⟩
  change ContinuousWithinAt (varFunc f a b) (Icc a b ∩ Iic xstar) xstar ↔
    ContinuousWithinAt f (Icc a b ∩ Iic xstar) xstar at hiff
  simp only [ContinuousWithinAt, hnhds] at hiff
  exact hiff.symm

/-- Equivalence of right continuity of $f \in \mathrm{BV}[a, b]$ and right continuity of $v_f$ at
$x^* \in [a, b)$ (`Result_f_OneSidedCont->v_f_OneSidedCont`, right case). -/
theorem result_oneSidedCont_iff_varFunc_right {f : ℝ → X} {a b xstar : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hx : xstar ∈ Ico a b) :
    ContinuousWithinAt f (Ici xstar) xstar ↔
      ContinuousWithinAt (varFunc f a b) (Ici xstar) xstar := by
  have hab : a ≤ b := hx.1.trans hx.2.le
  have hnhds : 𝓝[Icc a b ∩ Ici xstar] xstar = 𝓝[Ici xstar] xstar := by
    refine le_antisymm (nhdsWithin_mono _ inter_subset_right) (nhdsWithin_le_iff.mpr ?_)
    exact mem_nhdsWithin.mpr
      ⟨Iio b, isOpen_Iio, hx.2, fun t ht ↦ ⟨⟨hx.1.trans ht.2, ht.1.le⟩, ht.2⟩⟩
  have hiff :=
    hf.continuousWithinAt_variationOnFromTo_inter_Ici_iff ⟨le_rfl, hab⟩ ⟨hx.1, hx.2.le⟩
  change ContinuousWithinAt (varFunc f a b) (Icc a b ∩ Ici xstar) xstar ↔
    ContinuousWithinAt f (Icc a b ∩ Ici xstar) xstar at hiff
  simp only [ContinuousWithinAt, hnhds] at hiff
  exact hiff.symm

end BasicVariation

/-! ### Left and Right Local Quasi-Moduli -/

section QuasiModuli

variable {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]

/-- Vanishing of the left local quasi-modulus $\varpi^-(f, x^*, \delta) \to 0$ as
$\delta \to 0^+$ for $f \in \mathrm{BV}[a, b]$ and $x^* \in (a, b]$. -/
theorem tendsto_leftQuasiMod_zero {f : ℝ → X} {a b xstar : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hx : xstar ∈ Ioc a b) :
    Tendsto (leftQuasiMod f a b xstar) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ0, hδ0_pos, hδ0⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_leftLimOn hf hx) (ε / 2) (by positivity)
  refine ⟨δ0, hδ0_pos, fun δ hδ_pos hδ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ_dist ⊢
  have hδ_pos' : 0 < δ := mem_Ioi.mp hδ_pos
  have hδ_lt : δ < δ0 := by linarith [abs_of_pos hδ_pos']
  let y0 := max a (xstar - δ)
  have hy0_mem : y0 ∈ Ico (xstar - δ) xstar ∩ Icc a b :=
    ⟨⟨le_max_right _ _, max_lt hx.1 (by linarith)⟩,
      ⟨le_max_left _ _, max_le (hx.1.le.trans hx.2) (by linarith [hx.2])⟩⟩
  have hne : {d : ℝ | ∃ x ∈ Ico (xstar - δ) xstar ∩ Icc a b,
      dist (leftLimOn f xstar) (f x) = d}.Nonempty :=
    ⟨dist (leftLimOn f xstar) (f y0), y0, hy0_mem, rfl⟩
  have hbdd : BddAbove {d : ℝ | ∃ x ∈ Ico (xstar - δ) xstar ∩ Icc a b,
      dist (leftLimOn f xstar) (f x) = d} := by
    refine ⟨ε / 2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy_lt : y < xstar := hy.1.2
    have hy_dist : dist y xstar < δ0 := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt), neg_sub]
      linarith [hy.1.1]
    rw [dist_comm]
    exact (hδ0 hy_lt hy_dist).le
  have hnonneg : 0 ≤ leftQuasiMod f a b xstar δ :=
    dist_nonneg.trans (le_csSup hbdd ⟨y0, hy0_mem, rfl⟩)
  have hle : leftQuasiMod f a b xstar δ ≤ ε / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_lt : y < xstar := hy.1.2
    have hy_dist : dist y xstar < δ0 := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt), neg_sub]
      linarith [hy.1.1]
    rw [dist_comm]
    exact (hδ0 hy_lt hy_dist).le
  rw [abs_of_nonneg hnonneg]
  linarith

/-- Vanishing of the right local quasi-modulus $\varpi^+(f, x^*, \delta) \to 0$ as
$\delta \to 0^+$ for $f \in \mathrm{BV}[a, b]$ and $x^* \in [a, b)$. -/
theorem tendsto_rightQuasiMod_zero {f : ℝ → X} {a b xstar : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hx : xstar ∈ Ico a b) :
    Tendsto (rightQuasiMod f a b xstar) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ0, hδ0_pos, hδ0⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_rightLimOn hf hx) (ε / 2) (by positivity)
  refine ⟨δ0, hδ0_pos, fun δ hδ_pos hδ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ_dist ⊢
  have hδ_pos' : 0 < δ := mem_Ioi.mp hδ_pos
  have hδ_lt : δ < δ0 := by linarith [abs_of_pos hδ_pos']
  let y0 := min b (xstar + δ)
  have hy0_mem : y0 ∈ Ioc xstar (xstar + δ) ∩ Icc a b :=
    ⟨⟨lt_min hx.2 (by linarith), min_le_right _ _⟩,
      ⟨hx.1.trans (le_min hx.2.le (by linarith)), min_le_left _ _⟩⟩
  have hne : {d : ℝ | ∃ x ∈ Ioc xstar (xstar + δ) ∩ Icc a b,
      dist (rightLimOn f xstar) (f x) = d}.Nonempty :=
    ⟨dist (rightLimOn f xstar) (f y0), y0, hy0_mem, rfl⟩
  have hbdd : BddAbove {d : ℝ | ∃ x ∈ Ioc xstar (xstar + δ) ∩ Icc a b,
      dist (rightLimOn f xstar) (f x) = d} := by
    refine ⟨ε / 2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy_gt : xstar < y := hy.1.1
    have hy_dist : dist y xstar < δ0 := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
      linarith [hy.1.2]
    rw [dist_comm]
    exact (hδ0 hy_gt hy_dist).le
  have hnonneg : 0 ≤ rightQuasiMod f a b xstar δ :=
    dist_nonneg.trans (le_csSup hbdd ⟨y0, hy0_mem, rfl⟩)
  have hle : rightQuasiMod f a b xstar δ ≤ ε / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_gt : xstar < y := hy.1.1
    have hy_dist : dist y xstar < δ0 := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
      linarith [hy.1.2]
    rw [dist_comm]
    exact (hδ0 hy_gt hy_dist).le
  rw [abs_of_nonneg hnonneg]
  linarith

/-- Domination of the left local quasi-modulus of $f \in \mathrm{BV}[a, b]$ by that of its
cumulative variation function $v_f$ (`Lemma_QuasiMod_f<=QuasiMod_v_f`, left case). -/
theorem result_quasiMod_le_varFunc_left {f : ℝ → X} {a b xstar delta : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hx : xstar ∈ Ioc a b) (hdelta : 0 < delta) :
    leftQuasiMod f a b xstar delta ≤ leftQuasiMod (varFunc f a b) a b xstar delta := by
  have hab : a ≤ b := hx.1.le.trans hx.2
  have hv_bv : BoundedVariationOn (varFunc f a b) (Icc a b) := boundedVariationOn_varFunc hf hab
  let y0 := max a (xstar - delta)
  have hy0_mem : y0 ∈ Ico (xstar - delta) xstar ∩ Icc a b :=
    ⟨⟨le_max_right _ _, max_lt hx.1 (by linarith)⟩,
      ⟨le_max_left _ _, max_le hab (by linarith [hx.2])⟩⟩
  have hne_f : {d : ℝ | ∃ x ∈ Ico (xstar - delta) xstar ∩ Icc a b,
      dist (leftLimOn f xstar) (f x) = d}.Nonempty :=
    ⟨dist (leftLimOn f xstar) (f y0), y0, hy0_mem, rfl⟩
  have hbdd_v : BddAbove {d : ℝ | ∃ x ∈ Ico (xstar - delta) xstar ∩ Icc a b,
      dist (leftLimOn (varFunc f a b) xstar) (varFunc f a b x) = d} := by
    refine ⟨|leftLimOn (varFunc f a b) xstar| + totalVar f a b, ?_⟩
    rintro _ ⟨x, hxmem, rfl⟩
    have hv_nonneg : 0 ≤ varFunc f a b x := by
      rw [varFunc_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
      exact ENNReal.toReal_nonneg
    have hv_le : varFunc f a b x ≤ totalVar f a b := by
      rw [varFunc_def, totalVar_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
      exact ENNReal.toReal_mono hf (eVariationOn.mono _ inter_subset_left)
    rw [Real.dist_eq]
    calc
      |leftLimOn (varFunc f a b) xstar - varFunc f a b x| ≤
          |leftLimOn (varFunc f a b) xstar| + |varFunc f a b x| := abs_sub _ _
      _ ≤ |leftLimOn (varFunc f a b) xstar| + totalVar f a b := by
        rw [abs_of_nonneg hv_nonneg]; linarith
  refine csSup_le hne_f ?_
  rintro _ ⟨x, hxmem, rfl⟩
  have hle_pt : dist (leftLimOn f xstar) (f x) ≤
      dist (leftLimOn (varFunc f a b) xstar) (varFunc f a b x) := by
    have hlim_f : Tendsto (fun t ↦ dist (f t) (f x)) (𝓝[<] xstar)
        (𝓝 (dist (leftLimOn f xstar) (f x))) :=
      (tendsto_leftLimOn hf hx).dist tendsto_const_nhds
    have hlim_v : Tendsto (fun t ↦ varFunc f a b t - varFunc f a b x) (𝓝[<] xstar)
        (𝓝 (leftLimOn (varFunc f a b) xstar - varFunc f a b x)) :=
      (tendsto_leftLimOn hv_bv hx).sub tendsto_const_nhds
    have hev : ∀ᶠ t in 𝓝[<] xstar, dist (f t) (f x) ≤ varFunc f a b t - varFunc f a b x := by
      filter_upwards [Ioo_mem_nhdsLT hxmem.1.2] with t ht
      rw [dist_comm]
      exact dist_le_varFunc_sub hf hxmem.2.1 ht.1.le (ht.2.le.trans hx.2)
    have hlim_le : dist (leftLimOn f xstar) (f x) ≤
        leftLimOn (varFunc f a b) xstar - varFunc f a b x :=
      le_of_tendsto_of_tendsto hlim_f hlim_v hev
    exact hlim_le.trans (by rw [Real.dist_eq]; exact le_abs_self _)
  exact hle_pt.trans (le_csSup hbdd_v ⟨x, hxmem, rfl⟩)

/-- Domination of the right local quasi-modulus of $f \in \mathrm{BV}[a, b]$ by that of its
cumulative variation function $v_f$ (`Lemma_QuasiMod_f<=QuasiMod_v_f`, right case). -/
theorem result_quasiMod_le_varFunc_right {f : ℝ → X} {a b xstar delta : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hx : xstar ∈ Ico a b) (hdelta : 0 < delta) :
    rightQuasiMod f a b xstar delta ≤ rightQuasiMod (varFunc f a b) a b xstar delta := by
  have hab : a ≤ b := hx.1.trans hx.2.le
  have hv_bv : BoundedVariationOn (varFunc f a b) (Icc a b) := boundedVariationOn_varFunc hf hab
  let y0 := min b (xstar + delta)
  have hy0_mem : y0 ∈ Ioc xstar (xstar + delta) ∩ Icc a b :=
    ⟨⟨lt_min hx.2 (by linarith), min_le_right _ _⟩,
      ⟨hx.1.trans (le_min hx.2.le (by linarith)), min_le_left _ _⟩⟩
  have hne_f : {d : ℝ | ∃ x ∈ Ioc xstar (xstar + delta) ∩ Icc a b,
      dist (rightLimOn f xstar) (f x) = d}.Nonempty :=
    ⟨dist (rightLimOn f xstar) (f y0), y0, hy0_mem, rfl⟩
  have hbdd_v : BddAbove {d : ℝ | ∃ x ∈ Ioc xstar (xstar + delta) ∩ Icc a b,
      dist (rightLimOn (varFunc f a b) xstar) (varFunc f a b x) = d} := by
    refine ⟨|rightLimOn (varFunc f a b) xstar| + totalVar f a b, ?_⟩
    rintro _ ⟨x, hxmem, rfl⟩
    have hv_nonneg : 0 ≤ varFunc f a b x := by
      rw [varFunc_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
      exact ENNReal.toReal_nonneg
    have hv_le : varFunc f a b x ≤ totalVar f a b := by
      rw [varFunc_def, totalVar_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
      exact ENNReal.toReal_mono hf (eVariationOn.mono _ inter_subset_left)
    rw [Real.dist_eq]
    calc
      |rightLimOn (varFunc f a b) xstar - varFunc f a b x| ≤
          |rightLimOn (varFunc f a b) xstar| + |varFunc f a b x| := abs_sub _ _
      _ ≤ |rightLimOn (varFunc f a b) xstar| + totalVar f a b := by
        rw [abs_of_nonneg hv_nonneg]; linarith
  refine csSup_le hne_f ?_
  rintro _ ⟨x, hxmem, rfl⟩
  have hle_pt : dist (rightLimOn f xstar) (f x) ≤
      dist (rightLimOn (varFunc f a b) xstar) (varFunc f a b x) := by
    have hlim_f : Tendsto (fun t ↦ dist (f t) (f x)) (𝓝[>] xstar)
        (𝓝 (dist (rightLimOn f xstar) (f x))) :=
      (tendsto_rightLimOn hf hx).dist tendsto_const_nhds
    have hlim_v : Tendsto (fun t ↦ varFunc f a b x - varFunc f a b t) (𝓝[>] xstar)
        (𝓝 (varFunc f a b x - rightLimOn (varFunc f a b) xstar)) :=
      tendsto_const_nhds.sub (tendsto_rightLimOn hv_bv hx)
    have hev : ∀ᶠ t in 𝓝[>] xstar, dist (f t) (f x) ≤ varFunc f a b x - varFunc f a b t := by
      filter_upwards [Ioo_mem_nhdsGT hxmem.1.1] with t ht
      exact dist_le_varFunc_sub hf (hx.1.trans ht.1.le) ht.2.le hxmem.2.2
    have hlim_le : dist (rightLimOn f xstar) (f x) ≤
        varFunc f a b x - rightLimOn (varFunc f a b) xstar :=
      le_of_tendsto_of_tendsto hlim_f hlim_v hev
    exact hlim_le.trans (by rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _)
  exact hle_pt.trans (le_csSup hbdd_v ⟨x, hxmem, rfl⟩)

end QuasiModuli

end Papers.arxiv_2304_12375
