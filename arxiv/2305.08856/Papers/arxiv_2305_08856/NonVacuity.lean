module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Benítez-Babilonia, R. Felipe, L. Rubio,
   "Some results of fixed point of non-expansive mappings on asymmetric spaces",
   arXiv:2305.08856, https://arxiv.org/abs/2305.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_08856/README.md.
-/

public import Papers.arxiv_2305_08856.NonexpansiveFixedPoint

/-!
# Joint Non-Vacuity Witnesses on a Strictly Asymmetric $f$-Banach Space

This module verifies that the standing hypotheses of the main fixed point theorems of
L. Benítez-Babilonia, R. Felipe, and L. Rubio, *Some results of fixed point of non-expansive
mappings on asymmetric spaces* (`arXiv:2305.08856v1`), hold jointly on the strictly asymmetric
$f$-Banach space $(\mathbb{R}, \|\cdot|_{d_1})$ (`exampleAsymmetricNormD1`) and the compact
convex set $K = [0, 1]$ (`Set.Icc (0 : ℝ) 1`), under standard Lean axioms:

- Strict asymmetry, `ForwardImpBackwardConvergence` (with $C = 4$), $f$-Banach completeness, and
  identification of the forward topology $\tau^f$ with the standard topology on $\mathbb{R}$.
- $f$-closedness, $f$-boundedness, $f$-compactness, weak $f$-compactness, and forward normal
  structure of $K = [0, 1]$ in $(\mathbb{R}, \|\cdot|_{d_1})$.
- Joint instantiations of Theorems 5.1, 5.3, 5.4, 5.5, 5.6, Lemma 5.7, and Theorem 5.9 on
  strictly asymmetric spaces, including a non-contractive, non-identity $f$-non-expansive map
  $T(x) = \min(x, 1/2)$ on $[0, 1]$.
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace PaperLib

namespace Papers.arxiv_2305_08856

/-! ### Norm bounds and structure of $(\mathbb{R}, \|\cdot|_{d_1})$ -/

private theorem abs_le_four_mul_exampleAsymmetricNormD1 (z : ℝ) :
    |z| ≤ 4 * exampleAsymmetricNormD1 z := by
  rw [exampleAsymmetricNormD1_apply, abs_le]
  have h1 := le_max_left z (-(1 / 4 : ℝ) * z)
  have h2 := le_max_right z (-(1 / 4 : ℝ) * z)
  constructor <;> linarith

private theorem exampleAsymmetricNormD1_le_abs (z : ℝ) :
    exampleAsymmetricNormD1 z ≤ |z| := by
  rw [exampleAsymmetricNormD1_apply]
  refine max_le (le_abs_self z) ?_
  have h1 := neg_le_abs z
  have h2 := abs_nonneg z
  linarith

/-- The asymmetric norm `exampleAsymmetricNormD1` on $\mathbb{R}$ is strictly asymmetric:
$\|1|_{d_1} = 1 \ne \frac{1}{4} = \|-1|_{d_1}$. -/
theorem exampleAsymmetricNormD1_strictly_asymmetric :
    exampleAsymmetricNormD1 1 ≠ exampleAsymmetricNormD1 (-1) := by
  norm_num [exampleAsymmetricNormD1_apply]

/-- On $(\mathbb{R}, \|\cdot|_{d_1})$, $f$-convergence implies $b$-convergence (with constant
$C = 4$). -/
theorem forwardImpBackwardConvergence_exampleAsymmetricNormD1 :
    ForwardImpBackwardConvergence exampleAsymmetricNormD1.quasiMetric := by
  rw [forwardImpBackwardConvergence_iff_exists_neg_le_mul]
  refine ⟨4, by norm_num, fun z ↦ ?_⟩
  simp only [exampleAsymmetricNormD1_apply]
  have h1 := le_max_left z (-(1 / 4 : ℝ) * z)
  have h2 := le_max_right z (-(1 / 4 : ℝ) * z)
  exact max_le (by linarith) (by linarith)

/-- The strictly asymmetric normed space $(\mathbb{R}, \|\cdot|_{d_1})$ is $f$-Banach. -/
theorem isForwardBanach_exampleAsymmetricNormD1 :
    IsForwardBanach exampleAsymmetricNormD1 := by
  rw [isForwardBanach_iff, isForwardComplete_iff]
  intro u hu
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := isForwardCauchy_iff.mp hu (ε / 4) (by linarith)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have h1 : exampleAsymmetricNormD1 (u n - u m) < ε / 4 := hN m n hm hmn
      rw [Real.dist_eq, abs_sub_comm]
      linarith [abs_le_four_mul_exampleAsymmetricNormD1 (u n - u m)]
    · have h1 : exampleAsymmetricNormD1 (u m - u n) < ε / 4 := hN n m hn hnm
      rw [Real.dist_eq]
      linarith [abs_le_four_mul_exampleAsymmetricNormD1 (u m - u n)]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, forwardConvergesTo_iff.mpr ?_⟩
  refine squeeze_zero (g := fun n ↦ dist (u n) x)
    (fun n ↦ exampleAsymmetricNormD1.nonneg _)
    (fun n ↦ by
      change exampleAsymmetricNormD1 (u n - x) ≤ dist (u n) x
      rw [Real.dist_eq]
      exact exampleAsymmetricNormD1_le_abs (u n - x))
    (tendsto_iff_dist_tendsto_zero.mp hx)

/-- The forward topology of `exampleAsymmetricNormD1` coincides with the standard topology on
$\mathbb{R}$. -/
theorem forwardTopology_exampleAsymmetricNormD1_eq :
    forwardTopology exampleAsymmetricNormD1.quasiMetric = (inferInstance : TopologicalSpace ℝ) := by
  ext s
  rw [← isForwardOpen_def, isForwardOpen_iff, Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨r, hr, hsub⟩ := h x hx
    refine ⟨r, hr, fun y hy ↦ hsub ?_⟩
    rw [mem_forwardOpenBall, Metric.AsymmetricNorm.quasiMetric_apply]
    have hdist : |y - x| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact (exampleAsymmetricNormD1_le_abs (y - x)).trans_lt hdist
  · intro h x hx
    obtain ⟨r, hr, hsub⟩ := h x hx
    refine ⟨r / 4, by linarith, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hp : exampleAsymmetricNormD1 (y - x) < r / 4 := mem_forwardOpenBall.mp hy
    linarith [abs_le_four_mul_exampleAsymmetricNormD1 (y - x)]

/-! ### Properties of $K = [0, 1]$ in $(\mathbb{R}, \|\cdot|_{d_1})$ -/

/-- $K = [0, 1]$ is $f$-closed in $(\mathbb{R}, \|\cdot|_{d_1})$. -/
theorem isForwardClosed_Icc_exampleAsymmetricNormD1 :
    IsForwardClosed exampleAsymmetricNormD1.quasiMetric (Set.Icc (0 : ℝ) 1) := by
  rw [isForwardClosed_iff, forwardTopology_exampleAsymmetricNormD1_eq]
  exact isClosed_Icc

/-- $K = [0, 1]$ is $f$-bounded in $(\mathbb{R}, \|\cdot|_{d_1})$. -/
theorem isForwardBounded_Icc_exampleAsymmetricNormD1 :
    IsForwardBounded exampleAsymmetricNormD1 (Set.Icc (0 : ℝ) 1) := by
  rw [isForwardBounded_iff]
  refine ⟨0, 2, by norm_num, fun x hx ↦ ?_⟩
  rw [mem_forwardOpenBall, Metric.AsymmetricNorm.quasiMetric_apply, sub_zero,
    exampleAsymmetricNormD1_apply]
  have h0 : 0 ≤ x := hx.1
  have h1 : x ≤ 1 := hx.2
  exact max_lt (by linarith) (by linarith)

/-- $K = [0, 1]$ is $f$-compact in $(\mathbb{R}, \|\cdot|_{d_1})$. -/
theorem isForwardCompact_Icc_exampleAsymmetricNormD1 :
    IsForwardCompact exampleAsymmetricNormD1.quasiMetric (Set.Icc (0 : ℝ) 1) := by
  rw [isForwardCompact_iff, forwardTopology_exampleAsymmetricNormD1_eq]
  exact isCompact_Icc

/-- $K = [0, 1]$ is weakly $f$-compact in $(\mathbb{R}, \|\cdot|_{d_1})$. -/
theorem isWeaklyForwardCompact_Icc_exampleAsymmetricNormD1 :
    IsWeaklyForwardCompact exampleAsymmetricNormD1 (Set.Icc (0 : ℝ) 1) :=
  isForwardCompact_Icc_exampleAsymmetricNormD1.isWeaklyForwardCompact

/-- $K = [0, 1]$ has forward normal structure in $(\mathbb{R}, \|\cdot|_{d_1})$. -/
theorem hasForwardNormalStructure_Icc_exampleAsymmetricNormD1 :
    HasForwardNormalStructure exampleAsymmetricNormD1 (Set.Icc (0 : ℝ) 1) := by
  rw [hasForwardNormalStructure_iff]
  refine ⟨convex_Icc 0 1, fun H hHIcc hHconv hHbdd hHpos ↦ ?_⟩
  have hHne : H.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp [asymmetricDiam_def] at hHpos
  have hHbelow : BddBelow H := ⟨0, fun x hx ↦ (hHIcc hx).1⟩
  have hHabove : BddAbove H := ⟨1, fun x hx ↦ (hHIcc hx).2⟩
  let a : ℝ := sInf H
  let b : ℝ := sSup H
  let u : ℝ := (a + b) / 2
  have hba_le : b - a ≤ asymmetricDiam exampleAsymmetricNormD1 H := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v, hvH, hv⟩ := exists_lt_of_lt_csSup hHne (show b - ε / 2 < b by linarith)
    obtain ⟨w, hwH, hw⟩ := exists_lt_of_csInf_lt hHne (show a < a + ε / 2 by linarith)
    have hdiam := le_asymmetricDiam hHbdd hwH hvH
    have hle : v - w ≤ exampleAsymmetricNormD1 (v - w) := by
      rw [exampleAsymmetricNormD1_apply]
      exact le_max_left _ _
    linarith
  have hba_pos : 0 < b - a := by
    by_contra! hle
    have hsub : H.Subsingleton := fun x hx y hy ↦ by
      have hx1 : a ≤ x := csInf_le hHbelow hx
      have hx2 : x ≤ b := le_csSup hHabove hx
      have hy1 : a ≤ y := csInf_le hHbelow hy
      have hy2 : y ≤ b := le_csSup hHabove hy
      linarith
    have h0 := (asymmetricDiam_eq_zero_iff_subsingleton hHbdd).mpr hsub
    linarith
  have huH : u ∈ H := by
    obtain ⟨w, hwH, hwu⟩ := exists_lt_of_csInf_lt hHne (show a < u by dsimp [u]; linarith)
    obtain ⟨v, hvH, huv⟩ := exists_lt_of_lt_csSup hHne (show u < b by dsimp [u]; linarith)
    exact hHconv.ordConnected.out hwH hvH ⟨hwu.le, huv.le⟩
  have hrad : forwardRadius exampleAsymmetricNormD1 u H ≤ (b - a) / 2 := by
    refine forwardRadius_le_of_forall hHne fun v hvH ↦ ?_
    have hv1 : a ≤ v := csInf_le hHbelow hvH
    have hv2 : v ≤ b := le_csSup hHabove hvH
    rw [exampleAsymmetricNormD1_apply]
    exact max_le (by dsimp [u]; linarith) (by dsimp [u]; linarith)
  exact ⟨u, huH, by linarith⟩

/-! ### Joint non-vacuity instantiations of Section 5 theorems -/

private theorem forwardTopology_restrict_Icc_exampleDistD1_eq :
    forwardTopology (Metric.restrictQuasiMetric exampleDistD1 (Set.Icc (0 : ℝ) 1)) =
      (inferInstance : TopologicalSpace (Set.Icc (0 : ℝ) 1)) := by
  ext s
  rw [← isForwardOpen_def, isForwardOpen_iff, Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨r, hr, hsub⟩ := h x hx
    refine ⟨r, hr, fun y hy ↦ hsub ?_⟩
    rw [mem_forwardOpenBall, Metric.restrictQuasiMetric_apply,
      ← exampleAsymmetricNormD1_quasiMetric, Metric.AsymmetricNorm.quasiMetric_apply]
    have hdist : |y.1 - x.1| < r := by
      simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hy
    exact (exampleAsymmetricNormD1_le_abs (y.1 - x.1)).trans_lt hdist
  · intro h x hx
    obtain ⟨r, hr, hsub⟩ := h x hx
    refine ⟨r / 4, by linarith, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hp : exampleAsymmetricNormD1 (y.1 - x.1) < r / 4 := by
      have := mem_forwardOpenBall.mp hy
      rwa [Metric.restrictQuasiMetric_apply, ← exampleAsymmetricNormD1_quasiMetric,
        Metric.AsymmetricNorm.quasiMetric_apply] at this
    linarith [abs_le_four_mul_exampleAsymmetricNormD1 (y.1 - x.1)]

private theorem forwardImpBackward_restrict_Icc_exampleDistD1 :
    ForwardImpBackwardConvergence
      (Metric.restrictQuasiMetric exampleDistD1 (Set.Icc (0 : ℝ) 1)) := by
  rw [forwardImpBackwardConvergence_iff]
  intro u x₀ hu
  have hu' : ForwardConvergesTo exampleAsymmetricNormD1.quasiMetric (fun n ↦ (u n).1) x₀.1 := by
    rw [forwardConvergesTo_iff] at hu ⊢
    simpa only [Metric.restrictQuasiMetric_apply, ← exampleAsymmetricNormD1_quasiMetric] using hu
  have hbu' := forwardImpBackwardConvergence_iff.mp
    forwardImpBackwardConvergence_exampleAsymmetricNormD1 (fun n ↦ (u n).1) x₀.1 hu'
  rw [backwardConvergesTo_iff] at hbu' ⊢
  simpa only [Metric.restrictQuasiMetric_apply, ← exampleAsymmetricNormD1_quasiMetric] using hbu'

/-- Joint non-vacuity of **Theorem 5.1** on the strictly asymmetric space
$(\mathbb{R}, d_1)$ with $Tx = \frac{1}{2}x$, which is an $f$-contraction but not a
$b$-contraction. -/
theorem nonVacuity_theorem_5_1 :
    (∃! x : ℝ, exampleMapHalf x = x) ∧ ¬ IsBackwardContraction exampleDistD1 exampleMapHalf := by
  have hcomp : IsForwardComplete exampleDistD1 := by
    rw [← exampleAsymmetricNormD1_quasiMetric]
    exact isForwardBanach_iff.mp isForwardBanach_exampleAsymmetricNormD1
  have hfb : ForwardImpBackwardConvergence exampleDistD1 := by
    rw [← exampleAsymmetricNormD1_quasiMetric]
    exact forwardImpBackwardConvergence_exampleAsymmetricNormD1
  exact ⟨existsUnique_fixedPoint_of_isForwardContraction hcomp
    isForwardContraction_exampleMapHalf hfb, not_isBackwardContraction_exampleMapHalf⟩

/-- Joint non-vacuity of **Theorem 5.3** on the strictly asymmetric compact
space $([0, 1], d_1|_{[0, 1]})$ with the $b$-contraction $Tx = \frac{1}{8}x$. -/
theorem nonVacuity_theorem_5_3 :
    let K := Set.Icc (0 : ℝ) 1
    let T : K → K := fun x ↦ ⟨(1 / 8 : ℝ) * x.1, by linarith [x.2.1], by linarith [x.2.2]⟩
    ∃! x : K, T x = x := by
  let K := Set.Icc (0 : ℝ) 1
  let dK := Metric.restrictQuasiMetric exampleDistD1 K
  let T : K → K := fun x ↦ ⟨(1 / 8 : ℝ) * x.1, by linarith [x.2.1], by linarith [x.2.2]⟩
  have : Nonempty K := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hcomp : IsForwardCompact dK (Set.univ : Set K) := by
    rw [isForwardCompact_iff, forwardTopology_restrict_Icc_exampleDistD1_eq]
    have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_univ
  have hT : IsBackwardContraction dK T := by
    refine isBackwardContraction_iff.mpr ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ ?_⟩
    simp only [dK, T, Metric.restrictQuasiMetric_apply, exampleDistD1_eq_max]
    have h1 := le_max_left (x.1 - y.1) ((1 / 4 : ℝ) * (y.1 - x.1))
    have h2 := le_max_right (x.1 - y.1) ((1 / 4 : ℝ) * (y.1 - x.1))
    exact max_le (by linarith) (by linarith)
  exact existsUnique_fixedPoint_of_isBackwardContraction hcomp.isSeqForwardCompact hT
    forwardImpBackward_restrict_Icc_exampleDistD1

/-- Joint non-vacuity of **Theorem 5.4** on the strictly asymmetric $f$-compact
space $([0, 1], d_1|_{[0, 1]})$ with the $f$-shrinkage map $Tx = \frac{1}{2}x$. -/
theorem nonVacuity_theorem_5_4 :
    let K := Set.Icc (0 : ℝ) 1
    let T : K → K := fun x ↦ ⟨exampleMapHalf x.1, by
      simp only [exampleMapHalf_apply]; constructor <;> linarith [x.2.1, x.2.2]⟩
    ∃! x : K, T x = x := by
  let K := Set.Icc (0 : ℝ) 1
  let dK := Metric.restrictQuasiMetric exampleDistD1 K
  let T : K → K := fun x ↦ ⟨exampleMapHalf x.1, by
    simp only [exampleMapHalf_apply]; constructor <;> linarith [x.2.1, x.2.2]⟩
  have : Nonempty K := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hcomp : IsForwardCompact dK (Set.univ : Set K) := by
    rw [isForwardCompact_iff, forwardTopology_restrict_Icc_exampleDistD1_eq]
    have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_univ
  have hT : IsForwardShrinkage dK T := by
    refine isForwardShrinkage_iff.mpr fun x y hxy ↦ ?_
    have hpos : 0 < dK x y := by
      have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hxy (Subtype.ext h.symm)
      have habs : 0 < |y.1 - x.1| := abs_pos.mpr hne
      have hle := abs_le_four_mul_exampleAsymmetricNormD1 (y.1 - x.1)
      have heq : dK x y = exampleAsymmetricNormD1 (y.1 - x.1) := by
        dsimp only [dK]
        rw [Metric.restrictQuasiMetric_apply, ← exampleAsymmetricNormD1_quasiMetric,
          Metric.AsymmetricNorm.quasiMetric_apply]
      linarith
    have hhalf : dK (T x) (T y) ≤ (1 / 2 : ℝ) * dK x y := by
      simp only [dK, T, Metric.restrictQuasiMetric_apply, exampleDistD1_eq_max,
        exampleMapHalf_apply]
      have h1 := le_max_left (y.1 - x.1) ((1 / 4 : ℝ) * (x.1 - y.1))
      have h2 := le_max_right (y.1 - x.1) ((1 / 4 : ℝ) * (x.1 - y.1))
      exact max_le (by linarith) (by linarith)
    linarith
  exact existsUnique_fixedPoint_of_isForwardShrinkage hcomp hT
    forwardImpBackward_restrict_Icc_exampleDistD1

/-- Joint non-vacuity of **Theorem 5.5**, **Theorem 5.6**,
**Lemma 5.7**, and **Theorem 5.9** on the strictly asymmetric
$f$-Banach space $(\mathbb{R}, \|\cdot|_{d_1})$ with $K = [0, 1]$ and the non-contractive,
non-identity $f$-non-expansive map $T(x) = \min(x, 1/2)$. -/
theorem nonVacuity_nonexpansive_theorems :
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    let T : ℝ → ℝ := fun x ↦ min x (1 / 2)
    T 1 ≠ 1 ∧
    (¬ ∃ k < (1 : ℝ), ∀ x ∈ K, ∀ y ∈ K,
      exampleAsymmetricNormD1.quasiMetric (T x) (T y) ≤
        k * exampleAsymmetricNormD1.quasiMetric x y) ∧
    (∃ u ∈ K, T u = u) ∧
    (∃ u ∈ K, T u = u) ∧
    (∃ x : ℕ → ℝ, IsFixedPointForwardApproxSeq exampleAsymmetricNormD1 K T x) ∧
    (∃ u ∈ K, T u = u) := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let T : ℝ → ℝ := fun x ↦ min x (1 / 2)
  have hKne : K.Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hKconv : Convex ℝ K := convex_Icc 0 1
  have hTK : IsTInvariant T K := by
    rw [isTInvariant_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨le_min hx.1 (by norm_num), (min_le_right x (1 / 2)).trans (by norm_num)⟩
  have hTne : IsForwardNonexpansiveOn exampleAsymmetricNormD1.quasiMetric K T := by
    refine isForwardNonexpansiveOn_iff.mpr fun x _ y _ ↦ ?_
    simp only [T, Metric.AsymmetricNorm.quasiMetric_apply, exampleAsymmetricNormD1_apply]
    rcases le_total x y with hxy | hyx
    · have h1 : min y (1 / 2 : ℝ) - min x (1 / 2 : ℝ) ≤ y - x := by
        rcases le_total x (1 / 2) with hx | hx <;> rcases le_total y (1 / 2) with hy | hy <;>
          simp only [min_eq_left, min_eq_right, hx, hy] <;> linarith
      have h2 : 0 ≤ min y (1 / 2 : ℝ) - min x (1 / 2 : ℝ) :=
        sub_nonneg.mpr (min_le_min_right (1 / 2) hxy)
      have h3 := le_max_left (y - x) (-(1 / 4 : ℝ) * (y - x))
      exact max_le (by linarith) (by linarith)
    · have h1 : min x (1 / 2 : ℝ) - min y (1 / 2 : ℝ) ≤ x - y := by
        rcases le_total x (1 / 2) with hx | hx <;> rcases le_total y (1 / 2) with hy | hy <;>
          simp only [min_eq_left, min_eq_right, hx, hy] <;> linarith
      have h2 : 0 ≤ min x (1 / 2 : ℝ) - min y (1 / 2 : ℝ) :=
        sub_nonneg.mpr (min_le_min_right (1 / 2) hyx)
      have h3 := le_max_right (y - x) (-(1 / 4 : ℝ) * (y - x))
      exact max_le (by linarith) (by linarith)
  have hTIimg : (fun x ↦ T x - x) '' K = Set.Icc (-1 / 2 : ℝ) 0 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp [T]
      rcases le_total x (1 / 2) with hx' | hx'
      · rw [min_eq_left hx']; constructor <;> linarith
      · rw [min_eq_right hx']; constructor <;> linarith [hx.2]
    · intro ht
      refine ⟨1 / 2 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      dsimp [T]
      rw [min_eq_right (by linarith [ht.2])]
      ring
  have hTIcl : IsForwardClosed exampleAsymmetricNormD1.quasiMetric ((fun x ↦ T x - x) '' K) := by
    rw [hTIimg, isForwardClosed_iff, forwardTopology_exampleAsymmetricNormD1_eq]
    exact isClosed_Icc
  have h55 : ∃ u ∈ K, T u = u := exists_fixedPoint_schauder_type exampleAsymmetricNormD1 hKne
    isForwardCompact_Icc_exampleAsymmetricNormD1 hKconv hTK hTne
    forwardImpBackwardConvergence_exampleAsymmetricNormD1
  have h56 : ∃ u ∈ K, T u = u := exists_fixedPoint_of_isForwardClosed_sub_id exampleAsymmetricNormD1
    isForwardBanach_exampleAsymmetricNormD1 isForwardClosed_Icc_exampleAsymmetricNormD1
    isForwardBounded_Icc_exampleAsymmetricNormD1 hKconv hKne hTK hTne hTIcl
    forwardImpBackwardConvergence_exampleAsymmetricNormD1
  have h57 : ∃ x : ℕ → ℝ, IsFixedPointForwardApproxSeq exampleAsymmetricNormD1 K T x :=
    exists_fixedPointForwardApproxSeq exampleAsymmetricNormD1
      isForwardBanach_exampleAsymmetricNormD1 hKne hKconv
      isForwardClosed_Icc_exampleAsymmetricNormD1 isForwardBounded_Icc_exampleAsymmetricNormD1
      hTK hTne forwardImpBackwardConvergence_exampleAsymmetricNormD1
  have h59 : ∃ u ∈ K, T u = u := exists_fixedPoint_kirk_type exampleAsymmetricNormD1
    isForwardBanach_exampleAsymmetricNormD1 hKne hKconv
    isForwardBounded_Icc_exampleAsymmetricNormD1 isWeaklyForwardCompact_Icc_exampleAsymmetricNormD1
    hTK hTne hasForwardNormalStructure_Icc_exampleAsymmetricNormD1
    forwardImpBackwardConvergence_exampleAsymmetricNormD1
  refine ⟨by norm_num [T], ?_, h55, h56, h57, h59⟩
  rintro ⟨k, hk1, hk⟩
  have h01 := hk 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [Metric.AsymmetricNorm.quasiMetric_apply, exampleAsymmetricNormD1_apply] at h01
  norm_num [T] at h01
  linarith

end Papers.arxiv_2305_08856

end
