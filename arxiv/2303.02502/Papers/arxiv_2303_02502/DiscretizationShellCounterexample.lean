module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.DiscretizationTiling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Subquadratic Shell Counterexample for Tail Quadrature

Explicit one-dimensional counterexample `not_tailIntegral_sub_tilingTailIntegral_without_noncrit`
demonstrating under standard Lean axioms that in the subquadratic regime `1 < p < 2` (exemplified
by `d = 1`, `p = 3 / 2`, any `0 < s < 1`), the `O(h r^{p - 1 - s p})` bound on
`|T_r^s(x) - \tilde{T}_r^s(x)|` claimed in Lemma 4.2 fails at critical points
(`∇ φ x = 0`), even for globally smooth, bounded, globally Lipschitz `φ(z) = sin(z_0)^2`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Lemma 4.2 (lines 1214–1257).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

private lemma volume_coord_eq_const_zero_shell (i : Fin 1) (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) {y | y i = c} = 0 := by
  let S : Set (Fin 1 → ℝ) := Set.pi Set.univ fun j ↦ if j = i then ({c} : Set ℝ) else Set.univ
  have hmeas : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact measurableSet_singleton c; exact MeasurableSet.univ]
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ)) ⁻¹' S = {y | y i = c} := by
    ext y; simp only [S, mem_preimage, mem_univ_pi, mem_ofPred_eq]
    exact ⟨fun h ↦ by simpa using h i, fun h j ↦ by split_ifs with hj <;> simp [hj, h]⟩
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma neg_preimage_gridCube_ae_eq_shell (h : ℝ) (α : Fin 1 → ℤ) :
    ((fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) ⁻¹' gridCube h (-α)) =ᵐ[volume]
      gridCube h α := by
  rw [ae_eq_set]; constructor
  · refine measure_mono_null (t := ⋃ i : Fin 1, {y | y i = h * (α i : ℝ) + h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero_shell i _)
    rcases hy with ⟨hA, hB⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hB; obtain ⟨i, hi⟩ := hB; have hiA := hA i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith) (hi (by linarith))⟩
  · refine measure_mono_null (t := ⋃ i : Fin 1, {y | y i = h * (α i : ℝ) - h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero_shell i _)
    rcases hy with ⟨hB, hA⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hA; obtain ⟨i, hi⟩ := hA; have hiB := hB i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith [hi (by linarith)]) hiB.1⟩

private lemma finset_biUnion_ae_eq_shell {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f g : ι → Set α} (hfg : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (⋃ i ∈ s, f i) =ᵐ[μ] (⋃ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact (hfg a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))

private lemma neg_preimage_compl_tilingBall_ae_eq_shell (h r : ℝ) :
    ((fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) ⁻¹' (tilingBall h r)ᶜ) =ᵐ[volume]
      (tilingBall h r)ᶜ := by
  have htiling_ae : ((fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) ⁻¹' tilingBall h r) =ᵐ[volume]
      tilingBall h r := by
    by_cases hh : 0 < h
    · have hmem_neg (α : Fin 1 → ℤ) :
          -α ∈ gridBallFinset (d := 1) h r ↔ α ∈ gridBallFinset (d := 1) h r := by
        simp [mem_gridBallFinset_iff hh]
      have hpre : (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) ⁻¹' tilingBall h r =
          ⋃ α ∈ gridBallFinset (d := 1) h r, (fun y ↦ -y) ⁻¹' gridCube h (-α) := by
        ext y; simp only [tilingBall_def, mem_preimage, mem_iUnion, exists_prop]
        exact ⟨fun ⟨β, hβ, hy⟩ ↦ ⟨-β, (hmem_neg _).mp (by simpa using hβ), by simpa using hy⟩,
          fun ⟨α, hα, hy⟩ ↦ ⟨-α, (hmem_neg α).mpr hα, hy⟩⟩
      rw [hpre, tilingBall_def]
      exact finset_biUnion_ae_eq_shell _ fun α _ ↦ neg_preimage_gridCube_ae_eq_shell h α
    · have hemp : gridBallFinset (d := 1) h r = ∅ := by simp [gridBallFinset_def, hh]
      simp [tilingBall_def, hemp]
  exact htiling_ae.compl

private lemma norm_fin1_eq_abs_shell (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma measureReal_Ico_fin1_shell (a b : ℝ) (hab : a ≤ b) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).real {y : EuclideanSpace ℝ (Fin 1) |
      a ≤ y 0 ∧ y 0 < b} = b - a := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | a ≤ y 0 ∧ y 0 < b}
  have hmeas : MeasurableSet S :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico
  have hpre : (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ⁻¹' S =
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ico a b) := by
    ext z; simp only [S, mem_preimage, mem_univ_pi, Fin.forall_fin_one, Set.mem_Ico]; rfl
  rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
    hmeas.nullMeasurableSet, hpre, Real.volume_pi_Ico]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hab)

private lemma tilingBall_quarter_fin1_shell {r : ℝ} (hr : 0 < r) :
    tilingBall (d := 1) (r / 4) r =
      {y : EuclideanSpace ℝ (Fin 1) | -(7 / 8 : ℝ) * r ≤ y 0 ∧ y 0 < (7 / 8 : ℝ) * r} := by
  let h := r / 4
  have hh : 0 < h := by dsimp [h]; positivity
  ext y; rw [mem_tilingBall_iff]; constructor
  · rintro ⟨α, hαS, hyα⟩
    have hα_lt := mem_ball_zero_iff.mp ((mem_gridBallFinset_iff hh).mp hαS)
    have hα_abs : |(α 0 : ℝ)| < 4 := by
      have h1 : |h * (α 0 : ℝ)| ≤ ‖gridPoint h α‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gridPoint h α) 0
      rw [abs_mul, abs_of_pos hh] at h1; dsimp [h] at h1; nlinarith
    have hlt4 : α 0 < 4 := by exact_mod_cast (abs_lt.mp hα_abs).2
    have hgt4 : -4 < α 0 := by exact_mod_cast (abs_lt.mp hα_abs).1
    have h1 : (α 0 : ℝ) ≤ 3 := by exact_mod_cast (by omega : α 0 ≤ 3)
    have h2 : (-3 : ℝ) ≤ (α 0 : ℝ) := by exact_mod_cast (by omega : -3 ≤ α 0)
    have hy0 := mem_gridCube_iff.mp hyα 0; dsimp [h] at hy0; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨α, hyα⟩ := mem_iUnion.mp ((iUnion_gridCube (d := 1) hh).symm ▸ mem_univ y)
    refine ⟨α, (mem_gridBallFinset_iff hh).mpr (mem_ball_zero_iff.mpr ?_), hyα⟩
    have hy0 := mem_gridCube_iff.mp hyα 0; dsimp [h] at hy0
    have hlt4 : α 0 < 4 := by
      by_contra hge; push Not at hge
      have : (4 : ℝ) ≤ (α 0 : ℝ) := by exact_mod_cast hge
      nlinarith
    have hgt4 : -4 < α 0 := by
      by_contra hle; push Not at hle
      have : (α 0 : ℝ) ≤ -4 := by exact_mod_cast hle
      nlinarith
    have habs3 : |(α 0 : ℝ)| ≤ 3 := abs_le.mpr
      ⟨by exact_mod_cast (by omega : -3 ≤ α 0), by exact_mod_cast (by omega : α 0 ≤ 3)⟩
    rw [norm_gridPoint, abs_of_pos hh, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.sqrt_sq_eq_abs]; dsimp [h]; nlinarith

/-- Discrepancy counterexample in dimension `d = 1` at `p = 3 / 2` (for any `0 < s < 1`):
`φ(z) = sin(z_0)^2` belongs to `C_b^4(B_{1/2}(0))`, is globally bounded and globally Lipschitz
(`LipschitzWith 2 φ`), yet `|tailIntegral s (3 / 2) φ r 0 - tilingTailIntegral s (3 / 2) φ h r 0|`
fails `O(h r^{p - 1 - s p})` along `h = r / 4` as `r → 0⁺` because `∇ φ 0 = 0`. -/
theorem not_tailIntegral_sub_tilingTailIntegral_without_noncrit {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let φ : E₁ → ℝ := fun z ↦ Real.sin (z 0) ^ 2
    IsBoundedContDiffOn 4 (Metric.ball (0 : E₁) (1 / 2)) φ ∧
      BddAbove ((fun z : E₁ ↦ |φ z|) '' Set.univ) ∧
      LipschitzWith 2 φ ∧
      ¬ ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < (1 / 2 : ℝ) / (2 * (1 + Real.sqrt (1 : ℕ) / 8)) →
        0 < h → h ≤ r / 4 →
          |tailIntegral s (3 / 2) φ r 0 - tilingTailIntegral s (3 / 2) φ h r 0| ≤
            C * h * r ^ ((3 / 2 : ℝ) - 1 - s * (3 / 2)) := by
  have _ := hs₁
  intro E₁ φ
  let L : E₁ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) φ := (Real.contDiff_sin.comp L.contDiff).pow 2
  have hlip : LipschitzWith 2 φ := by
    rw [lipschitzWith_iff_dist_le_mul]; intro u v; rw [NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm]
    have hdiff : φ u - φ v =
        (Real.sin (u 0) + Real.sin (v 0)) * (Real.sin (u 0) - Real.sin (v 0)) := by
      dsimp [φ]; ring
    rw [hdiff, abs_mul]
    have h1 : |Real.sin (u 0) + Real.sin (v 0)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (u 0), Real.abs_sin_le_one (v 0)])
    have h2 : |Real.sin (u 0) - Real.sin (v 0)| ≤ ‖u - v‖ :=
      (Real.abs_sin_sub_sin_le (u 0) (v 0)).trans <| by
        calc |u 0 - v 0| = ‖(u - v) 0‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
          _ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 0
    exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_two
  refine ⟨isBoundedContDiffOn_of_contDiff_of_isBounded Metric.isBounded_ball
      (hsmooth.of_le (by simp)),
    ⟨1, by rintro _ ⟨z, _, rfl⟩; dsimp [φ]; rw [abs_of_nonneg (sq_nonneg _)]
           nlinarith [Real.sin_sq_le_one (z 0)]⟩, hlip, ?_⟩
  rintro ⟨C, hC_pos, hbd⟩
  let r₀ : ℝ := min (1 / 16 : ℝ) ((1 / (128 * C)) ^ (2 : ℝ))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  let h₀ : ℝ := r₀ / 4
  have hh₀_pos : 0 < h₀ := by dsimp [h₀]; positivity
  have hr₀_lt : r₀ < (1 / 2 : ℝ) / (2 * (1 + Real.sqrt (1 : ℕ) / 8)) := by
    rw [Nat.cast_one, Real.sqrt_one]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hspec := hbd hr₀_pos hr₀_lt hh₀_pos le_rfl
  have htiling := tilingBall_quarter_fin1_shell hr₀_pos
  have htiling_sub : tilingBall (d := 1) h₀ r₀ ⊆ Metric.ball (0 : E₁) r₀ := fun y hy ↦ by
    rw [htiling] at hy; rw [mem_ball_zero_iff, norm_fin1_eq_abs_shell]
    exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcompl_sub : (Metric.ball (0 : E₁) r₀)ᶜ ⊆ (tilingBall (d := 1) h₀ r₀)ᶜ :=
    Set.compl_subset_compl.mpr htiling_sub
  let f : E₁ → ℝ := fun y ↦ pLaplaceVec (3 / 2) (φ (0 + y) - φ 0) / ‖y‖ ^ ((1 : ℝ) + s * (3 / 2))
  let g : E₁ → ℝ := fun y ↦ (pLaplaceVec (3 / 2) (φ (0 + y) - φ 0) +
      pLaplaceVec (3 / 2) (φ (0 - y) - φ 0)) / ‖y‖ ^ ((1 : ℝ) + s * (3 / 2))
  have hf_half : IntegrableOn f (Metric.ball (0 : E₁) (r₀ / 2))ᶜ volume := by
    simpa [f, E₁, finrank_euclideanSpace_fin] using
      integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove (E := E₁) (s := s) (p := 3 / 2)
        (by simp [E₁]) hs₀ (by norm_num) (half_pos hr₀_pos) (0 : E₁)
        hsmooth.continuous.aestronglyMeasurable
        ⟨1, by rintro _ ⟨z, _, rfl⟩; dsimp [φ]; rw [abs_of_nonneg (sq_nonneg _)]
               nlinarith [Real.sin_sq_le_one (z 0)]⟩
  have hf_ball : IntegrableOn f (Metric.ball (0 : E₁) r₀)ᶜ volume :=
    hf_half.mono_set (Set.compl_subset_compl.mpr (Metric.ball_subset_ball (by linarith)))
  have hf_til : IntegrableOn f (tilingBall (d := 1) h₀ r₀)ᶜ volume :=
    hf_half.mono_set fun y hy ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact half_radius_le_norm_of_notMem_tilingBall hh₀_pos hy
  have hneg_pre_ball : (fun y : E₁ ↦ -y) ⁻¹' (Metric.ball (0 : E₁) r₀)ᶜ =
      (Metric.ball (0 : E₁) r₀)ᶜ := by ext y; simp
  have hf_neg_ball : IntegrableOn (fun y ↦ f (-y)) (Metric.ball (0 : E₁) r₀)ᶜ volume := by
    have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg _).measurableEmbedding).mpr hf_ball
    rwa [hneg_pre_ball] at h1
  have hf_neg_til : IntegrableOn (fun y ↦ f (-y)) (tilingBall (d := 1) h₀ r₀)ᶜ volume :=
    (((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg _).measurableEmbedding).mpr hf_til).congr_set_ae
      (neg_preimage_compl_tilingBall_ae_eq_shell h₀ r₀).symm
  have hg_eq : ∀ y : E₁, g y = f y + f (-y) := fun y ↦ by
    dsimp [g, f]; rw [norm_neg, ← add_div, sub_eq_add_neg (0 : E₁) y]
  have hg_til : IntegrableOn g (tilingBall (d := 1) h₀ r₀)ᶜ volume := by
    rw [show g = fun y ↦ f y + f (-y) from funext hg_eq]; exact hf_til.add hf_neg_til
  have hg_ball : IntegrableOn g (Metric.ball (0 : E₁) r₀)ᶜ volume := hg_til.mono_set hcompl_sub
  have hT_eq : tailIntegral s (3 / 2) φ r₀ 0 =
      (1 / 2) * ∫ y in (Metric.ball (0 : E₁) r₀)ᶜ, g y := by
    have heq_neg : ∫ y in (Metric.ball (0 : E₁) r₀)ᶜ, f (-y) =
        ∫ y in (Metric.ball (0 : E₁) r₀)ᶜ, f y := by
      have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg _).measurableEmbedding f (Metric.ball (0 : E₁) r₀)ᶜ
      rw [hneg_pre_ball] at h1; exact h1
    rw [tailIntegral_def, Nat.cast_one]
    have hfg : ∫ y in (Metric.ball (0 : E₁) r₀)ᶜ, g y =
        ∫ y in (Metric.ball (0 : E₁) r₀)ᶜ, (f y + f (-y)) := by simp_rw [hg_eq]
    rw [hfg, integral_add hf_ball hf_neg_ball, heq_neg]; dsimp [f]; ring
  have hsdiff_eq : (tilingBall (d := 1) h₀ r₀)ᶜ \ (Metric.ball (0 : E₁) r₀)ᶜ =
      Metric.ball (0 : E₁) r₀ \ tilingBall (d := 1) h₀ r₀ := by
    ext y; simp [and_comm]
  have hdiff_eq : tilingTailIntegral s (3 / 2) φ h₀ r₀ 0 - tailIntegral s (3 / 2) φ r₀ 0 =
      (1 / 2) * ∫ y in Metric.ball (0 : E₁) r₀ \ tilingBall (d := 1) h₀ r₀, g y := by
    rw [tilingTailIntegral_def, hT_eq, Nat.cast_one, ← mul_sub]; congr 1
    have hu := setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_tilingBall h₀ r₀).compl.diff isOpen_ball.measurableSet.compl)
      hg_ball (hg_til.mono_set sdiff_subset)
    rw [Set.union_sdiff_cancel hcompl_sub, hsdiff_eq] at hu; dsimp [g] at hu ⊢; linarith
  have hg_val : ∀ y : E₁, g y = 2 * |Real.sin (y 0)| / ‖y‖ ^ ((1 : ℝ) + s * (3 / 2)) := fun y ↦ by
    have hp : φ (0 + y) - φ 0 = Real.sin (y 0) ^ 2 := by rw [zero_add]; dsimp [φ]; simp
    have hm : φ (0 - y) - φ 0 = Real.sin (y 0) ^ 2 := by
      rw [zero_sub]; dsimp [φ]; rw [PiLp.neg_apply, Real.sin_neg]; simp
    dsimp [g]; rw [hp, hm, pLaplaceVec_real_of_nonneg (by norm_num) (sq_nonneg _),
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]; ring
  let S_hi : Set E₁ := {y : E₁ | (7 / 8 : ℝ) * r₀ ≤ y 0 ∧ y 0 < r₀}
  have hS_meas : MeasurableSet S_hi :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico
  have hS_sub : S_hi ⊆ Metric.ball (0 : E₁) r₀ \ tilingBall (d := 1) h₀ r₀ := fun y hy ↦ by
    rw [Set.mem_sdiff, mem_ball_zero_iff, norm_fin1_eq_abs_shell, htiling]
    exact ⟨abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩, fun h ↦ by linarith [hy.1, h.2]⟩
  have hS_vol : (volume : Measure E₁).real S_hi = r₀ / 8 := by
    simpa [show r₀ - (7 / 8 : ℝ) * r₀ = r₀ / 8 by ring] using
      measureReal_Ico_fin1_shell ((7 / 8 : ℝ) * r₀) r₀ (by linarith)
  have hg_lo : ∀ y ∈ S_hi, (3 / 4 : ℝ) * r₀ ^ (-(s * (3 / 2))) ≤ g y := fun y hy ↦ by
    rw [hg_val]
    have hy_pos : 0 < y 0 := by linarith [hy.1]
    have hy_le1 : y 0 ≤ 1 := hy.2.le.trans ((min_le_left _ _).trans (by norm_num))
    have hsin : y 0 / 2 ≤ Real.sin (y 0) := by
      have := Real.sin_gt_sub_cube hy_pos; nlinarith [sq_nonneg (y 0)]
    have hnum : (3 / 4 : ℝ) * r₀ ≤ 2 * |Real.sin (y 0)| := by
      rw [abs_of_nonneg (by linarith)]; linarith [hy.1]
    have hnorm_y : ‖y‖ ≤ r₀ := by
      rw [norm_fin1_eq_abs_shell, abs_of_pos hy_pos]; exact hy.2.le
    have hden_pos : 0 < ‖y‖ ^ ((1 : ℝ) + s * (3 / 2)) :=
      Real.rpow_pos_of_pos (by rw [norm_fin1_eq_abs_shell, abs_of_pos hy_pos]; exact hy_pos) _
    have hden_le : ‖y‖ ^ ((1 : ℝ) + s * (3 / 2)) ≤ r₀ ^ ((1 : ℝ) + s * (3 / 2)) :=
      Real.rpow_le_rpow (norm_nonneg y) hnorm_y (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum hden_pos hden_le
    have hrpow : (3 / 4 : ℝ) * r₀ ^ (-(s * (3 / 2))) =
        (3 / 4 : ℝ) * r₀ / r₀ ^ ((1 : ℝ) + s * (3 / 2)) := by
      rw [Real.rpow_add hr₀_pos, Real.rpow_one, Real.rpow_neg hr₀_pos.le]
      field_simp [hr₀_pos.ne']
    exact hrpow.le.trans hdiv
  have hint_ge : (3 / 64 : ℝ) * r₀ ^ (1 - s * (3 / 2)) ≤
      |tailIntegral s (3 / 2) φ r₀ 0 - tilingTailIntegral s (3 / 2) φ h₀ r₀ 0| := by
    rw [abs_sub_comm, hdiff_eq]
    have hg_diff : IntegrableOn g (Metric.ball (0 : E₁) r₀ \ tilingBall (d := 1) h₀ r₀) volume :=
      hg_til.mono_set (hsdiff_eq ▸ sdiff_subset)
    have h1 := setIntegral_mono_on (integrableOn_const
      ((measure_mono (hS_sub.trans sdiff_subset)).trans_lt measure_ball_lt_top).ne)
      (hg_diff.mono_set hS_sub) hS_meas hg_lo
    rw [setIntegral_const, smul_eq_mul, hS_vol] at h1
    have h2 := setIntegral_mono_set hg_diff (ae_of_all _ fun y ↦ by rw [hg_val]; positivity)
      (ae_of_all _ hS_sub)
    have h3 : (3 / 64 : ℝ) * r₀ ^ (1 - s * (3 / 2)) ≤
        (1 / 2) * ∫ y in Metric.ball (0 : E₁) r₀ \ tilingBall (d := 1) h₀ r₀, g y := by
      have hpow : r₀ * r₀ ^ (-(s * (3 / 2))) = r₀ ^ (1 - s * (3 / 2)) := by
        rw [show 1 - s * (3 / 2) = 1 + -(s * (3 / 2)) by ring, Real.rpow_add hr₀_pos,
          Real.rpow_one]
      nlinarith [h1.trans h2, hpow]
    exact h3.trans (le_abs_self _)
  have hr₀_sqrt : r₀ ^ (1 / 2 : ℝ) ≤ 1 / (128 * C) :=
    (Real.rpow_le_rpow hr₀_pos.le (min_le_right _ _) (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul (by positivity)]; norm_num)
  have hpow : r₀ ^ ((3 / 2 : ℝ) - 1 - s * (3 / 2)) = r₀ ^ (1 / 2 : ℝ) * r₀ ^ (-s * (3 / 2)) := by
    rw [← Real.rpow_add hr₀_pos]; congr 1; ring
  have hpow2 : r₀ ^ (-s * (3 / 2)) * r₀ = r₀ ^ (1 - s * (3 / 2)) := by
    conv_rhs => rw [show 1 - s * (3 / 2) = -s * (3 / 2) + 1 by ring]
    rw [Real.rpow_add hr₀_pos, Real.rpow_one]
  have hrhs_le : C * h₀ * r₀ ^ ((3 / 2 : ℝ) - 1 - s * (3 / 2)) ≤
      (1 / 512 : ℝ) * r₀ ^ (1 - s * (3 / 2)) := by
    rw [hpow]; dsimp [h₀]
    calc C * (r₀ / 4) * (r₀ ^ (1 / 2 : ℝ) * r₀ ^ (-s * (3 / 2)))
        = (C / 4) * (r₀ ^ (1 / 2 : ℝ) * (r₀ ^ (-s * (3 / 2)) * r₀)) := by ring
      _ = (C / 4) * (r₀ ^ (1 / 2 : ℝ) * r₀ ^ (1 - s * (3 / 2))) := by rw [hpow2]
      _ ≤ (C / 4) * ((1 / (128 * C)) * r₀ ^ (1 - s * (3 / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hr₀_sqrt (Real.rpow_nonneg hr₀_pos.le _)) (by positivity)
      _ = (1 / 512 : ℝ) * r₀ ^ (1 - s * (3 / 2)) := by field_simp [hC_pos.ne']; ring
  have hrpow_pos : 0 < r₀ ^ (1 - s * (3 / 2)) := Real.rpow_pos_of_pos hr₀_pos _
  nlinarith [hint_ge.trans hspec, hrhs_le]

end Papers.arxiv_2303_02502

end
