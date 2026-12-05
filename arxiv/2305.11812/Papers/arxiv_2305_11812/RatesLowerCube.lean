module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.LipschitzLP
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform Cube Geometry, Corner Regions, and McShane Evaluation

Geometric primitives on `EuclideanSpace ℝ (Fin d)`, the uniform probability distribution
`unifCubeLaw d` on $[-1, 1]^d$, overlap uniqueness and sharp `psi2Inf` evaluation under
`unifCubeLaw d`, and the outer-corner projection geometry for Khan, Saveski, and Ugander (2023),
"Off-policy evaluation beyond overlap: partial identification through smoothness"
(`arXiv:2305.11812v1`).

## Main declarations

- `Papers.«arxiv-2305.11812».box`, `Papers.«arxiv-2305.11812».cube`,
  `Papers.«arxiv-2305.11812».unifCubeLaw`: coordinate boxes, symmetric cubes $[-r, r]^d$,
  volume computations, and the uniform probability distribution on $[-1, 1]^d$.
- `Papers.«arxiv-2305.11812».psi2Inf_lipschitzFamily_unifCube_eq`,
  `Papers.«arxiv-2305.11812».psi2Inf_abs_le_of_unifCube`:
  overlap uniqueness and sharp McShane lower bound evaluation under `unifCubeLaw d`.
- `Papers.«arxiv-2305.11812».cornerPoint`, `Papers.«arxiv-2305.11812».cornerCone`,
  `Papers.«arxiv-2305.11812».cornerMass`: corner point $(1/2, \dots, 1/2)$, outer positive
  orthant corner region, projection inequality, and weighted corner mass.

## Source correspondence

- `contents/rates.tex`: Section 4.2 (`\label{thm:lower_bound}`).
- `contents/proofs.tex`: Appendix A.5 (`\label{eq:first_point_parameter}`,
  `\label{eq:separation}`, `\label{eq:kl_bound}`).
-/

namespace Papers.arxiv_2305_11812

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal BigOperators

public section

/-! ### Euclidean boxes, cubes, and the uniform cube distribution -/

section CubeGeometry

/-- Coordinate-aligned hyperrectangle $\{x \in \mathbb{R}^d \mid \forall k, x_k \in [a_k, b_k]\}$.
-/
def box (d : ℕ) (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Set.Icc (a k) (b k)}

/-- Definitional unfolding of `box`. -/
theorem box_def (d : ℕ) (a b : Fin d → ℝ) :
    box d a b = {x | ∀ k : Fin d, x k ∈ Set.Icc (a k) (b k)} := by rfl

/-- Membership characterization for `box`. -/
@[simp]
theorem mem_box_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ box d a b ↔ ∀ k : Fin d, x k ∈ Set.Icc (a k) (b k) := by rfl

/-- Measurability of `box d a b`. -/
theorem measurableSet_box (d : ℕ) (a b : Fin d → ℝ) : MeasurableSet (box d a b) := by
  have h : box d a b =
      ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹' Set.Icc (a k) (b k) := by
    ext x; simp [mem_box_iff]
  rw [h]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable

/-- Lebesgue volume of a coordinate box `box d a b`. -/
theorem volume_box (d : ℕ) (a b : Fin d → ℝ) :
    volume (box d a b) = ∏ k : Fin d, ENNReal.ofReal (b k - a k) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let S : Set (Fin d → ℝ) := Set.univ.pi fun k ↦ Set.Icc (a k) (b k)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : e ⁻¹' S = box d a b := by
    ext x
    change (∀ k ∈ Set.univ, x k ∈ Set.Icc (a k) (b k)) ↔ x ∈ box d a b
    simp [mem_box_iff]
  rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet, MeasureTheory.volume_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ by rw [Real.volume_Icc]

/-- Symmetric hypercube $[-r, r]^d$ in $\mathbb{R}^d$. -/
def cube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Set.Icc (-r) r}

/-- Definitional unfolding of `cube`. -/
theorem cube_def (d : ℕ) (r : ℝ) :
    cube d r = {x | ∀ k : Fin d, x k ∈ Set.Icc (-r) r} := by rfl

/-- Membership characterization for `cube`. -/
@[simp]
theorem mem_cube_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cube d r ↔ ∀ k : Fin d, x k ∈ Set.Icc (-r) r := by rfl

/-- `cube d r` coincides with `box d (fun _ ↦ -r) (fun _ ↦ r)`. -/
theorem cube_eq_box (d : ℕ) (r : ℝ) : cube d r = box d (fun _ ↦ -r) (fun _ ↦ r) := by rfl

/-- Measurability of `cube d r`. -/
theorem measurableSet_cube (d : ℕ) (r : ℝ) : MeasurableSet (cube d r) :=
  cube_eq_box d r ▸ measurableSet_box d _ _

/-- Monotonicity of `cube d r` in the half-width `r`. -/
theorem cube_mono (d : ℕ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : cube d r₁ ⊆ cube d r₂ := fun _ hx k ↦
  ⟨(neg_le_neg hr).trans (hx k).1, (hx k).2.trans hr⟩

/-- The origin belongs to `cube d r` whenever `0 ≤ r`. -/
theorem zero_mem_cube (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ cube d r := fun _ ↦ ⟨neg_nonpos.mpr hr, hr⟩

/-- Euclidean distance from the origin on `cube d r` is at most `√d * r`. -/
theorem dist_zero_le_of_mem_cube {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cube d r) :
    dist x 0 ≤ Real.sqrt d * r := by
  rw [PiLp.dist_eq_of_L2]
  have hsum : ∑ k : Fin d, dist (x k) ((0 : EuclideanSpace ℝ (Fin d)) k) ^ 2 ≤
      (d : ℝ) * r ^ 2 := by
    calc ∑ k : Fin d, dist (x k) ((0 : EuclideanSpace ℝ (Fin d)) k) ^ 2
        ≤ ∑ _ : Fin d, r ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [PiLp.zero_apply, Real.dist_eq, sub_zero, sq_abs]
          nlinarith [(hx k).1, (hx k).2]
      _ = (d : ℝ) * r ^ 2 := by simp
  calc Real.sqrt (∑ k : Fin d, dist (x k) ((0 : EuclideanSpace ℝ (Fin d)) k) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

/-- Lebesgue volume of `cube d r` is `(ENNReal.ofReal (2 * r)) ^ d` for `0 ≤ r`. -/
theorem volume_cube (d : ℕ) {r : ℝ} (_hr : 0 ≤ r) :
    volume (cube d r) = ENNReal.ofReal (2 * r) ^ d := by
  rw [cube_eq_box, volume_box, Finset.prod_const, Finset.card_fin]
  congr 2; ring

/-- Uniform probability distribution on $[-1, 1]^d \subseteq \mathbb{R}^d$. -/
noncomputable def unifCubeLaw (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((2⁻¹ : ℝ≥0∞) ^ d) • volume.restrict (cube d 1)

/-- Definitional unfolding of `unifCubeLaw`. -/
theorem unifCubeLaw_def (d : ℕ) :
    unifCubeLaw d = ((2⁻¹ : ℝ≥0∞) ^ d) • volume.restrict (cube d 1) := by rfl

/-- Evaluation of `unifCubeLaw d` on any set. -/
theorem unifCubeLaw_apply (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    unifCubeLaw d s = (2⁻¹ : ℝ≥0∞) ^ d * volume (s ∩ cube d 1) := by
  rw [unifCubeLaw_def, smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_cube d 1)]

/-- `unifCubeLaw d` is a probability measure for every dimension `d`. -/
instance instIsProbabilityMeasureUnifCubeLaw (d : ℕ) :
    IsProbabilityMeasure (unifCubeLaw d) := ⟨by
  rw [unifCubeLaw_apply, Set.univ_inter, volume_cube d zero_le_one]
  norm_num [← mul_pow, ENNReal.inv_mul_cancel]⟩

/-- Almost every point under `unifCubeLaw d` belongs to `cube d 1`. -/
theorem ae_mem_cube_unifCubeLaw (d : ℕ) : ∀ᵐ x ∂unifCubeLaw d, x ∈ cube d 1 :=
  Measure.ae_smul_measure (ae_restrict_mem (measurableSet_cube d 1)) _

/-- Real `unifCubeLaw d`-measure of `cube d (1 / 2)` is `(2⁻¹ : ℝ) ^ d`. -/
theorem unifCubeLaw_real_cube_half (d : ℕ) :
    (unifCubeLaw d).real (cube d (1 / 2)) = (2⁻¹ : ℝ) ^ d := by
  rw [measureReal_def, unifCubeLaw_apply,
    Set.inter_eq_left.mpr (cube_mono d (by norm_num)), volume_cube d (by norm_num)]
  norm_num

/-- Upper bound on the `unifCubeLaw d`-measure of a subset of `cube d 1` covered by a box. -/
theorem unifCubeLaw_le_box {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {a b : Fin d → ℝ}
    (hs : s ∩ cube d 1 ⊆ box d a b) :
    unifCubeLaw d s ≤ (2⁻¹ : ℝ≥0∞) ^ d * ∏ k : Fin d, ENNReal.ofReal (b k - a k) := by
  rw [unifCubeLaw_apply, ← volume_box]
  exact mul_le_mul_right (measure_mono hs) _

/-- Every overlap ball around a point of `cube d (1 / 2)` has positive `unifCubeLaw d` measure.
-/
theorem unifCubeLaw_overlap_ball_pos (d : ℕ) {π_b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : overlapSet π_b = cube d (1 / 2)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ overlapSet π_b) {ε : ℝ} (hε : 0 < ε) :
    0 < (unifCubeLaw d) {y ∈ overlapSet π_b | dist y x ≤ ε} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : {y ∈ overlapSet π_b | dist y x ≤ ε} = Set.univ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [Subsingleton.elim y x, dist_self]; exact ⟨hx, hε.le⟩
    rw [huniv, measure_univ]; exact zero_lt_one
  · have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    let δ₀ : ℝ := min (1 / 2) (ε / Real.sqrt d)
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hε hsqrt_pos)
    let a : Fin d → ℝ := fun k ↦ if x k ≤ 0 then x k else x k - δ₀
    let b : Fin d → ℝ := fun k ↦ if x k ≤ 0 then x k + δ₀ else x k
    have hx_cube : x ∈ cube d (1 / 2) := hsupp ▸ hx
    have hsub_half : box d a b ⊆ cube d (1 / 2) := fun y hy k ↦ by
      have hxk := hx_cube k; rcases hy k with ⟨hy1, hy2⟩
      have hle : δ₀ ≤ 1 / 2 := min_le_left _ _
      dsimp only [a, b] at hy1 hy2; split_ifs at hy1 hy2
      · exact ⟨hxk.1.trans hy1, hy2.trans (by linarith)⟩
      · exact ⟨by linarith, hy2.trans hxk.2⟩
    have hsub_ev : box d a b ⊆ {y ∈ overlapSet π_b | dist y x ≤ ε} := fun y hy ↦ by
      refine ⟨hsupp.symm ▸ hsub_half hy, ?_⟩
      rw [PiLp.dist_eq_of_L2]
      have hsum : ∑ k : Fin d, dist (y k) (x k) ^ 2 ≤ (d : ℝ) * δ₀ ^ 2 := by
        calc ∑ k : Fin d, dist (y k) (x k) ^ 2
            ≤ ∑ _ : Fin d, δ₀ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
              rcases hy k with ⟨hy1, hy2⟩; dsimp only [a, b] at hy1 hy2
              rw [Real.dist_eq, sq_abs]
              have habs : |y k - x k| ≤ δ₀ :=
                abs_le.mpr (by split_ifs at hy1 hy2 <;> constructor <;> linarith)
              rw [← sq_abs (y k - x k)]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (d : ℝ) * δ₀ ^ 2 := by simp
      calc Real.sqrt (∑ k : Fin d, dist (y k) (x k) ^ 2)
          ≤ Real.sqrt ((d : ℝ) * δ₀ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt d * δ₀ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ₀_pos.le]
        _ ≤ Real.sqrt d * (ε / Real.sqrt d) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hsqrt_pos.le
        _ = ε := mul_div_cancel₀ ε hsqrt_pos.ne'
    have hpos_box : 0 < unifCubeLaw d (box d a b) := by
      rw [unifCubeLaw_apply, Set.inter_eq_left.mpr (hsub_half.trans (cube_mono d (by norm_num))),
        volume_box]
      have hdiff : ∀ k : Fin d, b k - a k = δ₀ := fun k ↦ by dsimp only [a, b]; split_ifs <;> ring
      simp_rw [hdiff, Finset.prod_const, Finset.card_fin]
      exact ENNReal.mul_pos (pow_ne_zero d (by norm_num))
        (pow_ne_zero d (ENNReal.ofReal_pos.mpr hδ₀_pos).ne')
    exact hpos_box.trans_le (measure_mono hsub_ev)

/-- Every globally Lipschitz function on $\mathbb{R}^d$ is integrable under `unifCubeLaw d`. -/
theorem integrable_of_lipschitzWith_unifCubeLaw {d : ℕ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal μ) :
    Integrable μ (unifCubeLaw d) := by
  let C : ℝ := |μ 0| + L * (Real.sqrt d * 1)
  refine (integrable_const C).mono hLip.continuous.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_mem_cube_unifCubeLaw d] with x hx
  have hd : dist x 0 ≤ Real.sqrt d * 1 := dist_zero_le_of_mem_cube zero_le_one hx
  have hlipx : |μ x - μ 0| ≤ L * dist x 0 := by
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip.dist_le_mul x 0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  linarith [(abs_sub_abs_le_abs_sub (μ x) (μ 0)).trans hlipx, mul_le_mul_of_nonneg_left hd hL]

end CubeGeometry

/-! ### Overlap uniqueness and sharp McShane evaluation under `unifCubeLaw` -/

section UnifCubePsi2Inf

private lemma hasCondMean_elim {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure (𝒳 × ℝ)} {μ : 𝒳 → ℝ} (h : HasCondMean P μ) :
    Measurable μ ∧ Integrable Prod.snd P ∧ P[Prod.snd | covarSigma 𝒳] =ᵐ[P] fun z ↦ μ z.1 :=
  (hasCondMean_def P μ) ▸ h

private lemma eqOn_overlap_of_isConsistentWith_unifCube {d : ℕ}
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ}
    {P P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (hπb : Measurable π_b) (hcons : IsConsistentWith π_b P P₀)
    (hfst₀ : P₀.map Prod.fst = unifCubeLaw d) (hsupp : overlapSet π_b = cube d (1 / 2))
    {μ_P μ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hμP : HasCondMean P μ_P) (hμ₀ : HasCondMean P₀ μ₀)
    (hcontP : ContinuousOn μ_P (overlapSet π_b)) (hcont₀ : ContinuousOn μ₀ (overlapSet π_b)) :
    Set.EqOn μ_P μ₀ (overlapSet π_b) := by
  rcases hasCondMean_elim hμP with ⟨hμP_m, _, _⟩
  rcases hasCondMean_elim hμ₀ with ⟨hμ₀_m, _, _⟩
  intro x hx
  by_contra hne
  have hdiff_pos : 0 < |μ_P x - μ₀ x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmem : {y ∈ overlapSet π_b | |μ_P x - μ₀ x| / 2 < |μ_P y - μ₀ y|} ∈
      nhdsWithin x (overlapSet π_b) :=
    inter_mem self_mem_nhdsWithin
      (((hcontP.sub hcont₀).abs.continuousWithinAt hx).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds (half_lt_self hdiff_pos)))
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨ε, hε_pos, hsub⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ overlapSet π_b | dist y x ≤ ε / 2}
  have hS_meas : MeasurableSet S := (measurableSet_overlapSet hπb).inter
    (measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const)
  have hS_pos : 0 < (P₀.map Prod.fst) S := by
    rw [hfst₀]; exact unifCubeLaw_overlap_ball_pos d hsupp hx (half_pos hε_pos)
  let S_pos := {y ∈ S | μ₀ y < μ_P y}
  let S_neg := {y ∈ S | μ_P y < μ₀ y}
  have hS_union : S ⊆ S_pos ∪ S_neg := fun y hy ↦ by
    have hgt : 0 < |μ_P y - μ₀ y| := by
      have := (hsub ⟨by simpa [Metric.mem_ball] using hy.2.trans_lt (half_lt_self hε_pos),
        hy.1⟩).2
      linarith
    rcases lt_trichotomy (μ_P y) (μ₀ y) with hlt | heq | hgt'
    · exact Or.inr ⟨hy, hlt⟩
    · exfalso; simp [heq] at hgt
    · exact Or.inl ⟨hy, hgt'⟩
  have hSpos_m : MeasurableSet S_pos := hS_meas.inter (measurableSet_lt hμ₀_m hμP_m)
  have hSneg_m : MeasurableSet S_neg := hS_meas.inter (measurableSet_lt hμP_m hμ₀_m)
  have hone_pos : 0 < (P₀.map Prod.fst) S_pos ∨ 0 < (P₀.map Prod.fst) S_neg := by
    by_contra hnone; push Not at hnone
    have hle :=
      (measure_mono (μ := P₀.map Prod.fst) hS_union).trans (measure_union_le S_pos S_neg)
    rw [nonpos_iff_eq_zero.mp hnone.1, nonpos_iff_eq_zero.mp hnone.2, add_zero] at hle
    exact absurd (hS_pos.trans_le hle) (lt_irrefl _)
  have absurd_set : ∀ {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
      [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
      {T : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ},
      MeasurableSet T → 0 < Q₂ (T ×ˢ Set.univ) →
      HasCondMean Q₁ f → HasCondMean Q₂ g → (∀ y ∈ T, f y < g y) →
      (Q₁.restrict (T ×ˢ Set.univ) = Q₂.restrict (T ×ˢ Set.univ)) → False := by
    intro Q₁ Q₂ _ _ T f g hT hQ₂_prod hcmf hcmg hlt hPr
    rcases hasCondMean_elim hcmf with ⟨_, hf_snd, hf_ce⟩
    rcases hasCondMean_elim hcmg with ⟨_, hg_snd, hg_ce⟩
    have hT_prod : MeasurableSet (T ×ˢ (Set.univ : Set ℝ)) := hT.prod MeasurableSet.univ
    have hT_cov : MeasurableSet[covarSigma (EuclideanSpace ℝ (Fin d))]
        (T ×ˢ (Set.univ : Set ℝ)) :=
      covarSigma_def (EuclideanSpace ℝ (Fin d)) ▸ ⟨T, hT, by ext z; simp⟩
    have h_int_eq : ∫ z in T ×ˢ (Set.univ : Set ℝ), f z.1 ∂Q₂ =
        ∫ z in T ×ˢ (Set.univ : Set ℝ), g z.1 ∂Q₂ := by
      calc ∫ z in T ×ˢ (Set.univ : Set ℝ), f z.1 ∂Q₂
          = ∫ z in T ×ˢ (Set.univ : Set ℝ), f z.1 ∂Q₁ := by rw [hPr]
        _ = ∫ z in T ×ˢ (Set.univ : Set ℝ), z.2 ∂Q₁ := by
            rw [setIntegral_congr_ae hT_prod (hf_ce.mono fun z hz _ ↦ hz.symm),
              setIntegral_condExp covarSigma_le hf_snd hT_cov]
        _ = ∫ z in T ×ˢ (Set.univ : Set ℝ), z.2 ∂Q₂ := by rw [hPr]
        _ = ∫ z in T ×ˢ (Set.univ : Set ℝ), g z.1 ∂Q₂ := by
            rw [← setIntegral_condExp covarSigma_le hg_snd hT_cov,
              setIntegral_congr_ae hT_prod (hg_ce.mono fun z hz _ ↦ hz)]
    have hcef₂ : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ f z.1)
        (T ×ˢ Set.univ) Q₂ := by
      change Integrable _ (Q₂.restrict _)
      rw [← hPr]
      exact (integrable_condExp.congr hf_ce).integrableOn
    have hceg₂ : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ g z.1)
        (T ×ˢ Set.univ) Q₂ := (integrable_condExp.congr hg_ce).integrableOn
    let diff : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun z ↦ g z.1 - f z.1
    have hdiff_int : IntegrableOn diff (T ×ˢ Set.univ) Q₂ := hceg₂.sub hcef₂
    have hpos_int : 0 < ∫ z in T ×ˢ (Set.univ : Set ℝ), diff z ∂Q₂ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hdiff_int).mpr ?_
      · exact ae_restrict_of_forall_mem hT_prod fun z hz ↦ sub_nonneg.mpr (hlt z.1 hz.1).le
      · have hsupp_eq : Function.support diff ∩ (T ×ˢ (Set.univ : Set ℝ)) =
            T ×ˢ (Set.univ : Set ℝ) := by
          ext z; simp only [diff, mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero,
            mem_prod, mem_univ, and_true]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hlt z.1 h).ne', h⟩⟩
        rwa [hsupp_eq]
    have hsub_eq : ∫ z in T ×ˢ (Set.univ : Set ℝ), diff z ∂Q₂ =
        ∫ z in T ×ˢ (Set.univ : Set ℝ), g z.1 ∂Q₂ -
          ∫ z in T ×ˢ (Set.univ : Set ℝ), f z.1 ∂Q₂ :=
      integral_sub hceg₂ hcef₂
    rw [hsub_eq, ← h_int_eq, sub_self] at hpos_int
    exact lt_irrefl 0 hpos_int
  have hcons' := isConsistentWith_iff.mp hcons
  have prod_pos : ∀ (T : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet T →
      0 < (P₀.map Prod.fst) T → 0 < P₀ (T ×ˢ (Set.univ : Set ℝ)) := fun T hT hTpos ↦ by
    have hpre : Prod.fst ⁻¹' T = T ×ˢ (Set.univ : Set ℝ) := by ext z; simp
    rwa [Measure.map_apply measurable_fst hT, hpre] at hTpos
  rcases hone_pos with hpos_S | hneg_S
  · have hSpos_sub : S_pos ⊆ overlapSet π_b := fun _ hy ↦ hy.1.1
    have hPr : P₀.restrict (S_pos ×ˢ Set.univ) = P.restrict (S_pos ×ˢ Set.univ) := by
      rw [← Measure.restrict_restrict_of_subset (Set.prod_mono_left hSpos_sub), ← hcons'.1,
        Measure.restrict_restrict_of_subset (Set.prod_mono_left hSpos_sub)]
    have hP_prod : 0 < P (S_pos ×ˢ Set.univ) := by
      have heq : P (S_pos ×ˢ Set.univ) = P₀ (S_pos ×ˢ Set.univ) := by
        rw [← Measure.restrict_apply_self (μ := P), ← hPr, Measure.restrict_apply_self]
      rw [heq]; exact prod_pos S_pos hSpos_m hpos_S
    exact absurd_set hSpos_m hP_prod hμ₀ hμP (fun _ hy ↦ hy.2) hPr
  · have hSneg_sub : S_neg ⊆ overlapSet π_b := fun _ hy ↦ hy.1.1
    have hPr : P.restrict (S_neg ×ˢ Set.univ) = P₀.restrict (S_neg ×ˢ Set.univ) := by
      rw [← Measure.restrict_restrict_of_subset (Set.prod_mono_left hSneg_sub), hcons'.1,
        Measure.restrict_restrict_of_subset (Set.prod_mono_left hSneg_sub)]
    exact absurd_set hSneg_m (prod_pos S_neg hSneg_m hneg_S) hμP hμ₀ (fun _ hy ↦ hy.2) hPr

/-- Sharp `psi2Inf` evaluation for `lipschitzFamily` on `EuclideanSpace ℝ (Fin d)` when
`P₀.map Prod.fst = unifCubeLaw d` and `overlapSet π_b = cube d (1 / 2)`. -/
theorem psi2Inf_lipschitzFamily_unifCube_eq {d : ℕ}
    {π_b π_e μ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P₀] {L : ℝ}
    (hL : 0 ≤ L) (hπb : Measurable π_b) (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hsupp : overlapSet π_b = cube d (1 / 2))
    (hπe : Measurable π_e) (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hcm₀ : HasCondMean P₀ μ₀)
    (hfst₀ : P₀.map Prod.fst = unifCubeLaw d) :
    psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e =
      ∫ x, π_e x * mcShaneLower π_b μ₀ L x * noOverlapInd π_b x ∂unifCubeLaw d := by
  have hov : (overlapSet π_b).Nonempty := ⟨0, hsupp ▸ zero_mem_cube d (by norm_num)⟩
  have hLipOn₀ : ∀ a ∈ overlapSet π_b, ∀ b ∈ overlapSet π_b, |μ₀ a - μ₀ b| ≤ L * dist a b :=
    fun a _ b _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul a b
  let μ_star := mcShaneLower π_b μ₀ L
  have hm_star : Measurable μ_star := measurable_mcShaneLower hov hL hLipOn₀
  have hLip_star : LipschitzWith L.toNNReal μ_star := lipschitzWith_mcShaneLower hov hL hLipOn₀
  have heq_ov : Set.EqOn μ_star μ₀ (overlapSet π_b) := mcShaneLower_eqOn hL hLipOn₀
  rcases hπe_bdd with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := (hπe_nonneg 0).trans (hC 0)
  have hint_unif : ∀ {μ : EuclideanSpace ℝ (Fin d) → ℝ}, LipschitzWith L.toNNReal μ →
      Integrable (fun x ↦ π_e x * μ x * noOverlapInd π_b x) (unifCubeLaw d) := by
    intro μ hLipμ
    let B : ℝ := |μ 0| + L * (Real.sqrt d * 1)
    have hB_nonneg : 0 ≤ B := by positivity
    refine (integrable_const (C * B)).mono
      (((hπe.mul hLipμ.continuous.measurable).mul
        (measurable_noOverlapInd hπb)).aestronglyMeasurable) ?_
    filter_upwards [ae_mem_cube_unifCubeLaw d] with x hx
    have hlipx : |μ x - μ 0| ≤ L * dist x 0 := by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLipμ.dist_le_mul x 0
    have hμB : |μ x| ≤ B := by
      linarith [abs_sub_abs_le_abs_sub (μ x) (μ 0), hlipx,
        mul_le_mul_of_nonneg_left (dist_zero_le_of_mem_cube zero_le_one hx) hL]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_of_nonneg (mul_nonneg hC_nonneg hB_nonneg)]
    calc |π_e x| * |μ x| * |noOverlapInd π_b x|
        ≤ C * B * 1 := mul_le_mul (mul_le_mul (by rw [abs_of_nonneg (hπe_nonneg _)]; exact hC _)
            hμB (abs_nonneg _) hC_nonneg)
          (by rw [abs_of_nonneg (noOverlapInd_nonneg _ _)]; exact noOverlapInd_le_one _ _)
          (abs_nonneg _) (mul_nonneg hC_nonneg hB_nonneg)
      _ = C * B := mul_one _
  let P_star : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    P₀.restrict (overlapSet π_b ×ˢ Set.univ) +
      ((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, μ_star x))
  have hov_m := measurableSet_overlapSet hπb; have hno_m := measurableSet_noOverlapSet hπb
  have hφ : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, μ_star x)) :=
    measurable_id.prodMk hm_star
  have hprob_star : IsProbabilityMeasure P_star := ⟨by
    dsimp only [P_star]
    rw [add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      show overlapSet π_b ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' overlapSet π_b by ext z; simp,
      ← Measure.map_apply measurable_fst hov_m, ← compl_overlapSet_eq_noOverlapSet hπb_nonneg,
      measure_add_measure_compl hov_m, measure_univ]⟩
  have hdisj : Disjoint (overlapSet π_b) (noOverlapSet π_b) :=
    Set.disjoint_left.mpr fun _ hx hno ↦
      (mem_overlapSet_iff.mp hx).ne' (mem_noOverlapSet_iff.mp hno)
  have hcons_star : IsConsistentWith π_b P_star P₀ := by
    refine isConsistentWith_iff.mpr ⟨?_, ?_⟩
    · dsimp only [P_star]
      rw [Measure.restrict_add, Measure.restrict_restrict_of_subset Set.Subset.rfl]
      refine (congrArg (_ + ·) (Measure.restrict_eq_zero.mpr ?_)).trans (add_zero _)
      rw [Measure.map_apply hφ (hov_m.prod MeasurableSet.univ),
        Measure.restrict_apply ((hov_m.prod MeasurableSet.univ).preimage hφ),
        show (fun x ↦ (x, μ_star x)) ⁻¹' (overlapSet π_b ×ˢ Set.univ) ∩ noOverlapSet π_b = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hx, hno⟩ ↦ hdisj.le_bot ⟨hx.1, hno⟩,
        measure_empty]
    · dsimp only [P_star]
      rw [Measure.map_add _ _ measurable_fst, Measure.restrict_add,
        Measure.map_map measurable_fst hφ,
        show Prod.fst ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, μ_star x)) = id from rfl,
        Measure.map_id, Measure.restrict_restrict_of_subset Set.Subset.rfl]
      refine (congrArg (· + _) (Measure.restrict_eq_zero.mpr ?_)).trans (zero_add _)
      rw [Measure.map_apply measurable_fst hno_m,
        Measure.restrict_apply (hno_m.preimage measurable_fst),
        show Prod.fst ⁻¹' noOverlapSet π_b ∩ (overlapSet π_b ×ˢ Set.univ) = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hno, hov⟩ ↦ hdisj.le_bot ⟨hov.1, hno⟩,
        measure_empty]
  have hfst_star : P_star.map Prod.fst = unifCubeLaw d := by
    rw [hcons_star.map_fst_eq hπb hπb_nonneg, hfst₀]
  have hint_star_P₀ : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ_star z.1) P₀ :=
    (integrable_map_measure hm_star.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hfst₀ ▸ integrable_of_lipschitzWith_unifCubeLaw hL hLip_star)
  have hint_star_Pstar : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ_star z.1) P_star :=
    (integrable_map_measure hm_star.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hfst_star ▸ integrable_of_lipschitzWith_unifCubeLaw hL hLip_star)
  have hcm_star : HasCondMean P_star μ_star := by
    rcases hasCondMean_elim hcm₀ with ⟨_, hμ₀_snd, hμ₀_ce⟩
    have hint_snd : Integrable Prod.snd P_star := Integrable.add_measure hμ₀_snd.integrableOn
      ((integrable_map_measure measurable_snd.aestronglyMeasurable hφ.aemeasurable).mpr
        ((integrable_map_measure hm_star.aestronglyMeasurable measurable_fst.aemeasurable).mpr
          hint_star_P₀).integrableOn)
    have hsm : AEStronglyMeasurable[covarSigma (EuclideanSpace ℝ (Fin d))]
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ_star z.1) P_star :=
      (hm_star.comp (covarSigma_def (EuclideanSpace ℝ (Fin d)) ▸
        comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable
    refine (hasCondMean_def P_star μ_star).symm ▸ ⟨hm_star, hint_snd,
      (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le hint_snd
        (fun _ _ _ ↦ hint_star_Pstar.integrableOn) (fun s hs _ ↦ ?_) hsm).symm⟩
    rw [covarSigma_def] at hs; rcases hs with ⟨T, hT, rfl⟩
    have hT_prod : MeasurableSet (Prod.fst ⁻¹' T : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
      hT.preimage measurable_fst
    let Q₁ := P₀.restrict (overlapSet π_b ×ˢ Set.univ)
    let Q₂ := ((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, μ_star x))
    have hsplit (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (hf : Integrable f P_star) :
        ∫ z in Prod.fst ⁻¹' T, f z ∂P_star =
          ∫ z in Prod.fst ⁻¹' T, f z ∂Q₁ + ∫ z in Prod.fst ⁻¹' T, f z ∂Q₂ :=
      Measure.restrict_add Q₁ Q₂ _ ▸ integral_add_measure
        (hf.mono_measure (Measure.le_add_right le_rfl)).integrableOn
        (hf.mono_measure (Measure.le_add_left le_rfl)).integrableOn
    rw [hsplit _ hint_star_Pstar, hsplit _ hint_snd]; congr 1
    · have hQ₁_eq :
          Q₁.restrict (Prod.fst ⁻¹' T) = P₀.restrict ((T ∩ overlapSet π_b) ×ˢ Set.univ) := by
        dsimp [Q₁]; rw [Measure.restrict_restrict hT_prod,
          show Prod.fst ⁻¹' T = T ×ˢ (Set.univ : Set ℝ) by ext z; simp,
          Set.prod_inter_prod, Set.univ_inter]
      rw [hQ₁_eq,
        integral_congr_ae (ae_restrict_of_forall_mem ((hT.inter hov_m).prod MeasurableSet.univ)
          fun z hz ↦ heq_ov hz.1.2)]
      exact (setIntegral_congr_ae ((hT.inter hov_m).prod MeasurableSet.univ)
        (hμ₀_ce.mono fun z hz _ ↦ hz)).symm.trans (setIntegral_condExp covarSigma_le hμ₀_snd
          (covarSigma_def (EuclideanSpace ℝ (Fin d)) ▸
            ⟨T ∩ overlapSet π_b, hT.inter hov_m, by ext z; simp⟩))
    · have hμ_fst : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ_star z.1) :=
        hm_star.comp measurable_fst
      dsimp only [Q₂]; rw [← integral_indicator hT_prod, ← integral_indicator hT_prod,
        integral_map hφ.aemeasurable
          (hμ_fst.stronglyMeasurable.indicator hT_prod).aestronglyMeasurable,
        integral_map hφ.aemeasurable
          (measurable_snd.stronglyMeasurable.indicator hT_prod).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ T <;> simp [hx])
  have hmem_star : P_star ∈ lipschitzFamily π_b P₀ L :=
    mem_lipschitzFamily_iff.mpr ⟨hprob_star, hcons_star, ⟨μ_star, hLip_star, hcm_star⟩⟩
  have psi2_eq : ∀ {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
      {μ : EuclideanSpace ℝ (Fin d) → ℝ}, HasCondMean P μ → P.map Prod.fst = unifCubeLaw d →
      psi2 P π_b π_e = ∫ x, π_e x * μ x * noOverlapInd π_b x ∂unifCubeLaw d := by
    intro P _ μ hcm hfstP
    rcases hasCondMean_elim hcm with ⟨hμ_m, hμ_snd, _⟩
    have hint_P : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        z.2 * (π_e * noOverlapInd π_b) z.1) P := by
      refine (hμ_snd.norm.const_mul C).mono
        ((measurable_snd.mul ((hπe.mul (measurable_noOverlapInd hπb)).comp
          measurable_fst)).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Pi.mul_apply, abs_mul,
        Real.norm_of_nonneg (mul_nonneg hC_nonneg (norm_nonneg _)), Real.norm_eq_abs, mul_comm C]
      have h1 : |π_e z.1| ≤ C := by rw [abs_of_nonneg (hπe_nonneg _)]; exact hC _
      have h2 : |noOverlapInd π_b z.1| ≤ 1 := by
        rw [abs_of_nonneg (noOverlapInd_nonneg _ _)]; exact noOverlapInd_le_one _ _
      calc |z.2| * (|π_e z.1| * |noOverlapInd π_b z.1|)
          ≤ |z.2| * (C * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (abs_nonneg _) hC_nonneg) (abs_nonneg _)
        _ = |z.2| * C := by ring
    rw [psi2_def,
      show (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * π_e z.1 * noOverlapInd π_b z.1) =
        fun z ↦ z.2 * (π_e * noOverlapInd π_b) z.1 from funext fun _ ↦ by dsimp; ring,
      hcm.integral_mul_eq (hπe.mul (measurable_noOverlapInd hπb)) hint_P,
      show (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ z.1 * (π_e * noOverlapInd π_b) z.1) =
        fun z ↦ (π_e * μ * noOverlapInd π_b) z.1 from funext fun _ ↦ by dsimp; ring,
      integral_comp_fst_eq ((hπe.mul hμ_m).mul (measurable_noOverlapInd hπb)), hfstP]
    dsimp only [Pi.mul_apply]
  have hpsi_star : psi2 P_star π_b π_e =
      ∫ x, π_e x * μ_star x * noOverlapInd π_b x ∂unifCubeLaw d :=
    psi2_eq hcm_star hfst_star
  have hmin : ∀ y ∈ (fun P ↦ psi2 P π_b π_e) '' lipschitzFamily π_b P₀ L,
      psi2 P_star π_b π_e ≤ y := by
    rintro _ ⟨P, hP, rfl⟩
    rcases mem_lipschitzFamily_iff.mp hP with ⟨hP_prob, hP_cons, μ_P, hμP_lip, hμP_cm⟩
    have hfstP : P.map Prod.fst = unifCubeLaw d :=
      (hP_cons.map_fst_eq hπb hπb_nonneg).trans hfst₀
    have hov_eq := eqOn_overlap_of_isConsistentWith_unifCube hπb hP_cons hfst₀ hsupp hμP_cm hcm₀
      hμP_lip.continuous.continuousOn hLip₀.continuous.continuousOn
    dsimp only
    rw [hpsi_star, psi2_eq hμP_cm hfstP]
    refine integral_mono (hint_unif hLip_star) (hint_unif hμP_lip) fun x ↦ ?_
    have hle_mc : μ_star x ≤ μ_P x := mcShaneLower_le hov fun y hy ↦ by
      have h := (abs_sub_le_iff.mp (by
        simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hμP_lip.dist_le_mul y x)).1
      rw [hov_eq hy, dist_comm] at h; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_mc (hπe_nonneg x))
      (noOverlapInd_nonneg _ _)
  rw [psi2Inf_def, ← hpsi_star]
  exact le_antisymm (csInf_le ⟨psi2 P_star π_b π_e, hmin⟩ ⟨P_star, hmem_star, rfl⟩)
    (le_csInf ⟨_, _, hmem_star, rfl⟩ hmin)

/-- Uniform bound on `|psi2Inf|` under `unifCubeLaw d` from a bound on `|mcShaneLower|` over
`cube d 1`. -/
theorem psi2Inf_abs_le_of_unifCube {d : ℕ}
    {π_b π_e μ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P₀] {L C B : ℝ}
    (hL : 0 ≤ L) (hπb : Measurable π_b) (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hsupp : overlapSet π_b = cube d (1 / 2))
    (hπe : Measurable π_e) (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hπe_le : ∀ x, π_e x ≤ C)
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hcm₀ : HasCondMean P₀ μ₀)
    (hfst₀ : P₀.map Prod.fst = unifCubeLaw d)
    (hB : ∀ x ∈ cube d 1, |mcShaneLower π_b μ₀ L x| ≤ B) :
    |psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e| ≤ C * B := by
  have hov : (overlapSet π_b).Nonempty := ⟨0, hsupp ▸ zero_mem_cube d (by norm_num)⟩
  have hLipOn₀ : ∀ a ∈ overlapSet π_b, ∀ b ∈ overlapSet π_b, |μ₀ a - μ₀ b| ≤ L * dist a b :=
    fun a _ b _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul a b
  have hm := measurable_mcShaneLower hov hL hLipOn₀
  have hC_nonneg : 0 ≤ C := (hπe_nonneg 0).trans (hπe_le 0)
  have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans (hB 0 (zero_mem_cube d zero_le_one))
  have hpt : ∀ x ∈ cube d 1,
      |π_e x| * |mcShaneLower π_b μ₀ L x| * |noOverlapInd π_b x| ≤ C * B := fun x hx ↦
    (mul_le_mul
      (mul_le_mul (by rw [abs_of_nonneg (hπe_nonneg _)]; exact hπe_le _)
        (hB _ hx) (abs_nonneg _) hC_nonneg)
      (by rw [abs_of_nonneg (noOverlapInd_nonneg _ _)]; exact noOverlapInd_le_one _ _)
      (abs_nonneg _) (mul_nonneg hC_nonneg hB_nonneg)).trans_eq (mul_one _)
  rw [psi2Inf_lipschitzFamily_unifCube_eq hL hπb hπb_nonneg hsupp hπe hπe_nonneg ⟨C, hπe_le⟩
    hLip₀ hcm₀ hfst₀, ← Real.norm_eq_abs]
  have hint : Integrable (fun x ↦ π_e x * mcShaneLower π_b μ₀ L x * noOverlapInd π_b x)
      (unifCubeLaw d) := by
    refine (integrable_const (C * B)).mono
      (((hπe.mul hm).mul (measurable_noOverlapInd hπb)).aestronglyMeasurable) ?_
    filter_upwards [ae_mem_cube_unifCubeLaw d] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_of_nonneg (mul_nonneg hC_nonneg hB_nonneg)]
    exact hpt x hx
  calc ‖∫ x, π_e x * mcShaneLower π_b μ₀ L x * noOverlapInd π_b x ∂unifCubeLaw d‖
      ≤ ∫ x, ‖π_e x * mcShaneLower π_b μ₀ L x * noOverlapInd π_b x‖ ∂unifCubeLaw d :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), C * B ∂unifCubeLaw d := by
        refine integral_mono_ae hint.norm (integrable_const _) ?_
        filter_upwards [ae_mem_cube_unifCubeLaw d] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact hpt x hx
    _ = C * B := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

end UnifCubePsi2Inf

/-! ### Outer corner geometry, McShane bounds, and weighted corner mass -/

section CornerGeometry

/-- Positive boundary corner `(1/2, ..., 1/2)` of `cube d (1 / 2)`. -/
noncomputable def cornerPoint (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))

/-- Coordinate evaluation of `cornerPoint`. -/
@[simp]
theorem cornerPoint_apply (d : ℕ) (k : Fin d) : cornerPoint d k = 1 / 2 := by rfl

/-- `cornerPoint d` lies in `cube d (1 / 2)`. -/
theorem cornerPoint_mem_cube_half (d : ℕ) : cornerPoint d ∈ cube d (1 / 2) := fun _ ↦
  ⟨by norm_num, by norm_num⟩

/-- Euclidean norm of `cornerPoint d` is `√d / 2`. -/
theorem dist_zero_cornerPoint (d : ℕ) :
    dist (0 : EuclideanSpace ℝ (Fin d)) (cornerPoint d) = Real.sqrt d / 2 := by
  rw [PiLp.dist_eq_of_L2]
  have hsum : ∑ k : Fin d, dist ((0 : EuclideanSpace ℝ (Fin d)) k) (cornerPoint d k) ^ 2 =
      (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by
    simp [Real.dist_eq, Finset.sum_const]
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by norm_num)]
  ring

/-- Outer positive-orthant corner region `{x ∈ [-1, 1]^d | ∀ k, 1/2 < x_k}`. -/
def cornerCone (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ cube d 1 | ∀ k : Fin d, 1 / 2 < x k}

/-- Definitional unfolding of `cornerCone`. -/
theorem cornerCone_def (d : ℕ) :
    cornerCone d = {x ∈ cube d 1 | ∀ k : Fin d, 1 / 2 < x k} := by rfl

/-- Membership characterization for `cornerCone`. -/
@[simp]
theorem mem_cornerCone_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cornerCone d ↔ x ∈ cube d 1 ∧ ∀ k : Fin d, 1 / 2 < x k := by rfl

/-- Measurability of `cornerCone d`. -/
theorem measurableSet_cornerCone (d : ℕ) : MeasurableSet (cornerCone d) := by
  have h : {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, 1 / 2 < x k} =
      ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹' Set.Ioi (1 / 2) := by
    ext x; simp
  rw [cornerCone_def, show {x ∈ cube d 1 | ∀ k : Fin d, 1 / 2 < x k} =
    cube d 1 ∩ {x | ∀ k : Fin d, 1 / 2 < x k} from rfl, h]
  exact (measurableSet_cube d 1).inter <| MeasurableSet.iInter fun k ↦
    measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable

/-- `cornerCone d` is contained in `cube d 1`. -/
theorem cornerCone_subset_cube (d : ℕ) : cornerCone d ⊆ cube d 1 := fun _ hx ↦ hx.1

/-- For `d ≥ 1`, `cornerCone d` lies inside `noOverlapSet π_b`. -/
theorem cornerCone_subset_noOverlap (d : ℕ) [NeZero d]
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hsupp : overlapSet π_b = cube d (1 / 2)) :
    cornerCone d ⊆ noOverlapSet π_b := by
  intro x hx
  rw [← compl_overlapSet_eq_noOverlapSet hπb_nonneg, Set.mem_compl_iff, hsupp]
  intro hmem
  linarith [hx.2 0, (hmem 0).2]

/-- Outer corner projection inequality: `cornerPoint d` minimizes Euclidean distance to any
`x ∈ cornerCone d` over `cube d (1 / 2)`. -/
theorem dist_cornerPoint_le_of_mem_cornerCone {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cornerCone d) (hy : y ∈ cube d (1 / 2)) :
    dist x (cornerPoint d) ≤ dist x y := by
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq, cornerPoint_apply, sq_abs, sq_abs]
  have hxk : 1 / 2 < x k := hx.2 k
  have hyk : y k ≤ 1 / 2 := (hy k).2
  have hdiff : 0 ≤ x k - 1 / 2 ∧ x k - 1 / 2 ≤ x k - y k := ⟨by linarith, by linarith⟩
  nlinarith

/-- Real `unifCubeLaw d`-measure of `cornerCone d` is `4⁻¹ ^ d`. -/
theorem unifCubeLaw_cornerCone (d : ℕ) :
    (unifCubeLaw d).real (cornerCone d) = (4⁻¹ : ℝ) ^ d := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let S : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (1 / 2 : ℝ) 1
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hpre : e ⁻¹' S = cornerCone d := by
    ext x
    change (∀ k ∈ Set.univ, x k ∈ Set.Ioc (1 / 2 : ℝ) 1) ↔ x ∈ cornerCone d
    simp only [Set.mem_univ, Set.mem_Ioc, forall_true_left, mem_cornerCone_iff, mem_cube_iff,
      Set.mem_Icc]
    exact ⟨fun h ↦ ⟨fun k ↦ ⟨by linarith [(h k).1], (h k).2⟩, fun k ↦ (h k).1⟩,
      fun ⟨h1, h2⟩ k ↦ ⟨h2 k, (h1 k).2⟩⟩
  have hvol : volume (cornerCone d) = (2⁻¹ : ℝ≥0∞) ^ d := by
    rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet, MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ioc, Finset.prod_const, Finset.card_fin]
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [measureReal_def, unifCubeLaw_apply, Set.inter_eq_left.mpr (cornerCone_subset_cube d), hvol,
    ← mul_pow]
  norm_num

/-- Exact value of `mcShaneLower π_b 0 L x` on `cornerCone d`. -/
theorem mcShaneLower_zero_of_mem_cornerCone {d : ℕ}
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hsupp : overlapSet π_b = cube d (1 / 2))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cornerCone d) :
    mcShaneLower π_b (fun _ ↦ 0) L x = -L * dist x (cornerPoint d) := by
  have hov : (overlapSet π_b).Nonempty := ⟨cornerPoint d, hsupp ▸ cornerPoint_mem_cube_half d⟩
  refine le_antisymm ?_ ?_
  · refine mcShaneLower_le hov fun y hy ↦ ?_
    have hd : dist x (cornerPoint d) ≤ dist x y :=
      dist_cornerPoint_le_of_mem_cornerCone hx (hsupp ▸ hy)
    have hmul := mul_le_mul_of_nonneg_left hd hL
    linarith
  · have hle := le_mcShaneLower (μ₀ := fun _ ↦ (0 : ℝ)) hov hL
      (fun _ _ _ _ ↦ by rw [sub_self, abs_zero]; exact mul_nonneg hL dist_nonneg)
      (x := x) (hsupp ▸ cornerPoint_mem_cube_half d)
    linarith

/-- Pointwise bound on `|mcShaneLower π_b μ L x|` over `cube d 1`. -/
theorem mcShaneLower_abs_le {d : ℕ} {π_b μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hsupp : overlapSet π_b = cube d (1 / 2))
    (hLip : LipschitzWith L.toNNReal μ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cube d 1) :
    |mcShaneLower π_b μ L x| ≤ |μ 0| + Real.sqrt d * L := by
  have hov : (overlapSet π_b).Nonempty := ⟨0, hsupp ▸ zero_mem_cube d (by norm_num)⟩
  have hLipOn : ∀ a ∈ overlapSet π_b, ∀ b ∈ overlapSet π_b, |μ a - μ b| ≤ L * dist a b :=
    fun a _ b _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip.dist_le_mul a b
  have hdistx : dist x 0 ≤ Real.sqrt d * 1 := dist_zero_le_of_mem_cube zero_le_one hx
  have h0mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ overlapSet π_b :=
    hsupp ▸ zero_mem_cube d (by norm_num)
  have hup : mcShaneLower π_b μ L x ≤ |μ 0| + Real.sqrt d * L := by
    calc mcShaneLower π_b μ L x ≤ μ x := by
          refine mcShaneLower_le hov fun y _ ↦ ?_
          have h := (abs_sub_le_iff.mp (by
            simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip.dist_le_mul y x)).1
          rw [dist_comm] at h; linarith
      _ ≤ |μ 0| + Real.sqrt d * L := by
          have h : |μ x - μ 0| ≤ L * dist x 0 := by
            simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip.dist_le_mul x 0
          have h1 : μ x - μ 0 ≤ L * dist x 0 := (abs_sub_le_iff.mp h).1
          rw [dist_zero_right] at h1 hdistx
          have hLdist : L * ‖x‖ ≤ Real.sqrt d * L := by
            nlinarith [mul_le_mul_of_nonneg_left hdistx hL]
          linarith [le_abs_self (μ 0)]
  have hlo : -(|μ 0| + Real.sqrt d * L) ≤ mcShaneLower π_b μ L x := by
    have hle := le_mcShaneLower hov hL hLipOn (x := x) h0mem
    have hLdist : L * dist x 0 ≤ Real.sqrt d * L := by
      nlinarith [mul_le_mul_of_nonneg_left hdistx hL]
    linarith [neg_abs_le (μ 0)]
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Pointwise bound on `|mcShaneLower π_b μ L x|` over `cube d 1` when `μ 0 = 0`. -/
theorem mcShaneLower_abs_le_of_zero {d : ℕ} {π_b μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hsupp : overlapSet π_b = cube d (1 / 2))
    (hLip : LipschitzWith L.toNNReal μ) (h0 : μ 0 = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cube d 1) :
    |mcShaneLower π_b μ L x| ≤ Real.sqrt d * L := by
  simpa [h0] using mcShaneLower_abs_le hL hsupp hLip hx

/-- Pointwise bound on `|mcShaneLower π_b μ L x|` over `cube d 1` when `|μ| ≤ 1` on `cube d 1`.
-/
theorem mcShaneLower_abs_le_of_bdd {d : ℕ} {π_b μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hsupp : overlapSet π_b = cube d (1 / 2))
    (hLip : LipschitzWith L.toNNReal μ) (hbdd : ∀ x ∈ cube d 1, |μ x| ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cube d 1) :
    |mcShaneLower π_b μ L x| ≤ 1 + Real.sqrt d * L :=
  (mcShaneLower_abs_le hL hsupp hLip hx).trans
    (add_le_add_left (hbdd 0 (zero_mem_cube d zero_le_one)) _)

/-- Weighted corner mass `∫ x in cornerCone d, π_e x ∂unifCubeLaw d`. -/
noncomputable def cornerMass (d : ℕ) (π_e : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in cornerCone d, π_e x ∂unifCubeLaw d

/-- Definitional unfolding of `cornerMass`. -/
theorem cornerMass_def (d : ℕ) (π_e : EuclideanSpace ℝ (Fin d) → ℝ) :
    cornerMass d π_e = ∫ x in cornerCone d, π_e x ∂unifCubeLaw d := by rfl

/-- Nonnegativity of `cornerMass`. -/
theorem cornerMass_nonneg {d : ℕ} {π_e : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπe_nonneg : ∀ x, 0 ≤ π_e x) : 0 ≤ cornerMass d π_e :=
  setIntegral_nonneg (measurableSet_cornerCone d) fun x _ ↦ hπe_nonneg x

/-- Constant-policy specialization `cornerMass d (fun _ ↦ c) = c * 4⁻¹ ^ d`. -/
theorem cornerMass_const_eq (d : ℕ) (c : ℝ) :
    cornerMass d (fun _ ↦ c) = c * (4⁻¹ : ℝ) ^ d := by
  rw [cornerMass_def, setIntegral_const, smul_eq_mul, unifCubeLaw_cornerCone, mul_comm]

/-- Relation between `cornerMass` and the no-overlap policy expectation for constant `π_e ≡ c`. -/
theorem cornerMass_const_eq_of_noOverlap (d : ℕ) [NeZero d]
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} (hπb_meas : Measurable π_b)
    (hπb_nonneg : ∀ x, 0 ≤ π_b x) (hsupp : overlapSet π_b = cube d (1 / 2)) (c : ℝ) :
    cornerMass d (fun _ ↦ c) =
      ((4⁻¹ : ℝ) ^ d / (1 - (2⁻¹ : ℝ) ^ d)) *
        (∫ x, c * noOverlapInd π_b x ∂unifCubeLaw d) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hno : noOverlapSet π_b = (cube d (1 / 2))ᶜ := by
    rw [← compl_overlapSet_eq_noOverlapSet hπb_nonneg, hsupp]
  have hint : (∫ x, c * noOverlapInd π_b x ∂unifCubeLaw d) = c * (1 - (2⁻¹ : ℝ) ^ d) := by
    have hfun : (fun x ↦ c * noOverlapInd π_b x) = (noOverlapSet π_b).indicator (fun _ ↦ c) := by
      ext x; by_cases hx : x ∈ noOverlapSet π_b <;> simp [noOverlapInd_def, hx]
    rw [hfun, integral_indicator (measurableSet_noOverlapSet hπb_meas), setIntegral_const,
      smul_eq_mul, hno, measureReal_compl (measurableSet_cube d (1 / 2)), probReal_univ,
      unifCubeLaw_real_cube_half d, mul_comm]
  have hden : 1 - (2⁻¹ : ℝ) ^ d ≠ 0 := by
    have hlt : (2⁻¹ : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hd_pos.ne'
    linarith
  rw [hint, cornerMass_const_eq, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hden,
    mul_comm]

end CornerGeometry

end

end Papers.arxiv_2305_11812
