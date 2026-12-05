module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_17030.Basic
public import Papers.arxiv_2309_17030.Convection
public import Papers.arxiv_2309_17030.Diffusion

/-!
# Parabolic–Convective Smoothing Estimate (`LE3.6`, `(3.18)`–`(3.19)`)

Formalizes the parabolic–convective smoothing lemma `LE3.6` (`Magal-article.tex:816-851`):

- For `ε > 0`, `t > 0`, and an admissible velocity field `C` (`IsAdmissibleVelocity C`),
  `T_{ε²Δ}(t) u` belongs to `C¹(ℝ²) ∩ W^{1,1}(ℝ²) ⊆ D(B_y)` (`(3.18)`).
- Operator bound `(3.19)`: `‖B_y T_{ε²Δ}(t) u‖₁ ≤ κ (1 / √(ε² t) + 1) ‖u‖₁` with an explicit
  constant `convCompDiffKappa C hC > 0`.
- Strong joint continuity of `(t, u) ↦ B_y T_{ε²Δ}(t) u` on `(0, ∞) × L¹(ℝ²)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-- Parabolic range inclusion (`(3.18)`): for `ε > 0` and `t > 0`, `T_{ε²Δ}(t) u` lies in
`D(B_y)`. -/
theorem diffOp_mem_domain_convGen {ε : ℝ} (hε : 0 < ε) {C : R2 → R2}
    (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 < t) (u : L1R2) :
    diffOp ε t u ∈ (convGen C hC).domain :=
  mem_domain_convGen_of_isC1W11 C hC (isC1W11_diffSmoothRep hε ht u)
    (diffOp_ae_eq_diffSmoothRep hε ht u)

theorem convGen_diffOp_ae_eq {ε : ℝ} (hε : 0 < ε) {C : R2 → R2}
    (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 < t) (u : L1R2) :
    (convGen C hC ⟨diffOp ε t u, diffOp_mem_domain_convGen hε hC ht u⟩ : R2 → ℝ) =ᵐ[volume]
      fun x ↦ -divR2 (fun z ↦ diffSmoothRep ε t u z • C z) x := by
  let v := diffSmoothRep ε t u
  have hv : IsC1W11 v := isC1W11_diffSmoothRep hε ht u
  let divVC : R2 → ℝ := fun x ↦ -divR2 (fun z ↦ v z • C z) x
  let g : L1R2 := (memLp_one_iff_integrable.mpr (hv.integrable_divR2_smul hC).neg).toLp divVC
  have hg : (g : R2 → ℝ) =ᵐ[volume] divVC := MemLp.coeFn_toLp _
  have hmem := diffOp_mem_domain_convGen hε hC ht u
  have heq : convGen C hC ⟨diffOp ε t u, hmem⟩ = g :=
    convGen_apply_of_isC1W11 C hC hv (diffOp_ae_eq_diffSmoothRep hε ht u) hg hmem
  rw [heq]
  exact hg

/-- Deterministic positive constant `κ > 0` for `‖B_y T_{ε²Δ}(t)‖ ≤ κ ((ε² t)^{-1/2} + 1)`,
depending only on `(C, hC)`. -/
def convCompDiffKappa (C : R2 → R2) (hC : IsAdmissibleVelocity C) : ℝ :=
  max (2 * hC.norm_bounded.choose * exists_norm_partial_diffSmoothRep_le.choose)
    hC.divR2_bounded.choose + 1

theorem convCompDiffKappa_pos (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    0 < convCompDiffKappa C hC := by
  dsimp only [convCompDiffKappa]
  have h1 : 0 ≤ hC.norm_bounded.choose := hC.norm_bounded.choose_spec.1
  have h2 : 0 ≤ exists_norm_partial_diffSmoothRep_le.choose :=
    exists_norm_partial_diffSmoothRep_le.choose_spec.1
  have h3 : 0 ≤ hC.divR2_bounded.choose := hC.divR2_bounded.choose_spec.1
  positivity

private lemma norm_convGen_diffOp_apply_le {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 < t) (u : L1R2) :
    ‖convGen C hC ⟨diffOp ε t u, diffOp_mem_domain_convGen hε hC ht u⟩‖ ≤
      convCompDiffKappa C hC * (1 / Real.sqrt (ε ^ 2 * t) + 1) * ‖u‖ := by
  let M_C := hC.norm_bounded.choose
  have hM_C0 : 0 ≤ M_C := hC.norm_bounded.choose_spec.1
  have hM_C := hC.norm_bounded.choose_spec.2
  let M_div := hC.divR2_bounded.choose
  have hM_div0 : 0 ≤ M_div := hC.divR2_bounded.choose_spec.1
  have hM_div := hC.divR2_bounded.choose_spec.2
  let C₀ := exists_norm_partial_diffSmoothRep_le.choose
  have hC₀ : ∀ {ε' t' : ℝ}, 0 < ε' → 0 < t' → ∀ (w : L1R2) (i : Fin 2),
      ∫ x : R2, ‖fderiv ℝ (diffSmoothRep ε' t' w) x (EuclideanSpace.single i 1)‖ ≤
        (C₀ / Real.sqrt (ε' ^ 2 * t')) * ‖w‖ :=
    exists_norm_partial_diffSmoothRep_le.choose_spec.2
  let v := diffSmoothRep ε t u
  have hv : IsC1W11 v := isC1W11_diffSmoothRep hε ht u
  have hv_cd : ContDiff ℝ 1 v := ((isC1W11_def v).mp hv).1
  have hv_int : Integrable v := ((isC1W11_def v).mp hv).2.1
  have hpart0 : Integrable fun x : R2 ↦ ‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ :=
    (((isC1W11_def v).mp hv).2.2 0).norm
  have hpart1 : Integrable fun x : R2 ↦ ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖ :=
    (((isC1W11_def v).mp hv).2.2 1).norm
  have hgrad_le : ∀ x : R2, ‖gradient v x‖ ≤
      ‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ + ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖ := by
    intro x
    have hgrad_norm : ‖gradient v x‖ = ‖fderiv ℝ v x‖ := by
      change ‖(InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ v x)‖ = ‖fderiv ℝ v x‖
      exact LinearIsometryEquiv.norm_map _ _
    rw [hgrad_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hw : w = w 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        w 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    have hw1 : |w 1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
    calc ‖fderiv ℝ v x w‖
        = ‖w 0 • fderiv ℝ v x (EuclideanSpace.single 0 1) +
            w 1 • fderiv ℝ v x (EuclideanSpace.single 1 1)‖ := by
          conv_lhs => rw [hw, map_add, map_smul, map_smul]
      _ ≤ |w 0| * ‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ +
            |w 1| * ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖ :=
          (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
      _ ≤ (‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ +
            ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖) * ‖w‖ := by
          nlinarith [norm_nonneg (fderiv ℝ v x (EuclideanSpace.single 0 1)),
            norm_nonneg (fderiv ℝ v x (EuclideanSpace.single 1 1))]
  have hdom : Integrable fun x : R2 ↦ M_div * ‖v x‖ +
      M_C * (‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ +
        ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖) :=
    (hv_int.norm.const_mul M_div).add ((hpart0.add hpart1).const_mul M_C)
  have hpt : ∀ x : R2, ‖-divR2 (fun z ↦ v z • C z) x‖ ≤
      M_div * ‖v x‖ + M_C * (‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ +
        ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖) := fun x ↦ by
    rw [norm_neg, divR2_smul (hv_cd.differentiable one_ne_zero x) (hC.differentiable x)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM_div x) (abs_nonneg _)
    · calc ‖⟪gradient v x, C x⟫_ℝ‖
          ≤ ‖gradient v x‖ * ‖C x‖ := norm_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ +
              ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖) * M_C :=
            mul_le_mul (hgrad_le x) (hM_C x) (norm_nonneg _) (by positivity)
        _ = M_C * _ := mul_comm _ _
  have hv_norm : ∫ x : R2, ‖v x‖ ≤ ‖u‖ := by
    have heq : ∫ x : R2, ‖v x‖ = ‖diffOp ε t u‖ := by
      rw [norm_l1_eq_integral]
      exact integral_congr_ae ((diffOp_ae_eq_diffSmoothRep hε ht u).symm.mono fun x hx ↦
        congrArg norm hx)
    rw [heq]
    exact diffOp_apply_norm_le ε t u
  have hdiv_int : Integrable fun x : R2 ↦ ‖-divR2 (fun z ↦ v z • C z) x‖ :=
    (hv.integrable_divR2_smul hC).neg.norm
  have h01 : Integrable (fun x : R2 ↦ ‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ +
      ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖) := hpart0.add hpart1
  have hle_int : ‖convGen C hC ⟨diffOp ε t u, diffOp_mem_domain_convGen hε hC ht u⟩‖ ≤
      M_div * ‖u‖ + M_C * (2 * (C₀ / Real.sqrt (ε ^ 2 * t)) * ‖u‖) := by
    rw [norm_l1_eq_integral, integral_congr_ae ((convGen_diffOp_ae_eq hε hC ht u).mono
      fun x hx ↦ congrArg norm hx)]
    calc ∫ x : R2, ‖-divR2 (fun z ↦ v z • C z) x‖
        ≤ ∫ x : R2, (M_div * ‖v x‖ + M_C * (‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ +
            ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖)) :=
          integral_mono hdiv_int hdom hpt
      _ = M_div * (∫ x : R2, ‖v x‖) + M_C *
            ((∫ x : R2, ‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖) +
             ∫ x : R2, ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖) := by
          rw [integral_add (hv_int.norm.const_mul M_div) (h01.const_mul M_C),
            integral_const_mul, integral_const_mul, integral_add hpart0 hpart1]
      _ ≤ M_div * ‖u‖ + M_C *
            ((C₀ / Real.sqrt (ε ^ 2 * t)) * ‖u‖ + (C₀ / Real.sqrt (ε ^ 2 * t)) * ‖u‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hv_norm hM_div0)
            (mul_le_mul_of_nonneg_left (add_le_add (hC₀ hε ht u 0) (hC₀ hε ht u 1)) hM_C0)
      _ = M_div * ‖u‖ + M_C * (2 * (C₀ / Real.sqrt (ε ^ 2 * t)) * ‖u‖) := by ring
  have hκ1 : 2 * M_C * C₀ ≤ convCompDiffKappa C hC := by
    dsimp only [convCompDiffKappa, M_C, C₀]
    linarith [le_max_left (2 * hC.norm_bounded.choose *
      exists_norm_partial_diffSmoothRep_le.choose) hC.divR2_bounded.choose]
  have hκ2 : M_div ≤ convCompDiffKappa C hC := by
    dsimp only [convCompDiffKappa, M_div]
    linarith [le_max_right (2 * hC.norm_bounded.choose *
      exists_norm_partial_diffSmoothRep_le.choose) hC.divR2_bounded.choose]
  have hs_nn : 0 ≤ 1 / Real.sqrt (ε ^ 2 * t) := by positivity
  calc ‖convGen C hC ⟨diffOp ε t u, diffOp_mem_domain_convGen hε hC ht u⟩‖
      ≤ M_div * ‖u‖ + (2 * M_C * C₀) * (1 / Real.sqrt (ε ^ 2 * t)) * ‖u‖ := by
        refine hle_int.trans_eq ?_; ring
    _ ≤ convCompDiffKappa C hC * ‖u‖ +
          convCompDiffKappa C hC * (1 / Real.sqrt (ε ^ 2 * t)) * ‖u‖ := by
        gcongr
    _ = convCompDiffKappa C hC * (1 / Real.sqrt (ε ^ 2 * t) + 1) * ‖u‖ := by ring

/-- Bounded linear operator `B_y T_{ε²Δ}(t) : L¹(ℝ²) →L[ℝ] L¹(ℝ²)` for `ε > 0` and `t > 0`. -/
def convCompDiffOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {t : ℝ} (ht : 0 < t) : L1R2 →L[ℝ] L1R2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ convGen C hC ⟨diffOp ε t u, diffOp_mem_domain_convGen hε hC ht u⟩
      map_add' := fun u₁ u₂ ↦ by
        have h1 := diffOp_mem_domain_convGen hε hC ht u₁
        have h2 := diffOp_mem_domain_convGen hε hC ht u₂
        have hadd : diffOp ε t (u₁ + u₂) = diffOp ε t u₁ + diffOp ε t u₂ := map_add _ u₁ u₂
        have heq : (⟨diffOp ε t (u₁ + u₂), diffOp_mem_domain_convGen hε hC ht (u₁ + u₂)⟩ :
            (convGen C hC).domain) = ⟨diffOp ε t u₁, h1⟩ + ⟨diffOp ε t u₂, h2⟩ :=
          Subtype.ext hadd
        rw [heq, (convGen C hC).map_add]
      map_smul' := fun r u ↦ by
        have hsm : diffOp ε t (r • u) = r • diffOp ε t u := map_smul _ r u
        have heq : (⟨diffOp ε t (r • u), diffOp_mem_domain_convGen hε hC ht (r • u)⟩ :
            (convGen C hC).domain) = r • ⟨diffOp ε t u, diffOp_mem_domain_convGen hε hC ht u⟩ :=
          Subtype.ext hsm
        rw [heq, (convGen C hC).map_smul, RingHom.id_apply] }
    (convCompDiffKappa C hC * (1 / Real.sqrt (ε ^ 2 * t) + 1))
    (norm_convGen_diffOp_apply_le hε C hC ht)

@[simp]
theorem convCompDiffOp_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {t : ℝ} (ht : 0 < t) (u : L1R2) :
    convCompDiffOp hε C hC ht u =
      convGen C hC ⟨diffOp ε t u, diffOp_mem_domain_convGen hε hC ht u⟩ :=
  (rfl)

theorem norm_convCompDiffOp_le {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {t : ℝ} (ht : 0 < t) :
    ‖convCompDiffOp hε C hC ht‖ ≤ convCompDiffKappa C hC * (1 / Real.sqrt (ε ^ 2 * t) + 1) :=
  LinearMap.mkContinuous_norm_le _ (by have := convCompDiffKappa_pos C hC; positivity) _

/-- Parabolic–convective estimate `LE3.6` (`(3.18)`–`(3.19)`): there exists `κ > 0` such that
for all `ε > 0`, `t > 0`, and `u ∈ L¹(ℝ²)`, `T_{ε²Δ}(t) u ∈ D(B_y)` and
`‖B_y T_{ε²Δ}(t) u‖₁ ≤ κ (1 / √(ε² t) + 1) ‖u‖₁`. -/
theorem le3_6 (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {ε t : ℝ}, 0 < ε → 0 < t → ∀ (u : L1R2),
      ∃ hmem : diffOp ε t u ∈ (convGen C hC).domain,
        ‖convGen C hC ⟨diffOp ε t u, hmem⟩‖ ≤ κ * (1 / Real.sqrt (ε ^ 2 * t) + 1) * ‖u‖ :=
  ⟨convCompDiffKappa C hC, convCompDiffKappa_pos C hC, fun {_ _} hε ht u ↦
    ⟨diffOp_mem_domain_convGen hε hC ht u, norm_convGen_diffOp_apply_le hε C hC ht u⟩⟩

/-- Totalized operator `t ↦ B_y T_{ε²Δ}(t)` extended by `0` on `t ≤ 0`. -/
def convCompDiffOpFun {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (t : ℝ) : L1R2 →L[ℝ] L1R2 :=
  if ht : 0 < t then convCompDiffOp hε C hC ht else 0

@[simp]
theorem convCompDiffOpFun_of_pos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 < t) :
    convCompDiffOpFun hε C hC t = convCompDiffOp hε C hC ht := by
  simp [convCompDiffOpFun, ht]

@[simp]
theorem convCompDiffOpFun_of_nonpos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : t ≤ 0) :
    convCompDiffOpFun hε C hC t = 0 := by
  simp [convCompDiffOpFun, not_lt_of_ge ht]

theorem norm_convCompDiffOpFun_le {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 < t) :
    ‖convCompDiffOpFun hε C hC t‖ ≤
      convCompDiffKappa C hC * (1 / Real.sqrt (ε ^ 2 * t) + 1) := by
  rw [convCompDiffOpFun_of_pos hε C hC ht]
  exact norm_convCompDiffOp_le hε C hC ht

theorem convCompDiffOpFun_add_diffOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (u : L1R2) :
    convCompDiffOpFun hε C hC (s + r) u =
      convCompDiffOp hε C hC hs (diffOp ε r u) := by
  have hsr : 0 < s + r := add_pos_of_pos_of_nonneg hs hr
  rw [convCompDiffOpFun_of_pos hε C hC hsr, convCompDiffOp_apply, convCompDiffOp_apply]
  refine congrArg (convGen C hC) (Subtype.ext ?_)
  exact diffOp_add_apply ε hs.le hr u

private lemma continuous_diffOp_prod (ε : ℝ) :
    Continuous (fun p : ℝ × L1R2 ↦ diffOp ε p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, u₀⟩
  rw [Metric.continuousAt_iff]
  intro δ hδ
  have hcont_t : ContinuousAt (fun t : ℝ ↦ diffOp ε t u₀) t₀ :=
    (continuous_diffOp_apply ε u₀).continuousAt
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hcont_t (δ / 2) (half_pos hδ)
  refine ⟨min r (δ / 2), lt_min hr (half_pos hδ), fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hp1 : dist p.1 t₀ < r := hp.1.trans_le (min_le_left _ _)
  have hp2 : dist p.2 u₀ < δ / 2 := hp.2.trans_le (min_le_right _ _)
  have h1 : ‖diffOp ε p.1 (p.2 - u₀)‖ ≤ ‖p.2 - u₀‖ := diffOp_apply_norm_le ε p.1 (p.2 - u₀)
  have h2 : dist (diffOp ε p.1 u₀) (diffOp ε t₀ u₀) < δ / 2 := hr_ball hp1
  rw [dist_eq_norm] at h2 hp2 ⊢
  calc ‖diffOp ε p.1 p.2 - diffOp ε t₀ u₀‖
      = ‖diffOp ε p.1 (p.2 - u₀) + (diffOp ε p.1 u₀ - diffOp ε t₀ u₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖diffOp ε p.1 (p.2 - u₀)‖ + ‖diffOp ε p.1 u₀ - diffOp ε t₀ u₀‖ := norm_add_le _ _
    _ < ‖p.2 - u₀‖ + δ / 2 := add_lt_add_of_le_of_lt h1 h2
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := add_halves δ

theorem continuousOn_convCompDiffOpFun_prod {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    ContinuousOn (fun p : ℝ × L1R2 ↦ convCompDiffOpFun hε C hC p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  intro ⟨t₀, u₀⟩ hp₀
  have ht₀ : 0 < t₀ := hp₀.1
  let s : ℝ := t₀ / 2
  have hs : 0 < s := half_pos ht₀
  let N : Set (ℝ × L1R2) := Set.Ioi s ×ˢ Set.univ
  have hN_nhds : N ∈ 𝓝 (t₀, u₀) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨half_lt_self ht₀, trivial⟩
  have hcomp : Continuous (fun p : ℝ × L1R2 ↦
      convCompDiffOp hε C hC hs (diffOp ε (p.1 - s) p.2)) :=
    (convCompDiffOp hε C hC hs).continuous.comp
      ((continuous_diffOp_prod ε).comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd))
  refine (hcomp.continuousAt.continuousWithinAt).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem hN_nhds fun p hp ↦ ?_))
    (by
      have heq : t₀ = s + (t₀ - s) := by ring
      calc convCompDiffOpFun hε C hC t₀ u₀
          = convCompDiffOpFun hε C hC (s + (t₀ - s)) u₀ := by rw [← heq]
        _ = convCompDiffOp hε C hC hs (diffOp ε (t₀ - s) u₀) :=
            convCompDiffOpFun_add_diffOp hε C hC hs (by dsimp [s]; linarith) u₀)
  have hps : 0 ≤ p.1 - s := sub_nonneg.mpr (le_of_lt hp.1)
  have heq : p.1 = s + (p.1 - s) := by ring
  calc convCompDiffOpFun hε C hC p.1 p.2
      = convCompDiffOpFun hε C hC (s + (p.1 - s)) p.2 := by rw [← heq]
    _ = convCompDiffOp hε C hC hs (diffOp ε (p.1 - s) p.2) :=
        convCompDiffOpFun_add_diffOp hε C hC hs hps p.2

theorem continuousOn_convCompDiffOpFun_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (u : L1R2) :
    ContinuousOn (fun t : ℝ ↦ convCompDiffOpFun hε C hC t u) (Set.Ioi 0) :=
  (continuousOn_convCompDiffOpFun_prod hε C hC).comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, trivial⟩

end Papers.arxiv_2309_17030

end
