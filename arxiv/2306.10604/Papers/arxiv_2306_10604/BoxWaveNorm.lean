module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10604.BoxWaveBasis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 3D Box Wave Packets and `ℒ`-Energy Norm Bounds

This module constructs the 3D coordinate box geometry `coordBox3D`, separable tensor-product
wave packets `boxWave3D`, and normalized `H₀¹(Ω)` wave packets `boxWaveH01` underlying Lemma 2.3
and Lemma 2.4 (`\label{lem23}` and `\label{lem24}`) of Ivana Pultarova,
*Generalized spectrum of second order differential operators: 3D problems* (`arXiv:2306.10604`),
and proves uniform `ℒ`-energy norm lower and upper bounds.

## Main declarations

* `Papers.«arxiv-2306.10604».coordBox3D`, `Papers.«arxiv-2306.10604».boxTriProd`:
  3D coordinate box subdomains and separable tensor products.
* `Papers.«arxiv-2306.10604».boxWave3D`, `Papers.«arxiv-2306.10604».boxWaveH01`:
  tensor-product damped sine wave packets in `H₀¹(Ω)`.
* `Papers.«arxiv-2306.10604».dirichletNorm_boxWaveH01_lower`,
  `Papers.«arxiv-2306.10604».dirichletNorm_boxWaveH01_upper`:
  uniform `ℒ`-norm lower and upper bounds for `boxWaveH01`.

## Source correspondence

* `main.tex` lines 310–359 (`\label{lem23}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal

/-! ### 3D Box Geometry and Tensor-Product Damped Sine Wave Packet -/

/-- Closed 3D coordinate box `[x₀ j, x₀ j + a_j] × [x₀ m, x₀ m + a_m] × [x₀ l, x₀ l + a_l]`. -/
@[expose]
def coordBox3D (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) : Set Euclid3 :=
  {x : Euclid3 | x j ∈ Icc (x₀ j) (x₀ j + a_j) ∧ x m ∈ Icc (x₀ m) (x₀ m + a_m) ∧
    x l ∈ Icc (x₀ l) (x₀ l + a_l)}

theorem mem_coordBox3D_iff (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) (x : Euclid3) :
    x ∈ coordBox3D x₀ j m l a_j a_m a_l ↔
      x j ∈ Icc (x₀ j) (x₀ j + a_j) ∧ x m ∈ Icc (x₀ m) (x₀ m + a_m) ∧
        x l ∈ Icc (x₀ l) (x₀ l + a_l) := by unfold coordBox3D; rfl

/-- Separable 3D product `f₁(x i₁ - x₀ i₁) * f₂(x i₂ - x₀ i₂) * f₃(x i₃ - x₀ i₃)`. -/
@[expose]
def boxTriProd (x₀ : Euclid3) (i₁ i₂ i₃ : Fin 3) (f₁ f₂ f₃ : ℝ → ℝ)
    (x : Euclid3) : ℝ :=
  f₁ (x i₁ - x₀ i₁) * f₂ (x i₂ - x₀ i₂) * f₃ (x i₃ - x₀ i₃)

theorem boxTriProd_apply (x₀ : Euclid3) (i₁ i₂ i₃ : Fin 3) (f₁ f₂ f₃ : ℝ → ℝ)
    (x : Euclid3) :
    boxTriProd x₀ i₁ i₂ i₃ f₁ f₂ f₃ x =
      f₁ (x i₁ - x₀ i₁) * f₂ (x i₂ - x₀ i₂) * f₃ (x i₃ - x₀ i₃) := by unfold boxTriProd; rfl

theorem boxTriProd_eq_zero_of_not_mem (x₀ : Euclid3) {i₁ i₂ i₃ : Fin 3}
    {a₁ a₂ a₃ : ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (hs₁ : ∀ t ∉ Icc 0 a₁, f₁ t = 0) (hs₂ : ∀ t ∉ Icc 0 a₂, f₂ t = 0)
    (hs₃ : ∀ t ∉ Icc 0 a₃, f₃ t = 0)
    {x : Euclid3} (hx : x ∉ coordBox3D x₀ i₁ i₂ i₃ a₁ a₂ a₃) :
    boxTriProd x₀ i₁ i₂ i₃ f₁ f₂ f₃ x = 0 := by
  simp only [coordBox3D, mem_ofPred_eq, not_and_or] at hx
  dsimp only [boxTriProd]
  rcases hx with h1 | h2 | h3
  · rw [hs₁ _ (sub_notMem_Icc_of_notMem h1), zero_mul, zero_mul]
  · rw [hs₂ _ (sub_notMem_Icc_of_notMem h2), mul_zero, zero_mul]
  · rw [hs₃ _ (sub_notMem_Icc_of_notMem h3), mul_zero]

theorem norm_euclid3_le_two_mul_of_coord_le (x : Euclid3) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i : Fin 3, |x i| ≤ M) : ‖x‖ ≤ 2 * M := by
  have hsq : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : x 0 ^ 2 ≤ M ^ 2 := by have := hx 0; rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
    have h1 : x 1 ^ 2 ≤ M ^ 2 := by have := hx 1; rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    have h2 : x 2 ^ 2 ≤ M ^ 2 := by have := hx 2; rw [← sq_abs]; nlinarith [abs_nonneg (x 2)]
    simp only [Real.norm_eq_abs, sq_abs] at h0 h1 h2 ⊢; nlinarith
  nlinarith [norm_nonneg x]

theorem isCompact_coordBox3D {x₀ : Euclid3} {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m) {a_j a_m a_l : ℝ} :
    IsCompact (coordBox3D x₀ j m l a_j a_m a_l) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hcl : ∀ i : Fin 3, ∀ c d : ℝ, IsClosed {x : Euclid3 | x i ∈ Icc c d} := fun i c d ↦
      isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
    exact (hcl j _ _).inter ((hcl m _ _).inter (hcl l _ _))
  · rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨2 * (|a_j| + |a_m| + |a_l|), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine norm_euclid3_le_two_mul_of_coord_le (x - x₀) (by positivity) fun i ↦ ?_
    change |x i - x₀ i| ≤ |a_j| + |a_m| + |a_l|
    rcases fin3_eq_or_eq_or_eq hjm hlj hlm i with rfl | rfl | rfl
    · rw [abs_le]; constructor <;> linarith [hx.1.1, hx.1.2, neg_abs_le a_j, le_abs_self a_j,
        abs_nonneg a_m, abs_nonneg a_l]
    · rw [abs_le]; constructor <;> linarith [hx.2.1.1, hx.2.1.2, neg_abs_le a_m, le_abs_self a_m,
        abs_nonneg a_j, abs_nonneg a_l]
    · rw [abs_le]; constructor <;> linarith [hx.2.2.1, hx.2.2.2, neg_abs_le a_l, le_abs_self a_l,
        abs_nonneg a_j, abs_nonneg a_m]

theorem exists_box_subset_of_mem_open {U : Opens Euclid3} {x₀ : Euclid3}
    (hx₀ : x₀ ∈ (U : Set Euclid3)) {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {s_j s_m s_l : ℝ} (hs_j : 0 < s_j) (hs_m : 0 < s_m) (hs_l : 0 < s_l) :
    ∃ h : ℝ, 0 < h ∧
      coordBox3D x₀ j m l (h * s_j) (h * s_m) (h * s_l) ⊆ (U : Set Euclid3) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp U.isOpen x₀ hx₀
  let S : ℝ := s_j + s_m + s_l
  let h : ℝ := δ / (2 * S + 1)
  have hh : 0 < h := by positivity
  refine ⟨h, hh, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖x - x₀‖ ≤ 2 * (h * S) := by
    refine norm_euclid3_le_two_mul_of_coord_le (x - x₀) (by positivity) fun i ↦ ?_
    change |x i - x₀ i| ≤ h * S
    rcases fin3_eq_or_eq_or_eq hjm hlj hlm i with hij | him | hil
    · rw [hij, abs_of_nonneg (sub_nonneg.mpr hx.1.1)]; have := hx.1.2; nlinarith
    · rw [him, abs_of_nonneg (sub_nonneg.mpr hx.2.1.1)]; have := hx.2.1.2; nlinarith
    · rw [hil, abs_of_nonneg (sub_nonneg.mpr hx.2.2.1)]; have := hx.2.2.2; nlinarith
  have hlt : 2 * (h * S) < δ := by
    dsimp [h]
    have hden : 0 < 2 * S + 1 := by positivity
    rw [div_eq_mul_inv, show 2 * (δ * (2 * S + 1)⁻¹ * S) = δ * (2 * S / (2 * S + 1)) by ring]
    have hfrac : 2 * S / (2 * S + 1) < 1 := (div_lt_one hden).mpr (by linarith)
    nlinarith
  linarith

/-- Unnormalized 3D tensor-product damped sine wave packet supported in `coordBox3D`. -/
@[expose]
def boxWave3D (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) (n : ℕ) :
    Euclid3 → ℝ :=
  boxTriProd x₀ j m l (dampedSin1D a_j n) (dampedSin1D a_m n) (boxSin1D a_l 1)

/-- `j`-th partial derivative of `boxWave3D`. -/
@[expose]
def boxWaveGradJ (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) (n : ℕ) :
    Euclid3 → ℝ :=
  boxTriProd x₀ j m l (dampedSinDeriv1D a_j n) (dampedSin1D a_m n) (boxSin1D a_l 1)

theorem boxWaveGradJ_apply (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) (n : ℕ)
    (x : Euclid3) :
    boxWaveGradJ x₀ j m l a_j a_m a_l n x =
      boxTriProd x₀ j m l (dampedSinDeriv1D a_j n) (dampedSin1D a_m n) (boxSin1D a_l 1) x := by
  unfold boxWaveGradJ; rfl

/-- `m`-th partial derivative of `boxWave3D`. -/
@[expose]
def boxWaveGradM (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) (n : ℕ) :
    Euclid3 → ℝ :=
  boxTriProd x₀ j m l (dampedSin1D a_j n) (dampedSinDeriv1D a_m n) (boxSin1D a_l 1)

theorem boxWaveGradM_apply (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) (n : ℕ)
    (x : Euclid3) :
    boxWaveGradM x₀ j m l a_j a_m a_l n x =
      boxTriProd x₀ j m l (dampedSin1D a_j n) (dampedSinDeriv1D a_m n) (boxSin1D a_l 1) x := by
  unfold boxWaveGradM; rfl

/-- `l`-th partial derivative of `boxWave3D`. -/
@[expose]
def boxWaveGradL (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) (n : ℕ) :
    Euclid3 → ℝ :=
  boxTriProd x₀ j m l (dampedSin1D a_j n) (dampedSin1D a_m n) (boxSinDeriv1D a_l 1)

theorem boxWaveGradL_apply (x₀ : Euclid3) (j m l : Fin 3) (a_j a_m a_l : ℝ) (n : ℕ)
    (x : Euclid3) :
    boxWaveGradL x₀ j m l a_j a_m a_l n x =
      boxTriProd x₀ j m l (dampedSin1D a_j n) (dampedSin1D a_m n) (boxSinDeriv1D a_l 1) x := by
  unfold boxWaveGradL; rfl

theorem boxWave3D_eq_zero_of_not_mem (x₀ : Euclid3) (j m l : Fin 3)
    (a_j a_m a_l : ℝ) (n : ℕ) {x : Euclid3} (hx : x ∉ coordBox3D x₀ j m l a_j a_m a_l) :
    boxWave3D x₀ j m l a_j a_m a_l n x = 0 :=
  boxTriProd_eq_zero_of_not_mem x₀ (fun _ ht ↦ cutIcc_of_not_mem a_j _ ht)
    (fun _ ht ↦ cutIcc_of_not_mem a_m _ ht) (fun _ ht ↦ cutIcc_of_not_mem a_l _ ht) hx

theorem lipschitzWith_boxWave3D (x₀ : Euclid3) (j m l : Fin 3)
    {a_j a_m a_l : ℝ} (ha_j : 0 < a_j) (ha_m : 0 < a_m) (ha_l : 0 < a_l) (n : ℕ) :
    ∃ Lip : ℝ≥0, LipschitzWith Lip (boxWave3D x₀ j m l a_j a_m a_l n) := by
  let Lj : ℝ≥0 := ⟨(Real.pi / a_j) + ((n + 1 : ℝ) * Real.pi / a_j), by positivity⟩
  let Lm : ℝ≥0 := ⟨(Real.pi / a_m) + ((n + 1 : ℝ) * Real.pi / a_m), by positivity⟩
  let Ll : ℝ≥0 := ⟨(1 : ℕ) * Real.pi / a_l, by positivity⟩
  refine ⟨Lj + Lm + Ll, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq]
  have hcd : ∀ i : Fin 3, dist (x i - x₀ i) (y i - x₀ i) ≤ dist x y := fun i ↦ by
    rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.norm_eq_abs, dist_eq_norm]
    simpa using PiLp.norm_apply_le (x - y) i
  have hj_le : |dampedSin1D a_j n (x j - x₀ j) - dampedSin1D a_j n (y j - x₀ j)| ≤
      (Lj : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using ((lipschitzWith_dampedSin1D ha_j n).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hcd j) Lj.2)
  have hm_le : |dampedSin1D a_m n (x m - x₀ m) - dampedSin1D a_m n (y m - x₀ m)| ≤
      (Lm : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using ((lipschitzWith_dampedSin1D ha_m n).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hcd m) Lm.2)
  have hl_le : |boxSin1D a_l 1 (x l - x₀ l) - boxSin1D a_l 1 (y l - x₀ l)| ≤
      (Ll : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using ((lipschitzWith_boxSin1D ha_l 1).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hcd l) Ll.2)
  set A₁ := dampedSin1D a_j n (x j - x₀ j); set B₁ := dampedSin1D a_m n (x m - x₀ m)
  set C₁ := boxSin1D a_l 1 (x l - x₀ l); set A₂ := dampedSin1D a_j n (y j - x₀ j)
  set B₂ := dampedSin1D a_m n (y m - x₀ m); set C₂ := boxSin1D a_l 1 (y l - x₀ l)
  have hB1 := abs_dampedSin1D_le_one a_m n (x m - x₀ m)
  have hC1 := abs_boxSin1D_le_one a_l 1 (x l - x₀ l)
  have hA2 := abs_dampedSin1D_le_one a_j n (y j - x₀ j)
  have hB2 := abs_dampedSin1D_le_one a_m n (y m - x₀ m)
  change |A₁ * B₁ * C₁ - A₂ * B₂ * C₂| ≤ ((Lj + Lm + Ll : ℝ≥0) : ℝ) * dist x y
  rw [show A₁ * B₁ * C₁ - A₂ * B₂ * C₂ =
    (A₁ - A₂) * B₁ * C₁ + A₂ * (B₁ - B₂) * C₁ + A₂ * B₂ * (C₁ - C₂) by ring]
  have htri1 := abs_add_le ((A₁ - A₂) * B₁ * C₁ + A₂ * (B₁ - B₂) * C₁) (A₂ * B₂ * (C₁ - C₂))
  have htri2 := abs_add_le ((A₁ - A₂) * B₁ * C₁) (A₂ * (B₁ - B₂) * C₁)
  simp only [abs_mul] at htri1 htri2
  have ht1 : |A₁ - A₂| * |B₁| * |C₁| ≤ ((Lj : ℝ) * dist x y) * 1 * 1 := by gcongr
  have ht2 : |A₂| * |B₁ - B₂| * |C₁| ≤ 1 * ((Lm : ℝ) * dist x y) * 1 := by gcongr
  have ht3 : |A₂| * |B₂| * |C₁ - C₂| ≤ 1 * 1 * ((Ll : ℝ) * dist x y) := by gcongr
  have hsum : ((Lj : ℝ) * dist x y) * 1 * 1 + 1 * ((Lm : ℝ) * dist x y) * 1 +
      1 * 1 * ((Ll : ℝ) * dist x y) = ((Lj + Lm + Ll : ℝ≥0) : ℝ) * dist x y := by
    push_cast; ring
  linarith

theorem volume_hyperplane_eq_zero (i : Fin 3) (c : ℝ) :
    volume {x : Euclid3 | x i = c} = 0 := by
  let i₂ : Fin 3 := if i = 0 then 1 else 0
  have hi2 : i ≠ i₂ := by fin_cases i <;> simp [i₂]
  let e := coordEquiv3 i i₂
  have hpre : {x : Euclid3 | x i = c} = e ⁻¹' ({c} ×ˢ (univ : Set (ℝ × ℝ))) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true, e]
    rw [coordEquiv3_apply hi2 (thirdCoord_ne_left hi2).symm (thirdCoord_ne_right hi2).symm]
  rw [hpre, (measurePreserving_coordEquiv3 i i₂).measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem hasDerivAt_boxSin1D_one_of_mem_Ioo (a : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 a) :
    HasDerivAt (boxSin1D a 1) (boxSinDeriv1D a 1 t) t := by
  have hfn : boxSin1D a 1 = cutIcc a (fun u ↦ Real.sin ((1 : ℕ) * Real.pi * u / a)) := by
    ext u; rw [boxSin1D_apply]
  rw [hfn, boxSinDeriv1D_apply, cutIcc_of_mem (Ioo_subset_Icc_self ht)]
  exact hasDerivAt_cutIcc_of_mem_Ioo
    (((Real.hasDerivAt_sin _).comp t
      (by simpa using ((hasDerivAt_id t).const_mul ((1 : ℕ) * Real.pi)).div_const a)).congr_deriv
      (mul_comm _ _)) ht

theorem gradient_boxWave3D_ae (x₀ : Euclid3) {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {a_j a_m : ℝ} (ha_j : 0 < a_j) (ha_m : 0 < a_m) (a_l : ℝ) (n : ℕ) :
    ∀ᵐ x ∂volume, ∀ i : Fin 3,
      _root_.gradient (boxWave3D x₀ j m l a_j a_m a_l n) x i =
        if i = j then boxWaveGradJ x₀ j m l a_j a_m a_l n x
        else if i = m then boxWaveGradM x₀ j m l a_j a_m a_l n x
        else boxWaveGradL x₀ j m l a_j a_m a_l n x := by
  let bad : Set Euclid3 :=
    {x | x j = x₀ j} ∪ {x | x j = x₀ j + a_j} ∪ {x | x m = x₀ m} ∪
    {x | x m = x₀ m + a_m} ∪ {x | x l = x₀ l} ∪ {x | x l = x₀ l + a_l}
  have hbad : volume bad = 0 := by
    dsimp only [bad]
    exact measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (volume_hyperplane_eq_zero _ _) (volume_hyperplane_eq_zero _ _))
      (volume_hyperplane_eq_zero _ _)) (volume_hyperplane_eq_zero _ _))
      (volume_hyperplane_eq_zero _ _)) (volume_hyperplane_eq_zero _ _)
  have hae : ∀ᵐ x ∂volume, x ∉ bad := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hbad
  filter_upwards [hae] with x hx
  by_cases hbox : x ∈ coordBox3D x₀ j m l a_j a_m a_l
  · simp only [bad, mem_union, mem_ofPred_eq, not_or] at hx
    rcases hx with ⟨⟨⟨⟨⟨hj1, hj2⟩, hm1⟩, hm2⟩, hl1⟩, hl2⟩
    let pj := (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap
    let pm := (EuclideanSpace.proj (𝕜 := ℝ) m).toContinuousLinearMap
    let pl := (EuclideanSpace.proj (𝕜 := ℝ) l).toContinuousLinearMap
    have hdj : HasFDerivAt (fun y : Euclid3 ↦ dampedSin1D a_j n (y j - x₀ j))
        ((dampedSinDeriv1D a_j n (x j - x₀ j)) • pj) x :=
      ((hasDerivAt_dampedSin1D ha_j n (x j - x₀ j)).hasFDerivAt.comp x
        (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).sub_const (x₀ j))).congr_fderiv
        (by ext v; simp [pj, mul_comm])
    have hdm : HasFDerivAt (fun y : Euclid3 ↦ dampedSin1D a_m n (y m - x₀ m))
        ((dampedSinDeriv1D a_m n (x m - x₀ m)) • pm) x :=
      ((hasDerivAt_dampedSin1D ha_m n (x m - x₀ m)).hasFDerivAt.comp x
        (((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt).sub_const (x₀ m))).congr_fderiv
        (by ext v; simp [pm, mul_comm])
    have hl_oo : x l - x₀ l ∈ Ioo 0 a_l :=
      ⟨by linarith [lt_of_le_of_ne hbox.2.2.1 (Ne.symm hl1)],
       by linarith [lt_of_le_of_ne hbox.2.2.2 hl2]⟩
    have hdl : HasFDerivAt (fun y : Euclid3 ↦ boxSin1D a_l 1 (y l - x₀ l))
        ((boxSinDeriv1D a_l 1 (x l - x₀ l)) • pl) x :=
      ((hasDerivAt_boxSin1D_one_of_mem_Ioo a_l hl_oo).hasFDerivAt.comp x
        (((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt).sub_const (x₀ l))).congr_fderiv
        (by ext v; simp [pl, mul_comm])
    have hfd := ((hdj.mul hdm).mul hdl).congr_fderiv
      (by ext v; dsimp only [boxWaveGradJ, boxWaveGradM, boxWaveGradL, boxTriProd])
    have hbox_eq : boxWave3D x₀ j m l a_j a_m a_l n =
        (fun y : Euclid3 ↦ dampedSin1D a_j n (y j - x₀ j)) *
          (fun y : Euclid3 ↦ dampedSin1D a_m n (y m - x₀ m)) *
          (fun y : Euclid3 ↦ boxSin1D a_l 1 (y l - x₀ l)) := rfl
    intro i; let ei : Euclid3 := WithLp.toLp 2 (Pi.single i 1)
    have hgrad_inner : _root_.gradient (boxWave3D x₀ j m l a_j a_m a_l n) x i =
        fderiv ℝ (boxWave3D x₀ j m l a_j a_m a_l n) x ei := by
      have hdual : ⟪_root_.gradient (boxWave3D x₀ j m l a_j a_m a_l n) x, ei⟫_ℝ =
          fderiv ℝ (boxWave3D x₀ j m l a_j a_m a_l n) x ei := by
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
        exact DFunLike.congr_fun ((InnerProductSpace.toDual ℝ Euclid3).apply_symm_apply _) ei
      rw [← hdual, PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [ei]
      · intro b _ hbi; simp [ei, Pi.single_eq_of_ne hbi]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    have hp_eval : ∀ k : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) k).toContinuousLinearMap ei =
        if i = k then 1 else 0 := fun k ↦ by simp [ei, eq_comm]
    rw [hgrad_inner, hbox_eq, hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, pj, pm, pl, hp_eval]
    rcases fin3_eq_or_eq_or_eq hjm hlj hlm i with rfl | rfl | rfl
    · simp [hjm, hlj.symm, boxWaveGradJ, boxTriProd]; ring
    · simp [hjm.symm, hlm.symm, boxWaveGradM, boxTriProd]; ring
    · simp [hlj, hlm, boxWaveGradL, boxTriProd]
  · have hev : boxWave3D x₀ j m l a_j a_m a_l n =ᶠ[nhds x] 0 := by
      filter_upwards [(isCompact_coordBox3D hjm hlj hlm).isClosed.isOpen_compl.mem_nhds hbox] with
        y hy
      exact boxWave3D_eq_zero_of_not_mem x₀ j m l a_j a_m a_l n hy
    have hg0 : _root_.gradient (boxWave3D x₀ j m l a_j a_m a_l n) x = 0 := by
      change (InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ _ x) = 0; rw [hev.fderiv_eq]; simp
    intro i; rw [hg0, PiLp.zero_apply]
    split_ifs
    · exact (boxTriProd_eq_zero_of_not_mem x₀ (fun _ ht ↦ cutIcc_of_not_mem a_j _ ht)
        (fun _ ht ↦ cutIcc_of_not_mem a_m _ ht) (fun _ ht ↦ cutIcc_of_not_mem a_l _ ht) hbox).symm
    · exact (boxTriProd_eq_zero_of_not_mem x₀ (fun _ ht ↦ cutIcc_of_not_mem a_j _ ht)
        (fun _ ht ↦ cutIcc_of_not_mem a_m _ ht) (fun _ ht ↦ cutIcc_of_not_mem a_l _ ht) hbox).symm
    · exact (boxTriProd_eq_zero_of_not_mem x₀ (fun _ ht ↦ cutIcc_of_not_mem a_j _ ht)
        (fun _ ht ↦ cutIcc_of_not_mem a_m _ ht) (fun _ ht ↦ cutIcc_of_not_mem a_l _ ht) hbox).symm

theorem integrable_boxProd (x₀ : Euclid3) {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    (a_j a_m a_l : ℝ) {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃) :
    Integrable (boxTriProd x₀ j m l (cutIcc a_j g₁) (cutIcc a_m g₂) (cutIcc a_l g₃)) volume :=
  integrable_euclid3_separable hjm hlj.symm hlm.symm
    (integrable_cutIcc_sub (x₀ j) hg₁) (integrable_cutIcc_sub (x₀ m) hg₂)
    (integrable_cutIcc_sub (x₀ l) hg₃)

theorem integral_boxProd_sq (x₀ : Euclid3) {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {a_j a_m a_l : ℝ} (ha_j : 0 < a_j) (ha_m : 0 < a_m) (ha_l : 0 < a_l)
    (g₁ g₂ g₃ : ℝ → ℝ) :
    ∫ x : Euclid3,
        boxTriProd x₀ j m l (cutIcc a_j g₁) (cutIcc a_m g₂) (cutIcc a_l g₃) x ^ 2 =
      (∫ t in (0 : ℝ)..a_j, g₁ t ^ 2) * (∫ t in (0 : ℝ)..a_m, g₂ t ^ 2) *
        (∫ t in (0 : ℝ)..a_l, g₃ t ^ 2) := by
  have hsq : ∀ (a : ℝ) (g : ℝ → ℝ) (t : ℝ), cutIcc a g t ^ 2 = cutIcc a (fun u ↦ g u ^ 2) t :=
    fun a g t ↦ by simp only [cutIcc_apply]; split_ifs <;> simp
  have hcongr : (fun x : Euclid3 ↦
      boxTriProd x₀ j m l (cutIcc a_j g₁) (cutIcc a_m g₂) (cutIcc a_l g₃) x ^ 2) =
      boxTriProd x₀ j m l (cutIcc a_j (fun u ↦ g₁ u ^ 2)) (cutIcc a_m (fun u ↦ g₂ u ^ 2))
        (cutIcc a_l (fun u ↦ g₃ u ^ 2)) := by
    ext x; dsimp only [boxTriProd]; rw [mul_pow, mul_pow, hsq, hsq, hsq]
  rw [hcongr]
  change (∫ x : Euclid3,
      cutIcc a_j (fun u ↦ g₁ u ^ 2) (x j - x₀ j) *
      cutIcc a_m (fun u ↦ g₂ u ^ 2) (x m - x₀ m) *
      cutIcc a_l (fun u ↦ g₃ u ^ 2) (x l - x₀ l)) = _
  rw [integral_euclid3_separable hjm hlj.symm hlm.symm
      (fun t ↦ cutIcc a_j (fun u ↦ g₁ u ^ 2) (t - x₀ j))
      (fun t ↦ cutIcc a_m (fun u ↦ g₂ u ^ 2) (t - x₀ m))
      (fun t ↦ cutIcc a_l (fun u ↦ g₃ u ^ 2) (t - x₀ l)),
    integral_shift_cutIcc ha_j (x₀ j) (fun t ↦ g₁ t ^ 2),
    integral_shift_cutIcc ha_m (x₀ m) (fun t ↦ g₂ t ^ 2),
    integral_shift_cutIcc ha_l (x₀ l) (fun t ↦ g₃ t ^ 2)]

/-- Normalized 3D tensor-product damped sine wave packet in `H₀¹(Ω)`. -/
def boxWaveH01 (Ω : Opens Euclid3) (x₀ : Euclid3) {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m) {a_j a_m a_l : ℝ}
    (ha_j : 0 < a_j) (ha_m : 0 < a_m) (ha_l : 0 < a_l)
    (hBoxΩ : coordBox3D x₀ j m l a_j a_m a_l ⊆ (Ω : Set Euclid3))
    (h : ℝ) (n : ℕ) : H01 Ω :=
  (((n + 1 : ℝ) * Real.sqrt h)⁻¹) •
    ofLipschitzCompactSupport Ω (boxWave3D x₀ j m l a_j a_m a_l n)
      (lipschitzWith_boxWave3D x₀ j m l ha_j ha_m ha_l n).choose_spec
      (isCompact_coordBox3D hjm hlj hlm) hBoxΩ
      (fun _ hx ↦ boxWave3D_eq_zero_of_not_mem x₀ j m l a_j a_m a_l n hx)

theorem gradient_boxWaveH01_ae (Ω : Opens Euclid3) (x₀ : Euclid3) {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m) {a_j a_m a_l : ℝ}
    (ha_j : 0 < a_j) (ha_m : 0 < a_m) (ha_l : 0 < a_l)
    (hBoxΩ : coordBox3D x₀ j m l a_j a_m a_l ⊆ (Ω : Set Euclid3))
    (h : ℝ) (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), ∀ i : Fin 3,
      TauCeti.W1p.gradient
          (boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m ha_l hBoxΩ h n).toW1p x i =
        (((n + 1 : ℝ) * Real.sqrt h)⁻¹) *
          (if i = j then boxWaveGradJ x₀ j m l a_j a_m a_l n x
           else if i = m then boxWaveGradM x₀ j m l a_j a_m a_l n x
           else boxWaveGradL x₀ j m l a_j a_m a_l n x) := by
  let w₀ := ofLipschitzCompactSupport Ω (boxWave3D x₀ j m l a_j a_m a_l n)
    (lipschitzWith_boxWave3D x₀ j m l ha_j ha_m ha_l n).choose_spec
    (isCompact_coordBox3D hjm hlj hlm) hBoxΩ
    (fun _ hx ↦ boxWave3D_eq_zero_of_not_mem x₀ j m l a_j a_m a_l n hx)
  let c : ℝ := ((n + 1 : ℝ) * Real.sqrt h)⁻¹
  have hw_eq : (boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m ha_l hBoxΩ h n).toW1p = c • w₀.toW1p :=
    H01.toW1p_smul c w₀
  have hgrad_smul : TauCeti.W1p.gradient (c • w₀.toW1p) = c • TauCeti.W1p.gradient w₀.toW1p := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  have hae2 := gradient_ofLipschitzCompactSupport_ae Ω (boxWave3D x₀ j m l a_j a_m a_l n)
    (lipschitzWith_boxWave3D x₀ j m l ha_j ha_m ha_l n).choose_spec
    (isCompact_coordBox3D hjm hlj hlm) hBoxΩ
    (fun _ hx ↦ boxWave3D_eq_zero_of_not_mem x₀ j m l a_j a_m a_l n hx)
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient w₀.toW1p), hae2,
    ae_restrict_of_ae (gradient_boxWave3D_ae x₀ hjm hlj hlm ha_j ha_m a_l n)] with x hx1 hx2 hx3 i
  rw [hw_eq, hgrad_smul, hx1, Pi.smul_apply, hx2, PiLp.smul_apply, smul_eq_mul, hx3 i]

theorem fin3_sum_eq {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f j + f m + f l := by
  fin_cases j <;> fin_cases m <;> fin_cases l <;> simp_all [Fin.sum_univ_three] <;> ring

theorem setIntegral_eq_integral_of_supp_subset {S B : Set Euclid3} (hBS : B ⊆ S)
    {F : Euclid3 → ℝ} (hF : ∀ x ∉ B, F x = 0) : ∫ x in S, F x = ∫ x : Euclid3, F x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hF x fun hxB ↦ hx (hBS hxB)

theorem boxWaveGrad_eq_zero_of_not_mem (x₀ : Euclid3) {j m l : Fin 3}
    {a_j a_m a_l : ℝ} (n : ℕ) {x : Euclid3} (hx : x ∉ coordBox3D x₀ j m l a_j a_m a_l)
    (i : Fin 3) :
    (if i = j then boxWaveGradJ x₀ j m l a_j a_m a_l n x
     else if i = m then boxWaveGradM x₀ j m l a_j a_m a_l n x
     else boxWaveGradL x₀ j m l a_j a_m a_l n x) = 0 := by
  split_ifs
  · exact boxTriProd_eq_zero_of_not_mem x₀ (fun _ ht ↦ cutIcc_of_not_mem a_j _ ht)
      (fun _ ht ↦ cutIcc_of_not_mem a_m _ ht) (fun _ ht ↦ cutIcc_of_not_mem a_l _ ht) hx
  · exact boxTriProd_eq_zero_of_not_mem x₀ (fun _ ht ↦ cutIcc_of_not_mem a_j _ ht)
      (fun _ ht ↦ cutIcc_of_not_mem a_m _ ht) (fun _ ht ↦ cutIcc_of_not_mem a_l _ ht) hx
  · exact boxTriProd_eq_zero_of_not_mem x₀ (fun _ ht ↦ cutIcc_of_not_mem a_j _ ht)
      (fun _ ht ↦ cutIcc_of_not_mem a_m _ ht) (fun _ ht ↦ cutIcc_of_not_mem a_l _ ht) hx

theorem dirichletInner_boxWaveH01_eq (Ω : Opens Euclid3) (x₀ : Euclid3)
    {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {a_j a_m a_l : ℝ} (ha_j : 0 < a_j) (ha_m : 0 < a_m) (ha_l : 0 < a_l)
    (hBoxΩ : coordBox3D x₀ j m l a_j a_m a_l ⊆ (Ω : Set Euclid3))
    {h : ℝ} (hh : 0 < h) (ha_l_eq : a_l = h) {n : ℕ} (hn : 1 ≤ n) :
    dirichletInner Ω (boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m ha_l hBoxΩ h n)
        (boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m ha_l hBoxΩ h n) =
      (a_m / 8) * (∫ t in (0 : ℝ)..a_j, (dampedSinDeriv1D a_j n t / (n + 1 : ℝ)) ^ 2) +
      (a_j / 8) * (∫ t in (0 : ℝ)..a_m, (dampedSinDeriv1D a_m n t / (n + 1 : ℝ)) ^ 2) +
      (n + 1 : ℝ)⁻¹ ^ 2 * (Real.pi ^ 2 * a_j * a_m / (32 * h ^ 2)) := by
  let u := boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m ha_l hBoxΩ h n
  let c : ℝ := ((n + 1 : ℝ) * Real.sqrt h)⁻¹
  have hcongr :
      (fun x : Euclid3 ↦ ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient u.toW1p x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set Euclid3)]
      (fun x : Euclid3 ↦
        (c * boxWaveGradJ x₀ j m l a_j a_m a_l n x) ^ 2 +
        (c * boxWaveGradM x₀ j m l a_j a_m a_l n x) ^ 2 +
        (c * boxWaveGradL x₀ j m l a_j a_m a_l n x) ^ 2) := by
    filter_upwards [gradient_boxWaveH01_ae Ω x₀ hjm hlj hlm ha_j ha_m ha_l hBoxΩ h n] with x hx
    rw [PiLp.inner_apply, fin3_sum_eq hjm hlj hlm]
    simp only [RCLike.inner_apply, conj_trivial, sq]
    rw [hx j, hx m, hx l, ite_eq_left rfl, ite_eq_right hjm.symm, ite_eq_left rfl,
      ite_eq_right hlj, ite_eq_right hlm]
  rw [dirichletInner_def, laplacianOp_apply, integral_congr_ae hcongr]
  have hsq_cut : ∀ (a : ℝ) (g : ℝ → ℝ) (t : ℝ), cutIcc a g t ^ 2 = cutIcc a (fun u ↦ g u ^ 2) t :=
    fun a g t ↦ by simp only [cutIcc_apply]; split_ifs <;> simp
  have hint_sq : ∀ {g₁ g₂ g₃ : ℝ → ℝ}, Continuous g₁ → Continuous g₂ → Continuous g₃ →
      Integrable (fun x : Euclid3 ↦
        (c * boxTriProd x₀ j m l (cutIcc a_j g₁) (cutIcc a_m g₂) (cutIcc a_l g₃) x) ^ 2)
        volume := fun hg₁ hg₂ hg₃ ↦ by
    refine ((integrable_boxProd x₀ hjm hlj hlm a_j a_m a_l
      (hg₁.pow 2) (hg₂.pow 2) (hg₃.pow 2)).const_mul (c ^ 2)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [boxTriProd]; simp only [mul_pow, hsq_cut]; rfl
  have hintJ : Integrable (fun x ↦ (c * boxWaveGradJ x₀ j m l a_j a_m a_l n x) ^ 2) volume :=
    hint_sq (by fun_prop) (by fun_prop) (by fun_prop)
  have hintM : Integrable (fun x ↦ (c * boxWaveGradM x₀ j m l a_j a_m a_l n x) ^ 2) volume :=
    hint_sq (by fun_prop) (by fun_prop) (by fun_prop)
  have hintL : Integrable (fun x ↦ (c * boxWaveGradL x₀ j m l a_j a_m a_l n x) ^ 2) volume :=
    hint_sq (by fun_prop) (by fun_prop) (by fun_prop)
  have hsupp : ∀ (G : Euclid3 → ℝ), (∀ x ∉ coordBox3D x₀ j m l a_j a_m a_l, G x = 0) →
      ∀ x ∉ coordBox3D x₀ j m l a_j a_m a_l, (c * G x) ^ 2 = 0 := fun G hG x hx ↦ by
    rw [hG x hx, mul_zero, zero_pow two_ne_zero]
  rw [integral_add (f := fun x ↦ (c * boxWaveGradJ x₀ j m l a_j a_m a_l n x) ^ 2 +
      (c * boxWaveGradM x₀ j m l a_j a_m a_l n x) ^ 2)
      (hintJ.restrict.add hintM.restrict) hintL.restrict,
    integral_add (f := fun x ↦ (c * boxWaveGradJ x₀ j m l a_j a_m a_l n x) ^ 2)
      hintJ.restrict hintM.restrict,
    setIntegral_eq_integral_of_supp_subset hBoxΩ
      (hsupp _ fun x hx ↦ by simpa using boxWaveGrad_eq_zero_of_not_mem x₀ n hx j),
    setIntegral_eq_integral_of_supp_subset hBoxΩ
      (hsupp _ fun x hx ↦ by
        have := boxWaveGrad_eq_zero_of_not_mem x₀ n hx m
        rwa [ite_eq_right hjm.symm, ite_eq_left rfl] at this),
    setIntegral_eq_integral_of_supp_subset hBoxΩ
      (hsupp _ fun x hx ↦ by
        have := boxWaveGrad_eq_zero_of_not_mem x₀ n hx l
        rwa [ite_eq_right hlj, ite_eq_right hlm] at this)]
  have hcut_int : ∀ {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ),
      ∫ t in (0 : ℝ)..a, g t ^ 2 = ∫ t in (0 : ℝ)..a, cutIcc a g t ^ 2 := fun ha g ↦
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le ha.le] at ht; rw [cutIcc_of_mem ht]
  have hd_sq : ∀ {a : ℝ}, ∫ t in (0 : ℝ)..a, (dampedSinDeriv1D a n t) ^ 2 =
      (n + 1 : ℝ) ^ 2 *
        ∫ t in (0 : ℝ)..a, (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2 := fun {a} ↦ by
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    simp_rw [show ∀ t : ℝ, (dampedSinDeriv1D a n t) ^ 2 =
      (n + 1 : ℝ) ^ 2 * (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2 by intro t; field_simp [hn1],
      intervalIntegral.integral_const_mul]
  have hboxSin_sq : ∀ {a : ℝ}, 0 < a →
      ∫ t in (0 : ℝ)..a, boxSin1D a 1 t ^ 2 = a / 2 := fun {a} ha ↦ by
    simp_rw [boxSin1D_apply]; rw [← hcut_int ha]; exact integral_sin_sq_mul_eq ha le_rfl
  have hboxSinD_sq : ∀ {a : ℝ}, 0 < a →
      ∫ t in (0 : ℝ)..a, boxSinDeriv1D a 1 t ^ 2 = Real.pi ^ 2 / (2 * a) := fun {a} ha ↦ by
    simp_rw [boxSinDeriv1D_apply]; rw [← hcut_int ha]
    have heq : ∀ t : ℝ, (((1 : ℕ) : ℝ) * Real.pi / a *
        Real.cos (((1 : ℕ) : ℝ) * Real.pi * t / a)) ^ 2 =
        (Real.pi / a) ^ 2 * Real.cos ((1 : ℕ) * Real.pi * t / a) ^ 2 := fun t ↦ by push_cast; ring
    simp_rw [heq]; rw [intervalIntegral.integral_const_mul, integral_cos_sq_mul_eq ha le_rfl]
    field_simp [ha.ne']
  have hc_sq : c ^ 2 = (n + 1 : ℝ)⁻¹ ^ 2 * h⁻¹ := by
    simp only [c, mul_inv, mul_pow, inv_pow, Real.sq_sqrt hh.le]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hJ_val : ∫ x : Euclid3, (c * boxWaveGradJ x₀ j m l a_j a_m a_l n x) ^ 2 =
      (a_m / 8) * ∫ t in (0 : ℝ)..a_j, (dampedSinDeriv1D a_j n t / (n + 1 : ℝ)) ^ 2 := by
    simp_rw [mul_pow, boxWaveGradJ]
    rw [integral_const_mul]
    have hprod := integral_boxProd_sq x₀ hjm hlj hlm ha_j ha_m ha_l
      (fun t ↦ (Real.pi / a_j) * Real.cos (Real.pi * t / a_j) *
        Real.sin ((n + 1 : ℝ) * Real.pi * t / a_j) +
        ((n + 1 : ℝ) * Real.pi / a_j) * Real.sin (Real.pi * t / a_j) *
        Real.cos ((n + 1 : ℝ) * Real.pi * t / a_j))
      (fun t ↦ Real.sin (Real.pi * t / a_m) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a_m))
      (fun t ↦ Real.sin ((1 : ℕ) * Real.pi * t / a_l))
    change c ^ 2 * ∫ x : Euclid3,
      boxTriProd x₀ j m l (cutIcc a_j _) (cutIcc a_m _) (cutIcc a_l _) x ^ 2 = _
    rw [hprod, hcut_int ha_j, hcut_int ha_m, hcut_int ha_l]
    change c ^ 2 * ((∫ t in (0 : ℝ)..a_j, dampedSinDeriv1D a_j n t ^ 2) *
      (∫ t in (0 : ℝ)..a_m, dampedSin1D a_m n t ^ 2) *
      (∫ t in (0 : ℝ)..a_l, boxSin1D a_l 1 t ^ 2)) = _
    rw [hd_sq, integral_dampedSin1D_sq ha_m hn, hboxSin_sq ha_l, hc_sq, ha_l_eq]
    generalize (∫ t in (0 : ℝ)..a_j, (dampedSinDeriv1D a_j n t / (n + 1 : ℝ)) ^ 2) = I
    field_simp [hn1, hh.ne']; ring
  have hM_val : ∫ x : Euclid3, (c * boxWaveGradM x₀ j m l a_j a_m a_l n x) ^ 2 =
      (a_j / 8) * ∫ t in (0 : ℝ)..a_m, (dampedSinDeriv1D a_m n t / (n + 1 : ℝ)) ^ 2 := by
    simp_rw [mul_pow, boxWaveGradM]
    rw [integral_const_mul]
    have hprod := integral_boxProd_sq x₀ hjm hlj hlm ha_j ha_m ha_l
      (fun t ↦ Real.sin (Real.pi * t / a_j) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a_j))
      (fun t ↦ (Real.pi / a_m) * Real.cos (Real.pi * t / a_m) *
        Real.sin ((n + 1 : ℝ) * Real.pi * t / a_m) +
        ((n + 1 : ℝ) * Real.pi / a_m) * Real.sin (Real.pi * t / a_m) *
        Real.cos ((n + 1 : ℝ) * Real.pi * t / a_m))
      (fun t ↦ Real.sin ((1 : ℕ) * Real.pi * t / a_l))
    change c ^ 2 * ∫ x : Euclid3,
      boxTriProd x₀ j m l (cutIcc a_j _) (cutIcc a_m _) (cutIcc a_l _) x ^ 2 = _
    rw [hprod, hcut_int ha_j, hcut_int ha_m, hcut_int ha_l]
    change c ^ 2 * ((∫ t in (0 : ℝ)..a_j, dampedSin1D a_j n t ^ 2) *
      (∫ t in (0 : ℝ)..a_m, dampedSinDeriv1D a_m n t ^ 2) *
      (∫ t in (0 : ℝ)..a_l, boxSin1D a_l 1 t ^ 2)) = _
    rw [integral_dampedSin1D_sq ha_j hn, hd_sq, hboxSin_sq ha_l, hc_sq, ha_l_eq]
    generalize (∫ t in (0 : ℝ)..a_m, (dampedSinDeriv1D a_m n t / (n + 1 : ℝ)) ^ 2) = I
    field_simp [hn1, hh.ne']; ring
  have hL_val : ∫ x : Euclid3, (c * boxWaveGradL x₀ j m l a_j a_m a_l n x) ^ 2 =
      (n + 1 : ℝ)⁻¹ ^ 2 * (Real.pi ^ 2 * a_j * a_m / (32 * h ^ 2)) := by
    simp_rw [mul_pow, boxWaveGradL, boxTriProd_apply, dampedSin1D_apply, boxSinDeriv1D_apply]
    rw [integral_const_mul]
    change c ^ 2 * ∫ x : Euclid3,
      boxTriProd x₀ j m l (cutIcc a_j _) (cutIcc a_m _) (cutIcc a_l _) x ^ 2 = _
    rw [integral_boxProd_sq x₀ hjm hlj hlm ha_j ha_m ha_l,
      hcut_int ha_j, hcut_int ha_m, hcut_int ha_l]
    change c ^ 2 * ((∫ t in (0 : ℝ)..a_j, dampedSin1D a_j n t ^ 2) *
      (∫ t in (0 : ℝ)..a_m, dampedSin1D a_m n t ^ 2) *
      (∫ t in (0 : ℝ)..a_l, boxSinDeriv1D a_l 1 t ^ 2)) = _
    rw [integral_dampedSin1D_sq ha_j hn, integral_dampedSin1D_sq ha_m hn,
      hboxSinD_sq ha_l, hc_sq, ha_l_eq]
    field_simp [hh.ne']; ring
  rw [hJ_val, hM_val, hL_val]

theorem dirichletNorm_boxWaveH01_lower (Ω : Opens Euclid3) (x₀ : Euclid3)
    {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {k : Fin 3 → ℝ} {r h : ℝ} (hkr_j : k j < r) (hkr_m : r < k m) (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l (h * Real.sqrt (r - k j))
      (h * Real.sqrt (k m - r)) h ⊆ (Ω : Set Euclid3))
    {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (Real.pi ^ 2 / 128 *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r))) ≤
      dirichletNorm Ω (boxWaveH01 Ω x₀ hjm hlj hlm
        (mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkr_j)))
        (mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkr_m)))
        hh hBoxΩ h n) := by
  let a_j := h * Real.sqrt (r - k j); let a_m := h * Real.sqrt (k m - r)
  have ha_j : 0 < a_j := mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkr_j))
  have ha_m : 0 < a_m := mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkr_m))
  let u := boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n
  have h1 := integral_dampedSinDeriv1D_div_sq_lower ha_j hn
  have h2 := integral_dampedSinDeriv1D_div_sq_lower ha_m hn
  have h3 : 0 ≤ (n + 1 : ℝ)⁻¹ ^ 2 * (Real.pi ^ 2 * a_j * a_m / (32 * h ^ 2)) := by positivity
  have halg : Real.pi ^ 2 / 128 *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r)) =
      (a_m / 8) * (Real.pi ^ 2 / (16 * a_j)) + (a_j / 8) * (Real.pi ^ 2 / (16 * a_m)) := by
    simp only [a_j, a_m]; field_simp [hh.ne', ha_j.ne', ha_m.ne']; ring
  have hsq : Real.sqrt (Real.pi ^ 2 / 128 *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r))) ^ 2 ≤ dirichletNorm Ω u ^ 2 := by
    rw [Real.sq_sqrt (by positivity), dirichletNorm_sq,
      dirichletInner_boxWaveH01_eq Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ hh rfl (by omega)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a_m / 8),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a_j / 8)]
  nlinarith [dirichletNorm_nonneg Ω u,
    Real.sqrt_nonneg (Real.pi ^ 2 / 128 *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r)))]

theorem dirichletNorm_boxWaveH01_upper (Ω : Opens Euclid3) (x₀ : Euclid3)
    {j m l : Fin 3} (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {k : Fin 3 → ℝ} {r h : ℝ} (hkr_j : k j < r) (hkr_m : r < k m) (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l (h * Real.sqrt (r - k j))
      (h * Real.sqrt (k m - r)) h ⊆ (Ω : Set Euclid3))
    {n : ℕ} (hn : 1 ≤ n) :
    dirichletNorm Ω (boxWaveH01 Ω x₀ hjm hlj hlm
        (mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkr_j)))
        (mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkr_m)))
        hh hBoxΩ h n) ≤
      Real.sqrt ((Real.pi ^ 2 / 2) *
        (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
         Real.sqrt (r - k j) / Real.sqrt (k m - r)) +
        Real.pi ^ 2 * Real.sqrt (r - k j) * Real.sqrt (k m - r) / 32) := by
  let a_j := h * Real.sqrt (r - k j); let a_m := h * Real.sqrt (k m - r)
  have ha_j : 0 < a_j := mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkr_j))
  have ha_m : 0 < a_m := mul_pos hh (Real.sqrt_pos.mpr (sub_pos.mpr hkr_m))
  let u := boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n
  have h1 := integral_dampedSinDeriv1D_div_sq_upper ha_j n
  have h2 := integral_dampedSinDeriv1D_div_sq_upper ha_m n
  have hn1_le : (n + 1 : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ n + 1)]
  have h3 : (n + 1 : ℝ)⁻¹ ^ 2 * (Real.pi ^ 2 * a_j * a_m / (32 * h ^ 2)) ≤
      Real.pi ^ 2 * Real.sqrt (r - k j) * Real.sqrt (k m - r) / 32 := by
    rw [show Real.pi ^ 2 * a_j * a_m / (32 * h ^ 2) =
      Real.pi ^ 2 * Real.sqrt (r - k j) * Real.sqrt (k m - r) / 32 by
        simp only [a_j, a_m]; field_simp [hh.ne']]
    exact mul_le_of_le_one_left (by positivity) hn1_le
  have halg : (Real.pi ^ 2 / 2) *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r)) =
      (a_m / 8) * (4 * Real.pi ^ 2 / a_j) + (a_j / 8) * (4 * Real.pi ^ 2 / a_m) := by
    simp only [a_j, a_m]; field_simp [hh.ne', ha_j.ne', ha_m.ne']; ring
  have hsq : dirichletNorm Ω u ^ 2 ≤ Real.sqrt ((Real.pi ^ 2 / 2) *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r)) +
      Real.pi ^ 2 * Real.sqrt (r - k j) * Real.sqrt (k m - r) / 32) ^ 2 := by
    rw [dirichletNorm_sq,
      dirichletInner_boxWaveH01_eq Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ hh rfl hn,
      Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a_m / 8),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a_j / 8)]
  nlinarith [dirichletNorm_nonneg Ω u,
    Real.sqrt_nonneg ((Real.pi ^ 2 / 2) *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r)) +
      Real.pi ^ 2 * Real.sqrt (r - k j) * Real.sqrt (k m - r) / 32)]

end Papers.arxiv_2306_10604

end
