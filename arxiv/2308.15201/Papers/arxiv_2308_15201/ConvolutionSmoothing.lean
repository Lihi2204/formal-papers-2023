module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15201.CalculusChainRules
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convolution Smoothing on the 3D Nonnegative Orthant

Explicit $C_0^1(\mathbb{R}_+^3)$ convolution smoothing `smoothChi h` of a boundary-vanishing
continuous function $h \in C_0(\mathbb{R}_+^2)$ using the cubic Hermite cutoff
`cutPhi t = 3 * t ^ 2 - 2 * t ^ 3` and the averaged convolution `smoothHat h`, formalizing the
convolution smoothing lemma and its boundary derivative limits in Section 3 of Stachó
(`arXiv:2308.15201`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Cubic cutoff polynomial: `cutPhi`, `cutPhi_zero`, `cutPhi_one`, `hasDerivAt_cutPhi`,
  `deriv_cutPhi`, `cutPhi_mem_Icc`, `abs_cutPhi_le_one`, `abs_deriv_cutPhi_le`.
- Averaged smoothing and partial derivatives of $t_2 \widehat{h}$: `smoothHat`, `smoothHat_t2_zero`,
  `smoothHat_eq_avg`, `continuousOn_smoothHat`, `smoothHatProdDeriv`,
  `continuousOn_smoothHatProdDeriv`.
- Convolution smoothing $\chi$ and its explicit partial derivatives: `smoothChi`,
  `smoothChi_eq_zero_of_mem_frontier`, `continuousOn_smoothChi`, `smoothChiDeriv`,
  `continuousOn_smoothChiDeriv`, `isC1On_smoothChi`, `extPartialDeriv_smoothChi`,
  `tendsto_extPartialDeriv_smoothChi_at_t2_zero`, `convolution_smoothing_isC0OneOn`,
  `convolution_smoothing_isC1On_punctured`, `exists_isC0OneOn_convolution`,
  `exists_isC1On_convolution_punctured`.

## Source correspondence & errata

Corresponds to Section 3 of `main.tex` (lines 1027–1160).
Minor typographical slips in the source lemma statement (writing `D_3 \chi(t_2, t_2, 0)` for
`D_3 \chi(t_1, t_2, 0)` and omitting `\chi` on two terms) and in the proof (`\Phi` for `\phi`,
`\partial t_1` for `\partial t_m`) are formalized with the intended `vec3 t₀ t₁ 0` argument.
On `nonnegOrthantPunctured 3`, which is closed in $\mathbb{R}^3 \setminus \{0\}$ rather than in
$\mathbb{R}^3$, `IsC1On` and boundary vanishing on `nonnegOrthantPunctured 3 \ interior ...`
are provided alongside the full `IsC0OneOn (nonnegOrthant 3)` result.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. Cubic Cutoff Polynomial -/

section CutoffPolynomial

/-- The cubic Hermite cutoff polynomial $\phi(t) = 3 t^2 - 2 t^3$ on $[0, 1]$. -/
def cutPhi (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

theorem cutPhi_def (t : ℝ) : cutPhi t = 3 * t ^ 2 - 2 * t ^ 3 := rfl

@[simp] theorem cutPhi_zero : cutPhi 0 = 0 := by norm_num [cutPhi]
@[simp] theorem cutPhi_one : cutPhi 1 = 1 := by norm_num [cutPhi]

theorem hasDerivAt_cutPhi (t : ℝ) : HasDerivAt cutPhi (6 * t * (1 - t)) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  exact ((h2.const_mul 3).sub (h3.const_mul 2)).congr_deriv (by ring)

theorem deriv_cutPhi (t : ℝ) : deriv cutPhi t = 6 * t * (1 - t) :=
  (hasDerivAt_cutPhi t).deriv

@[simp] theorem deriv_cutPhi_zero : deriv cutPhi 0 = 0 := by rw [deriv_cutPhi]; ring
@[simp] theorem deriv_cutPhi_one : deriv cutPhi 1 = 0 := by rw [deriv_cutPhi]; ring

theorem continuous_cutPhi : Continuous cutPhi := by
  change Continuous (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3)
  fun_prop

theorem continuous_deriv_cutPhi : Continuous (deriv cutPhi) := by
  have heq : deriv cutPhi = fun t : ℝ ↦ 6 * t * (1 - t) := funext deriv_cutPhi
  rw [heq]
  fun_prop

theorem cutPhi_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : cutPhi t ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ t := ht.1
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hlo : 0 ≤ t ^ 2 * (3 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
  have hhi : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [cutPhi_def]
  constructor <;> linarith

theorem abs_cutPhi_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |cutPhi t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(cutPhi_mem_Icc ht).1], (cutPhi_mem_Icc ht).2⟩

theorem abs_deriv_cutPhi_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |deriv cutPhi t| ≤ 3 / 2 := by
  rw [deriv_cutPhi]
  have h0 : 0 ≤ 6 * t * (1 - t) := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  have hsq : 0 ≤ 6 * (t - 1 / 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  rw [abs_of_nonneg h0]
  linarith

theorem isC1OnReal_cutPhi : IsC1OnReal (Set.Icc (0 : ℝ) 1) cutPhi := by
  have hcont : ContDiff ℝ 1 cutPhi := by
    change ContDiff ℝ 1 (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3)
    exact (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul (contDiff_id.pow 3))
  exact IsC1OnReal.of_contDiff unitInterval_subset_closure_interior hcont

end CutoffPolynomial

/-! ### 2. Continuous Extension and Parameter-Dependent Integrals -/

section IntegralHelpers

private noncomputable def clampVec2 (s₁ s₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (max s₁ 0) (max s₂ 0)

private theorem clampVec2_mem_nonnegOrthant (s₁ s₂ : ℝ) :
    clampVec2 s₁ s₂ ∈ nonnegOrthant 2 := fun k ↦ by
  fin_cases k <;> simp [clampVec2]

private theorem clampVec2_eq_vec2 {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    clampVec2 s₁ s₂ = vec2 s₁ s₂ := by
  simp [clampVec2, max_eq_left hs₁, max_eq_left hs₂]

private theorem continuous_vec2_prod :
    Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • stdBasisVec 0 + p.2 • stdBasisVec 1 := by
    funext p; apply vec2_ext <;> simp [stdBasisVec_apply]
  rw [heq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private noncomputable def extFn2 (h : EuclideanSpace ℝ (Fin 2) → ℝ) (s₁ s₂ : ℝ) : ℝ :=
  h (clampVec2 s₁ s₂)

private theorem continuous_extFn2 {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h (nonnegOrthant 2)) :
    Continuous (fun p : ℝ × ℝ ↦ extFn2 h p.1 p.2) :=
  hh.comp_continuous
    (continuous_vec2_prod.comp
      ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const)))
    fun p ↦ clampVec2_mem_nonnegOrthant p.1 p.2

private theorem extFn2_eq {h : EuclideanSpace ℝ (Fin 2) → ℝ} {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) : extFn2 h s₁ s₂ = h (vec2 s₁ s₂) := by
  simp [extFn2, clampVec2_eq_vec2 hs₁ hs₂]

private theorem uIcc_zero_one_nonneg {u : ℝ} (hu : u ∈ Set.uIcc (0 : ℝ) 1) : 0 ≤ u := by
  rw [Set.uIcc_of_le zero_le_one] at hu
  exact hu.1

private theorem continuous_intervalIntegral_param {X : Type*} [MetricSpace X] [ProperSpace X]
    {a b : ℝ} {F : X → ℝ → ℝ} (hF : Continuous (fun p : X × ℝ ↦ F p.1 p.2)) :
    Continuous (fun x : X ↦ ∫ u in a..b, F x u) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let K : Set (X × ℝ) := Metric.closedBall x₀ 1 ×ˢ Set.uIcc a b
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  have huc : UniformContinuousOn (fun p : X × ℝ ↦ F p.1 p.2) K :=
    hK.uniformContinuousOn_of_continuous hF.continuousOn
  let ε' : ℝ := ε / (2 * (|b - a| + 1))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  refine ⟨min 1 δ, lt_min zero_lt_one hδ0, fun x hx ↦ ?_⟩
  have hx_ball : x ∈ Metric.closedBall x₀ 1 :=
    Metric.mem_closedBall.mpr ((lt_of_lt_of_le hx (min_le_left _ _)).le)
  have hx₀_ball : x₀ ∈ Metric.closedBall x₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hint_x : IntervalIntegrable (F x) MeasureTheory.volume a b :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hint_x₀ : IntervalIntegrable (F x₀) MeasureTheory.volume a b :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_x hint_x₀]
  have hbound : ‖∫ u in a..b, (F x u - F x₀ u)‖ ≤ ε' * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    have hu_uIcc : u ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hu
    have hdist : dist (x, u) (x₀, u) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hx (min_le_right _ _)
    simpa [Real.dist_eq] using
      (hδ (x, u) ⟨hx_ball, hu_uIcc⟩ (x₀, u) ⟨hx₀_ball, hu_uIcc⟩ hdist).le
  rw [Real.norm_eq_abs] at hbound
  have hle : ε' * |b - a| ≤ ε / 2 := by
    have heq : ε' * |b - a| = (ε / 2) * (|b - a| / (|b - a| + 1)) := by dsimp [ε']; field_simp
    rw [heq]
    calc (ε / 2) * (|b - a| / (|b - a| + 1)) ≤ (ε / 2) * 1 := by
          gcongr; exact (div_le_one (by positivity)).mpr (by linarith [abs_nonneg (b - a)])
      _ = ε / 2 := mul_one _
  linarith

private theorem continuous_double_intervalIntegral_param {X : Type*} [MetricSpace X] [ProperSpace X]
    {a b c d : ℝ} {G : X → ℝ → ℝ → ℝ}
    (hG : Continuous (fun p : (X × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2)) :
    Continuous (fun x : X ↦ ∫ u₁ in a..b, ∫ u₂ in c..d, G x u₁ u₂) :=
  continuous_intervalIntegral_param (X := X) (F := fun x u₁ ↦ ∫ u₂ in c..d, G x u₁ u₂)
    (continuous_intervalIntegral_param hG)

private theorem continuous_eucl3_proj (k : Fin 3) :
    Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦ t k) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k).continuous

private theorem rectIntegral_hasDerivAt_diag {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (a₀ b₀ z₀ : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ ∫ s₁ in a₀..(a₀ + z), ∫ s₂ in b₀..(b₀ + z), F (s₁, s₂))
      ((∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂)) +
        ∫ s₁ in a₀..(a₀ + z₀), F (s₁, b₀ + z₀)) z₀ := by
  let I : ℝ → ℝ := fun z ↦ ∫ s₁ in a₀..(a₀ + z), ∫ s₂ in b₀..(b₀ + z), F (s₁, s₂)
  let D : ℝ := (∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂)) +
    ∫ s₁ in a₀..(a₀ + z₀), F (s₁, b₀ + z₀)
  change HasDerivAt I D z₀
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let B₁ : Set ℝ := Set.Icc (min a₀ (a₀ + z₀) - 1) (max a₀ (a₀ + z₀) + 1)
  let B₂ : Set ℝ := Set.Icc (min b₀ (b₀ + z₀) - 1) (max b₀ (b₀ + z₀) + 1)
  let K : Set (ℝ × ℝ) := B₁ ×ˢ B₂
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(a₀, b₀), ⟨by linarith [min_le_left a₀ (a₀ + z₀)], by linarith [le_max_left a₀ (a₀ + z₀)]⟩,
      ⟨by linarith [min_le_left b₀ (b₀ + z₀)], by linarith [le_max_left b₀ (b₀ + z₀)]⟩⟩
  obtain ⟨pM, -, hpM⟩ := hK.exists_isMaxOn hK_ne hF.continuousOn.norm
  let M : ℝ := max ‖F pM‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ p ∈ K, ‖F p‖ ≤ M := fun p hp ↦ (hpM hp).trans (le_max_left _ _)
  have huc : UniformContinuousOn F K := hK.uniformContinuousOn_of_continuous hF.continuousOn
  let ε₁ : ℝ := ε / (4 * (|z₀| + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨δ₀, hδ₀, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
  let δ : ℝ := min 1 (min δ₀ (ε / (4 * M)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₀ (div_pos hε (by positivity)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with r hr
  have hr_abs : |r| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr
  have hr_lt_δ₀ : |r| < δ₀ := hr_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_M : |r| ≤ ε / (4 * M) :=
    (hr_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hg_cont : ∀ z : ℝ, Continuous (fun s₁ : ℝ ↦ ∫ s₂ in b₀..z, F (s₁, s₂)) :=
    fun z ↦ continuous_intervalIntegral_param (F := fun s₁ s₂ ↦ F (s₁, s₂)) hF
  have hg_int : ∀ z u v : ℝ,
      IntervalIntegrable (fun s₁ : ℝ ↦ ∫ s₂ in b₀..z, F (s₁, s₂)) MeasureTheory.volume u v :=
    fun z u v ↦ (hg_cont z).intervalIntegrable u v
  have hF_int₁ : ∀ s₁ u v : ℝ,
      IntervalIntegrable (fun s₂ : ℝ ↦ F (s₁, s₂)) MeasureTheory.volume u v :=
    fun s₁ u v ↦ (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
  have hsplit_I : I (z₀ + r) - I z₀ =
      (∫ s₁ in (a₀ + z₀)..(a₀ + z₀ + r), ∫ s₂ in b₀..(b₀ + z₀ + r), F (s₁, s₂)) +
        ∫ s₁ in a₀..(a₀ + z₀), ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, s₂) := by
    have h1 : I (z₀ + r) - ∫ s₁ in a₀..(a₀ + z₀), ∫ s₂ in b₀..(b₀ + z₀ + r), F (s₁, s₂) =
        ∫ s₁ in (a₀ + z₀)..(a₀ + z₀ + r), ∫ s₂ in b₀..(b₀ + z₀ + r), F (s₁, s₂) := by
      dsimp [I]
      rw [show a₀ + (z₀ + r) = a₀ + z₀ + r by ring, show b₀ + (z₀ + r) = b₀ + z₀ + r by ring]
      exact intervalIntegral.integral_interval_sub_left
        (hg_int (b₀ + z₀ + r) a₀ (a₀ + z₀ + r)) (hg_int (b₀ + z₀ + r) a₀ (a₀ + z₀))
    have h2 : (∫ s₁ in a₀..(a₀ + z₀), ∫ s₂ in b₀..(b₀ + z₀ + r), F (s₁, s₂)) - I z₀ =
        ∫ s₁ in a₀..(a₀ + z₀), ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, s₂) := by
      dsimp [I]
      rw [← intervalIntegral.integral_sub
        (hg_int (b₀ + z₀ + r) a₀ (a₀ + z₀)) (hg_int (b₀ + z₀) a₀ (a₀ + z₀))]
      refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
      exact intervalIntegral.integral_interval_sub_left
        (hF_int₁ s₁ b₀ (b₀ + z₀ + r)) (hF_int₁ s₁ b₀ (b₀ + z₀))
    linarith
  have hsplit_rD1 : r • ∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂) =
      ∫ s₁ in (a₀ + z₀)..(a₀ + z₀ + r), ∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂) := by
    rw [intervalIntegral.integral_const, show (a₀ + z₀ + r) - (a₀ + z₀) = r by ring]
  have hsplit_rD2 : r • ∫ s₁ in a₀..(a₀ + z₀), F (s₁, b₀ + z₀) =
      ∫ s₁ in a₀..(a₀ + z₀), ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, b₀ + z₀) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    rw [intervalIntegral.integral_const, show (b₀ + z₀ + r) - (b₀ + z₀) = r by ring, smul_eq_mul]
  have hdiff_eq : I (z₀ + r) - I z₀ - r • D =
      (∫ s₁ in (a₀ + z₀)..(a₀ + z₀ + r),
        ((∫ s₂ in b₀..(b₀ + z₀ + r), F (s₁, s₂)) - ∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂))) +
      ∫ s₁ in a₀..(a₀ + z₀),
        ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), (F (s₁, s₂) - F (s₁, b₀ + z₀)) := by
    have hD_split : r • D =
        (r • ∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂)) +
          (r • ∫ s₁ in a₀..(a₀ + z₀), F (s₁, b₀ + z₀)) := by
      dsimp [D]; simp only [mul_add]
    rw [hsplit_I, hD_split, hsplit_rD1, hsplit_rD2]
    have hsub1 := intervalIntegral.integral_sub
      (hg_int (b₀ + z₀ + r) (a₀ + z₀) (a₀ + z₀ + r))
      (intervalIntegrable_const (c := ∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂)))
    have hsub2 :
        (∫ s₁ in a₀..(a₀ + z₀), ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, s₂)) -
        (∫ s₁ in a₀..(a₀ + z₀), ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, b₀ + z₀)) =
        ∫ s₁ in a₀..(a₀ + z₀),
          ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), (F (s₁, s₂) - F (s₁, b₀ + z₀)) := by
      have hi1 : IntervalIntegrable (fun s₁ ↦ ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, s₂))
          MeasureTheory.volume a₀ (a₀ + z₀) :=
        (continuous_intervalIntegral_param (F := fun s₁ s₂ ↦ F (s₁, s₂)) hF).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s₁ ↦ ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, b₀ + z₀))
          MeasureTheory.volume a₀ (a₀ + z₀) :=
        (continuous_intervalIntegral_param (F := fun s₁ _ ↦ F (s₁, b₀ + z₀))
          (hF.comp (continuous_fst.prodMk continuous_const))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
      rw [← intervalIntegral.integral_sub
        (hF_int₁ s₁ (b₀ + z₀) (b₀ + z₀ + r)) intervalIntegrable_const]
    linarith
  have huIcc_B₁_base : ∀ s₁ ∈ Set.uIcc a₀ (a₀ + z₀), s₁ ∈ B₁ := fun s₁ hs₁ ↦
    ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have huIcc_B₂_base : ∀ s₂ ∈ Set.uIcc b₀ (b₀ + z₀), s₂ ∈ B₂ := fun s₂ hs₂ ↦
    ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  have hr_le1 : |r| ≤ 1 := (hr_abs.trans_le (min_le_left _ _)).le
  have huIcc_B₁_step : ∀ s₁ ∈ Set.uIcc (a₀ + z₀) (a₀ + z₀ + r),
      s₁ ∈ B₁ ∧ |s₁ - (a₀ + z₀)| ≤ |r| := fun s₁ hs₁ ↦ by
    have habs : |s₁ - (a₀ + z₀)| ≤ |r| := by
      rcases Set.mem_uIcc.mp hs₁ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
        rw [abs_le] <;> constructor <;> linarith [neg_abs_le r, le_abs_self r]
    refine ⟨⟨?_, ?_⟩, habs⟩
    · linarith [min_le_right a₀ (a₀ + z₀), neg_abs_le (s₁ - (a₀ + z₀))]
    · linarith [le_max_right a₀ (a₀ + z₀), le_abs_self (s₁ - (a₀ + z₀))]
  have huIcc_B₂_step : ∀ s₂ ∈ Set.uIcc (b₀ + z₀) (b₀ + z₀ + r),
      s₂ ∈ B₂ ∧ |s₂ - (b₀ + z₀)| ≤ |r| := fun s₂ hs₂ ↦ by
    have habs : |s₂ - (b₀ + z₀)| ≤ |r| := by
      rcases Set.mem_uIcc.mp hs₂ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
        rw [abs_le] <;> constructor <;> linarith [neg_abs_le r, le_abs_self r]
    refine ⟨⟨?_, ?_⟩, habs⟩
    · linarith [min_le_right b₀ (b₀ + z₀), neg_abs_le (s₂ - (b₀ + z₀))]
    · linarith [le_max_right b₀ (b₀ + z₀), le_abs_self (s₂ - (b₀ + z₀))]
  have hε₁_le : ε₁ * |z₀| ≤ ε / 4 := by
    have heq : ε₁ * |z₀| = (ε / 4) * (|z₀| / (|z₀| + 1)) := by dsimp [ε₁]; field_simp
    rw [heq]
    calc (ε / 4) * (|z₀| / (|z₀| + 1)) ≤ (ε / 4) * 1 := by
          gcongr; exact (div_le_one (by positivity)).mpr (by linarith [abs_nonneg z₀])
      _ = ε / 4 := mul_one _
  have hnormA :
      ‖∫ s₁ in (a₀ + z₀)..(a₀ + z₀ + r),
        ((∫ s₂ in b₀..(b₀ + z₀ + r), F (s₁, s₂)) - ∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂))‖ ≤
        (ε / 2) * |r| := by
    calc ‖∫ s₁ in (a₀ + z₀)..(a₀ + z₀ + r),
          ((∫ s₂ in b₀..(b₀ + z₀ + r), F (s₁, s₂)) - ∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂))‖
        ≤ (ε / 2) * |(a₀ + z₀ + r) - (a₀ + z₀)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s₁ hs₁ ↦ ?_
          obtain ⟨hs₁_B₁, hs₁_abs⟩ := huIcc_B₁_step s₁ (Set.uIoc_subset_uIcc hs₁)
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hF_int₁ s₁ b₀ (b₀ + z₀)) (hF_int₁ s₁ (b₀ + z₀) (b₀ + z₀ + r))
          have hsub := intervalIntegral.integral_sub
            (hF_int₁ s₁ b₀ (b₀ + z₀)) (hF_int₁ (a₀ + z₀) b₀ (b₀ + z₀))
          have hdecomp :
              (∫ s₂ in b₀..(b₀ + z₀ + r), F (s₁, s₂)) - ∫ s₂ in b₀..(b₀ + z₀), F (a₀ + z₀, s₂) =
              (∫ s₂ in b₀..(b₀ + z₀), (F (s₁, s₂) - F (a₀ + z₀, s₂))) +
                ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, s₂) := by linarith
          rw [hdecomp]
          have hpart1 : ‖∫ s₂ in b₀..(b₀ + z₀), (F (s₁, s₂) - F (a₀ + z₀, s₂))‖ ≤ ε₁ * |z₀| := by
            calc ‖∫ s₂ in b₀..(b₀ + z₀), (F (s₁, s₂) - F (a₀ + z₀, s₂))‖
                ≤ ε₁ * |(b₀ + z₀) - b₀| := by
                  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s₂ hs₂ ↦ ?_
                  have hs₂_B₂ := huIcc_B₂_base s₂ (Set.uIoc_subset_uIcc hs₂)
                  have hdist : dist (s₁, s₂) (a₀ + z₀, s₂) < δ₀ := by
                    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
                    exact hs₁_abs.trans_lt hr_lt_δ₀
                  simpa [Real.dist_eq] using (hδ_uc (s₁, s₂) ⟨hs₁_B₁, hs₂_B₂⟩
                    (a₀ + z₀, s₂) ⟨huIcc_B₁_base _ Set.right_mem_uIcc, hs₂_B₂⟩ hdist).le
              _ = ε₁ * |z₀| := by ring_nf
          have hpart2 : ‖∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, s₂)‖ ≤ M * |r| := by
            calc ‖∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), F (s₁, s₂)‖
                ≤ M * |(b₀ + z₀ + r) - (b₀ + z₀)| :=
                  intervalIntegral.norm_integral_le_of_norm_le_const fun s₂ hs₂ ↦
                    hM_bound (s₁, s₂)
                      ⟨hs₁_B₁, (huIcc_B₂_step s₂ (Set.uIoc_subset_uIcc hs₂)).1⟩
              _ = M * |r| := by ring_nf
          have hpart2_le : M * |r| ≤ ε / 4 := by
            calc M * |r| ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hr_le_M hM_pos.le
              _ = ε / 4 := by field_simp
          exact (norm_add_le _ _).trans (by linarith)
      _ = (ε / 2) * |r| := by ring_nf
  have hnormB :
      ‖∫ s₁ in a₀..(a₀ + z₀),
        ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), (F (s₁, s₂) - F (s₁, b₀ + z₀))‖ ≤ (ε / 2) * |r| := by
    calc ‖∫ s₁ in a₀..(a₀ + z₀),
          ∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), (F (s₁, s₂) - F (s₁, b₀ + z₀))‖
        ≤ (ε₁ * |r|) * |(a₀ + z₀) - a₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s₁ hs₁ ↦ ?_
          have hs₁_B₁ := huIcc_B₁_base s₁ (Set.uIoc_subset_uIcc hs₁)
          calc ‖∫ s₂ in (b₀ + z₀)..(b₀ + z₀ + r), (F (s₁, s₂) - F (s₁, b₀ + z₀))‖
              ≤ ε₁ * |(b₀ + z₀ + r) - (b₀ + z₀)| := by
                refine intervalIntegral.norm_integral_le_of_norm_le_const fun s₂ hs₂ ↦ ?_
                obtain ⟨hs₂_B₂, hs₂_abs⟩ := huIcc_B₂_step s₂ (Set.uIoc_subset_uIcc hs₂)
                have hdist : dist (s₁, s₂) (s₁, b₀ + z₀) < δ₀ := by
                  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
                  exact hs₂_abs.trans_lt hr_lt_δ₀
                simpa [Real.dist_eq] using (hδ_uc (s₁, s₂) ⟨hs₁_B₁, hs₂_B₂⟩
                  (s₁, b₀ + z₀) ⟨hs₁_B₁, huIcc_B₂_base _ Set.right_mem_uIcc⟩ hdist).le
            _ = ε₁ * |r| := by ring_nf
      _ = (ε₁ * |z₀|) * |r| := by rw [show (a₀ + z₀) - a₀ = z₀ by ring]; ring
      _ ≤ (ε / 4) * |r| := mul_le_mul_of_nonneg_right hε₁_le (abs_nonneg r)
      _ ≤ (ε / 2) * |r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg r)
  rw [hdiff_eq]
  have htot := (norm_add_le _ _).trans (add_le_add hnormA hnormB)
  simpa [Real.norm_eq_abs] using htot.trans_eq (by ring)

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

end IntegralHelpers

/-! ### 3. Averaged Smoothing `smoothHat` and Derivatives of $t_2 \widehat{h}$ -/

section SmoothHat

/-- The averaged convolution $\widehat{h}(t_0, t_1, t_2) =
\int_0^1 \int_0^1 h(t_0 + u_1 t_2, t_1 + u_2 t_2)\,du_2\,du_1$. -/
noncomputable def smoothHat (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, h (vec2 (t 0 + u₁ * t 2) (t 1 + u₂ * t 2))

theorem smoothHat_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    smoothHat h t =
      ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, h (vec2 (t 0 + u₁ * t 2) (t 1 + u₂ * t 2)) := rfl

theorem smoothHat_t2_zero (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    {t : EuclideanSpace ℝ (Fin 3)} (ht2 : t 2 = 0) :
    smoothHat h t = h (vec2 (t 0) (t 1)) := by
  simp [smoothHat, ht2]

theorem smoothHat_eq_avg (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    {t : EuclideanSpace ℝ (Fin 3)} (ht2 : t 2 ≠ 0) :
    smoothHat h t = (t 2)⁻¹ ^ 2 *
      ∫ s₁ in (t 0)..(t 0 + t 2), ∫ s₂ in (t 1)..(t 1 + t 2), h (vec2 s₁ s₂) := by
  have hinner : ∀ u₁ : ℝ,
      (∫ u₂ in (0 : ℝ)..1, h (vec2 (t 0 + u₁ * t 2) (t 1 + u₂ * t 2))) =
        (t 2)⁻¹ * ∫ s₂ in (t 1)..(t 1 + t 2), h (vec2 (t 0 + u₁ * t 2) s₂) := fun u₁ ↦ by
    have hcomp := intervalIntegral.integral_comp_add_mul
      (a := (0 : ℝ)) (b := 1) (fun s₂ ↦ h (vec2 (t 0 + u₁ * t 2) s₂)) ht2 (t 1)
    simpa [mul_comm (t 2), smul_eq_mul] using hcomp
  have houter := intervalIntegral.integral_comp_add_mul
    (a := (0 : ℝ)) (b := 1)
    (fun s₁ ↦ ∫ s₂ in (t 1)..(t 1 + t 2), h (vec2 s₁ s₂)) ht2 (t 0)
  rw [smoothHat]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have houter' :
      (∫ u₁ in (0 : ℝ)..1, ∫ s₂ in (t 1)..(t 1 + t 2), h (vec2 (t 0 + u₁ * t 2) s₂)) =
        (t 2)⁻¹ * ∫ s₁ in (t 0)..(t 0 + t 2),
          ∫ s₂ in (t 1)..(t 1 + t 2), h (vec2 s₁ s₂) := by
    simpa [mul_comm (t 2), smul_eq_mul] using houter
  rw [houter']
  ring

private theorem smoothHat_eq_extFn2 {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ nonnegOrthant 3) :
    smoothHat h t =
      ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, extFn2 h (t 0 + u₁ * t 2) (t 1 + u₂ * t 2) := by
  refine intervalIntegral.integral_congr fun u₁ hu₁ ↦
    intervalIntegral.integral_congr fun u₂ hu₂ ↦ ?_
  exact (extFn2_eq (add_nonneg (ht 0) (mul_nonneg (uIcc_zero_one_nonneg hu₁) (ht 2)))
    (add_nonneg (ht 1) (mul_nonneg (uIcc_zero_one_nonneg hu₂) (ht 2)))).symm

theorem continuousOn_smoothHat {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h (nonnegOrthant 2)) :
    ContinuousOn (smoothHat h) (nonnegOrthant 3) := by
  have hcont_ext :
      Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦
        ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1,
          extFn2 h (t 0 + u₁ * t 2) (t 1 + u₂ * t 2)) := by
    refine continuous_double_intervalIntegral_param (a := 0) (b := 1) (c := 0) (d := 1) ?_
    have hp1 : Continuous (fun p : (EuclideanSpace ℝ (Fin 3) × ℝ) × ℝ ↦
        p.1.1 0 + p.1.2 * p.1.1 2) :=
      ((continuous_eucl3_proj 0).comp (continuous_fst.comp continuous_fst)).add
        ((continuous_snd.comp continuous_fst).mul
          ((continuous_eucl3_proj 2).comp (continuous_fst.comp continuous_fst)))
    have hp2 : Continuous (fun p : (EuclideanSpace ℝ (Fin 3) × ℝ) × ℝ ↦
        p.1.1 1 + p.2 * p.1.1 2) :=
      ((continuous_eucl3_proj 1).comp (continuous_fst.comp continuous_fst)).add
        (continuous_snd.mul
          ((continuous_eucl3_proj 2).comp (continuous_fst.comp continuous_fst)))
    exact (continuous_extFn2 hh).comp (hp1.prodMk hp2)
  exact hcont_ext.continuousOn.congr fun _ ht ↦ smoothHat_eq_extFn2 ht

/-- Explicit continuous formula on $\mathbb{R}_+^3$ for the $k$-th partial derivative of
$t_2 \widehat{h}(t)$. -/
noncomputable def smoothHatProdDeriv (h : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match k with
  | 0 => ∫ u₂ in (0 : ℝ)..1,
      (h (vec2 (t 0 + t 2) (t 1 + u₂ * t 2)) - h (vec2 (t 0) (t 1 + u₂ * t 2)))
  | 1 => ∫ u₁ in (0 : ℝ)..1,
      (h (vec2 (t 0 + u₁ * t 2) (t 1 + t 2)) - h (vec2 (t 0 + u₁ * t 2) (t 1)))
  | 2 => -smoothHat h t +
      (∫ u₂ in (0 : ℝ)..1, h (vec2 (t 0 + t 2) (t 1 + u₂ * t 2))) +
      (∫ u₁ in (0 : ℝ)..1, h (vec2 (t 0 + u₁ * t 2) (t 1 + t 2)))

theorem smoothHatProdDeriv_zero (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    smoothHatProdDeriv h 0 t =
      ∫ u₂ in (0 : ℝ)..1,
        (h (vec2 (t 0 + t 2) (t 1 + u₂ * t 2)) - h (vec2 (t 0) (t 1 + u₂ * t 2))) := rfl

theorem smoothHatProdDeriv_one (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    smoothHatProdDeriv h 1 t =
      ∫ u₁ in (0 : ℝ)..1,
        (h (vec2 (t 0 + u₁ * t 2) (t 1 + t 2)) - h (vec2 (t 0 + u₁ * t 2) (t 1))) := rfl

theorem smoothHatProdDeriv_two (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    smoothHatProdDeriv h 2 t = -smoothHat h t +
      (∫ u₂ in (0 : ℝ)..1, h (vec2 (t 0 + t 2) (t 1 + u₂ * t 2))) +
      (∫ u₁ in (0 : ℝ)..1, h (vec2 (t 0 + u₁ * t 2) (t 1 + t 2))) := rfl

@[simp] theorem smoothHatProdDeriv_t2_zero (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    {t : EuclideanSpace ℝ (Fin 3)} (ht2 : t 2 = 0) (k : Fin 3) :
    smoothHatProdDeriv h k t = match k with
      | 0 => 0
      | 1 => 0
      | 2 => h (vec2 (t 0) (t 1)) := by
  fin_cases k
  · simp [smoothHatProdDeriv_zero, ht2]
  · simp [smoothHatProdDeriv_one, ht2]
  · simp [smoothHatProdDeriv_two, smoothHat_t2_zero h ht2, ht2]

private theorem intervalIntegrable_vec2_unit {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h (nonnegOrthant 2)) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ a u) (hb0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ b u) :
    IntervalIntegrable (fun u ↦ h (vec2 (a u) (b u))) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hint : IntervalIntegrable (fun u ↦ extFn2 h (a u) (b u)) MeasureTheory.volume 0 1 :=
    ((continuous_extFn2 hh).comp (ha.prodMk hb)).intervalIntegrable 0 1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
  exact hint.congr_fun (fun u hu ↦ extFn2_eq (ha0 u hu) (hb0 u hu)) measurableSet_Ioc

theorem continuousOn_smoothHatProdDeriv {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h (nonnegOrthant 2)) (k : Fin 3) :
    ContinuousOn (smoothHatProdDeriv h k) (nonnegOrthant 3) := by
  have hcont_r : Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦
      ∫ u₂ in (0 : ℝ)..1, extFn2 h (t 0 + t 2) (t 1 + u₂ * t 2)) :=
    continuous_intervalIntegral_param <| (continuous_extFn2 hh).comp <|
      (((continuous_eucl3_proj 0).add (continuous_eucl3_proj 2)).comp continuous_fst).prodMk
        (((continuous_eucl3_proj 1).comp continuous_fst).add
          (continuous_snd.mul ((continuous_eucl3_proj 2).comp continuous_fst)))
  have hcont_l : Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦
      ∫ u₂ in (0 : ℝ)..1, extFn2 h (t 0) (t 1 + u₂ * t 2)) :=
    continuous_intervalIntegral_param <| (continuous_extFn2 hh).comp <|
      ((continuous_eucl3_proj 0).comp continuous_fst).prodMk
        (((continuous_eucl3_proj 1).comp continuous_fst).add
          (continuous_snd.mul ((continuous_eucl3_proj 2).comp continuous_fst)))
  have hcont_t : Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦
      ∫ u₁ in (0 : ℝ)..1, extFn2 h (t 0 + u₁ * t 2) (t 1 + t 2)) :=
    continuous_intervalIntegral_param <| (continuous_extFn2 hh).comp <|
      (((continuous_eucl3_proj 0).comp continuous_fst).add
        (continuous_snd.mul ((continuous_eucl3_proj 2).comp continuous_fst))).prodMk
        (((continuous_eucl3_proj 1).add (continuous_eucl3_proj 2)).comp continuous_fst)
  have hcont_b : Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦
      ∫ u₁ in (0 : ℝ)..1, extFn2 h (t 0 + u₁ * t 2) (t 1)) :=
    continuous_intervalIntegral_param <| (continuous_extFn2 hh).comp <|
      (((continuous_eucl3_proj 0).comp continuous_fst).add
        (continuous_snd.mul ((continuous_eucl3_proj 2).comp continuous_fst))).prodMk
        ((continuous_eucl3_proj 1).comp continuous_fst)
  have heq_r : ∀ t ∈ nonnegOrthant 3,
      (∫ u₂ in (0 : ℝ)..1, h (vec2 (t 0 + t 2) (t 1 + u₂ * t 2))) =
        ∫ u₂ in (0 : ℝ)..1, extFn2 h (t 0 + t 2) (t 1 + u₂ * t 2) := fun t ht ↦
    intervalIntegral.integral_congr fun u₂ hu₂ ↦
      (extFn2_eq (add_nonneg (ht 0) (ht 2))
        (add_nonneg (ht 1) (mul_nonneg (uIcc_zero_one_nonneg hu₂) (ht 2)))).symm
  have heq_l : ∀ t ∈ nonnegOrthant 3,
      (∫ u₂ in (0 : ℝ)..1, h (vec2 (t 0) (t 1 + u₂ * t 2))) =
        ∫ u₂ in (0 : ℝ)..1, extFn2 h (t 0) (t 1 + u₂ * t 2) := fun t ht ↦
    intervalIntegral.integral_congr fun u₂ hu₂ ↦
      (extFn2_eq (ht 0) (add_nonneg (ht 1) (mul_nonneg (uIcc_zero_one_nonneg hu₂) (ht 2)))).symm
  have heq_t : ∀ t ∈ nonnegOrthant 3,
      (∫ u₁ in (0 : ℝ)..1, h (vec2 (t 0 + u₁ * t 2) (t 1 + t 2))) =
        ∫ u₁ in (0 : ℝ)..1, extFn2 h (t 0 + u₁ * t 2) (t 1 + t 2) := fun t ht ↦
    intervalIntegral.integral_congr fun u₁ hu₁ ↦
      (extFn2_eq (add_nonneg (ht 0) (mul_nonneg (uIcc_zero_one_nonneg hu₁) (ht 2)))
        (add_nonneg (ht 1) (ht 2))).symm
  have heq_b : ∀ t ∈ nonnegOrthant 3,
      (∫ u₁ in (0 : ℝ)..1, h (vec2 (t 0 + u₁ * t 2) (t 1))) =
        ∫ u₁ in (0 : ℝ)..1, extFn2 h (t 0 + u₁ * t 2) (t 1) := fun t ht ↦
    intervalIntegral.integral_congr fun u₁ hu₁ ↦
      (extFn2_eq (add_nonneg (ht 0) (mul_nonneg (uIcc_zero_one_nonneg hu₁) (ht 2))) (ht 1)).symm
  rcases fin3_cases k with rfl | rfl | rfl
  · refine ((hcont_r.continuousOn.congr heq_r).sub (hcont_l.continuousOn.congr heq_l)).congr
      fun t ht ↦ ?_
    dsimp only [Pi.sub_apply]
    rw [smoothHatProdDeriv_zero]
    have hi1 : IntervalIntegrable
        (fun u₂ ↦ h (vec2 (t 0 + t 2) (t 1 + u₂ * t 2))) MeasureTheory.volume 0 1 :=
      intervalIntegrable_vec2_unit hh continuous_const
        (continuous_const.add (continuous_id.mul continuous_const))
        (fun _ _ ↦ add_nonneg (ht 0) (ht 2))
        (fun _ hu ↦ add_nonneg (ht 1) (mul_nonneg hu.1.le (ht 2)))
    have hi2 : IntervalIntegrable
        (fun u₂ ↦ h (vec2 (t 0) (t 1 + u₂ * t 2))) MeasureTheory.volume 0 1 :=
      intervalIntegrable_vec2_unit hh continuous_const
        (continuous_const.add (continuous_id.mul continuous_const))
        (fun _ _ ↦ ht 0) (fun _ hu ↦ add_nonneg (ht 1) (mul_nonneg hu.1.le (ht 2)))
    exact intervalIntegral.integral_sub hi1 hi2
  · refine ((hcont_t.continuousOn.congr heq_t).sub (hcont_b.continuousOn.congr heq_b)).congr
      fun t ht ↦ ?_
    dsimp only [Pi.sub_apply]
    rw [smoothHatProdDeriv_one]
    have hi1 : IntervalIntegrable
        (fun u₁ ↦ h (vec2 (t 0 + u₁ * t 2) (t 1 + t 2))) MeasureTheory.volume 0 1 :=
      intervalIntegrable_vec2_unit hh
        (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
        (fun _ hu ↦ add_nonneg (ht 0) (mul_nonneg hu.1.le (ht 2)))
        (fun _ _ ↦ add_nonneg (ht 1) (ht 2))
    have hi2 : IntervalIntegrable
        (fun u₁ ↦ h (vec2 (t 0 + u₁ * t 2) (t 1))) MeasureTheory.volume 0 1 :=
      intervalIntegrable_vec2_unit hh
        (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
        (fun _ hu ↦ add_nonneg (ht 0) (mul_nonneg hu.1.le (ht 2))) (fun _ _ ↦ ht 1)
    exact intervalIntegral.integral_sub hi1 hi2
  · exact (((continuousOn_smoothHat hh).neg).add (hcont_r.continuousOn.congr heq_r)).add
      (hcont_t.continuousOn.congr heq_t)

private theorem slice0_integral_eq {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ y₀ z : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (hz : 0 < z) :
    (z⁻¹ * ∫ s₂ in y₀..(y₀ + z), extFn2 h x₀ s₂) =
      ∫ u₂ in (0 : ℝ)..1, h (vec2 x₀ (y₀ + u₂ * z)) := by
  have hc := intervalIntegral.integral_comp_add_mul
    (a := (0 : ℝ)) (b := 1) (fun s₂ ↦ extFn2 h x₀ s₂) hz.ne' y₀
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hc
  rw [← hc]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [mul_comm z u, extFn2_eq hx₀ (add_nonneg hy₀ (mul_nonneg (uIcc_zero_one_nonneg hu) hz.le))]

private theorem slice1_integral_eq {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ y₀ z : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (hz : 0 < z) :
    (z⁻¹ * ∫ s₁ in x₀..(x₀ + z), extFn2 h s₁ y₀) =
      ∫ u₁ in (0 : ℝ)..1, h (vec2 (x₀ + u₁ * z) y₀) := by
  have hc := intervalIntegral.integral_comp_add_mul
    (a := (0 : ℝ)) (b := 1) (fun s₁ ↦ extFn2 h s₁ y₀) hz.ne' x₀
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hc
  rw [← hc]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [mul_comm z u, extFn2_eq (add_nonneg hx₀ (mul_nonneg (uIcc_zero_one_nonneg hu) hz.le)) hy₀]

private theorem hasDerivAt_t2_mul_smoothHat {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h (nonnegOrthant 2)) {t : EuclideanSpace ℝ (Fin 3)}
    (ht : t ∈ posOrthant 3) (k : Fin 3) :
    HasDerivAt (fun r : ℝ ↦ (t + EuclideanSpace.single k r) 2 *
      smoothHat h (t + EuclideanSpace.single k r)) (smoothHatProdDeriv h k t) 0 := by
  let m := min (t 0) (min (t 1) (t 2))
  have hm_pos : 0 < m := lt_min (ht 0) (lt_min (ht 1) (ht 2))
  have hev_pos : ∀ r ∈ Metric.ball (0 : ℝ) m, t + EuclideanSpace.single k r ∈ posOrthant 3 := by
    intro r hr j
    have hr_abs : |r| < m := by simpa [Metric.mem_ball, Real.dist_eq] using hr
    have htj : m ≤ t j := by
      fin_cases j
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    simp only [PiLp.add_apply, PiLp.single_apply]
    split_ifs
    · linarith [neg_abs_le r]
    · simpa using ht j
  have hev_eq : (fun r : ℝ ↦ (t + EuclideanSpace.single k r) 2 *
        smoothHat h (t + EuclideanSpace.single k r)) =ᶠ[𝓝 0]
      (fun r : ℝ ↦ ((t + EuclideanSpace.single k r) 2)⁻¹ *
        ∫ s₁ in ((t + EuclideanSpace.single k r) 0)..
            ((t + EuclideanSpace.single k r) 0 + (t + EuclideanSpace.single k r) 2),
          ∫ s₂ in ((t + EuclideanSpace.single k r) 1)..
              ((t + EuclideanSpace.single k r) 1 + (t + EuclideanSpace.single k r) 2),
            extFn2 h s₁ s₂) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hm_pos) fun r hr ↦ ?_
    have htr := hev_pos r hr
    have htr2 : (t + EuclideanSpace.single k r) 2 ≠ 0 := (htr 2).ne'
    dsimp only
    rw [smoothHat_eq_avg h htr2]
    have hmul : (t + EuclideanSpace.single k r) 2 *
        ((t + EuclideanSpace.single k r) 2)⁻¹ ^ 2 =
        ((t + EuclideanSpace.single k r) 2)⁻¹ := by field_simp [htr2]
    rw [← mul_assoc, hmul]
    congr 1
    refine intervalIntegral.integral_congr fun s₁ hs₁ ↦
      intervalIntegral.integral_congr fun s₂ hs₂ ↦ ?_
    rw [Set.uIcc_of_le (le_add_of_nonneg_right (htr 2).le)] at hs₁ hs₂
    exact (extFn2_eq ((htr 0).le.trans hs₁.1) ((htr 1).le.trans hs₂.1)).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev_eq
  rcases fin3_cases k with rfl | rfl | rfl
  · have hG2_cont : Continuous (fun s₁ : ℝ ↦ ∫ s₂ in (t 1)..(t 1 + t 2), extFn2 h s₁ s₂) :=
      continuous_intervalIntegral_param (continuous_extFn2 hh)
    have hp : HasDerivAt (fun r : ℝ ↦ (t 0 + r, t 0 + r + t 2)) (1, 1) 0 :=
      ((hasDerivAt_id 0).const_add (t 0)).prodMk
        (((hasDerivAt_id 0).const_add (t 0)).add_const (t 2))
    have hftc : HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2,
          ∫ s₂ in (t 1)..(t 1 + t 2), extFn2 h x s₂)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (∫ s₂ in (t 1)..(t 1 + t 2), extFn2 h (t 0 + t 2) s₂) -
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (∫ s₂ in (t 1)..(t 1 + t 2), extFn2 h (t 0) s₂))
        (t 0 + 0, t 0 + 0 + t 2) := by
      simpa using intervalIntegral.integral_hasFDerivAt (a := t 0) (b := t 0 + t 2)
        (hG2_cont.intervalIntegrable _ _)
        (hG2_cont.stronglyMeasurableAtFilter MeasureTheory.volume _)
        (hG2_cont.stronglyMeasurableAtFilter MeasureTheory.volume _)
        hG2_cont.continuousAt hG2_cont.continuousAt
    have hcomp := (hftc.comp_hasDerivAt 0 hp).const_mul (t 2)⁻¹
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp
    · have hsnd : (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 1) = 1 := rfl
      have hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 1) = 1 := rfl
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, hsnd, hfst, one_smul]
      rw [smoothHatProdDeriv_zero, mul_sub,
        slice0_integral_eq (add_nonneg (ht 0).le (ht 2).le) (ht 1).le (ht 2),
        slice0_integral_eq (ht 0).le (ht 1).le (ht 2), intervalIntegral.integral_sub]
      · exact intervalIntegrable_vec2_unit hh continuous_const
          (continuous_const.add (continuous_id.mul continuous_const))
          (fun _ _ ↦ add_nonneg (ht 0).le (ht 2).le)
          (fun _ hu ↦ add_nonneg (ht 1).le (mul_nonneg hu.1.le (ht 2).le))
      · exact intervalIntegrable_vec2_unit hh continuous_const
          (continuous_const.add (continuous_id.mul continuous_const))
          (fun _ _ ↦ (ht 0).le)
          (fun _ hu ↦ add_nonneg (ht 1).le (mul_nonneg hu.1.le (ht 2).le))
  · have hG1_cont : Continuous (fun s₂ : ℝ ↦ ∫ s₁ in (t 0)..(t 0 + t 2), extFn2 h s₁ s₂) :=
      continuous_intervalIntegral_param (F := fun s₂ s₁ ↦ extFn2 h s₁ s₂)
        ((continuous_extFn2 hh).comp continuous_swap)
    have hp : HasDerivAt (fun r : ℝ ↦ (t 1 + r, t 1 + r + t 2)) (1, 1) 0 :=
      ((hasDerivAt_id 0).const_add (t 1)).prodMk
        (((hasDerivAt_id 0).const_add (t 1)).add_const (t 2))
    have hftc : HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2,
          ∫ s₁ in (t 0)..(t 0 + t 2), extFn2 h s₁ x)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (∫ s₁ in (t 0)..(t 0 + t 2), extFn2 h s₁ (t 1 + t 2)) -
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (∫ s₁ in (t 0)..(t 0 + t 2), extFn2 h s₁ (t 1)))
        (t 1 + 0, t 1 + 0 + t 2) := by
      simpa using intervalIntegral.integral_hasFDerivAt (a := t 1) (b := t 1 + t 2)
        (hG1_cont.intervalIntegrable _ _)
        (hG1_cont.stronglyMeasurableAtFilter MeasureTheory.volume _)
        (hG1_cont.stronglyMeasurableAtFilter MeasureTheory.volume _)
        hG1_cont.continuousAt hG1_cont.continuousAt
    have hcomp := (hftc.comp_hasDerivAt 0 hp).const_mul (t 2)⁻¹
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp only [Function.comp_def, PiLp.add_apply, PiLp.single_apply, Fin.reduceEq, ↓reduceIte,
        add_zero]
      rw [MeasureTheory.intervalIntegral_intervalIntegral_swap ?_]
      exact ((continuous_extFn2 hh).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    · have hsnd : (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 1) = 1 := rfl
      have hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 1) = 1 := rfl
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, hsnd, hfst, one_smul]
      rw [smoothHatProdDeriv_one, mul_sub,
        slice1_integral_eq (ht 0).le (add_nonneg (ht 1).le (ht 2).le) (ht 2),
        slice1_integral_eq (ht 0).le (ht 1).le (ht 2), intervalIntegral.integral_sub]
      · exact intervalIntegrable_vec2_unit hh
          (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
          (fun _ hu ↦ add_nonneg (ht 0).le (mul_nonneg hu.1.le (ht 2).le))
          (fun _ _ ↦ add_nonneg (ht 1).le (ht 2).le)
      · exact intervalIntegrable_vec2_unit hh
          (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
          (fun _ hu ↦ add_nonneg (ht 0).le (mul_nonneg hu.1.le (ht 2).le)) (fun _ _ ↦ (ht 1).le)
  · have hinv : HasDerivAt (fun r : ℝ ↦ (t 2 + r)⁻¹) (-((t 2) ^ 2)⁻¹) 0 := by
      have hid : HasDerivAt (fun r : ℝ ↦ t 2 + r) 1 0 := (hasDerivAt_id 0).const_add (t 2)
      exact (hid.inv (by simpa using (ht 2).ne')).congr_deriv (by ring)
    have hrect0 : HasDerivAt
        (fun z : ℝ ↦ ∫ s₁ in (t 0)..(t 0 + z), ∫ s₂ in (t 1)..(t 1 + z), extFn2 h s₁ s₂)
        ((∫ s₂ in (t 1)..(t 1 + t 2), extFn2 h (t 0 + t 2) s₂) +
          ∫ s₁ in (t 0)..(t 0 + t 2), extFn2 h s₁ (t 1 + t 2)) (t 2 + 0) := by
      simpa using rectIntegral_hasDerivAt_diag (continuous_extFn2 hh) (t 0) (t 1) (t 2)
    have hrect := hrect0.comp 0 ((hasDerivAt_id 0).const_add (t 2))
    have hprod := hinv.mul hrect
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp
    · dsimp only [Function.comp_def]
      simp only [add_zero, mul_one]
      have hhat : (t 2 ^ 2)⁻¹ *
          (∫ s₁ in (t 0)..(t 0 + t 2), ∫ s₂ in (t 1)..(t 1 + t 2), extFn2 h s₁ s₂) =
          smoothHat h t := by
        rw [smoothHat_eq_avg h (ht 2).ne']
        have hcon :
            (∫ s₁ in (t 0)..(t 0 + t 2), ∫ s₂ in (t 1)..(t 1 + t 2), extFn2 h s₁ s₂) =
            ∫ s₁ in (t 0)..(t 0 + t 2), ∫ s₂ in (t 1)..(t 1 + t 2), h (vec2 s₁ s₂) := by
          refine intervalIntegral.integral_congr fun s₁ hs₁ ↦
            intervalIntegral.integral_congr fun s₂ hs₂ ↦ ?_
          rw [Set.uIcc_of_le (le_add_of_nonneg_right (ht 2).le)] at hs₁ hs₂
          exact extFn2_eq ((ht 0).le.trans hs₁.1) ((ht 1).le.trans hs₂.1)
        rw [hcon, inv_pow]
      rw [smoothHatProdDeriv_two, mul_add,
        slice0_integral_eq (add_nonneg (ht 0).le (ht 2).le) (ht 1).le (ht 2),
        slice1_integral_eq (ht 0).le (add_nonneg (ht 1).le (ht 2).le) (ht 2),
        neg_mul, hhat]
      ring

end SmoothHat

/-! ### 4. Convolution Smoothing `smoothChi` and Regularity on $\mathbb{R}_+^3$ -/

section SmoothChi

/-- Explicit convolution smoothing $\chi(t_0, t_1, t_2) =
\phi\bigl(\frac{t_0}{t_0 + t_2}\bigr) \phi\bigl(\frac{t_1}{t_1 + t_2}\bigr) t_2 \widehat{h}(t)$
for $t_2 > 0$, extended by $0$ for $t_2 \le 0$. -/
noncomputable def smoothChi (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if 0 < t 2 then
    cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * t 2 * smoothHat h t
  else 0

theorem smoothChi_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    smoothChi h t =
      if 0 < t 2 then
        cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * t 2 * smoothHat h t
      else 0 := rfl

theorem smoothChi_of_pos (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    {t : EuclideanSpace ℝ (Fin 3)} (ht2 : 0 < t 2) :
    smoothChi h t =
      cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * t 2 * smoothHat h t :=
  ite_eq_left_iff.mpr fun hc ↦ absurd ht2 hc

theorem smoothChi_of_nonpos (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    {t : EuclideanSpace ℝ (Fin 3)} (ht2 : t 2 ≤ 0) :
    smoothChi h t = 0 :=
  ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr ht2)

theorem smoothChi_eq_zero_of_mem_frontier (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ frontier (nonnegOrthant 3)) :
    smoothChi h t = 0 := by
  rw [frontier_nonnegOrthant] at ht
  obtain ⟨_, k, hk⟩ := ht
  fin_cases k <;> dsimp at hk
  · by_cases ht2 : 0 < t 2
    · rw [smoothChi_of_pos h ht2, hk]; simp
    · exact smoothChi_of_nonpos h (not_lt.mp ht2)
  · by_cases ht2 : 0 < t 2
    · rw [smoothChi_of_pos h ht2, hk]; simp
    · exact smoothChi_of_nonpos h (not_lt.mp ht2)
  · exact smoothChi_of_nonpos h hk.le

private theorem div_add_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a / (a + b) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ha (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private theorem sq_div_add_sq_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ b ^ 2 / (a + b) ^ 2 ∧ b ^ 2 / (a + b) ^ 2 ≤ 1 := by
  have hden : 0 < (a + b) ^ 2 := by positivity
  refine ⟨div_nonneg (sq_nonneg b) hden.le, (div_le_one hden).mpr ?_⟩
  nlinarith

private theorem mul_div_add_sq_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * b / (a + b) ^ 2 ∧ a * b / (a + b) ^ 2 ≤ 1 := by
  have hden : 0 < (a + b) ^ 2 := by positivity
  refine ⟨div_nonneg (mul_nonneg ha hb.le) hden.le, (div_le_one hden).mpr ?_⟩
  nlinarith

theorem continuousOn_smoothChi {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h (nonnegOrthant 2)) :
    ContinuousOn (smoothChi h) (nonnegOrthant 3) := by
  intro t₀ ht₀
  by_cases ht2 : 0 < t₀ 2
  · have hopen : {t : EuclideanSpace ℝ (Fin 3) | 0 < t 2} ∈ 𝓝 t₀ :=
      (isOpen_lt continuous_const (continuous_eucl3_proj 2)).mem_nhds ht2
    have hq0 : ContinuousWithinAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 0 / (t 0 + t 2))
        (nonnegOrthant 3) t₀ :=
      ((continuous_eucl3_proj 0).continuousWithinAt).div
        (((continuous_eucl3_proj 0).add (continuous_eucl3_proj 2)).continuousWithinAt)
        (by linarith [ht₀ 0])
    have hq1 : ContinuousWithinAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 1 / (t 1 + t 2))
        (nonnegOrthant 3) t₀ :=
      ((continuous_eucl3_proj 1).continuousWithinAt).div
        (((continuous_eucl3_proj 1).add (continuous_eucl3_proj 2)).continuousWithinAt)
        (by linarith [ht₀ 1])
    have hcont_cut : ContinuousWithinAt
        (fun t : EuclideanSpace ℝ (Fin 3) ↦
          cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * t 2 * smoothHat h t)
        (nonnegOrthant 3) t₀ :=
      (((continuous_cutPhi.continuousAt.comp_continuousWithinAt hq0).mul
        (continuous_cutPhi.continuousAt.comp_continuousWithinAt hq1)).mul
        (continuous_eucl3_proj 2).continuousWithinAt).mul (continuousOn_smoothHat hh t₀ ht₀)
    refine hcont_cut.congr_of_eventuallyEq ?_ (smoothChi_of_pos h ht2)
    filter_upwards [nhdsWithin_le_nhds hopen] with t ht
    exact smoothChi_of_pos h ht
  · have ht2_eq : t₀ 2 = 0 := le_antisymm (not_lt.mp ht2) (ht₀ 2)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hbound₁⟩ :=
      Metric.continuousWithinAt_iff.mp (continuousOn_smoothHat hh t₀ ht₀) 1 zero_lt_one
    let B : ℝ := |smoothHat h t₀| + 1
    have hB_pos : 0 < B := by positivity
    refine ⟨min δ₁ (ε / B), lt_min hδ₁ (div_pos hε hB_pos), fun t ht_mem hdist ↦ ?_⟩
    rw [smoothChi_of_nonpos h (t := t₀) ht2_eq.le, Real.dist_eq, sub_zero]
    by_cases ht2' : 0 < t 2
    · rw [smoothChi_of_pos h ht2']
      have hhat_le : |smoothHat h t| ≤ B := by
        have h1 := hbound₁ ht_mem (hdist.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at h1
        have htri : |smoothHat h t| ≤ |smoothHat h t - smoothHat h t₀| + |smoothHat h t₀| :=
          calc |smoothHat h t| = |(smoothHat h t - smoothHat h t₀) + smoothHat h t₀| := by ring_nf
            _ ≤ |smoothHat h t - smoothHat h t₀| + |smoothHat h t₀| := abs_add_le _ _
        dsimp [B]; linarith
      have hc0 := abs_cutPhi_le_one (div_add_mem_Icc (ht_mem 0) ht2')
      have hc1 := abs_cutPhi_le_one (div_add_mem_Icc (ht_mem 1) ht2')
      have ht2_lt : |t 2| < ε / B := by
        have hcoord : |t 2 - t₀ 2| ≤ dist t t₀ := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (t - t₀) 2
        rw [ht2_eq, sub_zero] at hcoord
        exact hcoord.trans_lt (hdist.trans_le (min_le_right _ _))
      calc |cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * t 2 * smoothHat h t|
          = |cutPhi (t 0 / (t 0 + t 2))| * |cutPhi (t 1 / (t 1 + t 2))| *
              |t 2| * |smoothHat h t| := by simp [abs_mul]
        _ ≤ 1 * 1 * |t 2| * B := by gcongr
        _ = |t 2| * B := by ring
        _ < (ε / B) * B := mul_lt_mul_of_pos_right ht2_lt hB_pos
        _ = ε := div_mul_cancel₀ ε hB_pos.ne'
    · rw [smoothChi_of_nonpos h (not_lt.mp ht2'), abs_zero]; exact hε

/-- Explicit partial derivatives of `smoothChi h` on $\mathbb{R}_+^3$. -/
noncomputable def smoothChiDeriv (h : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if 0 < t 2 then
    match k with
    | 0 => cutPhi (t 1 / (t 1 + t 2)) *
        (deriv cutPhi (t 0 / (t 0 + t 2)) * (t 2 ^ 2 / (t 0 + t 2) ^ 2) * smoothHat h t +
          cutPhi (t 0 / (t 0 + t 2)) * smoothHatProdDeriv h 0 t)
    | 1 => cutPhi (t 0 / (t 0 + t 2)) *
        (deriv cutPhi (t 1 / (t 1 + t 2)) * (t 2 ^ 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
          cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 1 t)
    | 2 =>
        -deriv cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) *
            (t 0 * t 2 / (t 0 + t 2) ^ 2) * smoothHat h t -
          cutPhi (t 0 / (t 0 + t 2)) * deriv cutPhi (t 1 / (t 1 + t 2)) *
            (t 1 * t 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
          cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 2 t
  else
    match k with
    | 0 => 0
    | 1 => 0
    | 2 => h (vec2 (t 0) (t 1))

theorem smoothChiDeriv_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    (t : EuclideanSpace ℝ (Fin 3)) :
    smoothChiDeriv h k t =
      if 0 < t 2 then
        match k with
        | 0 => cutPhi (t 1 / (t 1 + t 2)) *
            (deriv cutPhi (t 0 / (t 0 + t 2)) * (t 2 ^ 2 / (t 0 + t 2) ^ 2) * smoothHat h t +
              cutPhi (t 0 / (t 0 + t 2)) * smoothHatProdDeriv h 0 t)
        | 1 => cutPhi (t 0 / (t 0 + t 2)) *
            (deriv cutPhi (t 1 / (t 1 + t 2)) * (t 2 ^ 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
              cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 1 t)
        | 2 =>
            -deriv cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) *
                (t 0 * t 2 / (t 0 + t 2) ^ 2) * smoothHat h t -
              cutPhi (t 0 / (t 0 + t 2)) * deriv cutPhi (t 1 / (t 1 + t 2)) *
                (t 1 * t 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
              cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 2 t
      else
        match k with
        | 0 => 0
        | 1 => 0
        | 2 => h (vec2 (t 0) (t 1)) := rfl

theorem smoothChiDeriv_of_pos (h : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    {t : EuclideanSpace ℝ (Fin 3)} (ht2 : 0 < t 2) :
    smoothChiDeriv h k t = match k with
      | 0 => cutPhi (t 1 / (t 1 + t 2)) *
          (deriv cutPhi (t 0 / (t 0 + t 2)) * (t 2 ^ 2 / (t 0 + t 2) ^ 2) * smoothHat h t +
            cutPhi (t 0 / (t 0 + t 2)) * smoothHatProdDeriv h 0 t)
      | 1 => cutPhi (t 0 / (t 0 + t 2)) *
          (deriv cutPhi (t 1 / (t 1 + t 2)) * (t 2 ^ 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
            cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 1 t)
      | 2 =>
          -deriv cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) *
              (t 0 * t 2 / (t 0 + t 2) ^ 2) * smoothHat h t -
            cutPhi (t 0 / (t 0 + t 2)) * deriv cutPhi (t 1 / (t 1 + t 2)) *
              (t 1 * t 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
            cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 2 t :=
  ite_eq_left_iff.mpr fun hc ↦ absurd ht2 hc

theorem smoothChiDeriv_of_nonpos (h : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    {t : EuclideanSpace ℝ (Fin 3)} (ht2 : t 2 ≤ 0) :
    smoothChiDeriv h k t = match k with
      | 0 => 0
      | 1 => 0
      | 2 => h (vec2 (t 0) (t 1)) :=
  ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr ht2)

private noncomputable def smoothChiDerivPos (h : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match k with
  | 0 => cutPhi (t 1 / (t 1 + t 2)) *
      (deriv cutPhi (t 0 / (t 0 + t 2)) * (t 2 ^ 2 / (t 0 + t 2) ^ 2) * smoothHat h t +
        cutPhi (t 0 / (t 0 + t 2)) * smoothHatProdDeriv h 0 t)
  | 1 => cutPhi (t 0 / (t 0 + t 2)) *
      (deriv cutPhi (t 1 / (t 1 + t 2)) * (t 2 ^ 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
        cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 1 t)
  | 2 =>
      -deriv cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) *
          (t 0 * t 2 / (t 0 + t 2) ^ 2) * smoothHat h t -
        cutPhi (t 0 / (t 0 + t 2)) * deriv cutPhi (t 1 / (t 1 + t 2)) *
          (t 1 * t 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
        cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 2 t

private theorem smoothChiDeriv_eq_pos (h : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    {t : EuclideanSpace ℝ (Fin 3)} (ht2 : 0 < t 2) :
    smoothChiDeriv h k t = smoothChiDerivPos h k t :=
  smoothChiDeriv_of_pos h k ht2

private theorem smoothChiDeriv_t2_eq_zero_of_zero_coord {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) {t : EuclideanSpace ℝ (Fin 3)}
    (ht : t ∈ nonnegOrthant 3) (ht01 : t 0 = 0 ∨ t 1 = 0) :
    h (vec2 (t 0) (t 1)) = 0 := by
  refine hh.2.2 (vec2 (t 0) (t 1)) ?_
  rw [frontier_nonnegOrthant]
  refine ⟨fun i ↦ by fin_cases i <;> simp [ht 0, ht 1], ?_⟩
  rcases ht01 with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩

private theorem continuousWithinAt_smoothChiDerivPos {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h (nonnegOrthant 2)) (k : Fin 3)
    {t₀ : EuclideanSpace ℝ (Fin 3)} (ht₀ : t₀ ∈ nonnegOrthant 3)
    (h02 : 0 < t₀ 0 + t₀ 2) (h12 : 0 < t₀ 1 + t₀ 2) :
    ContinuousWithinAt (smoothChiDerivPos h k) (nonnegOrthant 3) t₀ := by
  have hq0 : ContinuousWithinAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 0 / (t 0 + t 2))
      (nonnegOrthant 3) t₀ :=
    ((continuous_eucl3_proj 0).continuousWithinAt).div
      (((continuous_eucl3_proj 0).add (continuous_eucl3_proj 2)).continuousWithinAt) h02.ne'
  have hq1 : ContinuousWithinAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 1 / (t 1 + t 2))
      (nonnegOrthant 3) t₀ :=
    ((continuous_eucl3_proj 1).continuousWithinAt).div
      (((continuous_eucl3_proj 1).add (continuous_eucl3_proj 2)).continuousWithinAt) h12.ne'
  have hc0 := continuous_cutPhi.continuousAt.comp_continuousWithinAt hq0
  have hc1 := continuous_cutPhi.continuousAt.comp_continuousWithinAt hq1
  have hd0 := continuous_deriv_cutPhi.continuousAt.comp_continuousWithinAt hq0
  have hd1 := continuous_deriv_cutPhi.continuousAt.comp_continuousWithinAt hq1
  have hhat := continuousOn_smoothHat hh t₀ ht₀
  have hpd := continuousOn_smoothHatProdDeriv hh k t₀ ht₀
  fin_cases k <;> dsimp [smoothChiDerivPos]
  · have hr0 : ContinuousWithinAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 2 ^ 2 / (t 0 + t 2) ^ 2)
        (nonnegOrthant 3) t₀ :=
      (((continuous_eucl3_proj 2).pow 2).continuousWithinAt).div
        ((((continuous_eucl3_proj 0).add (continuous_eucl3_proj 2)).pow 2).continuousWithinAt)
        (pow_ne_zero 2 h02.ne')
    exact hc1.mul (((hd0.mul hr0).mul hhat).add (hc0.mul hpd))
  · have hr1 : ContinuousWithinAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 2 ^ 2 / (t 1 + t 2) ^ 2)
        (nonnegOrthant 3) t₀ :=
      (((continuous_eucl3_proj 2).pow 2).continuousWithinAt).div
        ((((continuous_eucl3_proj 1).add (continuous_eucl3_proj 2)).pow 2).continuousWithinAt)
        (pow_ne_zero 2 h12.ne')
    exact hc0.mul (((hd1.mul hr1).mul hhat).add (hc1.mul hpd))
  · have hm0 : ContinuousWithinAt
        (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 0 * t 2 / (t 0 + t 2) ^ 2)
        (nonnegOrthant 3) t₀ :=
      (((continuous_eucl3_proj 0).mul (continuous_eucl3_proj 2)).continuousWithinAt).div
        ((((continuous_eucl3_proj 0).add (continuous_eucl3_proj 2)).pow 2).continuousWithinAt)
        (pow_ne_zero 2 h02.ne')
    have hm1 : ContinuousWithinAt
        (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 1 * t 2 / (t 1 + t 2) ^ 2)
        (nonnegOrthant 3) t₀ :=
      (((continuous_eucl3_proj 1).mul (continuous_eucl3_proj 2)).continuousWithinAt).div
        ((((continuous_eucl3_proj 1).add (continuous_eucl3_proj 2)).pow 2).continuousWithinAt)
        (pow_ne_zero 2 h12.ne')
    exact ((((hd0.neg.mul hc1).mul hm0).mul hhat).sub
      (((hc0.mul hd1).mul hm1).mul hhat)).add ((hc0.mul hc1).mul hpd)

private theorem abs_smoothChiDerivPos_le (h : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ nonnegOrthant 3) (ht2 : 0 < t 2) :
    |smoothChiDerivPos h k t| ≤ 3 * |smoothHat h t| + |smoothHatProdDeriv h k t| := by
  have hc0 := abs_cutPhi_le_one (div_add_mem_Icc (ht 0) ht2)
  have hc1 := abs_cutPhi_le_one (div_add_mem_Icc (ht 1) ht2)
  have hd0 := abs_deriv_cutPhi_le (div_add_mem_Icc (ht 0) ht2)
  have hd1 := abs_deriv_cutPhi_le (div_add_mem_Icc (ht 1) ht2)
  have hsq0 := sq_div_add_sq_le_one (ht 0) ht2
  have hsq1 := sq_div_add_sq_le_one (ht 1) ht2
  have hmul0 := mul_div_add_sq_le_one (ht 0) ht2
  have hmul1 := mul_div_add_sq_le_one (ht 1) ht2
  fin_cases k <;> dsimp [smoothChiDerivPos]
  · rw [abs_mul]
    have hin : |deriv cutPhi (t 0 / (t 0 + t 2)) * (t 2 ^ 2 / (t 0 + t 2) ^ 2) * smoothHat h t +
          cutPhi (t 0 / (t 0 + t 2)) * smoothHatProdDeriv h 0 t| ≤
        3 * |smoothHat h t| + |smoothHatProdDeriv h 0 t| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [abs_mul, abs_of_nonneg hsq0.1]
        calc |deriv cutPhi (t 0 / (t 0 + t 2))| * (t 2 ^ 2 / (t 0 + t 2) ^ 2) * |smoothHat h t|
            ≤ (3 / 2) * 1 * |smoothHat h t| := by gcongr; exact hsq0.2
          _ ≤ 3 * |smoothHat h t| := by linarith [abs_nonneg (smoothHat h t)]
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hc0
    exact (mul_le_mul hc1 hin (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  · rw [abs_mul]
    have hin : |deriv cutPhi (t 1 / (t 1 + t 2)) * (t 2 ^ 2 / (t 1 + t 2) ^ 2) * smoothHat h t +
          cutPhi (t 1 / (t 1 + t 2)) * smoothHatProdDeriv h 1 t| ≤
        3 * |smoothHat h t| + |smoothHatProdDeriv h 1 t| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [abs_mul, abs_of_nonneg hsq1.1]
        calc |deriv cutPhi (t 1 / (t 1 + t 2))| * (t 2 ^ 2 / (t 1 + t 2) ^ 2) * |smoothHat h t|
            ≤ (3 / 2) * 1 * |smoothHat h t| := by gcongr; exact hsq1.2
          _ ≤ 3 * |smoothHat h t| := by linarith [abs_nonneg (smoothHat h t)]
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hc1
    exact (mul_le_mul hc0 hin (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  · refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · have ha : |-deriv cutPhi (t 0 / (t 0 + t 2)) * cutPhi (t 1 / (t 1 + t 2)) *
          (t 0 * t 2 / (t 0 + t 2) ^ 2) * smoothHat h t| ≤ (3 / 2) * |smoothHat h t| := by
        simp only [abs_mul, abs_neg, abs_of_nonneg hmul0.1]
        calc |deriv cutPhi (t 0 / (t 0 + t 2))| * |cutPhi (t 1 / (t 1 + t 2))| *
              (t 0 * t 2 / (t 0 + t 2) ^ 2) * |smoothHat h t|
            ≤ (3 / 2) * 1 * 1 * |smoothHat h t| := by
              gcongr
              · exact hmul0.1
              · exact hmul0.2
          _ = (3 / 2) * |smoothHat h t| := by ring
      have hb : |cutPhi (t 0 / (t 0 + t 2)) * deriv cutPhi (t 1 / (t 1 + t 2)) *
          (t 1 * t 2 / (t 1 + t 2) ^ 2) * smoothHat h t| ≤ (3 / 2) * |smoothHat h t| := by
        simp only [abs_mul, abs_of_nonneg hmul1.1]
        calc |cutPhi (t 0 / (t 0 + t 2))| * |deriv cutPhi (t 1 / (t 1 + t 2))| *
              (t 1 * t 2 / (t 1 + t 2) ^ 2) * |smoothHat h t|
            ≤ 1 * (3 / 2) * 1 * |smoothHat h t| := by
              gcongr
              · exact hmul1.1
              · exact hmul1.2
          _ = (3 / 2) * |smoothHat h t| := by ring
      linarith
    · simp only [abs_mul]
      calc |cutPhi (t 0 / (t 0 + t 2))| * |cutPhi (t 1 / (t 1 + t 2))| *
            |smoothHatProdDeriv h 2 t|
          ≤ 1 * 1 * |smoothHatProdDeriv h 2 t| := by gcongr
        _ = |smoothHatProdDeriv h 2 t| := by ring

theorem continuousOn_smoothChiDeriv {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) (k : Fin 3) :
    ContinuousOn (smoothChiDeriv h k) (nonnegOrthant 3) := by
  have hh_cont := hh.2.1
  have hmap_v : MapsTo (fun t : EuclideanSpace ℝ (Fin 3) ↦ vec2 (t 0) (t 1))
      (nonnegOrthant 3) (nonnegOrthant 2) := fun t ht i ↦ by fin_cases i <;> simp [ht 0, ht 1]
  have hcont_v : Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦ vec2 (t 0) (t 1)) :=
    continuous_vec2_prod.comp ((continuous_eucl3_proj 0).prodMk (continuous_eucl3_proj 1))
  intro t₀ ht₀
  have hvec2 : ContinuousWithinAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ h (vec2 (t 0) (t 1)))
      (nonnegOrthant 3) t₀ :=
    ContinuousWithinAt.comp (f := fun t : EuclideanSpace ℝ (Fin 3) ↦ vec2 (t 0) (t 1))
      (hh_cont (vec2 (t₀ 0) (t₀ 1)) (hmap_v ht₀)) hcont_v.continuousWithinAt hmap_v
  by_cases ht2 : 0 < t₀ 2
  · have hopen : {t : EuclideanSpace ℝ (Fin 3) | 0 < t 2} ∈ 𝓝 t₀ :=
      (isOpen_lt continuous_const (continuous_eucl3_proj 2)).mem_nhds ht2
    refine (continuousWithinAt_smoothChiDerivPos hh_cont k ht₀ (by linarith [ht₀ 0])
      (by linarith [ht₀ 1])).congr_of_eventuallyEq ?_ (smoothChiDeriv_eq_pos h k ht2)
    filter_upwards [nhdsWithin_le_nhds hopen] with t ht
    exact smoothChiDeriv_eq_pos h k ht
  · have ht2_eq : t₀ 2 = 0 := le_antisymm (not_lt.mp ht2) (ht₀ 2)
    by_cases ht01 : 0 < t₀ 0 ∧ 0 < t₀ 1
    · have hcpos := continuousWithinAt_smoothChiDerivPos hh_cont k ht₀
        (by linarith [ht01.1, ht₀ 2]) (by linarith [ht01.2, ht₀ 2])
      let v : ℝ := if k = 2 then h (vec2 (t₀ 0) (t₀ 1)) else 0
      have hpos_val : smoothChiDerivPos h k t₀ = v := by
        fin_cases k <;> simp [smoothChiDerivPos, v, ht2_eq, smoothHat_t2_zero h ht2_eq,
          ht01.1.ne', ht01.2.ne']
      have hcpos_t : Tendsto (smoothChiDerivPos h k) (𝓝[nonnegOrthant 3] t₀) (𝓝 v) := by
        rw [← hpos_val]; exact hcpos.tendsto
      have hval_nonpos : smoothChiDeriv h k t₀ = v := by
        rw [smoothChiDeriv_of_nonpos h k ht2_eq.le]
        fin_cases k <;> simp [v]
      rw [ContinuousWithinAt, hval_nonpos, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hcpos_t ε hε,
        Metric.tendsto_nhds.mp hvec2.tendsto ε hε] with t ht_pos ht_vec
      by_cases htp : 0 < t 2
      · rwa [smoothChiDeriv_eq_pos h k htp]
      · rw [smoothChiDeriv_of_nonpos h k (not_lt.mp htp)]
        fin_cases k <;> simp only [v]
        · simpa [Real.dist_eq] using hε
        · simpa [Real.dist_eq] using hε
        · exact ht_vec
    · have ht01_or : t₀ 0 = 0 ∨ t₀ 1 = 0 := by
        rcases le_or_gt (t₀ 0) 0 with h0 | h0
        · exact Or.inl (le_antisymm h0 (ht₀ 0))
        · rcases le_or_gt (t₀ 1) 0 with h1 | h1
          · exact Or.inr (le_antisymm h1 (ht₀ 1))
          · exact absurd ⟨h0, h1⟩ ht01
      have hh0 : h (vec2 (t₀ 0) (t₀ 1)) = 0 :=
        smoothChiDeriv_t2_eq_zero_of_zero_coord hh ht₀ ht01_or
      have hhat0 : smoothHat h t₀ = 0 := by rw [smoothHat_t2_zero h ht2_eq, hh0]
      have hpd0 : smoothHatProdDeriv h k t₀ = 0 := by
        rw [smoothHatProdDeriv_t2_zero h ht2_eq k]
        fin_cases k <;> simp [hh0]
      have hhat_tend : Tendsto (smoothHat h) (𝓝[nonnegOrthant 3] t₀) (𝓝 0) := by
        simpa [hhat0] using (continuousOn_smoothHat hh_cont t₀ ht₀).tendsto
      have hpd_tend : Tendsto (smoothHatProdDeriv h k) (𝓝[nonnegOrthant 3] t₀) (𝓝 0) := by
        simpa [hpd0] using (continuousOn_smoothHatProdDeriv hh_cont k t₀ ht₀).tendsto
      have hvec2_tend : Tendsto (fun t : EuclideanSpace ℝ (Fin 3) ↦ h (vec2 (t 0) (t 1)))
          (𝓝[nonnegOrthant 3] t₀) (𝓝 0) := by
        simpa [hh0] using hvec2.tendsto
      have hval0 : (match k with | 0 => (0 : ℝ) | 1 => 0 | 2 => h (vec2 (t₀ 0) (t₀ 1))) = 0 := by
        fin_cases k <;> simp [hh0]
      rw [ContinuousWithinAt, smoothChiDeriv_of_nonpos h k ht2_eq.le, hval0, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [self_mem_nhdsWithin,
        Metric.tendsto_nhds.mp hhat_tend (ε / 6) (by positivity),
        Metric.tendsto_nhds.mp hpd_tend (ε / 4) (by positivity),
        Metric.tendsto_nhds.mp hvec2_tend ε hε] with t ht_mem hhat_lt hpd_lt hvec2_lt
      simp only [Real.dist_eq, sub_zero] at hhat_lt hpd_lt hvec2_lt ⊢
      by_cases htp : 0 < t 2
      · rw [smoothChiDeriv_eq_pos h k htp]
        exact (abs_smoothChiDerivPos_le h k ht_mem htp).trans_lt (by linarith)
      · rw [smoothChiDeriv_of_nonpos h k (not_lt.mp htp)]
        fin_cases k
        · simpa using hε
        · simpa using hε
        · exact hvec2_lt

private theorem hasDerivAt_cutPhi_of_eq {x y : ℝ} (hxy : y = x) :
    HasDerivAt cutPhi (deriv cutPhi x) y := by
  subst hxy; rw [deriv_cutPhi]; exact hasDerivAt_cutPhi _

private theorem hasDerivAt_smoothChi_interior {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h (nonnegOrthant 2)) {t : EuclideanSpace ℝ (Fin 3)}
    (ht : t ∈ interior (nonnegOrthant 3)) (k : Fin 3) :
    HasDerivAt (fun r : ℝ ↦ smoothChi h (t + EuclideanSpace.single k r))
      (smoothChiDeriv h k t) 0 := by
  rw [interior_nonnegOrthant_eq_posOrthant] at ht
  have ht2 : 0 < t 2 := ht 2
  have ht02 : 0 < t 0 + t 2 := by linarith [ht 0, ht 2]
  have ht12 : 0 < t 1 + t 2 := by linarith [ht 1, ht 2]
  have hP := hasDerivAt_t2_mul_smoothHat hh ht k
  have hev : (fun r : ℝ ↦ smoothChi h (t + EuclideanSpace.single k r)) =ᶠ[𝓝 0]
      (fun r : ℝ ↦
        cutPhi ((t + EuclideanSpace.single k r) 0 /
            ((t + EuclideanSpace.single k r) 0 + (t + EuclideanSpace.single k r) 2)) *
          cutPhi ((t + EuclideanSpace.single k r) 1 /
            ((t + EuclideanSpace.single k r) 1 + (t + EuclideanSpace.single k r) 2)) *
          ((t + EuclideanSpace.single k r) 2 *
            smoothHat h (t + EuclideanSpace.single k r))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ht2] with r hr
    have hr2 : 0 < (t + EuclideanSpace.single k r) 2 := by
      have hr_abs : |r| < t 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hr
      simp only [PiLp.add_apply, PiLp.single_apply]
      split_ifs
      · linarith [neg_abs_le r]
      · simpa using ht2
    rw [smoothChi_of_pos h hr2]; ring
  have hsingle : ∀ m : Fin 3, t + EuclideanSpace.single m 0 = t := fun m ↦ by
    apply vec3_ext <;> simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  rcases fin3_cases k with rfl | rfl | rfl
  · have hq0 : HasDerivAt (fun r : ℝ ↦ (t 0 + r) / ((t 0 + r) + t 2))
        (t 2 / (t 0 + t 2) ^ 2) 0 :=
      (((hasDerivAt_id 0).const_add (t 0)).div
        (((hasDerivAt_id 0).const_add (t 0)).add_const (t 2)) (by simpa using ht02.ne')).congr_deriv
        (by simp only [id_eq]; ring)
    have hprod := (((hasDerivAt_cutPhi_of_eq (x := t 0 / (t 0 + t 2)) (by simp)).comp 0 hq0).mul
      (hasDerivAt_const 0 (cutPhi (t 1 / (t 1 + t 2))))).mul hP
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp
    · simp only [Pi.mul_apply, Function.comp_def, add_zero, mul_zero, hsingle]
      rw [smoothChiDeriv_of_pos h 0 ht2]; ring
  · have hq1 : HasDerivAt (fun r : ℝ ↦ (t 1 + r) / ((t 1 + r) + t 2))
        (t 2 / (t 1 + t 2) ^ 2) 0 :=
      (((hasDerivAt_id 0).const_add (t 1)).div
        (((hasDerivAt_id 0).const_add (t 1)).add_const (t 2)) (by simpa using ht12.ne')).congr_deriv
        (by simp only [id_eq]; ring)
    have hprod := ((hasDerivAt_const 0 (cutPhi (t 0 / (t 0 + t 2)))).mul
      ((hasDerivAt_cutPhi_of_eq (x := t 1 / (t 1 + t 2)) (by simp)).comp 0 hq1)).mul hP
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp
    · simp only [Pi.mul_apply, Function.comp_def, add_zero, zero_mul, hsingle]
      rw [smoothChiDeriv_of_pos h 1 ht2]; ring
  · have hq0 : HasDerivAt (fun r : ℝ ↦ t 0 / (t 0 + (t 2 + r)))
        (-(t 0) / (t 0 + t 2) ^ 2) 0 :=
      ((hasDerivAt_const 0 (t 0)).div (((hasDerivAt_id 0).const_add (t 2)).const_add (t 0))
        (by simpa using ht02.ne')).congr_deriv (by simp only [id_eq]; ring)
    have hq1 : HasDerivAt (fun r : ℝ ↦ t 1 / (t 1 + (t 2 + r)))
        (-(t 1) / (t 1 + t 2) ^ 2) 0 :=
      ((hasDerivAt_const 0 (t 1)).div (((hasDerivAt_id 0).const_add (t 2)).const_add (t 1))
        (by simpa using ht12.ne')).congr_deriv (by simp only [id_eq]; ring)
    have hprod := (((hasDerivAt_cutPhi_of_eq (x := t 0 / (t 0 + t 2)) (by simp)).comp 0 hq0).mul
      ((hasDerivAt_cutPhi_of_eq (x := t 1 / (t 1 + t 2)) (by simp)).comp 0 hq1)).mul hP
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp
    · simp only [Pi.mul_apply, Function.comp_def, add_zero, hsingle]
      rw [smoothChiDeriv_of_pos h 2 ht2]; ring

theorem isC1On_smoothChi {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) :
    IsC1On (nonnegOrthant 3) (smoothChi h) :=
  ⟨nonnegOrthant_subset_closure_interior 3, continuousOn_smoothChi hh.2.1,
    smoothChiDeriv h, continuousOn_smoothChiDeriv hh,
    fun _ ht k ↦ hasDerivAt_smoothChi_interior hh.2.1 ht k⟩

theorem extPartialDeriv_smoothChi {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) (k : Fin 3)
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ nonnegOrthant 3) :
    extPartialDeriv (nonnegOrthant 3) (smoothChi h) k t = smoothChiDeriv h k t :=
  extPartialDeriv_eq_of_continuousOn (nonnegOrthant_subset_closure_interior 3)
    (continuousOn_smoothChiDeriv hh) (fun _ hx m ↦ hasDerivAt_smoothChi_interior hh.2.1 hx m) ht

theorem tendsto_extPartialDeriv_smoothChi_at_t2_zero {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) :
    (∀ m ∈ ({0, 1} : Finset (Fin 3)),
      Tendsto (extPartialDeriv (nonnegOrthant 3) (smoothChi h) m)
        (𝓝[nonnegOrthant 3 ∩ {t | 0 < t 2}] (vec3 t₀ t₁ 0)) (𝓝 0)) ∧
    Tendsto (extPartialDeriv (nonnegOrthant 3) (smoothChi h) 2)
      (𝓝[nonnegOrthant 3 ∩ {t | 0 < t 2}] (vec3 t₀ t₁ 0)) (𝓝 (h (vec2 t₀ t₁))) := by
  have hmem : vec3 t₀ t₁ 0 ∈ nonnegOrthant 3 := fun i ↦ by fin_cases i <;> simp [ht₀, ht₁]
  have hhc := (isC1On_smoothChi hh).continuousOn_extPartialDeriv
  have hsub : nonnegOrthant 3 ∩ {t : EuclideanSpace ℝ (Fin 3) | 0 < t 2} ⊆ nonnegOrthant 3 :=
    Set.inter_subset_left
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · have hval : extPartialDeriv (nonnegOrthant 3) (smoothChi h) m (vec3 t₀ t₁ 0) = 0 := by
      rw [extPartialDeriv_smoothChi hh m hmem, smoothChiDeriv_of_nonpos h m (by simp)]
      rcases Finset.mem_insert.mp hm with rfl | hm1
      · rfl
      · rw [Finset.mem_singleton.mp hm1]
    have htend :=
      (hhc m (vec3 t₀ t₁ 0) hmem).tendsto.mono_left (nhdsWithin_mono (vec3 t₀ t₁ 0) hsub)
    rwa [hval] at htend
  · have hval :
        extPartialDeriv (nonnegOrthant 3) (smoothChi h) 2 (vec3 t₀ t₁ 0) = h (vec2 t₀ t₁) := by
      rw [extPartialDeriv_smoothChi hh 2 hmem, smoothChiDeriv_of_nonpos h 2 (by simp)]
      simp
    have htend :=
      (hhc 2 (vec3 t₀ t₁ 0) hmem).tendsto.mono_left (nhdsWithin_mono (vec3 t₀ t₁ 0) hsub)
    rwa [hval] at htend

private theorem extPartialDeriv_smoothChi_zero_face {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) {t : EuclideanSpace ℝ (Fin 3)}
    (ht : t ∈ nonnegOrthant 3) (hz : t 0 = 0 ∨ t 1 = 0) (k : Fin 3) :
    extPartialDeriv (nonnegOrthant 3) (smoothChi h) k t = 0 := by
  rw [extPartialDeriv_smoothChi hh k ht]
  by_cases htp : 0 < t 2
  · rw [smoothChiDeriv_of_pos h k htp]
    rcases hz with h0 | h1
    · rcases fin3_cases k with rfl | rfl | rfl <;> simp [h0]
    · rcases fin3_cases k with rfl | rfl | rfl <;> simp [h1]
  · rw [smoothChiDeriv_of_nonpos h k (not_lt.mp htp)]
    rcases fin3_cases k with rfl | rfl | rfl
    · rfl
    · rfl
    · exact smoothChiDeriv_t2_eq_zero_of_zero_coord hh ht hz

/-- Explicit convolution smoothing theorem on $\mathbb{R}_+^3$: `smoothChi h` belongs to
$C_0^1(\mathbb{R}_+^3)$ and satisfies all marginal and vertical derivative identities. -/
theorem convolution_smoothing_isC0OneOn {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) :
    IsC0OneOn (nonnegOrthant 3) (smoothChi h) ∧
    (∀ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ → 0 ≤ t₁ → 0 ≤ t₂ →
      (∀ m ∈ ({0, 1} : Finset (Fin 3)),
        extPartialDeriv (nonnegOrthant 3) (smoothChi h) m (vec3 0 t₁ t₂) = 0 ∧
        extPartialDeriv (nonnegOrthant 3) (smoothChi h) m (vec3 t₀ 0 t₂) = 0 ∧
        extPartialDeriv (nonnegOrthant 3) (smoothChi h) m (vec3 t₀ t₁ 0) = 0) ∧
      extPartialDeriv (nonnegOrthant 3) (smoothChi h) 2 (vec3 t₀ t₁ 0) = h (vec2 t₀ t₁) ∧
      extPartialDeriv (nonnegOrthant 3) (smoothChi h) 2 (vec3 0 t₁ t₂) = 0 ∧
      extPartialDeriv (nonnegOrthant 3) (smoothChi h) 2 (vec3 t₀ 0 t₂) = 0) := by
  refine ⟨⟨isClosed_nonnegOrthant 3, isC1On_smoothChi hh,
    fun x hx ↦ smoothChi_eq_zero_of_mem_frontier h hx⟩, fun t₀ t₁ t₂ ht₀ ht₁ ht₂ ↦ ?_⟩
  have hmA : vec3 0 t₁ t₂ ∈ nonnegOrthant 3 := fun i ↦ by fin_cases i <;> simp [ht₁, ht₂]
  have hmB : vec3 t₀ 0 t₂ ∈ nonnegOrthant 3 := fun i ↦ by fin_cases i <;> simp [ht₀, ht₂]
  have hmC : vec3 t₀ t₁ 0 ∈ nonnegOrthant 3 := fun i ↦ by fin_cases i <;> simp [ht₀, ht₁]
  refine ⟨fun m hm ↦ ⟨extPartialDeriv_smoothChi_zero_face hh hmA (Or.inl (by simp)) m,
      extPartialDeriv_smoothChi_zero_face hh hmB (Or.inr (by simp)) m, ?_⟩, ?_,
    extPartialDeriv_smoothChi_zero_face hh hmA (Or.inl (by simp)) 2,
    extPartialDeriv_smoothChi_zero_face hh hmB (Or.inr (by simp)) 2⟩
  · rw [extPartialDeriv_smoothChi hh m hmC, smoothChiDeriv_of_nonpos h m (by simp)]
    rcases Finset.mem_insert.mp hm with rfl | hm1
    · rfl
    · rw [Finset.mem_singleton.mp hm1]
  · rw [extPartialDeriv_smoothChi hh 2 hmC, smoothChiDeriv_of_nonpos h 2 (by simp)]
    simp

/-- Convolution smoothing on the punctured nonnegative orthant $\mathbb{R}_+^3 \setminus \{0\}$:
`smoothChi h` belongs to $C^1(\mathbb{R}_+^3 \setminus \{0\})$, vanishes on
$(\mathbb{R}_+^3 \setminus \{0\}) \setminus (\mathbb{R}_+^3 \setminus \{0\})^\circ$ and on
each simplex edge $\Delta_{3,k}$, and satisfies all nonzero boundary derivative equations. -/
theorem convolution_smoothing_isC1On_punctured {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) :
    IsC1On (nonnegOrthantPunctured 3) (smoothChi h) ∧
    (∀ x ∈ nonnegOrthantPunctured 3 \ interior (nonnegOrthantPunctured 3), smoothChi h x = 0) ∧
    (∀ k : Fin 3, ∀ x ∈ unitSimplex3Edge k, smoothChi h x = 0) ∧
    (∀ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ → 0 ≤ t₁ → 0 ≤ t₂ →
      (∀ m ∈ ({0, 1} : Finset (Fin 3)),
        (vec3 0 t₁ t₂ ≠ 0 →
          extPartialDeriv (nonnegOrthantPunctured 3) (smoothChi h) m (vec3 0 t₁ t₂) = 0) ∧
        (vec3 t₀ 0 t₂ ≠ 0 →
          extPartialDeriv (nonnegOrthantPunctured 3) (smoothChi h) m (vec3 t₀ 0 t₂) = 0) ∧
        (vec3 t₀ t₁ 0 ≠ 0 →
          extPartialDeriv (nonnegOrthantPunctured 3) (smoothChi h) m (vec3 t₀ t₁ 0) = 0)) ∧
      (vec3 t₀ t₁ 0 ≠ 0 →
        extPartialDeriv (nonnegOrthantPunctured 3) (smoothChi h) 2 (vec3 t₀ t₁ 0) =
          h (vec2 t₀ t₁)) ∧
      (vec3 0 t₁ t₂ ≠ 0 →
        extPartialDeriv (nonnegOrthantPunctured 3) (smoothChi h) 2 (vec3 0 t₁ t₂) = 0) ∧
      (vec3 t₀ 0 t₂ ≠ 0 →
        extPartialDeriv (nonnegOrthantPunctured 3) (smoothChi h) 2 (vec3 t₀ 0 t₂) = 0)) := by
  have hmain := convolution_smoothing_isC0OneOn hh
  have hc1_3 := hmain.1.2.1
  have hc1_p : IsC1On (nonnegOrthantPunctured 3) (smoothChi h) :=
    hc1_3.mono Set.sdiff_subset (nonnegOrthantPunctured_subset_closure_interior 3)
  refine ⟨hc1_p, fun x hx ↦ ?_, fun k x hx ↦ ?_, fun t₀ t₁ t₂ ht₀ ht₁ ht₂ ↦ ?_⟩
  · rw [nonnegOrthantPunctured_diff_interior] at hx
    exact hmain.1.2.2 x (frontier_nonnegOrthant 3 ▸ ⟨hx.1.1, hx.2⟩)
  · exact hmain.1.2.2 x (frontier_nonnegOrthant 3 ▸ ⟨hx.1.1, k, hx.2⟩)
  · have hpts := hmain.2 t₀ t₁ t₂ ht₀ ht₁ ht₂
    have hmA : vec3 0 t₁ t₂ ∈ nonnegOrthant 3 := fun i ↦ by fin_cases i <;> simp [ht₁, ht₂]
    have hmB : vec3 t₀ 0 t₂ ∈ nonnegOrthant 3 := fun i ↦ by fin_cases i <;> simp [ht₀, ht₂]
    have hmC : vec3 t₀ t₁ 0 ∈ nonnegOrthant 3 := fun i ↦ by fin_cases i <;> simp [ht₀, ht₁]
    have hmono : ∀ {x : EuclideanSpace ℝ (Fin 3)} {q : Fin 3},
        x ∈ nonnegOrthant 3 → x ≠ 0 →
        extPartialDeriv (nonnegOrthantPunctured 3) (smoothChi h) q x =
          extPartialDeriv (nonnegOrthant 3) (smoothChi h) q x := fun hx hne ↦
      extPartialDeriv_mono Set.sdiff_subset hc1_3
        (nonnegOrthantPunctured_subset_closure_interior 3) _ ⟨hx, hne⟩
    refine ⟨fun m hm ↦ ⟨fun hne ↦ ?_, fun hne ↦ ?_, fun hne ↦ ?_⟩,
      fun hne ↦ ?_, fun hne ↦ ?_, fun hne ↦ ?_⟩
    · rw [hmono hmA hne]; exact (hpts.1 m hm).1
    · rw [hmono hmB hne]; exact (hpts.1 m hm).2.1
    · rw [hmono hmC hne]; exact (hpts.1 m hm).2.2
    · rw [hmono hmC hne]; exact hpts.2.1
    · rw [hmono hmA hne]; exact hpts.2.2.1
    · rw [hmono hmB hne]; exact hpts.2.2.2

/-- Existential convolution smoothing lemma on $\mathbb{R}_+^3$. -/
theorem exists_isC0OneOn_convolution {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsC0OneOn (nonnegOrthant 3) χ ∧
      (∀ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ → 0 ≤ t₁ → 0 ≤ t₂ →
        (∀ m ∈ ({0, 1} : Finset (Fin 3)),
          extPartialDeriv (nonnegOrthant 3) χ m (vec3 0 t₁ t₂) = 0 ∧
          extPartialDeriv (nonnegOrthant 3) χ m (vec3 t₀ 0 t₂) = 0 ∧
          extPartialDeriv (nonnegOrthant 3) χ m (vec3 t₀ t₁ 0) = 0) ∧
        extPartialDeriv (nonnegOrthant 3) χ 2 (vec3 t₀ t₁ 0) = h (vec2 t₀ t₁) ∧
        extPartialDeriv (nonnegOrthant 3) χ 2 (vec3 0 t₁ t₂) = 0 ∧
        extPartialDeriv (nonnegOrthant 3) χ 2 (vec3 t₀ 0 t₂) = 0) :=
  ⟨smoothChi h, convolution_smoothing_isC0OneOn hh⟩

/-- Existential convolution smoothing lemma on $\mathbb{R}_+^3 \setminus \{0\}$. -/
theorem exists_isC1On_convolution_punctured {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0ZeroOn (nonnegOrthant 2) h) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsC1On (nonnegOrthantPunctured 3) χ ∧
      (∀ x ∈ nonnegOrthantPunctured 3 \ interior (nonnegOrthantPunctured 3), χ x = 0) ∧
      (∀ k : Fin 3, ∀ x ∈ unitSimplex3Edge k, χ x = 0) ∧
      (∀ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ → 0 ≤ t₁ → 0 ≤ t₂ →
        (∀ m ∈ ({0, 1} : Finset (Fin 3)),
          (vec3 0 t₁ t₂ ≠ 0 →
            extPartialDeriv (nonnegOrthantPunctured 3) χ m (vec3 0 t₁ t₂) = 0) ∧
          (vec3 t₀ 0 t₂ ≠ 0 →
            extPartialDeriv (nonnegOrthantPunctured 3) χ m (vec3 t₀ 0 t₂) = 0) ∧
          (vec3 t₀ t₁ 0 ≠ 0 →
            extPartialDeriv (nonnegOrthantPunctured 3) χ m (vec3 t₀ t₁ 0) = 0)) ∧
        (vec3 t₀ t₁ 0 ≠ 0 →
          extPartialDeriv (nonnegOrthantPunctured 3) χ 2 (vec3 t₀ t₁ 0) = h (vec2 t₀ t₁)) ∧
        (vec3 0 t₁ t₂ ≠ 0 →
          extPartialDeriv (nonnegOrthantPunctured 3) χ 2 (vec3 0 t₁ t₂) = 0) ∧
        (vec3 t₀ 0 t₂ ≠ 0 →
          extPartialDeriv (nonnegOrthantPunctured 3) χ 2 (vec3 t₀ 0 t₂) = 0)) :=
  ⟨smoothChi h, convolution_smoothing_isC1On_punctured hh⟩

end SmoothChi

/-! ### 5. Non-Vacuity Benchmark Witness -/

section Benchmark

/-- Concrete non-degenerate witness: applying `smoothChi` to `h(x) = x₀ x₁ ∈ C₀(ℝ₊²)` yields
a genuine `C₀¹(ℝ₊³)` function with vertical derivative `2` at `(1, 2, 0)`. -/
theorem smoothChi_prod_benchmark :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 * x 1
    IsC0ZeroOn (nonnegOrthant 2) h ∧
      IsC0OneOn (nonnegOrthant 3) (smoothChi h) ∧
      extPartialDeriv (nonnegOrthant 3) (smoothChi h) 2 (vec3 1 2 0) = 2 := by
  intro h
  have hcont : Continuous h :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.mul
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous
  have hh : IsC0ZeroOn (nonnegOrthant 2) h := by
    refine ⟨isClosed_nonnegOrthant 2, hcont.continuousOn, fun x hx ↦ ?_⟩
    rw [frontier_nonnegOrthant] at hx
    obtain ⟨_, k, hk⟩ := hx
    fin_cases k <;> dsimp at hk <;> simp [h, hk]
  have hconv := convolution_smoothing_isC0OneOn hh
  refine ⟨hh, hconv.1, ?_⟩
  have hval := (hconv.2 1 2 0 zero_le_one (by norm_num) le_rfl).2.1
  simpa [h] using hval

end Benchmark

end Papers.arxiv_2308_15201
