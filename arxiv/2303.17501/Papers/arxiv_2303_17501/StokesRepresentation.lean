module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Brown, "An estimate arising in
   scattering theory", arXiv:2303.17501, https://arxiv.org/abs/2303.17501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17501.ComplexStokes

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2303_17501.PrincipalValueLimit
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Pompeiu.Disc.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Stokes Representation of the Planar Scattering Operator

This module formalizes the three-term principal-value and boundary decomposition of the planar
scattering operator $AB$ on bounded Lipschitz domains, together with explicit unit-disc evaluations
and counterexamples refuting the $-\pi$ sign in the source formula, in Lean with standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_17501.stokesTermITrunc`, `Papers.arxiv_2303_17501.stokesTermI`,
  `Papers.arxiv_2303_17501.stokesTermII`, `Papers.arxiv_2303_17501.stokesTermIISource`,
  `Papers.arxiv_2303_17501.stokesTermIII`: the three terms in the Stokes decomposition of
  $-8i\pi^2 AB u(z)$ (plus the source-sign variant of term $II$).
* `Papers.arxiv_2303_17501.stokes_representation_abOperator`,
  `Papers.arxiv_2303_17501.ae_stokes_representation_abOperator`: principal-value convergence and
  pointwise / almost-everywhere Stokes representation of $-8i\pi^2 AB u(z)$.
* `Papers.arxiv_2303_17501.isBounded_and_isLipschitzDomain_unitDisc`,
  `Papers.arxiv_2303_17501.innerConjCauchy_unitDisc_const_one`,
  `Papers.arxiv_2303_17501.not_wirtingerDeriv_innerConjCauchy_neg_pi_unitDisc`,
  `Papers.arxiv_2303_17501.not_stokes_representation_source_sign_unitDisc`: unit-disc domain
  witness, explicit evaluation, and smooth counterexamples to the $-\pi$ sign.

## Source correspondence

* `main.tex` (`arXiv:2303.17501`):
  * `\label{OpRep}`: `stokesTermI`, `stokesTermII`, `stokesTermIII`,
    `stokes_representation_abOperator`, `ae_stokes_representation_abOperator`.

## Formalization Notes

* In `arXiv:2303.17501`, the display following `\label{OpRep}` writes
  $\frac{\partial}{\partial\zeta} \int_\Omega \frac{u(w) e^{kw - \bar k \bar w}}{\bar\zeta - \bar w}
  \,dm(w) = -\pi u(\zeta) 1_\Omega(\zeta) e^{k\zeta - \bar k \bar\zeta}$ and puts a $-\pi$
  coefficient in front of term $II$ of `\label{OpRep}`. Because
  $\frac{\partial}{\partial\bar\zeta} \int_{\mathbb{C}} \frac{g(w)}{\zeta - w}\,dm(w) =
  +\pi g(\zeta)$, complex conjugation yields $+\pi$ rather than $-\pi$; this is verified by
  `wirtingerDeriv_innerConjCauchy_of_tsupport_subset` and `stokes_representation_abOperator`, and
  the $-\pi$ sign is refuted on the unit disc by
  `not_wirtingerDeriv_innerConjCauchy_neg_pi_unitDisc` and
  `not_stokes_representation_source_sign_unitDisc`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_17501

/-! ### 3. Decomposition Terms and Stokes Representation of `AB` -/

/-- Truncated principal-value singular integral at radius `ε > 0` for term `I`:
$$\int_{\Omega \setminus \overline{B(z, \varepsilon)}} (-2i)
  \frac{e^{-k\zeta + \bar k \bar\zeta}}{(z - \zeta)^2}
  \left(\int_\Omega \frac{u(w) e^{kw - \bar k \bar w}}{\bar\zeta - \bar w}\,dm(w)\right)
  dm(\zeta).$$
-/
def stokesTermITrunc (Ω : Set ℂ) (k : ℂ) (u : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  ∫ ζ in Ω \ closedBall z ε,
    (-2 * Complex.I) *
      (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k (Ω.indicator u) ζ)

theorem stokesTermITrunc_def (Ω : Set ℂ) (k : ℂ) (u : ℂ → ℂ) (ε : ℝ) (z : ℂ) :
    stokesTermITrunc Ω k u ε z =
      ∫ ζ in Ω \ closedBall z ε,
        (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ *
            innerConjCauchy k (Ω.indicator u) ζ) := by rfl

/-- Term `I` of the Stokes decomposition: the Cauchy principal value as `ε → 0⁺`
of `stokesTermITrunc Ω k u ε z` (`limUnder (𝓝[>] 0)`). -/
def stokesTermI (Ω : Set ℂ) (k : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ stokesTermITrunc Ω k u ε z)

theorem stokesTermI_def (Ω : Set ℂ) (k : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    stokesTermI Ω k u z = limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ stokesTermITrunc Ω k u ε z) := by rfl

/-- Term `II` of the Stokes decomposition (with the mathematically valid `+π` fundamental-solution
sign from $\partial_\zeta \int (\bar\zeta - \bar w)^{-1} g(w)\,dm(w) = +\pi g(\zeta)$):
$$II(z) = +\pi \int_\Omega (-2i) \frac{u(\zeta)}{z - \zeta}\,dm(\zeta).$$ -/
def stokesTermII (Ω : Set ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * ∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * u ζ)

theorem stokesTermII_def (Ω : Set ℂ) (u : ℂ → ℂ) (z : ℂ) :
    stokesTermII Ω u z = (Real.pi : ℂ) * ∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * u ζ) := by rfl

/-- Term `II` written with the `-π` sign appearing in `arXiv:2303.17501`:
`stokesTermIISource Ω u z = -stokesTermII Ω u z`. -/
def stokesTermIISource (Ω : Set ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(Real.pi : ℂ) * ∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * u ζ)

theorem stokesTermIISource_def (Ω : Set ℂ) (u : ℂ → ℂ) (z : ℂ) :
    stokesTermIISource Ω u z =
      -(Real.pi : ℂ) * ∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * u ζ) := by rfl

@[simp] theorem stokesTermIISource_eq_neg (Ω : Set ℂ) (u : ℂ → ℂ) (z : ℂ) :
    stokesTermIISource Ω u z = -stokesTermII Ω u z := by
  rw [stokesTermIISource_def, stokesTermII_def, neg_mul]

/-- Term `III` of the Stokes decomposition: the negative boundary integral
$$III(z) = -\int_{\partial\Omega} \frac{e^{-k\zeta + \bar k \bar\zeta}}{z - \zeta}
  \left(\int_\Omega \frac{u(w) e^{kw - \bar k \bar w}}{\bar\zeta - \bar w}\,dm(w)\right)
  d\bar\zeta.$$
-/
def stokesTermIII (Ω : Set ℂ) (k : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  -boundaryIntegralDBar Ω
    (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k (Ω.indicator u) ζ))

theorem stokesTermIII_def (Ω : Set ℂ) (k : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    stokesTermIII Ω k u z =
      -boundaryIntegralDBar Ω
        (fun ζ ↦ scatteringPhase (-k) ζ *
          ((z - ζ)⁻¹ * innerConjCauchy k (Ω.indicator u) ζ)) := by rfl


/-- **Cauchy principal-value convergence and Stokes representation for smooth data** (with the
mathematically valid `+π` sign on term `II`).
Let `Ω ⊆ ℂ` be a bounded Lipschitz domain, `k ≠ 0`, and `u : ℂ → ℂ` be a `C¹` function
(such as any test function $u \in C_c^\infty(\mathbb{R}^2)$ as in `arXiv:2303.17501`). For every
`z ∉ frontier Ω`, the Cauchy principal-value limit defining `stokesTermI Ω k u z` exists and
`-8 * I * π^2 * abOperator Ω k u z = k⁻¹ * (stokesTermI Ω k u z + stokesTermII Ω u z +
stokesTermIII Ω k u z)`. -/
theorem stokes_representation_abOperator {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    {z : ℂ} (hz : z ∉ frontier Ω) :
    (∃ L : ℂ, Tendsto (fun ε : ℝ ↦ stokesTermITrunc Ω k u ε z) (𝓝[>] 0) (𝓝 L)) ∧
    (-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z =
      k⁻¹ * (stokesTermI Ω k u z + stokesTermII Ω u z + stokesTermIII Ω k u z) := by
  suffices hmain : Tendsto (fun ε : ℝ ↦ stokesTermITrunc Ω k u ε z) (𝓝[>] 0)
      (𝓝 (k * ((-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z) -
        stokesTermII Ω u z - stokesTermIII Ω k u z)) by
    refine ⟨⟨_, hmain⟩, ?_⟩
    rw [stokesTermI_def, hmain.limUnder_eq]
    have hcancel : k * ((-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z) -
        stokesTermII Ω u z - stokesTermIII Ω k u z + stokesTermII Ω u z +
        stokesTermIII Ω k u z =
        k * ((-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z) := by ring
    rw [hcancel, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  have hK : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  obtain ⟨R_Ω, hR_Ω⟩ := hΩ_bdd.closure.subset_closedBall 0
  set R₀ : ℝ := max (max R_Ω ‖z‖) 1 + 2
  have hR₀_pos : 0 < R₀ := by positivity
  have hcl_sub_R₀ : closure Ω ⊆ closedBall 0 (R₀ - 1) := fun w hw ↦ by
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖w‖ ≤ R_Ω := by simpa using hR_Ω hw
    have h2 : R_Ω ≤ max (max R_Ω ‖z‖) 1 := (le_max_left _ _).trans (le_max_left _ _)
    dsimp [R₀]; linarith
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
      (closedBall z (2 * δ) ⊆ Ω ∨ Disjoint (closedBall z (2 * δ)) (closure Ω)) := by
    by_cases hzΩ : z ∈ Ω
    · obtain ⟨r, hr_pos, hrΩ⟩ := Metric.isOpen_iff.mp hΩ_lip.isOpen z hzΩ
      exact ⟨r / 3, by positivity, Or.inl ((closedBall_subset_ball (by linarith)).trans hrΩ)⟩
    · have hz_ncl : z ∉ closure Ω := by
        rw [closure_eq_self_union_frontier]; exact fun h ↦ h.elim hzΩ hz
      obtain ⟨r, hr_pos, hr_compl⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hz_ncl
      refine ⟨r / 3, by positivity, Or.inr (Set.disjoint_left.mpr fun w hw hcl ↦ ?_)⟩
      exact hr_compl (closedBall_subset_ball (by linarith) hw) hcl
  obtain ⟨δ, hδ_pos, hδ_dich⟩ := hδ_exists
  let v : ℂ → ℂ := Ω.indicator u
  have hv_split : ∃ v₁ v₂ : ℂ → ℂ,
      v = v₁ + v₂ ∧ HasCompactSupport v₁ ∧ ContDiff ℝ 1 v₁ ∧
      (∀ w ∈ ball z δ, v₂ w = 0) ∧
      Function.support v₂ ⊆ closedBall 0 (R₀ - 1) ∧
      MemLp v₂ 4 volume ∧ Integrable v₂ := by
    obtain ⟨M_u, hM_u⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
    have hv_asm : AEStronglyMeasurable v volume :=
      hu.continuous.aestronglyMeasurable.indicator hΩ_lip.isOpen.measurableSet
    have hv_supp : Function.support v ⊆ closedBall 0 (R₀ - 1) :=
      Set.support_indicator_subset.trans (subset_closure.trans hcl_sub_R₀)
    have hv_bd : ∀ w, ‖v w‖ ≤ (closedBall (0 : ℂ) (R₀ - 1)).indicator (fun _ ↦ max M_u 0) w :=
      fun w ↦ by
      by_cases hwΩ : w ∈ Ω
      · have hw_cb : w ∈ closedBall 0 (R₀ - 1) := hcl_sub_R₀ (subset_closure hwΩ)
        rw [Set.indicator_of_mem hw_cb]; dsimp only [v]; rw [Set.indicator_of_mem hwΩ]
        exact (hM_u w (subset_closure hwΩ)).trans (le_max_left _ _)
      · dsimp only [v]; rw [Set.indicator_of_notMem hwΩ, norm_zero]
        by_cases hw_cb : w ∈ closedBall (0 : ℂ) (R₀ - 1)
        · rw [Set.indicator_of_mem hw_cb]; positivity
        · rw [Set.indicator_of_notMem hw_cb]
    have hv_mem4 : MemLp v 4 volume := by
      refine MemLp.mono' ?_ hv_asm (Eventually.of_forall hv_bd)
      exact memLp_indicator_const 4 measurableSet_closedBall.nullMeasurableSet (max M_u 0)
        (Or.inr (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R₀ - 1)).ne)
    have hv_int : Integrable v :=
      Integrable.mono' ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R₀ - 1)).ne))
        hv_asm (Eventually.of_forall hv_bd)
    rcases hδ_dich with hcb_Ω | hcb_disj
    · let v₁ : ℂ → ℂ := fun w ↦ (radialPunctureBump z δ w : ℂ) * u w
      let v₂ : ℂ → ℂ := v - v₁
      have hv₁_cd : ContDiff ℝ 1 v₁ :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_radialPunctureBump z δ)).of_le
          (by simp)).mul hu
      have hv₁_supp : Function.support v₁ ⊆ closedBall z (2 * δ) := fun w hw ↦ by
        rw [mem_closedBall]; by_contra! hgt
        exact hw (by simp [v₁, radialPunctureBump_zero hδ_pos hgt.le])
      have hv₁_cpt : HasCompactSupport v₁ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (2 * δ)) hv₁_supp
      have hv₁_mem4 : MemLp v₁ 4 volume := hv₁_cd.continuous.memLp_of_hasCompactSupport hv₁_cpt
      have hv₁_int : Integrable v₁ := hv₁_cd.continuous.integrable_of_hasCompactSupport hv₁_cpt
      refine ⟨v₁, v₂, by ext w; simp [v₂], hv₁_cpt, hv₁_cd, fun w hw ↦ ?_, fun w hw ↦ ?_,
        hv_mem4.sub hv₁_mem4, hv_int.sub hv₁_int⟩
      · have hwΩ : w ∈ Ω := hcb_Ω (closedBall_subset_closedBall (by linarith)
          (ball_subset_closedBall hw))
        simp [v₂, v, v₁, Set.indicator_of_mem hwΩ,
          radialPunctureBump_one hδ_pos (ball_subset_closedBall hw)]
      · have hsub : Function.support v₂ ⊆ Function.support v ∪ Function.support v₁ :=
          Function.support_sub _ _
        rcases hsub hw with hw1 | hw2
        · exact hv_supp hw1
        · exact hcl_sub_R₀ (subset_closure (hcb_Ω (hv₁_supp hw2)))
    · refine ⟨0, v, (zero_add v).symm, HasCompactSupport.zero, contDiff_const,
        fun w hw ↦ ?_, hv_supp, hv_mem4, hv_int⟩
      have hw_nΩ : w ∉ Ω := fun hm ↦
        Set.disjoint_left.mp hcb_disj
          (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))
          (subset_closure hm)
      simp [v, Set.indicator_of_notMem hw_nΩ]
  obtain ⟨v₁, v₂, hv_eq, hv₁_cpt, hv₁_cd, hv₂_zero, hv₂_supp, hv₂_mem4, hv₂_int⟩ := hv_split
  have hint_inner_of_memLp4 {w : ℂ → ℂ} (hw4 : MemLp w 4 volume)
      (hws : Function.support w ⊆ closedBall 0 R₀) (ζ : ℂ) :
      Integrable (fun y ↦ (starRingEnd ℂ ζ - starRingEnd ℂ y)⁻¹ * scatteringPhase k y * w y) := by
    have : (4 : ℝ≥0∞).HolderConjugate ((4 / 3 : ℝ≥0) : ℝ≥0∞) := holderConjugate_four_fourThirds
    have hq_lt_two : ((4 / 3 : ℝ≥0) : ℝ≥0∞) < 2 := by
      rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.coe_lt_coe]; norm_num
    have hint_smul := TauCeti.integrable_sub_inv_smul_of_memLp
      (p := 4) (q := ((4 / 3 : ℝ≥0) : ℝ≥0∞)) hq_lt_two hw4 hws ζ
    have hm_ig : AEStronglyMeasurable
        (fun y ↦ (starRingEnd ℂ ζ - starRingEnd ℂ y)⁻¹ * scatteringPhase k y * w y) volume :=
      (((continuous_const.sub Complex.continuous_conj).measurable.inv.mul
        (contDiff_scatteringPhase k (n := 0)).continuous.measurable).aestronglyMeasurable)
        |>.mul hw4.aestronglyMeasurable
    refine Integrable.mono' hint_smul.norm hm_ig (Eventually.of_forall fun y ↦ ?_)
    simp only [smul_eq_mul, norm_mul, norm_scatteringPhase, mul_one, norm_inv, ← map_sub,
      Complex.norm_conj, le_rfl]
  have hv₁_supp_R₀ : Function.support v₁ ⊆ closedBall 0 R₀ := by
    have hv_s : Function.support v ⊆ closedBall 0 R₀ :=
      Set.support_indicator_subset.trans
        (subset_closure.trans (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith))))
    have hv₂_s : Function.support v₂ ⊆ closedBall 0 R₀ :=
      hv₂_supp.trans (closedBall_subset_closedBall (by linarith))
    have hv₁_eq : v₁ = v - v₂ := by rw [hv_eq]; simp
    rw [hv₁_eq]
    exact (Function.support_sub _ _).trans (union_subset hv_s hv₂_s)
  have hv₂_supp_R₀ : Function.support v₂ ⊆ closedBall 0 R₀ :=
    hv₂_supp.trans (closedBall_subset_closedBall (by linarith))
  have hv₁_mem4 : MemLp v₁ 4 volume := hv₁_cd.continuous.memLp_of_hasCompactSupport hv₁_cpt
  have hJ_add : ∀ ζ : ℂ, innerConjCauchy k v ζ =
      innerConjCauchy k v₁ ζ + innerConjCauchy k v₂ ζ := fun ζ ↦ by
    rw [hv_eq, innerConjCauchy_def, innerConjCauchy_def, innerConjCauchy_def,
      ← integral_add (hint_inner_of_memLp4 hv₁_mem4 hv₁_supp_R₀ ζ)
        (hint_inner_of_memLp4 hv₂_mem4 hv₂_supp_R₀ ζ)]
    congr 1; ext y; simp [mul_add]
  let C_ker : ℝ :=
    (eLpNorm (TauCeti.truncatedCauchyKernel (R₀ + R₀)) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume).toReal
  have hC_ker_nn : 0 ≤ C_ker := ENNReal.toReal_nonneg
  have hR₀_sub_lt : R₀ - 1 < R₀ := by linarith
  obtain ⟨ψ_box, hψ_box_cd, hψ_box_rng, hψ_box_one, hψ_box_cpt, hψ_box_tsupp⟩ :=
    (isCompact_closedBall (0 : ℂ) (R₀ - 1)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball hR₀_sub_lt)
  let m_cut : ℂ → ℂ := fun y ↦
    (((1 - radialPunctureBump z (δ / 2) y) * ψ_box y : ℝ) : ℂ)
  have hm_cut_cd : ContDiff ℝ ∞ m_cut :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub (contDiff_radialPunctureBump z (δ / 2))).mul hψ_box_cd)
  have hm_cut_cpt : HasCompactSupport m_cut := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun y hy ↦ ?_
    have hψ_ne : ψ_box y ≠ 0 := fun h0 ↦ hy (by simp [m_cut, h0])
    exact ball_subset_closedBall (hψ_box_tsupp (subset_tsupport _ hψ_ne))
  have hm_cut_norm_le : ∀ y, ‖m_cut y‖ ≤ 1 := fun y ↦ by
    dsimp only [m_cut]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h1 : |1 - radialPunctureBump z (δ / 2) y| ≤ 1 := by
      rw [abs_le]
      have ha := radialPunctureBump_nonneg z (δ / 2) y
      have hb := radialPunctureBump_le_one z (δ / 2) y
      constructor <;> linarith
    have hψ_mem : ψ_box y ∈ Icc (0 : ℝ) 1 := hψ_box_rng (mem_range_self y)
    have h2 : |ψ_box y| ≤ 1 := by rw [abs_of_nonneg hψ_mem.1]; exact hψ_mem.2
    calc |1 - radialPunctureBump z (δ / 2) y| * |ψ_box y|
        ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hm_cut_v₂ : ∀ y, m_cut y * v₂ y = v₂ y := fun y ↦ by
    by_cases hy0 : v₂ y = 0
    · simp [hy0]
    · have hy_cb : y ∈ closedBall 0 (R₀ - 1) := hv₂_supp hy0
      have hψ1 : ψ_box y = 1 := interior_subset (hψ_box_one hy_cb)
      have hy_nb : y ∉ ball z δ := fun hb ↦ hy0 (hv₂_zero y hb)
      have hdist : 2 * (δ / 2) ≤ dist y z := by
        have h := not_lt.mp (mt mem_ball.mpr hy_nb); linarith
      have hr0 : radialPunctureBump z (δ / 2) y = 0 :=
        radialPunctureBump_zero (half_pos hδ_pos) hdist
      simp [m_cut, hψ1, hr0]
  let J₂ : ℂ → ℂ := innerConjCauchy k v₂
  have hJ₂_cont_on : ContinuousOn J₂ (closedBall 0 R₀) := by
    rw [Metric.continuousOn_iff]
    intro ζ₀ hζ₀ η hη
    have hpos_eps : 0 < η / (3 * (C_ker + 1)) := div_pos hη (by positivity)
    obtain ⟨g, hg_cpt, hg_cd, hg_err⟩ :=
      hv₂_mem4.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hpos_eps
    let w : ℂ → ℂ := fun y ↦ m_cut y * g y
    have hw_cd : ContDiff ℝ 1 w := (hm_cut_cd.of_le (by simp)).mul (hg_cd.of_le (by simp))
    have hw_cpt : HasCompactSupport w := HasCompactSupport.mul_right hm_cut_cpt
    have hw_sub_mem : MemLp (v₂ - w) 4 volume :=
      hv₂_mem4.sub (hw_cd.continuous.memLp_of_hasCompactSupport hw_cpt)
    have hw_sub_supp : Function.support (v₂ - w) ⊆ closedBall 0 R₀ := by
      refine (Function.support_sub _ _).trans (union_subset hv₂_supp_R₀ fun y hy ↦ ?_)
      have hm_ne : m_cut y ≠ 0 := fun h0 ↦ hy (by simp [w, h0])
      have hψ_ne : ψ_box y ≠ 0 := fun h0 ↦ hm_ne (by simp [m_cut, h0])
      exact ball_subset_closedBall (hψ_box_tsupp (subset_tsupport _ hψ_ne))
    have hw_eLp : (eLpNorm (v₂ - w) 4 volume).toReal ≤ η / (3 * (C_ker + 1)) := by
      have hle_pt : ∀ y, ‖(v₂ - w) y‖ ≤ ‖(v₂ - g) y‖ := fun y ↦ by
        change ‖v₂ y - m_cut y * g y‖ ≤ ‖v₂ y - g y‖
        have hmv : v₂ y - m_cut y * g y = m_cut y * (v₂ y - g y) := by
          rw [mul_sub, hm_cut_v₂ y]
        rw [hmv, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hm_cut_norm_le y)
      have heLp_le : eLpNorm (v₂ - w) 4 volume ≤ ENNReal.ofReal (η / (3 * (C_ker + 1))) :=
        (eLpNorm_mono hw_sub_mem.aestronglyMeasurable hle_pt).trans hg_err
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
        (ENNReal.toReal_ofReal hpos_eps.le)
    have hsup : ∀ ζ ∈ closedBall 0 R₀, ‖J₂ ζ - innerConjCauchy k w ζ‖ ≤ η / 3 := by
      intro ζ hζ
      have hsub_J : J₂ ζ - innerConjCauchy k w ζ = innerConjCauchy k (v₂ - w) ζ := by
        dsimp only [J₂]
        rw [innerConjCauchy_def, innerConjCauchy_def, innerConjCauchy_def,
          ← integral_sub (hint_inner_of_memLp4 hv₂_mem4 hv₂_supp_R₀ ζ)
            (hint_inner_of_memLp4 (hw_cd.continuous.memLp_of_hasCompactSupport hw_cpt)
              (by intro y hy; have hm : m_cut y ≠ 0 := fun h0 ↦ hy (by simp [w, h0])
                  have hψ : ψ_box y ≠ 0 := fun h0 ↦ hm (by simp [m_cut, h0])
                  exact ball_subset_closedBall (hψ_box_tsupp (subset_tsupport _ hψ))) ζ)]
        congr 1; ext y; simp [mul_sub]
      rw [hsub_J]
      calc ‖innerConjCauchy k (v₂ - w) ζ‖
          ≤ C_ker * (eLpNorm (v₂ - w) 4 volume).toReal :=
            norm_innerConjCauchy_le_of_memLp_four hw_sub_mem hw_sub_supp hζ k
        _ ≤ C_ker * (η / (3 * (C_ker + 1))) :=
            mul_le_mul_of_nonneg_left hw_eLp hC_ker_nn
        _ ≤ (C_ker + 1) * (η / (3 * (C_ker + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos_eps.le
        _ = η / 3 := by field_simp [(by positivity : 0 < C_ker + 1).ne']
    have hcont_w := (contDiff_innerConjCauchy k hw_cpt hw_cd).continuous.continuousAt (x := ζ₀)
    obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ := Metric.continuousAt_iff.mp hcont_w (η / 3) (by positivity)
    refine ⟨δ_w, hδ_w_pos, fun ζ hζ hdist ↦ ?_⟩
    calc dist (J₂ ζ) (J₂ ζ₀)
        ≤ dist (J₂ ζ) (innerConjCauchy k w ζ) +
            dist (innerConjCauchy k w ζ) (innerConjCauchy k w ζ₀) +
            dist (innerConjCauchy k w ζ₀) (J₂ ζ₀) := dist_triangle4 _ _ _ _
      _ < η / 3 + η / 3 + η / 3 := by
          have h1 : dist (J₂ ζ) (innerConjCauchy k w ζ) ≤ η / 3 := by
            rw [dist_eq_norm]; exact hsup ζ hζ
          have h3 : dist (innerConjCauchy k w ζ₀) (J₂ ζ₀) ≤ η / 3 := by
            rw [dist_comm, dist_eq_norm]; exact hsup ζ₀ hζ₀
          linarith [hδ_w hdist]
      _ = η := by ring
  let target (w : ℂ → ℂ) : ℂ :=
    k * (∫ ζ in Ω, (-2 * Complex.I) *
        (((z - ζ)⁻¹ * innerConjCauchy k w ζ) * scatteringPhase (-k) ζ)) -
      (Real.pi : ℂ) * (∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * w ζ)) +
      boundaryIntegralDBar Ω
        (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k w ζ))
  have hlim_v₁ := tendsto_pv_ibp_of_smooth_source hΩ_bdd hΩ_lip hk hv₁_cpt hv₁_cd hz
  set r₀ : ℝ := min (δ / 4) (1 / 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hlim_v₂ : Tendsto (fun ε : ℝ ↦ ∫ ζ in Ω \ closedBall z ε,
        (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k v₂ ζ))
      (𝓝[>] 0) (𝓝 (target v₂)) := by
    have hloc_inv : IntegrableOn (fun ζ : ℂ ↦ ‖(z - ζ)⁻¹‖) Ω volume :=
      (((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact hK).mono_set
        subset_closure).norm
    set I_pole : ℝ := ∫ ζ in Ω, ‖(z - ζ)⁻¹‖
    have hI_pole_nn : 0 ≤ I_pole := integral_nonneg fun _ ↦ norm_nonneg _
    have hbdy_inv_bdd : ∃ B_fr : ℝ, 0 ≤ B_fr ∧ ∀ ζ ∈ frontier Ω, ‖(z - ζ)⁻¹‖ ≤ B_fr := by
      have hfr_cpt : IsCompact (frontier Ω) :=
        isCompact_of_isClosed_isBounded isClosed_frontier
          (hΩ_bdd.closure.subset frontier_subset_closure)
      have hcont_fr : ContinuousOn (fun ζ : ℂ ↦ (z - ζ)⁻¹) (frontier Ω) := by
        intro ζ hζ
        have hne : z - ζ ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hz (heq ▸ hζ))
        exact ((continuousAt_const.sub continuousAt_id).inv₀ hne).continuousWithinAt
      obtain ⟨B, hB⟩ := hfr_cpt.exists_bound_of_continuousOn hcont_fr
      exact ⟨max B 0, le_max_right _ _, fun ζ hζ ↦ (hB ζ hζ).trans (le_max_left _ _)⟩
    obtain ⟨B_fr, hB_fr_nn, hB_fr⟩ := hbdy_inv_bdd
    have hfin_fr := euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomain_complex
      hΩ_bdd hΩ_lip
    set M_fr : ℝ := (μHE[1] : Measure ℂ).real (frontier Ω)
    have hM_fr_nn : 0 ≤ M_fr := measureReal_nonneg
    obtain ⟨L_ph, hL_ph⟩ := ((contDiff_scatteringPhase (-k) (n := 1)).contDiffOn
      (s := closedBall z r₀)).exists_lipschitzOnWith one_ne_zero (convex_closedBall z r₀)
      (isCompact_closedBall z r₀)
    have hL1_le_L4 {h : ℂ → ℂ} (hh4 : MemLp h 4 volume)
        (hhs : Function.support h ⊆ closedBall 0 R₀) :
        Integrable h ∧ ∫ y, ‖h y‖ ≤
          (eLpNorm ((closedBall (0 : ℂ) R₀).indicator (fun _ ↦ (1 : ℝ)))
            ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume).toReal * (eLpNorm h 4 volume).toReal := by
      have : ((4 / 3 : ℝ≥0) : ℝ≥0∞).HolderConjugate 4 := holderConjugate_four_fourThirds.symm
      let ind : ℂ → ℝ := (closedBall (0 : ℂ) R₀).indicator (fun _ ↦ (1 : ℝ))
      have hind_mem : MemLp ind ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume :=
        memLp_indicator_const ((4 / 3 : ℝ≥0) : ℝ≥0∞) measurableSet_closedBall.nullMeasurableSet
          (1 : ℝ) (Or.inr (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R₀)).ne)
      have hprod := hind_mem.norm.integrable_mul hh4.norm
      have hpt_eq : ∀ y : ℂ, ‖h y‖ = ‖ind y‖ * ‖h y‖ := fun y ↦ by
        by_cases hy : h y = 0
        · simp [hy]
        · dsimp only [ind]; rw [Set.indicator_of_mem (hhs hy)]; simp
      have hhh_int : Integrable h :=
        Integrable.mono' hprod hh4.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ (hpt_eq y).le.trans (by simp))
      refine ⟨hhh_int, ?_⟩
      have hint_eq : ∫ y, ‖h y‖ = ∫ y, ‖h y‖ * ‖ind y‖ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          change ‖h y‖ = ‖h y‖ * ‖ind y‖
          rw [mul_comm]; exact hpt_eq y)
      rw [hint_eq]
      have hconj_real : (4 : ℝ).HolderConjugate (4 / 3 : ℝ) := by
        rw [Real.holderConjugate_iff]; norm_num
      have hle_lint := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_real
        hh4.aestronglyMeasurable.eNorm hind_mem.aestronglyMeasurable.eNorm
      have he1 : (∫⁻ y, ‖h y‖ₑ ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) = eLpNorm h 4 volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hh4.aestronglyMeasurable]
        norm_num
      have he2 : (∫⁻ y, ‖ind y‖ₑ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) =
          eLpNorm ind ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume := by
        have hne0 : ((4 / 3 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
          rw [ne_eq, ENNReal.coe_eq_zero]; norm_num
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.coe_ne_top
          hind_mem.aestronglyMeasurable]
        have htr : (((4 / 3 : ℝ≥0) : ℝ≥0∞)).toReal = (4 / 3 : ℝ) := by norm_num
        rw [htr]
      rw [he1, he2] at hle_lint
      have hnn : 0 ≤ᶠ[ae volume] fun y : ℂ ↦ ‖h y‖ * ‖ind y‖ :=
        Eventually.of_forall fun _ ↦ by positivity
      rw [integral_eq_lintegral_of_nonneg_ae hnn
        (hh4.norm.aestronglyMeasurable.mul hind_mem.norm.aestronglyMeasurable)]
      have hl_eq : (∫⁻ y, ENNReal.ofReal (‖h y‖ * ‖ind y‖)) = ∫⁻ y, ‖h y‖ₑ * ‖ind y‖ₑ := by
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      rw [hl_eq]
      calc (∫⁻ y, ‖h y‖ₑ * ‖ind y‖ₑ).toReal
          ≤ (eLpNorm h 4 volume * eLpNorm ind ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_lt_top hh4.eLpNorm_lt_top hind_mem.eLpNorm_lt_top).ne hle_lint
        _ = (eLpNorm ind ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume).toReal * (eLpNorm h 4 volume).toReal := by
            rw [ENNReal.toReal_mul, mul_comm]
    rw [Metric.tendsto_nhds]
    intro η hη
    set C_L1 : ℝ := (eLpNorm ((closedBall (0 : ℂ) R₀).indicator (fun _ ↦ (1 : ℝ)))
      ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume).toReal
    have hC_L1_nn : 0 ≤ C_L1 := ENNReal.toReal_nonneg
    set V_Ω : ℝ := volume.real (closure Ω)
    have hV_Ω_nn : 0 ≤ V_Ω := measureReal_nonneg
    set K_trunc : ℝ :=
      2 * r₀⁻¹ ^ 2 * V_Ω * C_ker +
      4 * Real.pi * r₀ * ((L_ph : ℝ) * C_ker + (δ / 4)⁻¹ ^ 2 * C_L1)
    set K_targ : ℝ :=
      2 * ‖k‖ * I_pole * C_ker +
      2 * Real.pi * (δ / 2)⁻¹ * C_L1 +
      B_fr * M_fr * C_ker
    set K_tot : ℝ := K_trunc + K_targ + 1
    have hK_tot_pos : 0 < K_tot := by positivity
    have heps_pos : 0 < η / (3 * K_tot) := div_pos hη (by positivity)
    obtain ⟨g, hg_cpt, hg_cd, hg_err⟩ :=
      hv₂_mem4.exist_eLpNorm_sub_le (by norm_num) (by norm_num) heps_pos
    let w : ℂ → ℂ := fun y ↦ m_cut y * g y
    have hw_cd : ContDiff ℝ 1 w := (hm_cut_cd.of_le (by simp)).mul (hg_cd.of_le (by simp))
    have hw_cpt : HasCompactSupport w := HasCompactSupport.mul_right hm_cut_cpt
    have hw_mem4 : MemLp w 4 volume := hw_cd.continuous.memLp_of_hasCompactSupport hw_cpt
    have hw_supp_R₀ : Function.support w ⊆ closedBall 0 R₀ := fun y hy ↦ by
      have hm : m_cut y ≠ 0 := fun h0 ↦ hy (by simp [w, h0])
      have hψ : ψ_box y ≠ 0 := fun h0 ↦ hm (by simp [m_cut, h0])
      exact ball_subset_closedBall (hψ_box_tsupp (subset_tsupport _ hψ))
    let Δw : ℂ → ℂ := v₂ - w
    have hΔw_mem4 : MemLp Δw 4 volume := hv₂_mem4.sub hw_mem4
    have hΔw_supp_R₀ : Function.support Δw ⊆ closedBall 0 R₀ :=
      (Function.support_sub _ _).trans (union_subset hv₂_supp_R₀ hw_supp_R₀)
    have hΔw_zero_half : ∀ y ∈ ball z (δ / 2), Δw y = 0 := fun y hy ↦ by
      have hv₂0 : v₂ y = 0 := hv₂_zero y (ball_subset_ball (by linarith) hy)
      have hm0 : m_cut y = 0 := by
        simp [m_cut, radialPunctureBump_one (half_pos hδ_pos) (ball_subset_closedBall hy)]
      simp [Δw, w, hv₂0, hm0]
    have hΔw_norm4 : (eLpNorm Δw 4 volume).toReal ≤ η / (3 * K_tot) := by
      have hle_pt : ∀ y, ‖Δw y‖ ≤ ‖(v₂ - g) y‖ := fun y ↦ by
        change ‖v₂ y - m_cut y * g y‖ ≤ ‖v₂ y - g y‖
        have hmv : v₂ y - m_cut y * g y = m_cut y * (v₂ y - g y) := by
          rw [mul_sub, hm_cut_v₂ y]
        rw [hmv, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hm_cut_norm_le y)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((eLpNorm_mono hΔw_mem4.aestronglyMeasurable hle_pt).trans hg_err))
        |>.trans_eq (ENNReal.toReal_ofReal heps_pos.le)
    obtain ⟨hΔw_int, hΔw_L1⟩ := hL1_le_L4 hΔw_mem4 hΔw_supp_R₀
    set N4 : ℝ := (eLpNorm Δw 4 volume).toReal
    have hN4_nn : 0 ≤ N4 := ENNReal.toReal_nonneg
    have hΔw_L1' : ∫ y, ‖Δw y‖ ≤ C_L1 * N4 := hΔw_L1
    have hΔJ_eq : ∀ ζ : ℂ,
        innerConjCauchy k v₂ ζ - innerConjCauchy k w ζ = innerConjCauchy k Δw ζ := fun ζ ↦ by
      rw [innerConjCauchy_def, innerConjCauchy_def, innerConjCauchy_def,
        ← integral_sub (hint_inner_of_memLp4 hv₂_mem4 hv₂_supp_R₀ ζ)
          (hint_inner_of_memLp4 hw_mem4 hw_supp_R₀ ζ)]
      congr 1; ext y; simp [Δw, mul_sub]
    have hΔJ_sup : ∀ ζ ∈ closedBall 0 R₀, ‖innerConjCauchy k Δw ζ‖ ≤ C_ker * N4 := fun ζ hζ ↦
      norm_innerConjCauchy_le_of_memLp_four hΔw_mem4 hΔw_supp_R₀ hζ k
    have hΔJ_cont_cl : ContinuousOn (innerConjCauchy k Δw) (closedBall 0 R₀) := by
      have hc : ContinuousOn (fun ζ ↦ J₂ ζ - innerConjCauchy k w ζ) (closedBall 0 R₀) :=
        hJ₂_cont_on.sub (contDiff_innerConjCauchy k hw_cpt hw_cd).continuous.continuousOn
      exact hc.congr fun ζ _ ↦ (hΔJ_eq ζ).symm
    -- Step A: Bound `‖target v₂ - target w‖ ≤ K_targ * N4`:
    have htarg_diff : ‖target v₂ - target w‖ ≤ K_targ * N4 := by
      have hint_t1 (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall 0 R₀)) :
          IntegrableOn (fun ζ ↦ (-2 * Complex.I) * (((z - ζ)⁻¹ * f ζ) * scatteringPhase (-k) ζ))
            Ω volume := by
        obtain ⟨Mf, hMf⟩ := (isCompact_closedBall 0 R₀).exists_bound_of_continuousOn hf
        have hm : AEStronglyMeasurable
            (fun ζ ↦ (-2 * Complex.I) * (((z - ζ)⁻¹ * f ζ) * scatteringPhase (-k) ζ))
            (volume.restrict Ω) := by
          refine AEStronglyMeasurable.const_mul (AEStronglyMeasurable.mul (AEStronglyMeasurable.mul
            ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) ?_)
            (contDiff_scatteringPhase (-k) (n := 0)).continuous.aestronglyMeasurable) _
          exact (hf.mono (subset_closure.trans
            (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith))))).aestronglyMeasurable
            hΩ_lip.isOpen.measurableSet
        refine Integrable.mono' (hloc_inv.const_mul (2 * max Mf 0)) hm ?_
        filter_upwards [ae_restrict_mem hΩ_lip.isOpen.measurableSet] with ζ hζ
        have hζR : ζ ∈ closedBall 0 R₀ :=
          (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith))) (subset_closure hζ)
        calc ‖(-2 * Complex.I) * (((z - ζ)⁻¹ * f ζ) * scatteringPhase (-k) ζ)‖
            = 2 * (‖(z - ζ)⁻¹‖ * ‖f ζ‖) := by
                rw [norm_mul (-2 * Complex.I), show ‖-2 * Complex.I‖ = 2 by simp,
                  norm_mul ((z - ζ)⁻¹ * f ζ), norm_scatteringPhase, mul_one, norm_mul]
          _ ≤ 2 * (‖(z - ζ)⁻¹‖ * max Mf 0) := by
              gcongr; exact (hMf ζ hζR).trans (le_max_left _ _)
          _ = 2 * max Mf 0 * ‖(z - ζ)⁻¹‖ := by ring
      have ht1_le : ‖k * (∫ ζ in Ω, (-2 * Complex.I) *
            (((z - ζ)⁻¹ * J₂ ζ) * scatteringPhase (-k) ζ)) -
          k * (∫ ζ in Ω, (-2 * Complex.I) *
            (((z - ζ)⁻¹ * innerConjCauchy k w ζ) * scatteringPhase (-k) ζ))‖ ≤
          2 * ‖k‖ * I_pole * C_ker * N4 := by
        rw [← mul_sub, ← integral_sub (hint_t1 J₂ hJ₂_cont_on)
          (hint_t1 _ (contDiff_innerConjCauchy k hw_cpt hw_cd).continuous.continuousOn),
          norm_mul]
        have h1 : ‖∫ ζ in Ω, ((-2 * Complex.I) * (((z - ζ)⁻¹ * J₂ ζ) * scatteringPhase (-k) ζ) -
            (-2 * Complex.I) * (((z - ζ)⁻¹ * innerConjCauchy k w ζ) * scatteringPhase (-k) ζ))‖ ≤
            ∫ ζ in Ω, (2 * C_ker * N4) * ‖(z - ζ)⁻¹‖ := by
          refine norm_integral_le_of_norm_le (hloc_inv.const_mul _) ?_
          filter_upwards [ae_restrict_mem hΩ_lip.isOpen.measurableSet] with ζ hζ
          have hζR : ζ ∈ closedBall 0 R₀ :=
            (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith))) (subset_closure hζ)
          have halg : (-2 * Complex.I) * (((z - ζ)⁻¹ * J₂ ζ) * scatteringPhase (-k) ζ) -
              (-2 * Complex.I) * (((z - ζ)⁻¹ * innerConjCauchy k w ζ) * scatteringPhase (-k) ζ) =
              (-2 * Complex.I) * ((z - ζ)⁻¹ * innerConjCauchy k Δw ζ * scatteringPhase (-k) ζ) := by
            rw [← hΔJ_eq ζ]; dsimp [J₂]; ring
          rw [halg]
          calc ‖(-2 * Complex.I) * ((z - ζ)⁻¹ * innerConjCauchy k Δw ζ * scatteringPhase (-k) ζ)‖
              = 2 * (‖(z - ζ)⁻¹‖ * ‖innerConjCauchy k Δw ζ‖) := by
                  rw [norm_mul (-2 * Complex.I), show ‖-2 * Complex.I‖ = 2 by simp,
                    norm_mul ((z - ζ)⁻¹ * innerConjCauchy k Δw ζ), norm_scatteringPhase, mul_one,
                    norm_mul]
            _ ≤ 2 * (‖(z - ζ)⁻¹‖ * (C_ker * N4)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hΔJ_sup ζ hζR) (norm_nonneg _)) zero_le_two
            _ = (2 * C_ker * N4) * ‖(z - ζ)⁻¹‖ := by ring
        rw [integral_const_mul] at h1
        calc ‖k‖ * ‖∫ ζ in Ω, _‖ ≤ ‖k‖ * ((2 * C_ker * N4) * I_pole) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = 2 * ‖k‖ * I_pole * C_ker * N4 := by ring
      have hint_t2 {f : ℂ → ℂ} (hf : Integrable f) (hf0 : ∀ y ∈ ball z (δ / 2), f y = 0) :
          IntegrableOn (fun ζ ↦ (-2 * Complex.I) * ((z - ζ)⁻¹ * f ζ)) Ω volume := by
        have hm : AEStronglyMeasurable
            (fun ζ ↦ (-2 * Complex.I) * ((z - ζ)⁻¹ * f ζ)) (volume.restrict Ω) :=
          AEStronglyMeasurable.const_mul
            (AEStronglyMeasurable.mul
              ((measurable_const.sub measurable_id).inv.aestronglyMeasurable)
              hf.aestronglyMeasurable.restrict) _
        refine Integrable.mono' (hf.norm.integrableOn.const_mul (2 * (δ / 2)⁻¹)) hm
          (Eventually.of_forall fun ζ ↦ ?_)
        by_cases hζb : ζ ∈ ball z (δ / 2)
        · simp [hf0 ζ hζb]
        · have hge : δ / 2 ≤ ‖z - ζ‖ := by
            have h := not_lt.mp (mt mem_ball.mpr hζb); rwa [dist_eq_norm, norm_sub_rev] at h
          calc ‖(-2 * Complex.I) * ((z - ζ)⁻¹ * f ζ)‖
              = 2 * (‖z - ζ‖⁻¹ * ‖f ζ‖) := by simp
            _ ≤ 2 * ((δ / 2)⁻¹ * ‖f ζ‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hge) (norm_nonneg _))
                  zero_le_two
            _ = 2 * (δ / 2)⁻¹ * ‖f ζ‖ := by ring
      have hw_zero_half : ∀ y ∈ ball z (δ / 2), w y = 0 := fun y hy ↦ by
        simp [w, m_cut, radialPunctureBump_one (half_pos hδ_pos) (ball_subset_closedBall hy)]
      have ht2_le : ‖(Real.pi : ℂ) * (∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ)) -
          (Real.pi : ℂ) * (∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * w ζ))‖ ≤
          2 * Real.pi * (δ / 2)⁻¹ * C_L1 * N4 := by
        rw [← mul_sub, ← integral_sub
          (hint_t2 hv₂_int fun y hy ↦ hv₂_zero y (ball_subset_ball (by linarith) hy))
          (hint_t2 (hw_cd.continuous.integrable_of_hasCompactSupport hw_cpt) hw_zero_half),
          norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have h1 : ‖∫ ζ in Ω, ((-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ) -
            (-2 * Complex.I) * ((z - ζ)⁻¹ * w ζ))‖ ≤
            ∫ ζ : ℂ, 2 * (δ / 2)⁻¹ * ‖Δw ζ‖ := by
          calc ‖∫ ζ in Ω, ((-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ) -
                (-2 * Complex.I) * ((z - ζ)⁻¹ * w ζ))‖
              ≤ ∫ ζ in Ω, 2 * (δ / 2)⁻¹ * ‖Δw ζ‖ := by
                refine norm_integral_le_of_norm_le (hΔw_int.norm.integrableOn.const_mul _)
                  (Eventually.of_forall fun ζ ↦ ?_)
                have halg : (-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ) -
                    (-2 * Complex.I) * ((z - ζ)⁻¹ * w ζ) =
                    (-2 * Complex.I) * ((z - ζ)⁻¹ * Δw ζ) := by dsimp [Δw]; ring
                rw [halg]
                by_cases hζb : ζ ∈ ball z (δ / 2)
                · simp [hΔw_zero_half ζ hζb]
                · have hge : δ / 2 ≤ ‖z - ζ‖ := by
                    have h := not_lt.mp (mt mem_ball.mpr hζb)
                    rwa [dist_eq_norm, norm_sub_rev] at h
                  calc ‖(-2 * Complex.I) * ((z - ζ)⁻¹ * Δw ζ)‖
                      = 2 * (‖z - ζ‖⁻¹ * ‖Δw ζ‖) := by simp
                    _ ≤ 2 * ((δ / 2)⁻¹ * ‖Δw ζ‖) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hge)
                            (norm_nonneg _)) zero_le_two
                    _ = 2 * (δ / 2)⁻¹ * ‖Δw ζ‖ := by ring
            _ ≤ ∫ ζ : ℂ, 2 * (δ / 2)⁻¹ * ‖Δw ζ‖ :=
                setIntegral_le_integral (hΔw_int.norm.const_mul _)
                  (Eventually.of_forall fun _ ↦ by positivity)
        rw [integral_const_mul] at h1
        calc Real.pi * ‖∫ ζ in Ω, _‖
            ≤ Real.pi * (2 * (δ / 2)⁻¹ * ∫ ζ, ‖Δw ζ‖) :=
              mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
          _ ≤ Real.pi * (2 * (δ / 2)⁻¹ * (C_L1 * N4)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hΔw_L1' (by positivity)) Real.pi_pos.le
          _ = 2 * Real.pi * (δ / 2)⁻¹ * C_L1 * N4 := by ring
      have hint_bdy (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall 0 R₀)) :
          IntegrableOn (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * f ζ) *
            (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))) (frontier Ω) μHE[1] := by
        obtain ⟨Mf, hMf⟩ := (isCompact_closedBall 0 R₀).exists_bound_of_continuousOn hf
        have hm : AEStronglyMeasurable
            (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * f ζ) *
              (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)))
            ((μHE[1] : Measure ℂ).restrict (frontier Ω)) := by
          refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul
            (contDiff_scatteringPhase (-k) (n := 0)).continuous.aestronglyMeasurable
            (AEStronglyMeasurable.mul
              ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) ?_))
            (measurable_const.mul (Complex.continuous_conj.measurable.comp
              (measurable_domainOuterNormal Ω))).aestronglyMeasurable
          exact (hf.mono (frontier_subset_closure.trans
            (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith))))).aestronglyMeasurable
            isClosed_frontier.measurableSet
        refine Integrable.mono' (integrableOn_const (C := B_fr * max Mf 0) hfin_fr.ne) hm ?_
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with ζ hζ
        have hζR : ζ ∈ closedBall 0 R₀ :=
          (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith)))
            (frontier_subset_closure hζ)
        have hν : ‖domainOuterNormal Ω ζ‖ ≤ 1 := by
          rw [domainOuterNormal_apply]
          by_cases hr : ζ ∈ TauCeti.reducedBoundary volume (⊤ : Opens ℂ) Ω
          · rw [TauCeti.outerNormalBorel_of_mem hr, TauCeti.norm_outerNormal hr]
          · rw [TauCeti.outerNormalBorel_of_notMem hr, norm_zero]; exact zero_le_one
        calc ‖scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * f ζ) *
              (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))‖
            = ‖(z - ζ)⁻¹‖ * ‖f ζ‖ * ‖domainOuterNormal Ω ζ‖ := by
                rw [norm_mul, norm_mul, norm_scatteringPhase, one_mul, norm_mul, norm_mul,
                  norm_neg, Complex.norm_I, one_mul, Complex.norm_conj]
          _ ≤ B_fr * max Mf 0 * 1 :=
              mul_le_mul (mul_le_mul (hB_fr ζ hζ) ((hMf ζ hζR).trans (le_max_left _ _))
                (norm_nonneg _) hB_fr_nn) hν (norm_nonneg _) (by positivity)
          _ = B_fr * max Mf 0 := mul_one _
      have ht3_le : ‖boundaryIntegralDBar Ω
            (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J₂ ζ)) -
          boundaryIntegralDBar Ω
            (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k w ζ))‖ ≤
          B_fr * M_fr * C_ker * N4 := by
        rw [boundaryIntegralDBar_def, boundaryIntegralDBar_def,
          ← integral_sub (hint_bdy J₂ hJ₂_cont_on)
            (hint_bdy _ (contDiff_innerConjCauchy k hw_cpt hw_cd).continuous.continuousOn)]
        have h1 : ‖∫ ζ in frontier Ω,
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J₂ ζ) *
                (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) -
              scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k w ζ) *
                (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))) ∂μHE[1]‖ ≤
            ∫ _ in frontier Ω, B_fr * C_ker * N4 ∂μHE[1] := by
          refine norm_integral_le_of_norm_le (integrableOn_const hfin_fr.ne) ?_
          filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with ζ hζ
          have hζR : ζ ∈ closedBall 0 R₀ :=
            (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith)))
              (frontier_subset_closure hζ)
          have hν : ‖domainOuterNormal Ω ζ‖ ≤ 1 := by
            rw [domainOuterNormal_apply]
            by_cases hr : ζ ∈ TauCeti.reducedBoundary volume (⊤ : Opens ℂ) Ω
            · rw [TauCeti.outerNormalBorel_of_mem hr, TauCeti.norm_outerNormal hr]
            · rw [TauCeti.outerNormalBorel_of_notMem hr, norm_zero]; exact zero_le_one
          have halg : scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J₂ ζ) *
                (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) -
              scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k w ζ) *
                (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) =
              scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k Δw ζ) *
                (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) := by
            rw [← hΔJ_eq ζ]; dsimp [J₂]; ring
          rw [halg]
          calc ‖scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k Δw ζ) *
                (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))‖
              = ‖(z - ζ)⁻¹‖ * ‖innerConjCauchy k Δw ζ‖ * ‖domainOuterNormal Ω ζ‖ := by
                rw [norm_mul, norm_mul, norm_scatteringPhase, one_mul, norm_mul, norm_mul,
                  norm_neg, Complex.norm_I, one_mul, Complex.norm_conj]
            _ ≤ B_fr * (C_ker * N4) * 1 :=
                mul_le_mul (mul_le_mul (hB_fr ζ hζ) (hΔJ_sup ζ hζR)
                  (norm_nonneg _) hB_fr_nn) hν (norm_nonneg _) (by positivity)
            _ = B_fr * C_ker * N4 := by ring
        rw [setIntegral_const, smul_eq_mul] at h1
        exact h1.trans_eq (by dsimp [M_fr]; ring)
      -- Combine `ht1_le`, `ht2_le`, `ht3_le`:
      have hsplit_t : target v₂ - target w =
          ((k * (∫ ζ in Ω, (-2 * Complex.I) * (((z - ζ)⁻¹ * J₂ ζ) * scatteringPhase (-k) ζ)) -
            k * (∫ ζ in Ω, (-2 * Complex.I) *
              (((z - ζ)⁻¹ * innerConjCauchy k w ζ) * scatteringPhase (-k) ζ))) -
          ((Real.pi : ℂ) * (∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ)) -
            (Real.pi : ℂ) * (∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * w ζ)))) +
          (boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J₂ ζ)) -
            boundaryIntegralDBar Ω
              (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k w ζ))) := by
        dsimp [target, J₂]; ring
      rw [hsplit_t]
      calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add_left (norm_sub_le _ _) _
        _ ≤ (2 * ‖k‖ * I_pole * C_ker * N4 + 2 * Real.pi * (δ / 2)⁻¹ * C_L1 * N4) +
              B_fr * M_fr * C_ker * N4 := add_le_add (add_le_add ht1_le ht2_le) ht3_le
        _ = K_targ * N4 := by dsimp [K_targ]; ring
    -- Step B: Uniform bound `‖Trunc(v₂, ε) - Trunc(w, ε)‖ ≤ K_trunc * N4` for all `0 < ε < r₀`!
    have htrunc_diff : ∀ {ε : ℝ}, 0 < ε → ε < r₀ →
        ‖(∫ ζ in Ω \ closedBall z ε,
            (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J₂ ζ)) -
          (∫ ζ in Ω \ closedBall z ε,
            (-2 * Complex.I) *
              (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k w ζ))‖ ≤
          K_trunc * N4 := by
      intro ε hε_pos hε_lt
      have hint_tr (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall 0 R₀)) :
          IntegrableOn (fun ζ ↦ (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * f ζ))
            (Ω \ closedBall z ε) volume := by
        have hcont : ContinuousOn (fun ζ ↦ (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * f ζ)) (closure Ω \ ball z ε) := by
          refine ContinuousOn.const_mul (ContinuousOn.mul (ContinuousOn.mul
            (contDiff_scatteringPhase (-k) (n := 0)).continuous.continuousOn ?_)
            (hf.mono (sdiff_subset.trans (hcl_sub_R₀.trans
              (closedBall_subset_closedBall (by linarith)))))) _
          intro y hy
          have hne : z - y ≠ 0 := fun h0 ↦
            hy.2 ((sub_eq_zero.mp h0).symm ▸ mem_ball_self hε_pos)
          exact (((continuousAt_const.sub continuousAt_id).pow 2).inv₀
            (pow_ne_zero 2 hne)).continuousWithinAt
        exact (hcont.integrableOn_compact (hK.diff isOpen_ball)).mono_set fun y hy ↦
          ⟨subset_closure hy.1, fun hb ↦ hy.2 (ball_subset_closedBall hb)⟩
      rw [← integral_sub (hint_tr J₂ hJ₂_cont_on)
        (hint_tr _ (contDiff_innerConjCauchy k hw_cpt hw_cd).continuous.continuousOn)]
      have hcongr_tr : (∫ ζ in Ω \ closedBall z ε,
          ((-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J₂ ζ) -
            (-2 * Complex.I) *
              (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k w ζ))) =
          (-2 * Complex.I) * ∫ ζ in Ω \ closedBall z ε,
            ((z - ζ) ^ 2)⁻¹ * (scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (hΩ_lip.isOpen.measurableSet.diff measurableSet_closedBall)
          fun ζ _ ↦ ?_
        rw [← hΔJ_eq ζ]; dsimp [J₂]; ring
      rw [hcongr_tr, norm_mul, show ‖-2 * Complex.I‖ = 2 by simp]
      -- Bound on `Ω \ closedBall z r₀`:
      have hfar_bound : ‖∫ ζ in Ω \ closedBall z r₀,
          ((z - ζ) ^ 2)⁻¹ * (scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ)‖ ≤
          r₀⁻¹ ^ 2 * V_Ω * C_ker * N4 := by
        have hint_c : IntegrableOn (fun _ : ℂ ↦ r₀⁻¹ ^ 2 * (C_ker * N4)) (closure Ω) volume :=
          integrableOn_const hK.measure_lt_top.ne
        calc ‖∫ ζ in Ω \ closedBall z r₀,
              ((z - ζ) ^ 2)⁻¹ * (scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ)‖
            ≤ ∫ ζ in Ω \ closedBall z r₀, r₀⁻¹ ^ 2 * (C_ker * N4) := by
              refine norm_integral_le_of_norm_le
                (hint_c.mono_set (sdiff_subset.trans subset_closure)) ?_
              filter_upwards [ae_restrict_mem
                (hΩ_lip.isOpen.measurableSet.diff measurableSet_closedBall)] with ζ hζ
              have hζR : ζ ∈ closedBall 0 R₀ :=
                (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith)))
                  (subset_closure hζ.1)
              have hgt : r₀ < ‖z - ζ‖ := by
                have h := not_le.mp (mt mem_closedBall.mpr hζ.2)
                rwa [dist_eq_norm, norm_sub_rev] at h
              rw [norm_mul, norm_mul, norm_scatteringPhase, one_mul, norm_inv, norm_pow, ← inv_pow]
              exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr₀_pos hgt.le) 2)
                (hΔJ_sup ζ hζR) (norm_nonneg _) (by positivity)
          _ ≤ ∫ _ in closure Ω, r₀⁻¹ ^ 2 * (C_ker * N4) :=
              setIntegral_mono_set hint_c (Eventually.of_forall fun _ ↦ by positivity)
                (Eventually.of_forall fun _ h ↦ subset_closure h.1)
          _ = r₀⁻¹ ^ 2 * V_Ω * C_ker * N4 := by
              rw [setIntegral_const, smul_eq_mul]; dsimp [V_Ω]; ring
      rcases hδ_dich with hcb_Ω | hcb_disj
      · -- Interior case: `closedBall z r₀ ⊆ closedBall z (2 * δ) ⊆ Ω`, split into
        -- `(Ω \ closedBall z r₀) ∪ (closedBall z r₀ \ closedBall z ε)`!
        have hr₀_Ω : closedBall z r₀ ⊆ Ω :=
          (closedBall_subset_closedBall (by dsimp [r₀]; linarith [min_le_left (δ / 4) (1 / 2)]))
            |>.trans hcb_Ω
        have hunion : Ω \ closedBall z ε =
            (Ω \ closedBall z r₀) ∪ (closedBall z r₀ \ closedBall z ε) := by
          ext ζ; simp only [Set.mem_sdiff, Set.mem_union, mem_closedBall]
          constructor
          · rintro ⟨hΩ, hnε⟩
            by_cases hr : dist ζ z ≤ r₀
            · exact Or.inr ⟨hr, hnε⟩
            · exact Or.inl ⟨hΩ, hr⟩
          · rintro (⟨hΩ, hnr⟩ | ⟨hr, hnε⟩)
            · exact ⟨hΩ, fun hle ↦ hnr (hle.trans hε_lt.le)⟩
            · exact ⟨hr₀_Ω hr, hnε⟩
        have hdisj_u : Disjoint (Ω \ closedBall z r₀) (closedBall z r₀ \ closedBall z ε) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
        have hint_all : IntegrableOn
            (fun ζ ↦ ((z - ζ) ^ 2)⁻¹ * (scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ))
            (Ω \ closedBall z ε) volume := by
          have hc : ContinuousOn
              (fun ζ ↦ ((z - ζ) ^ 2)⁻¹ * (scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ))
              (closure Ω \ ball z ε) := by
            refine ContinuousOn.mul ?_
              ((contDiff_scatteringPhase (-k) (n := 0)).continuous.continuousOn.mul
                (hΔJ_cont_cl.mono (sdiff_subset.trans (hcl_sub_R₀.trans
                  (closedBall_subset_closedBall (by linarith))))))
            intro y hy
            have hne : z - y ≠ 0 := fun h0 ↦
              hy.2 ((sub_eq_zero.mp h0).symm ▸ mem_ball_self hε_pos)
            exact (((continuousAt_const.sub continuousAt_id).pow 2).inv₀
              (pow_ne_zero 2 hne)).continuousWithinAt
          exact (hc.integrableOn_compact (hK.diff isOpen_ball)).mono_set fun y hy ↦
            ⟨subset_closure hy.1, fun hb ↦ hy.2 (ball_subset_closedBall hb)⟩
        have hsub1 : Ω \ closedBall z r₀ ⊆ Ω \ closedBall z ε := by
          rw [hunion]; exact subset_union_left
        have hsub2 : closedBall z r₀ \ closedBall z ε ⊆ Ω \ closedBall z ε := by
          rw [hunion]; exact subset_union_right
        have hsplit_u := setIntegral_union hdisj_u
          (measurableSet_closedBall.diff measurableSet_closedBall)
          (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)
        rw [← hunion] at hsplit_u
        rw [hsplit_u]
        -- Bound the inner annulus via `norm_setIntegral_annulus_inv_sq_le`!
        let Φ : ℂ → ℂ := fun ζ ↦
          (closedBall 0 R₀).indicator
            (fun y ↦ scatteringPhase (-k) y * innerConjCauchy k Δw y) ζ
        have hΦ_meas : AEStronglyMeasurable Φ volume :=
          (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
            (((contDiff_scatteringPhase (-k) (n := 0)).continuous.continuousOn.mul
              hΔJ_cont_cl).aestronglyMeasurable measurableSet_closedBall)
        have hcb_r₀_R₀ : closedBall z r₀ ⊆ closedBall 0 R₀ := fun ζ hζ ↦ by
          rw [mem_closedBall, dist_zero_right]
          have h1 : ‖ζ - z‖ ≤ 1 / 2 := by
            rw [← dist_eq_norm]
            exact (mem_closedBall.mp hζ).trans (min_le_right (δ / 4) (1 / 2))
          have h2 : ‖z‖ ≤ max (max R_Ω ‖z‖) 1 := (le_max_right _ _).trans (le_max_left _ _)
          have htr := norm_add_le z (ζ - z)
          have hz_add : z + (ζ - z) = ζ := by ring
          rw [hz_add] at htr; dsimp [R₀]; linarith
        have hΦ_eq_ann : ∫ ζ in closedBall z r₀ \ closedBall z ε,
            ((z - ζ) ^ 2)⁻¹ * (scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ) =
            ∫ ζ in closedBall z r₀ \ closedBall z ε, ((z - ζ) ^ 2)⁻¹ * Φ ζ := by
          refine setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_closedBall)
            fun ζ hζ ↦ ?_
          dsimp only [Φ]; rw [Set.indicator_of_mem (hcb_r₀_R₀ hζ.1)]
        have hΦ_lip : ∀ ζ ∈ closedBall z r₀,
            ‖Φ ζ - Φ z‖ ≤ ((L_ph : ℝ) * C_ker + (δ / 4)⁻¹ ^ 2 * C_L1) * N4 * ‖ζ - z‖ := by
          intro ζ hζ
          have hz_r₀ : z ∈ closedBall z r₀ := mem_closedBall_self hr₀_pos.le
          dsimp only [Φ]
          rw [Set.indicator_of_mem (hcb_r₀_R₀ hζ), Set.indicator_of_mem (hcb_r₀_R₀ hz_r₀)]
          have hsplit_Φ : scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ -
              scatteringPhase (-k) z * innerConjCauchy k Δw z =
              (scatteringPhase (-k) ζ - scatteringPhase (-k) z) * innerConjCauchy k Δw z +
              scatteringPhase (-k) ζ * (innerConjCauchy k Δw ζ - innerConjCauchy k Δw z) := by ring
          rw [hsplit_Φ]
          have h1 : ‖(scatteringPhase (-k) ζ - scatteringPhase (-k) z) *
              innerConjCauchy k Δw z‖ ≤ (L_ph : ℝ) * C_ker * N4 * ‖ζ - z‖ := by
            rw [norm_mul]
            have hl := hL_ph.dist_le_mul ζ hζ z hz_r₀
            rw [dist_eq_norm, dist_eq_norm] at hl
            calc ‖scatteringPhase (-k) ζ - scatteringPhase (-k) z‖ * ‖innerConjCauchy k Δw z‖
                ≤ ((L_ph : ℝ) * ‖ζ - z‖) * (C_ker * N4) :=
                  mul_le_mul hl (hΔJ_sup z (hcb_r₀_R₀ hz_r₀)) (norm_nonneg _) (by positivity)
              _ = (L_ph : ℝ) * C_ker * N4 * ‖ζ - z‖ := by ring
          have h2 : ‖scatteringPhase (-k) ζ *
              (innerConjCauchy k Δw ζ - innerConjCauchy k Δw z)‖ ≤
              (δ / 4)⁻¹ ^ 2 * C_L1 * N4 * ‖ζ - z‖ := by
            rw [norm_mul, norm_scatteringPhase, one_mul]
            have hsub_δ4 : closedBall z r₀ ⊆ closedBall z ((δ / 2) / 2) :=
              closedBall_subset_closedBall
                (by dsimp [r₀]; linarith [min_le_left (δ / 4) (1 / 2)])
            have hlip_ΔJ := norm_innerConjCauchy_sub_le_of_disjoint k hΔw_int (half_pos hδ_pos)
              hΔw_zero_half (hsub_δ4 hζ) (hsub_δ4 hz_r₀)
            rw [show (δ / 2) / 2 = δ / 4 by ring] at hlip_ΔJ
            exact hlip_ΔJ.trans (by
              calc (δ / 4)⁻¹ ^ 2 * ‖ζ - z‖ * ∫ y, ‖Δw y‖
                  ≤ (δ / 4)⁻¹ ^ 2 * ‖ζ - z‖ * (C_L1 * N4) :=
                    mul_le_mul_of_nonneg_left hΔw_L1' (by positivity)
                _ = (δ / 4)⁻¹ ^ 2 * C_L1 * N4 * ‖ζ - z‖ := by ring)
          calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
            _ ≤ (L_ph : ℝ) * C_ker * N4 * ‖ζ - z‖ + (δ / 4)⁻¹ ^ 2 * C_L1 * N4 * ‖ζ - z‖ :=
                add_le_add h1 h2
            _ = ((L_ph : ℝ) * C_ker + (δ / 4)⁻¹ ^ 2 * C_L1) * N4 * ‖ζ - z‖ := by ring
        have hann_bound : ‖∫ ζ in closedBall z r₀ \ closedBall z ε,
            ((z - ζ) ^ 2)⁻¹ * (scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ)‖ ≤
            2 * Real.pi * r₀ * (((L_ph : ℝ) * C_ker + (δ / 4)⁻¹ ^ 2 * C_L1) * N4) := by
          rw [hΦ_eq_ann]
          exact norm_setIntegral_annulus_inv_sq_le hε_pos hε_lt.le (by positivity) hΦ_meas hΦ_lip
        calc 2 * ‖_ + _‖ ≤ 2 * (‖_‖ + ‖_‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two
          _ ≤ 2 * (r₀⁻¹ ^ 2 * V_Ω * C_ker * N4 +
                2 * Real.pi * r₀ * (((L_ph : ℝ) * C_ker + (δ / 4)⁻¹ ^ 2 * C_L1) * N4)) :=
              mul_le_mul_of_nonneg_left (add_le_add hfar_bound hann_bound) zero_le_two
          _ = K_trunc * N4 := by dsimp [K_trunc]; ring
      · -- Exterior case: `Disjoint (closedBall z (2*δ)) (closure Ω)`!
        have hsdiff_eq : Ω \ closedBall z ε = Ω \ closedBall z r₀ := by
          have h1 : Ω \ closedBall z ε = Ω := by
            ext ζ; simp only [Set.mem_sdiff, mem_closedBall, and_iff_left_iff_imp]
            intro hζΩ hcb
            exact Set.disjoint_left.mp hcb_disj
              (closedBall_subset_closedBall
                (by linarith [hε_lt, min_le_left (δ / 4) (1 / 2)]) hcb)
              (subset_closure hζΩ)
          have h2 : Ω \ closedBall z r₀ = Ω := by
            ext ζ; simp only [Set.mem_sdiff, mem_closedBall, and_iff_left_iff_imp]
            intro hζΩ hcb
            exact Set.disjoint_left.mp hcb_disj
              (closedBall_subset_closedBall
                (by dsimp [r₀]; linarith [min_le_left (δ / 4) (1 / 2)]) hcb)
              (subset_closure hζΩ)
          rw [h1, h2]
        rw [hsdiff_eq]
        calc 2 * ‖∫ ζ in Ω \ closedBall z r₀,
              ((z - ζ) ^ 2)⁻¹ * (scatteringPhase (-k) ζ * innerConjCauchy k Δw ζ)‖
            ≤ 2 * (r₀⁻¹ ^ 2 * V_Ω * C_ker * N4) :=
              mul_le_mul_of_nonneg_left hfar_bound zero_le_two
          _ ≤ K_trunc * N4 := by
              have hnn : 0 ≤ 4 * Real.pi * r₀ *
                  ((L_ph : ℝ) * C_ker + (δ / 4)⁻¹ ^ 2 * C_L1) * N4 := by positivity
              dsimp [K_trunc]; linarith
    -- Step C: Apply `tendsto_pv_ibp_of_smooth_source` to `w` and conclude by 3ε!
    have hlim_w := tendsto_pv_ibp_of_smooth_source hΩ_bdd hΩ_lip hk hw_cpt hw_cd hz
    have hev_w := Metric.tendsto_nhds.mp hlim_w (η / 3) (by positivity)
    filter_upwards [hev_w, Ioo_mem_nhdsGT hr₀_pos] with ε hε_w hε_r₀
    calc dist (∫ ζ in Ω \ closedBall z ε,
            (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J₂ ζ))
          (target v₂)
        ≤ dist (∫ ζ in Ω \ closedBall z ε,
              (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J₂ ζ))
            (∫ ζ in Ω \ closedBall z ε,
              (-2 * Complex.I) *
                (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k w ζ)) +
          dist (∫ ζ in Ω \ closedBall z ε,
              (-2 * Complex.I) *
                (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k w ζ))
            (target w) +
          dist (target w) (target v₂) := dist_triangle4 _ _ _ _
      _ < K_trunc * N4 + η / 3 + K_targ * N4 := by
          have h1 := htrunc_diff hε_r₀.1 hε_r₀.2
          rw [← dist_eq_norm] at h1
          have h3 : dist (target w) (target v₂) ≤ K_targ * N4 := by
            rw [dist_comm, dist_eq_norm]; exact htarg_diff
          linarith
      _ = (K_trunc + K_targ) * N4 + η / 3 := by ring
      _ ≤ K_tot * (η / (3 * K_tot)) + η / 3 := by
          have h1 : (K_trunc + K_targ) * N4 ≤ K_tot * N4 :=
            mul_le_mul_of_nonneg_right (by dsimp [K_tot]; linarith) hN4_nn
          have h2 : K_tot * N4 ≤ K_tot * (η / (3 * K_tot)) :=
            mul_le_mul_of_nonneg_left hΔw_norm4 hK_tot_pos.le
          linarith
      _ < η := by
          have hcancel : K_tot * (η / (3 * K_tot)) = η / 3 := by
            field_simp [hK_tot_pos.ne']
          linarith
  have hsum_lim := hlim_v₁.add hlim_v₂
  have htrunc_sum : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ ζ in Ω \ closedBall z ε,
          (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k v₁ ζ)) +
        (∫ ζ in Ω \ closedBall z ε,
          (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k v₂ ζ)) =
      stokesTermITrunc Ω k u ε z := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε_pos : 0 < ε)
    have hint_tr (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall 0 R₀)) :
        IntegrableOn (fun ζ ↦ (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * f ζ))
          (Ω \ closedBall z ε) volume := by
      have hcont : ContinuousOn (fun ζ ↦ (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * f ζ)) (closure Ω \ ball z ε) := by
        refine ContinuousOn.const_mul (ContinuousOn.mul (ContinuousOn.mul
          (contDiff_scatteringPhase (-k) (n := 0)).continuous.continuousOn ?_)
          (hf.mono (sdiff_subset.trans (hcl_sub_R₀.trans
            (closedBall_subset_closedBall (by linarith)))))) _
        intro y hy
        have hne : z - y ≠ 0 := fun h0 ↦
          hy.2 ((sub_eq_zero.mp h0).symm ▸ mem_ball_self hε_pos)
        exact (((continuousAt_const.sub continuousAt_id).pow 2).inv₀
          (pow_ne_zero 2 hne)).continuousWithinAt
      exact (hcont.integrableOn_compact (hK.diff isOpen_ball)).mono_set fun y hy ↦
        ⟨subset_closure hy.1, fun hb ↦ hy.2 (ball_subset_closedBall hb)⟩
    rw [← integral_add
      (hint_tr _ (contDiff_innerConjCauchy k hv₁_cpt hv₁_cd).continuous.continuousOn)
      (hint_tr J₂ hJ₂_cont_on), stokesTermITrunc_def]
    refine setIntegral_congr_fun (hΩ_lip.isOpen.measurableSet.diff measurableSet_closedBall)
      fun ζ _ ↦ ?_
    change _ = (-2 * Complex.I) *
      (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k v ζ)
    rw [hJ_add ζ]; ring
  have htarg_sum : target v₁ + target v₂ =
      k * ((-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z) -
        stokesTermII Ω u z - stokesTermIII Ω k u z := by
    have hloc_inv : IntegrableOn (fun ζ : ℂ ↦ ‖(z - ζ)⁻¹‖) Ω volume :=
      (((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact hK).mono_set
        subset_closure).norm
    have hint_p1 (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall 0 R₀)) :
        IntegrableOn (fun ζ ↦ (-2 * Complex.I) * (((z - ζ)⁻¹ * f ζ) * scatteringPhase (-k) ζ))
          Ω volume := by
      obtain ⟨Mf, hMf⟩ := (isCompact_closedBall 0 R₀).exists_bound_of_continuousOn hf
      have hm : AEStronglyMeasurable
          (fun ζ ↦ (-2 * Complex.I) * (((z - ζ)⁻¹ * f ζ) * scatteringPhase (-k) ζ))
          (volume.restrict Ω) := by
        refine AEStronglyMeasurable.const_mul (AEStronglyMeasurable.mul (AEStronglyMeasurable.mul
          ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) ?_)
          (contDiff_scatteringPhase (-k) (n := 0)).continuous.aestronglyMeasurable) _
        exact (hf.mono (subset_closure.trans
          (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith))))).aestronglyMeasurable
          hΩ_lip.isOpen.measurableSet
      refine Integrable.mono' (hloc_inv.const_mul (2 * max Mf 0)) hm ?_
      filter_upwards [ae_restrict_mem hΩ_lip.isOpen.measurableSet] with ζ hζ
      have hζR : ζ ∈ closedBall 0 R₀ :=
        (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith))) (subset_closure hζ)
      calc ‖(-2 * Complex.I) * (((z - ζ)⁻¹ * f ζ) * scatteringPhase (-k) ζ)‖
          = 2 * (‖(z - ζ)⁻¹‖ * ‖f ζ‖) := by
              rw [norm_mul (-2 * Complex.I), show ‖-2 * Complex.I‖ = 2 by simp,
                norm_mul ((z - ζ)⁻¹ * f ζ), norm_scatteringPhase, mul_one, norm_mul]
        _ ≤ 2 * (‖(z - ζ)⁻¹‖ * max Mf 0) := by
            gcongr; exact (hMf ζ hζR).trans (le_max_left _ _)
        _ = 2 * max Mf 0 * ‖(z - ζ)⁻¹‖ := by ring
    have hs1 : (∫ ζ in Ω, (-2 * Complex.I) *
          (((z - ζ)⁻¹ * innerConjCauchy k v₁ ζ) * scatteringPhase (-k) ζ)) +
        (∫ ζ in Ω, (-2 * Complex.I) *
          (((z - ζ)⁻¹ * innerConjCauchy k v₂ ζ) * scatteringPhase (-k) ζ)) =
        (-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z := by
      rw [← integral_add
        (hint_p1 _ (contDiff_innerConjCauchy k hv₁_cpt hv₁_cd).continuous.continuousOn)
        (hint_p1 J₂ hJ₂_cont_on),
        neg_eight_I_pi_sq_mul_abOperator_eq Ω hΩ_lip.isOpen.measurableSet k u z]
      refine setIntegral_congr_fun hΩ_lip.isOpen.measurableSet fun ζ _ ↦ ?_
      change _ = (-2 * Complex.I) *
        (((z - ζ)⁻¹ * innerConjCauchy k v ζ) * scatteringPhase (-k) ζ)
      rw [hJ_add ζ]; ring
    have hi_v₁ : IntegrableOn (fun ζ ↦ (-2 * Complex.I) * ((z - ζ)⁻¹ * v₁ ζ)) Ω volume := by
      obtain ⟨M1, hM1⟩ := hv₁_cpt.exists_bound_of_continuous hv₁_cd.continuous
      exact Integrable.mono' (hloc_inv.const_mul (2 * max M1 0))
        ((measurable_const.mul ((measurable_const.sub measurable_id).inv.mul
          hv₁_cd.continuous.measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun ζ ↦ by
          calc ‖(-2 * Complex.I) * ((z - ζ)⁻¹ * v₁ ζ)‖
              = 2 * (‖(z - ζ)⁻¹‖ * ‖v₁ ζ‖) := by simp
            _ ≤ 2 * (‖(z - ζ)⁻¹‖ * max M1 0) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ((hM1 ζ).trans (le_max_left _ _)) (norm_nonneg _))
                  zero_le_two
            _ = 2 * max M1 0 * ‖(z - ζ)⁻¹‖ := by ring)
    have hi_v₂ : IntegrableOn (fun ζ ↦ (-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ)) Ω volume := by
      have hm : AEStronglyMeasurable
          (fun ζ ↦ (-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ)) (volume.restrict Ω) :=
        AEStronglyMeasurable.const_mul
          (AEStronglyMeasurable.mul
            ((measurable_const.sub measurable_id).inv.aestronglyMeasurable)
            hv₂_int.aestronglyMeasurable.restrict) _
      refine Integrable.mono' (hv₂_int.norm.integrableOn.const_mul (2 * δ⁻¹)) hm
        (Eventually.of_forall fun ζ ↦ ?_)
      by_cases hζb : ζ ∈ ball z δ
      · simp [hv₂_zero ζ hζb]
      · have hge : δ ≤ ‖z - ζ‖ := by
          have h := not_lt.mp (mt mem_ball.mpr hζb); rwa [dist_eq_norm, norm_sub_rev] at h
        calc ‖(-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ)‖
            = 2 * (‖z - ζ‖⁻¹ * ‖v₂ ζ‖) := by simp
          _ ≤ 2 * (δ⁻¹ * ‖v₂ ζ‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos hge) (norm_nonneg _)) zero_le_two
          _ = 2 * δ⁻¹ * ‖v₂ ζ‖ := by ring
    have hs2 : (∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * v₁ ζ)) +
        (∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * v₂ ζ)) =
        ∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * u ζ) := by
      rw [← integral_add hi_v₁ hi_v₂]
      refine setIntegral_congr_fun hΩ_lip.isOpen.measurableSet fun ζ hζ ↦ ?_
      have hv_ζ : v₁ ζ + v₂ ζ = u ζ := by
        have h := congrFun hv_eq ζ; simp [v, Set.indicator_of_mem hζ] at h; exact h.symm
      rw [← hv_ζ]; ring
    have hfin_fr := euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomain_complex
      hΩ_bdd hΩ_lip
    have hfr_cpt : IsCompact (frontier Ω) :=
      isCompact_of_isClosed_isBounded isClosed_frontier
        (hΩ_bdd.closure.subset frontier_subset_closure)
    have hcont_fr : ContinuousOn (fun ζ : ℂ ↦ (z - ζ)⁻¹) (frontier Ω) := fun ζ hζ ↦ by
      have hne : z - ζ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hz (heq ▸ hζ)
      exact ((continuousAt_const.sub continuousAt_id).inv₀ hne).continuousWithinAt
    obtain ⟨B_fr, hB_fr⟩ := hfr_cpt.exists_bound_of_continuousOn hcont_fr
    have hint_bdy (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall 0 R₀)) :
        IntegrableOn (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * f ζ) *
          (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))) (frontier Ω) μHE[1] := by
      obtain ⟨Mf, hMf⟩ := (isCompact_closedBall 0 R₀).exists_bound_of_continuousOn hf
      have hm : AEStronglyMeasurable
          (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * f ζ) *
            (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)))
          ((μHE[1] : Measure ℂ).restrict (frontier Ω)) := by
        refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul
          (contDiff_scatteringPhase (-k) (n := 0)).continuous.aestronglyMeasurable
          (AEStronglyMeasurable.mul
            ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) ?_))
          (measurable_const.mul (Complex.continuous_conj.measurable.comp
            (measurable_domainOuterNormal Ω))).aestronglyMeasurable
        exact (hf.mono (frontier_subset_closure.trans
          (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith))))).aestronglyMeasurable
          isClosed_frontier.measurableSet
      refine Integrable.mono' (integrableOn_const (C := max B_fr 0 * max Mf 0) hfin_fr.ne) hm ?_
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with ζ hζ
      have hζR : ζ ∈ closedBall 0 R₀ :=
        (hcl_sub_R₀.trans (closedBall_subset_closedBall (by linarith)))
          (frontier_subset_closure hζ)
      have hν : ‖domainOuterNormal Ω ζ‖ ≤ 1 := by
        rw [domainOuterNormal_apply]
        by_cases hr : ζ ∈ TauCeti.reducedBoundary volume (⊤ : Opens ℂ) Ω
        · rw [TauCeti.outerNormalBorel_of_mem hr, TauCeti.norm_outerNormal hr]
        · rw [TauCeti.outerNormalBorel_of_notMem hr, norm_zero]; exact zero_le_one
      calc ‖scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * f ζ) *
            (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))‖
          = ‖(z - ζ)⁻¹‖ * ‖f ζ‖ * ‖domainOuterNormal Ω ζ‖ := by
              rw [norm_mul, norm_mul, norm_scatteringPhase, one_mul, norm_mul, norm_mul,
                norm_neg, Complex.norm_I, one_mul, Complex.norm_conj]
        _ ≤ max B_fr 0 * max Mf 0 * 1 :=
            mul_le_mul (mul_le_mul ((hB_fr ζ hζ).trans (le_max_left _ _))
              ((hMf ζ hζR).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
              hν (norm_nonneg _) (by positivity)
        _ = max B_fr 0 * max Mf 0 := mul_one _
    have hs3 : boundaryIntegralDBar Ω
          (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k v₁ ζ)) +
        boundaryIntegralDBar Ω
          (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k v₂ ζ)) =
        -stokesTermIII Ω k u z := by
      rw [boundaryIntegralDBar_def, boundaryIntegralDBar_def, stokesTermIII_def, neg_neg,
        boundaryIntegralDBar_def, ← integral_add
          (hint_bdy _ (contDiff_innerConjCauchy k hv₁_cpt hv₁_cd).continuous.continuousOn)
          (hint_bdy J₂ hJ₂_cont_on)]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun ζ _ ↦ ?_
      change _ = scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k v ζ) *
        (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))
      rw [hJ_add ζ]; ring
    dsimp only [target]
    rw [stokesTermII_def]
    linear_combination k * hs1 - (Real.pi : ℂ) * hs2 + hs3
  rw [htarg_sum] at hsum_lim
  exact hsum_lim.congr' htrunc_sum

/-- **Almost-everywhere Stokes representation of `abOperator`**: since the frontier of any bounded
planar Lipschitz domain `Ω` has planar Lebesgue measure zero
(`volume_frontier_eq_zero_of_isLipschitzDomain`), the Stokes decomposition holds at Lebesgue-almost
every `z : ℂ`. -/
theorem ae_stokes_representation_abOperator {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) :
    ∀ᵐ z : ℂ ∂volume,
      (∃ L : ℂ, Tendsto (fun ε : ℝ ↦ stokesTermITrunc Ω k u ε z) (𝓝[>] 0) (𝓝 L)) ∧
      (-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z =
        k⁻¹ * (stokesTermI Ω k u z + stokesTermII Ω u z + stokesTermIII Ω k u z) := by
  have hnull : ∀ᵐ z : ℂ ∂volume, z ∉ frontier Ω := by
    rw [ae_iff]; simpa using volume_frontier_eq_zero_of_isLipschitzDomain hΩ_bdd hΩ_lip
  exact hnull.mono fun z hz ↦ stokes_representation_abOperator hΩ_bdd hΩ_lip hk hu hz

/-! ### 4. Unit Disc Sanity Checks and Source Sign Refutations -/

/-- Open unit disc `ball (0 : ℂ) 1` is a bounded Lipschitz domain in `ℂ`, establishing joint
satisfiability of all domain hypotheses in this module. -/
theorem isBounded_and_isLipschitzDomain_unitDisc :
    Bornology.IsBounded (ball (0 : ℂ) 1) ∧ (ball (0 : ℂ) 1).IsLipschitzDomain ℝ := by
  have heq : ball (0 : ℂ) 1 = Complex.equivRealProdL2.symm ''
      ball (0 : WithLp 2 (ℝ × ℝ)) 1 := by
    ext z; simp only [mem_image, mem_ball, dist_zero_right]
    refine ⟨fun hz ↦ ⟨Complex.equivRealProdL2 z, ?_,
      Complex.equivRealProdL2.symm_apply_apply z⟩, ?_⟩
    · rwa [LinearIsometryEquiv.norm_map]
    · rintro ⟨w, hw, rfl⟩; rwa [LinearIsometryEquiv.norm_map]
  refine ⟨isBounded_ball, ?_⟩
  rw [heq]
  have : Nontrivial (WithLp 2 (ℝ × ℝ)) :=
    Module.nontrivial_of_finrank_pos
      (by rw [← Complex.equivRealProdL2.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
          norm_num)
  exact (TauCeti.isLipschitzDomainWith_ball 0 one_pos one_pos).isLipschitzDomain.image
    Complex.equivRealProdL2.symm.toAffineIsometryEquiv

/-- Explicit evaluation of the inner conjugate Cauchy integral on the unit disc at `k = 0`, `u = 1`
for every interior point `ζ ∈ ball (0 : ℂ) 1`:
`∫ w in ball 0 1, (ζ̄ - w̄)⁻¹ = π * ζ`. -/
theorem innerConjCauchy_unitDisc_const_one {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    innerConjCauchy 0 ((ball (0 : ℂ) 1).indicator 1) ζ = (Real.pi : ℂ) * ζ := by
  rw [innerConjCauchy_indicator_eq _ measurableSet_ball]
  simp only [scatteringPhase_zero_left, Pi.one_apply, mul_one]
  have h1 : (∫ w in ball (0 : ℂ) 1, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹) =
      starRingEnd ℂ (∫ w in ball (0 : ℂ) 1, (ζ - w)⁻¹) := by
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ by simp
  have hle : ‖ζ‖ ≤ 1 := (mem_ball_zero_iff.mp hζ).le
  have hdisc := TauCeti.pi_inv_mul_integral_sub_inv_ball_zero zero_le_one ζ
  rw [ite_eq_left hle] at hdisc
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint_val : (∫ w in ball (0 : ℂ) 1, (ζ - w)⁻¹) = (Real.pi : ℂ) * starRingEnd ℂ ζ := by
    have hm := congrArg ((Real.pi : ℂ) * ·) hdisc
    rwa [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at hm
  rw [h1, hint_val, map_mul, Complex.conj_ofReal, Complex.conj_conj]

/-- **Refutation of the `-π` sign in the source formula for `∂_ζ` of the conjugate Cauchy
integral.** Let `Ω = ball (0 : ℂ) 1` and let `u ∈ C_c^∞(ℂ)` equal `1` on `closedBall 0 (1/2)` with
`tsupport u ⊆ Ω`. At `k = 0` and `ζ = 0 ∈ Ω`, `u(0) = 1`, while
`∂_ζ (innerConjCauchy 0 (Ω.indicator u)) 0 1 = +π ≠ -π * u(0) * 1_Ω(0) * e^0`. -/
theorem not_wirtingerDeriv_innerConjCauchy_neg_pi_unitDisc :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ ball (0 : ℂ) 1 ∧
      u 0 = 1 ∧
      TauCeti.wirtingerDeriv (innerConjCauchy 0 ((ball (0 : ℂ) 1).indicator u)) 0 1 ≠
        -(Real.pi : ℂ) * u 0 * (ball (0 : ℂ) 1).indicator (1 : ℂ → ℂ) 0 *
          scatteringPhase 0 0 := by
  let u : ℂ → ℂ := fun w ↦ (radialPunctureBump 0 (1 / 3) w : ℂ)
  have hu_cd : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp (contDiff_radialPunctureBump 0 (1 / 3))
  have hu_supp : Function.support u ⊆ closedBall 0 (2 / 3) := fun w hw ↦ by
    rw [mem_closedBall]; by_contra! hgt
    have hge : 2 * (1 / 3 : ℝ) ≤ dist w 0 := by linarith
    have hr0 := radialPunctureBump_zero (z := 0) (ζ := w) (by norm_num : (0 : ℝ) < 1 / 3) hge
    exact hw (by dsimp only [u]; rw [hr0]; simp)
  have hu_tsupp : tsupport u ⊆ ball (0 : ℂ) 1 :=
    (closure_minimal hu_supp isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num : (2 / 3 : ℝ) < 1))
  have hu_cpt : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 / 3)) hu_supp
  have hu0 : u 0 = 1 := by
    dsimp only [u]
    rw [radialPunctureBump_one (by norm_num : (0 : ℝ) < 1 / 3)
      (mem_closedBall_self (by norm_num))]
    simp
  refine ⟨u, hu_cd, hu_cpt, hu_tsupp, hu0, ?_⟩
  rw [wirtingerDeriv_innerConjCauchy_of_tsupport_subset isBounded_ball (hu_cd.of_le (by simp))
    hu_tsupp 0 0]
  have hmem0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [Set.indicator_of_mem hmem0, Pi.one_apply, hu0, scatteringPhase_zero_left, mul_one]
  intro heq
  have hre := congrArg Complex.re heq
  simp at hre
  linarith [Real.pi_pos]

/-- **Refutation of the `-π` sign on term `II` of the Stokes decomposition on a genuine bounded
Lipschitz domain.** Let `Ω = ball (0 : ℂ) 1` (bounded Lipschitz domain), `k = 1 ≠ 0`, and
`z = 0 ∉ frontier Ω`. There exists a smooth compactly supported test function `u ∈ C_c^∞(ℂ)`
(`tsupport u ⊆ Ω`) such that
`-8 * I * π^2 * abOperator Ω 1 u 0 ≠ 1⁻¹ * (stokesTermI Ω 1 u 0 + stokesTermIISource Ω u 0 +
stokesTermIII Ω 1 u 0)`. -/
theorem not_stokes_representation_source_sign_unitDisc :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ ball (0 : ℂ) 1 ∧
      (-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator (ball (0 : ℂ) 1) 1 u 0 ≠
        (1 : ℂ)⁻¹ * (stokesTermI (ball (0 : ℂ) 1) 1 u 0 +
          stokesTermIISource (ball (0 : ℂ) 1) u 0 +
          stokesTermIII (ball (0 : ℂ) 1) 1 u 0) := by
  let ψ : ℂ → ℝ := radialPunctureBump 0 (1 / 3)
  let u : ℂ → ℂ := fun w ↦ -w * (ψ w : ℂ)
  have hu_cd : ContDiff ℝ ∞ u :=
    (contDiff_id.neg).mul (Complex.ofRealCLM.contDiff.comp (contDiff_radialPunctureBump 0 (1 / 3)))
  have hu_supp : Function.support u ⊆ closedBall 0 (2 / 3) := fun w hw ↦ by
    rw [mem_closedBall]; by_contra! hgt
    have hge : 2 * (1 / 3 : ℝ) ≤ dist w 0 := by linarith
    have hr0 : ψ w = 0 :=
      radialPunctureBump_zero (z := 0) (ζ := w) (by norm_num : (0 : ℝ) < 1 / 3) hge
    exact hw (by dsimp only [u]; rw [hr0]; simp)
  have hu_tsupp : tsupport u ⊆ ball (0 : ℂ) 1 :=
    (closure_minimal hu_supp isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num : (2 / 3 : ℝ) < 1))
  have hu_cpt : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 / 3)) hu_supp
  obtain ⟨hΩ_bdd, hΩ_lip⟩ := isBounded_and_isLipschitzDomain_unitDisc
  have hz : (0 : ℂ) ∉ frontier (ball (0 : ℂ) 1) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]; simp
  have hvalid := (stokes_representation_abOperator hΩ_bdd hΩ_lip one_ne_zero
    (hu_cd.of_le (by simp)) hz).2
  have hII_ne : stokesTermII (ball (0 : ℂ) 1) u 0 ≠ 0 := by
    rw [stokesTermII_def]
    have hpt_ae : ∀ᵐ ζ : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
        (-2 * Complex.I) * (((0 : ℂ) - ζ)⁻¹ * u ζ) = (-2 * Complex.I) * (ψ ζ : ℂ) := by
      have h0 : ∀ᵐ ζ : ℂ ∂volume.restrict (ball (0 : ℂ) 1), ζ ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [h0] with ζ hζ
      dsimp only [u]
      rw [zero_sub, inv_neg]
      field_simp [hζ]
    rw [integral_congr_ae hpt_ae, integral_const_mul]
    have hψ_int : IntegrableOn ψ (ball (0 : ℂ) 1) volume :=
      ((contDiff_radialPunctureBump 0 (1 / 3)).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hreal_int : (∫ ζ in ball (0 : ℂ) 1, (ψ ζ : ℂ)) = ↑(∫ ζ in ball (0 : ℂ) 1, ψ ζ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hψ_int
    rw [hreal_int]
    have hpos_int : 0 < ∫ ζ in ball (0 : ℂ) 1, ψ ζ := by
      have hsub : closedBall (0 : ℂ) (1 / 3) ⊆ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (by norm_num)
      have h1 : ∫ ζ in closedBall (0 : ℂ) (1 / 3), (1 : ℝ) ≤ ∫ ζ in ball (0 : ℂ) 1, ψ ζ := by
        calc ∫ _ in closedBall (0 : ℂ) (1 / 3), (1 : ℝ)
            = ∫ ζ in ball (0 : ℂ) 1,
                (closedBall (0 : ℂ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ζ := by
              rw [← integral_indicator measurableSet_closedBall]
              symm
              refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ ?_
              exact Set.indicator_of_notMem (fun hm ↦ hζ (hsub hm)) _
          _ ≤ ∫ ζ in ball (0 : ℂ) 1, ψ ζ := by
              refine setIntegral_mono_on
                ((integrable_indicator_iff measurableSet_closedBall).mpr
                  (integrableOn_const measure_closedBall_lt_top.ne)).integrableOn
                hψ_int measurableSet_ball fun ζ _ ↦ ?_
              by_cases hζ : ζ ∈ closedBall (0 : ℂ) (1 / 3)
              · rw [Set.indicator_of_mem hζ]
                dsimp only [ψ]
                rw [radialPunctureBump_one (by norm_num : (0 : ℝ) < 1 / 3) hζ]
              · rw [Set.indicator_of_notMem hζ]; exact radialPunctureBump_nonneg 0 (1 / 3) ζ
      have hvol_pos : 0 < ∫ _ in closedBall (0 : ℂ) (1 / 3), (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Complex.volume_closedBall,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
          ENNReal.coe_toReal, NNReal.coe_real_pi]
        positivity
      exact hvol_pos.trans_le h1
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have h2i_ne : (-2 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact mul_ne_zero hpi_ne (mul_ne_zero h2i_ne (Complex.ofReal_ne_zero.mpr hpos_int.ne'))
  refine ⟨u, hu_cd, hu_cpt, hu_tsupp, fun hbad ↦ hII_ne ?_⟩
  rw [hvalid, inv_one, one_mul, one_mul, stokesTermIISource_eq_neg] at hbad
  have hdiff : (2 : ℂ) * stokesTermII (ball (0 : ℂ) 1) u 0 = 0 := by
    linear_combination hbad
  exact (mul_eq_zero.mp hdiff).resolve_left two_ne_zero

end Papers.arxiv_2303_17501

end

