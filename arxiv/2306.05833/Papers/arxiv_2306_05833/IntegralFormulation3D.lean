module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2306_05833.ConvexRayGeometry
public import Papers.arxiv_2306_05833.PhaseAndPlanck

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# 3D Radiative Transfer Integral Formulation and Monotone Source Iteration

Integral representation of the 3D radiative transfer equation with anisotropic scattering on
bounded open convex domains `Ω ⊆ ℝ³`, directional transport differential equation along
characteristics, boundary-plus-volume decompositions of mean intensity and radiative flux,
and monotonicity of the 3D source-iteration step.

## Main declarations

- Characteristic transport solution: `charIntensity3D`, `charIntensity3D_nonneg`,
  `charIntensity3D_mono`, `backwardExitTime_add_smul`, `backwardEntryPoint_add_smul`,
  `hasDerivAt_charIntensity3D`.
- Boundary and volume integral operators (Proposition 1 and flux representation):
  `boundaryMeanIntensity3D`, `volumeMeanIntensity3D`, `boundaryFlux3D`, `volumeFlux3D`,
  `meanIntensity3D_charIntensity3D_eq`, `fluxVector3D_charIntensity3D_eq`.
- 3D source-iteration step and unit-ball witness: `iterSource3D`, `iter3DMeanIntensity`,
  `iter3DFluxVector`, `iter3DFields`, `iter3DMeanIntensity_eq_meanIntensity3D`,
  `iter3DFluxVector_eq_fluxVector3D`, `iter3DFields_mono`, `charIntensity3D_ball_zero_const`,
  `ball_zero_one_integralFormulation_witness`.

## Source correspondence

- `scatteringPHT.tex`, Section 3 (compiled lines 253–347):
  3D transport solution along characteristics (lines 282–286), Proposition 3.1 (`\label{prop2}`,
  eqs. `\eqref{SE1}` and `\eqref{SE23}`, lines 298–314), radiative flux decomposition
  (eq. `\eqref{gen1}`, lines 317–334), and iterative algorithm (Section 3.2, lines 336–346).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter KineticTransport MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real RealInnerProductSpace Topology

/-! ### 1. Characteristic Solution of 3D Radiative Transfer -/

/-- Characteristic solution of the 3D radiative transfer equation along the backward ray from `x`
in direction `-ω`, integrating boundary inflow `I_bdy` at `backwardEntryPoint Ω x ω` and source
`S` along `(0, backwardExitTime Ω x ω)`. -/
def charIntensity3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (I_bdy : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : ℝ :=
  I_bdy (backwardEntryPoint Ω x ω) ω *
      Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) +
    ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω),
      Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S (x - s • ω.1) ω

/-- Function-level unfolding lemma for `charIntensity3D`. -/
theorem charIntensity3D_def :
    charIntensity3D = fun Ω κ I_bdy S x ω ↦
      I_bdy (backwardEntryPoint Ω x ω) ω *
          Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) +
        ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω),
          Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S (x - s • ω.1) ω := (rfl)

/-- Pointwise evaluation lemma for `charIntensity3D`. -/
theorem charIntensity3D_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (I_bdy : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    charIntensity3D Ω κ I_bdy S x ω =
      I_bdy (backwardEntryPoint Ω x ω) ω *
          Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) +
        ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω),
          Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S (x - s • ω.1) ω := (rfl)

/-- Nonnegativity of `charIntensity3D` when boundary inflow and ray source are nonnegative. -/
theorem charIntensity3D_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {I_bdy : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    {S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {ω : UnitSphere 3}
    (hbdy : 0 ≤ I_bdy (backwardEntryPoint Ω x ω) ω)
    (hsrc : ∀ s ∈ Ioo (0 : ℝ) (backwardExitTime Ω x ω), 0 ≤ S (x - s • ω.1) ω) :
    0 ≤ charIntensity3D Ω κ I_bdy S x ω := by
  rw [charIntensity3D_apply]
  refine add_nonneg (mul_nonneg hbdy (Real.exp_nonneg _)) ?_
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
  exact mul_nonneg (Real.exp_nonneg _) (hsrc s hs)

/-- Pointwise monotonicity of `charIntensity3D` with respect to boundary inflow and source. -/
theorem charIntensity3D_mono {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {I_bdy₁ I_bdy₂ : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    {S₁ S₂ : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {ω : UnitSphere 3}
    (hbdy : I_bdy₁ (backwardEntryPoint Ω x ω) ω ≤ I_bdy₂ (backwardEntryPoint Ω x ω) ω)
    (hsrc : ∀ s ∈ Ioo (0 : ℝ) (backwardExitTime Ω x ω), S₁ (x - s • ω.1) ω ≤ S₂ (x - s • ω.1) ω)
    (hint₁ : IntegrableOn (fun s ↦
      Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S₁ (x - s • ω.1) ω)
      (Ioo (0 : ℝ) (backwardExitTime Ω x ω)))
    (hint₂ : IntegrableOn (fun s ↦
      Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S₂ (x - s • ω.1) ω)
      (Ioo (0 : ℝ) (backwardExitTime Ω x ω))) :
    charIntensity3D Ω κ I_bdy₁ S₁ x ω ≤ charIntensity3D Ω κ I_bdy₂ S₂ x ω := by
  rw [charIntensity3D_apply, charIntensity3D_apply]
  refine add_le_add (mul_le_mul_of_nonneg_right hbdy (Real.exp_nonneg _)) ?_
  refine setIntegral_mono_on hint₁ hint₂ measurableSet_Ioo fun s hs ↦ ?_
  exact mul_le_mul_of_nonneg_left (hsrc s hs) (Real.exp_nonneg _)

/-- Shifting the basepoint along `ω` shifts the backward exit time by `t` on bounded open
convex domains `Ω`. -/
theorem backwardExitTime_add_smul {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3) {t : ℝ}
    (hxt : x + t • ω.1 ∈ Ω) (ht : -backwardExitTime Ω x ω < t) :
    backwardExitTime Ω (x + t • ω.1) ω = backwardExitTime Ω x ω + t := by
  set T₀ : ℝ := backwardExitTime Ω x ω
  have hTt : 0 < T₀ + t := by linarith
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have hmem := sub_smul_mem_of_lt_backwardExitTime (Ω := Ω) hTt.le (not_le.mp hlt)
    have heq : (x + t • ω.1) - (T₀ + t) • ω.1 = x - T₀ • ω.1 := by
      rw [add_smul]; abel
    rw [heq] at hmem
    exact sub_smul_notMem_of_ge_backwardExitTime hΩ hΩo hΩb hx le_rfl hmem
  · rw [backwardExitTime_def]
    refine le_csSup (backwardExitTime_bddAbove hΩb (x + t • ω.1) ω) ⟨hTt.le, fun u hu ↦ ?_⟩
    rcases le_or_gt u t with hut | hut
    · rcases eq_or_lt_of_le hut with rfl | hut'
      · simpa using hx
      · have ht_pos : 0 < t := lt_of_le_of_lt hu.1 hut'
        have hcombo : (x + t • ω.1) - u • ω.1 = (u / t) • x + (1 - u / t) • (x + t • ω.1) := by
          rw [smul_add, smul_smul, sub_mul, one_mul, div_mul_cancel₀ _ ht_pos.ne']
          module
        rw [hcombo]
        exact hΩ hx hxt (div_nonneg hu.1 ht_pos.le)
          (sub_nonneg.mpr ((div_le_one ht_pos).mpr hut)) (by ring)
    · have heq : (x + t • ω.1) - u • ω.1 = x - (u - t) • ω.1 := by
        rw [sub_smul]; abel
      rw [heq]
      exact sub_smul_mem_of_lt_backwardExitTime (sub_nonneg.mpr hut.le) (by linarith [hu.2])

/-- Shifting the basepoint along `ω` leaves `backwardEntryPoint` invariant on bounded open
convex domains `Ω`. -/
theorem backwardEntryPoint_add_smul {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3) {t : ℝ}
    (hxt : x + t • ω.1 ∈ Ω) (ht : -backwardExitTime Ω x ω < t) :
    backwardEntryPoint Ω (x + t • ω.1) ω = backwardEntryPoint Ω x ω := by
  rw [backwardEntryPoint_def, backwardEntryPoint_def,
    backwardExitTime_add_smul hΩ hΩo hΩb hx ω hxt ht, add_smul]
  abel

/-- Directional radiative transfer equation along characteristics at `t = 0`:
`d/dt|_{t=0} I(x + t ω, ω) = S(x, ω) - κ(x) I(x, ω)`. -/
theorem hasDerivAt_charIntensity3D {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ContinuousOn κ (closure Ω))
    (I_bdy : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    {S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hS : ContinuousOn (fun y ↦ S y ω) (closure Ω)) :
    HasDerivAt (fun t : ℝ ↦ charIntensity3D Ω κ I_bdy S (x + t • ω.1) ω)
      (S x ω - κ x * charIntensity3D Ω κ I_bdy S x ω) 0 := by
  set T₀ : ℝ := backwardExitTime Ω x ω
  have hT₀ : 0 < T₀ := backwardExitTime_pos hΩo hΩb hx ω
  obtain ⟨r₀, hr₀, hball0⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hx)
  set r : ℝ := min (r₀ / 2) (T₀ / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hT₀)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_lt_T₀ : r < T₀ := (min_le_right _ _).trans_lt (half_lt_self hT₀)
  have hseg_mem : ∀ v ∈ Icc (-r) T₀, x - v • ω.1 ∈ closure Ω := by
    intro v hv
    rcases le_or_gt v 0 with hv0 | hv0
    · apply subset_closure; apply hball0
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonpos hv0]
      linarith [hv.1]
    · rcases lt_or_eq_of_le hv.2 with hvT | rfl
      · exact subset_closure (sub_smul_mem_of_lt_backwardExitTime hv0.le hvT)
      · exact frontier_subset_closure
          (by simpa [backwardEntryPoint_def] using backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx ω)
  have hκ_line : ContinuousOn (fun v : ℝ ↦ κ (x - v • ω.1)) (Icc (-r) T₀) :=
    hκ.comp (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn hseg_mem
  have hS_line : ContinuousOn (fun v : ℝ ↦ S (x - v • ω.1) ω) (Icc (-r) T₀) :=
    hS.comp (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn hseg_mem
  have hκ_ii : IntervalIntegrable (fun u ↦ κ (x - u • ω.1)) volume (-r) T₀ :=
    hκ_line.intervalIntegrable_of_Icc (by linarith)
  let K : ℝ → ℝ := fun v ↦ ∫ u in (0 : ℝ)..v, κ (x - u • ω.1)
  have hK_deriv : ∀ v ∈ Ioo (-r) T₀, HasDerivAt K (κ (x - v • ω.1)) v := by
    intro v hv
    refine intervalIntegral.integral_hasDerivAt_right
      (hκ_ii.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hT₀.le⟩)
        (by rw [uIcc_of_le (by linarith)]; exact Ioo_subset_Icc_self hv)))
      ⟨Ioo (-r) T₀, isOpen_Ioo.mem_nhds hv,
        (hκ_line.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hκ_line.continuousAt (Icc_mem_nhds hv.1 hv.2))
  have hK_cont : ContinuousOn K (Icc (-r) T₀) := by
    have hint_on : IntegrableOn (fun u ↦ κ (x - u • ω.1)) (uIcc (-r) T₀) volume := by
      rw [uIcc_of_le (by linarith)]; exact hκ_line.integrableOn_Icc
    refine ((intervalIntegral.continuousOn_primitive_interval hint_on).mono
      (by rw [uIcc_of_le (by linarith)])).sub
      (continuousOn_const (c := ∫ u in (-r)..0, κ (x - u • ω.1))) |>.congr fun v hv ↦ ?_
    dsimp only [K, Pi.sub_apply]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hκ_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hT₀.le⟩)))
      (hκ_ii.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hT₀.le⟩)
        (by rw [uIcc_of_le (by linarith)]; exact hv)))
    linarith
  have hK_zero : K 0 = 0 := intervalIntegral.integral_same
  have hK_deriv0 : HasDerivAt (fun t : ℝ ↦ K (-t)) (-κ x) 0 := by
    have h0 : HasDerivAt K (κ x) (-0) := by
      have h0' := hK_deriv 0 ⟨by linarith, hT₀⟩
      rw [zero_smul, sub_zero] at h0'
      simpa using h0'
    simpa [Function.comp_def] using h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  let g : ℝ → ℝ := fun v ↦ Real.exp (-K v) * S (x - v • ω.1) ω
  have hg_line : ContinuousOn g (Icc (-r) T₀) :=
    (Real.continuous_exp.comp_continuousOn hK_cont.neg).mul hS_line
  have hg_ii : IntervalIntegrable g volume (-r) T₀ :=
    hg_line.intervalIntegrable_of_Icc (by linarith)
  let G : ℝ → ℝ := fun t ↦ ∫ v in (-t)..T₀, g v
  have hG_deriv0 : HasDerivAt G (S x ω) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ ∫ v in (0 : ℝ)..(-t), g v) (-S x ω) 0 := by
      have hp := intervalIntegral.integral_hasDerivAt_right
        (hg_ii.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hT₀.le⟩)
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hT₀.le⟩)))
        ⟨Ioo (-r) T₀, isOpen_Ioo.mem_nhds ⟨by linarith, hT₀⟩,
          (hg_line.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hg_line.continuousAt (Icc_mem_nhds (by linarith) hT₀))
      have hp' : HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, g v) (S x ω) (-0) := by
        simpa [g, hK_zero] using hp
      simpa [Function.comp_def] using hp'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hconst : HasDerivAt (fun _ : ℝ ↦ ∫ v in (0 : ℝ)..T₀, g v) 0 0 := hasDerivAt_const 0 _
    refine ((hconst.sub h0).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show -r < 0 by linarith) hr] with t ht
    have hint : IntervalIntegrable g volume (-r) T₀ :=
      hg_line.intervalIntegrable_of_Icc (by linarith)
    have h1 : (-t) ∈ Icc (-r) T₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h0' : (0 : ℝ) ∈ Icc (-r) T₀ := ⟨by linarith, hT₀.le⟩
    have hT' : T₀ ∈ Icc (-r) T₀ := ⟨by linarith, le_rfl⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact h0')
        (by rw [uIcc_of_le (by linarith)]; exact h1)))
      (hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact h1)
        (by rw [uIcc_of_le (by linarith)]; exact hT')))
    dsimp only [G, Pi.sub_apply]; linarith
  have htau_shift : ∀ t ∈ Ioo (-r) r, ∀ s ∈ Icc (0 : ℝ) (T₀ + t),
      segmentOpticalDepth κ (x + t • ω.1) ((x + t • ω.1) - s • ω.1) = K (s - t) - K (-t) := by
    intro t ht s hs
    rw [segmentOpticalDepth_sub_smul κ (x + t • ω.1) ω hs.1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.1]
    have hcongr : ∫ u in (0 : ℝ)..s, κ ((x + t • ω.1) - u • ω.1) =
        ∫ u in (0 : ℝ)..s, κ (x - (u - t) • ω.1) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [show (x + t • ω.1) - u • ω.1 = x - (u - t) • ω.1 by rw [sub_smul]; abel]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun v ↦ κ (x - v • ω.1)) t,
      zero_sub]
    have hint : IntervalIntegrable (fun v ↦ κ (x - v • ω.1)) volume (-r) T₀ :=
      hκ_line.intervalIntegrable_of_Icc (by linarith)
    have hmt : (-t) ∈ Icc (-r) T₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hst : s - t ∈ Icc (-r) T₀ := ⟨by linarith [hs.1, ht.2], by linarith [hs.2]⟩
    have h0' : (0 : ℝ) ∈ Icc (-r) T₀ := ⟨by linarith, hT₀.le⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact h0')
        (by rw [uIcc_of_le (by linarith)]; exact hmt)))
      (hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact hmt)
        (by rw [uIcc_of_le (by linarith)]; exact hst)))
    dsimp only [K, Pi.sub_apply]; linarith
  let b₀ : ℝ := I_bdy (backwardEntryPoint Ω x ω) ω * Real.exp (-K T₀)
  have hev : (fun t : ℝ ↦ charIntensity3D Ω κ I_bdy S (x + t • ω.1) ω) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ b₀ * Real.exp (K (-t)) + Real.exp (K (-t)) * G t := by
    filter_upwards [Ioo_mem_nhds (show -r < 0 by linarith) hr] with t ht
    have hxt : x + t • ω.1 ∈ Ω := hball0 (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω,
        mul_one, Real.norm_eq_abs]
      exact (abs_lt.mpr ht).trans hr_lt_r₀)
    have ht_gt : -T₀ < t := by linarith [ht.1]
    have hT_eq : backwardExitTime Ω (x + t • ω.1) ω = T₀ + t :=
      backwardExitTime_add_smul hΩ hΩo hΩb hx ω hxt ht_gt
    have hb_eq : backwardEntryPoint Ω (x + t • ω.1) ω = backwardEntryPoint Ω x ω :=
      backwardEntryPoint_add_smul hΩ hΩo hΩb hx ω hxt ht_gt
    rw [charIntensity3D_apply, hb_eq, hT_eq]
    have htau_bdy : segmentOpticalDepth κ (x + t • ω.1) (backwardEntryPoint Ω x ω) =
        K T₀ - K (-t) := by
      rw [← hb_eq, backwardEntryPoint_def, hT_eq]
      simpa using htau_shift t ht (T₀ + t) ⟨by linarith, le_rfl⟩
    have hterm1 : I_bdy (backwardEntryPoint Ω x ω) ω *
        Real.exp (-segmentOpticalDepth κ (x + t • ω.1) (backwardEntryPoint Ω x ω)) =
        b₀ * Real.exp (K (-t)) := by
      rw [htau_bdy, show -(K T₀ - K (-t)) = -K T₀ + K (-t) by ring, Real.exp_add]
      dsimp only [b₀]; ring
    have hterm2 : ∫ s in Ioo (0 : ℝ) (T₀ + t),
        Real.exp (-segmentOpticalDepth κ (x + t • ω.1) ((x + t • ω.1) - s • ω.1)) *
          S ((x + t • ω.1) - s • ω.1) ω = Real.exp (K (-t)) * G t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
      have hcongr : ∫ s in (0 : ℝ)..(T₀ + t),
          Real.exp (-segmentOpticalDepth κ (x + t • ω.1) ((x + t • ω.1) - s • ω.1)) *
            S ((x + t • ω.1) - s • ω.1) ω =
          ∫ s in (0 : ℝ)..(T₀ + t), Real.exp (K (-t)) * g (s - t) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith)] at hs
        rw [htau_shift t ht s hs, show -(K (s - t) - K (-t)) = K (-t) + -K (s - t) by ring,
          Real.exp_add, show (x + t • ω.1) - s • ω.1 = x - (s - t) • ω.1 by rw [sub_smul]; abel]
        dsimp only [g]; ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right g t, zero_sub, add_sub_cancel_right]
    rw [hterm1, hterm2]
  have hdiff1 : HasDerivAt (fun t : ℝ ↦ b₀ * Real.exp (K (-t)))
      (b₀ * (Real.exp (K 0) * (-κ x))) 0 :=
    (hK_deriv0.exp.const_mul b₀).congr_deriv (by simp)
  have hdiff2 : HasDerivAt (fun t : ℝ ↦ Real.exp (K (-t)) * G t)
      (Real.exp (K 0) * (-κ x) * G 0 + Real.exp (K 0) * S x ω) 0 :=
    (hK_deriv0.exp.mul hG_deriv0).congr_deriv (by simp)
  have hval0 : charIntensity3D Ω κ I_bdy S x ω = b₀ * Real.exp (K 0) + Real.exp (K 0) * G 0 := by
    have h0 := hev.self_of_nhds
    simpa using h0
  refine (hdiff1.add hdiff2).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [hval0, hK_zero, Real.exp_zero]; ring

/-! ### 2. Boundary and Volume Integral Operators (Proposition 1 and Flux Representation) -/

/-- Boundary contribution `S^E_ν(x)` to the mean intensity in absence of boundary reflection
(`R_ν = 0`, eq. `\eqref{SE1}` with incoming ray direction `radialDir y x`). -/
def boundaryMeanIntensity3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ y in frontier Ω,
      Q y (radialDir y x) *
        (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ)) *
        Real.exp (-segmentOpticalDepth κ x y) ∂μHE[2]

/-- Unfolding lemma for `boundaryMeanIntensity3D`. -/
theorem boundaryMeanIntensity3D_def :
    boundaryMeanIntensity3D = fun Ω κ Q x ↦
      (4 * Real.pi)⁻¹ *
        ∫ y in frontier Ω,
          Q y (radialDir y x) *
            (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ)) *
            Real.exp (-segmentOpticalDepth κ x y) ∂μHE[2] := (rfl)

/-- Pointwise evaluation lemma for `boundaryMeanIntensity3D`. -/
theorem boundaryMeanIntensity3D_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boundaryMeanIntensity3D Ω κ Q x =
      (4 * Real.pi)⁻¹ *
        ∫ y in frontier Ω,
          Q y (radialDir y x) *
            (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ)) *
            Real.exp (-segmentOpticalDepth κ x y) ∂μHE[2] := (rfl)

/-- Volume source contribution `\mathcal{J}[\mathcal{S}_\nu](x)` to the mean intensity
(eq. `\eqref{SE23}` with incoming ray direction `radialDir y x`). -/
def volumeMeanIntensity3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ y in Ω,
      Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) * S y (radialDir y x)

/-- Unfolding lemma for `volumeMeanIntensity3D`. -/
theorem volumeMeanIntensity3D_def :
    volumeMeanIntensity3D = fun Ω κ S x ↦
      (4 * Real.pi)⁻¹ *
        ∫ y in Ω,
          Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) * S y (radialDir y x) := (rfl)

/-- Pointwise evaluation lemma for `volumeMeanIntensity3D`. -/
theorem volumeMeanIntensity3D_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    volumeMeanIntensity3D Ω κ S x =
      (4 * Real.pi)⁻¹ *
        ∫ y in Ω,
          Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) * S y (radialDir y x) := (rfl)

/-- Boundary contribution `K^E_ν(x)` to the radiative flux vector in absence of boundary
reflection (`R_ν = 0`, eq. `\eqref{gen1}` with incoming displacement `x - y`). -/
def boundaryFlux3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (4 * Real.pi)⁻¹ •
    ∫ y in frontier Ω,
      (Q y (radialDir y x) *
        (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (4 : ℕ)) *
        Real.exp (-segmentOpticalDepth κ x y)) • (x - y) ∂μHE[2]

/-- Unfolding lemma for `boundaryFlux3D`. -/
theorem boundaryFlux3D_def :
    boundaryFlux3D = fun Ω κ Q x ↦
      (4 * Real.pi)⁻¹ •
        ∫ y in frontier Ω,
          (Q y (radialDir y x) *
            (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (4 : ℕ)) *
            Real.exp (-segmentOpticalDepth κ x y)) • (x - y) ∂μHE[2] := (rfl)

/-- Pointwise evaluation lemma for `boundaryFlux3D`. -/
theorem boundaryFlux3D_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boundaryFlux3D Ω κ Q x =
      (4 * Real.pi)⁻¹ •
        ∫ y in frontier Ω,
          (Q y (radialDir y x) *
            (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (4 : ℕ)) *
            Real.exp (-segmentOpticalDepth κ x y)) • (x - y) ∂μHE[2] := (rfl)

/-- Volume source contribution `\mathcal{K}[\mathcal{S}_\nu](x)` to the radiative flux vector
(eq. `\eqref{gen1}` with incoming displacement `x - y` and incoming direction `radialDir y x`). -/
def volumeFlux3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (4 * Real.pi)⁻¹ •
    ∫ y in Ω,
      (S y (radialDir y x) *
        (Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (3 : ℕ))) • (x - y)

/-- Unfolding lemma for `volumeFlux3D`. -/
theorem volumeFlux3D_def :
    volumeFlux3D = fun Ω κ S x ↦
      (4 * Real.pi)⁻¹ •
        ∫ y in Ω,
          (S y (radialDir y x) *
            (Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (3 : ℕ))) • (x - y) := (rfl)

/-- Pointwise evaluation lemma for `volumeFlux3D`. -/
theorem volumeFlux3D_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    volumeFlux3D Ω κ S x =
      (4 * Real.pi)⁻¹ •
        ∫ y in Ω,
          (S y (radialDir y x) *
            (Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (3 : ℕ))) • (x - y) := (rfl)

private lemma segmentOpticalDepth_eq_norm_mul_Ioo_one (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    segmentOpticalDepth κ x y = ‖y - x‖ * ∫ u in Ioo (0 : ℝ) 1, κ (x + u • (y - x)) := by
  rw [segmentOpticalDepth_def]
  set L : ℝ := ‖y - x‖
  rcases eq_or_ne L 0 with h0 | h0
  · simp [h0]
  have hL : 0 < L := lt_of_le_of_ne (norm_nonneg _) h0.symm
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun s ↦ κ (x + (s / L) • (y - x))) (a := 0) (b := 1) h0
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hcongr : ∫ u in (0 : ℝ)..1, κ (x + (L * u / L) • (y - x)) =
      ∫ u in (0 : ℝ)..1, κ (x + u • (y - x)) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [mul_div_cancel_left₀ u h0]
  rw [hcongr] at hsub
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

private lemma continuousOn_segmentOpticalDepth {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closure Ω)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ContinuousOn κ (closure Ω)) :
    ContinuousOn (fun y ↦ segmentOpticalDepth κ x y) (closure Ω) := by
  have hfun : (fun y ↦ segmentOpticalDepth κ x y) =
      fun y ↦ ‖y - x‖ * ∫ u in Ioo (0 : ℝ) 1, κ (x + u • (y - x)) :=
    funext (segmentOpticalDepth_eq_norm_mul_Ioo_one κ x)
  rw [hfun]
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hκ
  have hmem : ∀ y ∈ closure Ω, ∀ u ∈ Ioo (0 : ℝ) 1, x + u • (y - x) ∈ closure Ω := by
    intro y hy u hu
    have hcombo : x + u • (y - x) = (1 - u) • x + u • y := by module
    rw [hcombo]
    exact hΩ.closure hx hy (sub_nonneg.mpr hu.2.le) hu.1.le (by ring)
  refine (continuous_id.sub continuous_const).norm.continuousOn.mul ?_
  refine continuousOn_of_dominated (bound := fun _ ↦ C) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (integrableOn_const (by simp)) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
  · exact (hκ.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (hmem y hy)).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hC _ (hmem y hy u hu)
  · exact hκ.comp ((continuous_const (y := x)).add ((continuous_const (y := u)).smul
      (continuous_id.sub (continuous_const (y := x))))).continuousOn
      fun y hy ↦ hmem y hy u hu

private lemma continuous_boundaryIntensity {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ContinuousOn κ (closure Ω))
    {Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hQ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
      (frontier Ω ×ˢ univ)) :
    Continuous fun ω : UnitSphere 3 ↦
      Q (backwardEntryPoint Ω x ω) ω *
        Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) := by
  let e := frontierHomeomorphSphere hΩ hΩo hΩb hx
  have hentry_front : ∀ ω : UnitSphere 3, backwardEntryPoint Ω x ω ∈ frontier Ω :=
    backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx
  have hentry_cont : Continuous fun ω : UnitSphere 3 ↦ backwardEntryPoint Ω x ω := by
    have hcoe : (fun ω : UnitSphere 3 ↦ backwardEntryPoint Ω x ω) =
        fun ω ↦ (e.symm ω : EuclideanSpace ℝ (Fin 3)) :=
      funext fun ω ↦ (coe_frontierHomeomorphSphere_symm_apply hΩ hΩo hΩb hx ω).symm
    rw [hcoe]
    exact continuous_subtype_val.comp e.symm.continuous
  have hQ_cont : Continuous fun ω : UnitSphere 3 ↦ Q (backwardEntryPoint Ω x ω) ω :=
    hQ.comp_continuous (hentry_cont.prodMk continuous_id) fun ω ↦ ⟨hentry_front ω, trivial⟩
  have htau_cont : Continuous fun ω : UnitSphere 3 ↦
      Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) :=
    Real.continuous_exp.comp ((continuousOn_segmentOpticalDepth hΩ hΩb
      (subset_closure hx) hκ).neg.comp_continuous hentry_cont fun ω ↦
      frontier_subset_closure (hentry_front ω))
  exact hQ_cont.mul htau_cont

private lemma integral_sphere_neg_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : UnitSphere 3 → F) :
    ∫ ω : UnitSphere 3, f ω ∂sphereMeasure 3 =
      ∫ ω : UnitSphere 3, f ⟨-ω.1, by simp⟩ ∂sphereMeasure 3 := by
  let negE : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.neg ℝ
  let me : UnitSphere 3 ≃ᵐ UnitSphere 3 :=
    negE.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcoe : (me : UnitSphere 3 → UnitSphere 3) = negE.unitSphereEquiv :=
    funext fun _ ↦ Subtype.ext (by simp [me])
  have hmp : MeasurePreserving me (sphereMeasure 3) (sphereMeasure 3) :=
    hcoe ▸ measurePreserving_unitSphereEquiv negE
  rw [← hmp.integral_comp' f]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    have hω : me ω = ⟨-ω.1, by simp⟩ := by
      rw [hcoe]; exact Subtype.ext (by simp [negE])
    dsimp only; rw [hω])

private lemma integrable_and_integral_convex_sphere_Ioo
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {f : EuclideanSpace ℝ (Fin 3) → F} (hf : IntegrableOn f Ω) :
    Integrable (fun ω : UnitSphere 3 ↦
      ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω), (s ^ 2) • f (x - s • ω.1))
      (sphereMeasure 3) ∧
    ∫ y in Ω, f y =
      ∫ ω : UnitSphere 3,
        (∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω), (s ^ 2) • f (x - s • ω.1))
          ∂sphereMeasure 3 := by
  refine ⟨?_, integral_convex_eq_integral_sphere_Ioo hΩ hΩo hΩb hx hf⟩
  have hint : Integrable (Ω.indicator f) volume := hf.integrable_indicator hΩo.measurableSet
  have hint' : Integrable (fun u ↦ Ω.indicator f (x - u)) volume := by
    simpa [sub_eq_add_neg] using (hint.comp_add_left x).comp_neg
  have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (fun u ↦ Ω.indicator f (x - u)) hint').1.integral_prod_left
  rw [finrank_euclideanSpace_fin, ← sphereMeasure_def] at hprod
  refine hprod.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [TauCeti.integral_volumeIoiPow (3 - 1) fun s ↦ Ω.indicator f (x - s • ω.1)]
  have hcongr : ∀ s ∈ Ioi (0 : ℝ), s ^ (3 - 1) • Ω.indicator f (x - s • ω.1) =
      (Iio (backwardExitTime Ω x ω)).indicator (fun s ↦ (s ^ 2) • f (x - s • ω.1)) s := by
    intro s (hs : 0 < s)
    by_cases hlt : s < backwardExitTime Ω x ω
    · rw [indicator_of_mem (mem_Iio.mpr hlt),
        indicator_of_mem (sub_smul_mem_of_lt_backwardExitTime hs.le hlt)]
    · rw [indicator_of_notMem (mem_Iio.not.mpr hlt),
        indicator_of_notMem (sub_smul_notMem_of_ge_backwardExitTime hΩ hΩo hΩb hx (not_lt.mp hlt)),
        smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

private lemma radialDir_sub_smul_eq (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3)
    {s : ℝ} (hs : 0 < s) : radialDir (x - s • ω.1) x = ω := by
  refine Subtype.ext ?_
  have hne : x ≠ x - s • ω.1 := by
    intro heq
    have h0 : s • ω.1 = 0 := by rw [← sub_self x]; nth_rw 2 [heq]; abel
    have h1 := congrArg norm h0
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hs.le, norm_zero] at h1
    exact hs.ne' h1
  rw [coe_radialDir_of_ne hne, sub_sub_cancel, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
    Real.norm_of_nonneg hs.le, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- **Proposition 1** (`\label{prop2}`, eqs. `\eqref{SE1}` and `\eqref{SE23}`): in absence of
boundary reflection (`R_ν = 0`), the mean intensity of the characteristic radiance field
decomposes into the boundary inflow surface integral `boundaryMeanIntensity3D` plus the volume
source integral `volumeMeanIntensity3D`. -/
theorem meanIntensity3D_charIntensity3D_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ContinuousOn κ (closure Ω))
    {Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hQ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
      (frontier Ω ×ˢ univ))
    {S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hS : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) *
      S y (radialDir y x)) Ω) :
    meanIntensity3D (charIntensity3D Ω κ Q S x) =
      boundaryMeanIntensity3D Ω κ Q x + volumeMeanIntensity3D Ω κ S x := by
  let g_bdy : UnitSphere 3 → ℝ := fun ω ↦
    Q (backwardEntryPoint Ω x ω) ω * Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω))
  let g_vol : UnitSphere 3 → ℝ := fun ω ↦
    ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω),
      Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S (x - s • ω.1) ω
  let f_vol : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) * S y (radialDir y x)
  have hg_bdy_cont : Continuous g_bdy := continuous_boundaryIntensity hΩ hΩo hΩb hx hκ hQ
  have hg_bdy_int : Integrable g_bdy (sphereMeasure 3) :=
    hg_bdy_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvol_polar := integrable_and_integral_convex_sphere_Ioo hΩ hΩo hΩb hx hS
  have hg_vol_eq : g_vol = fun ω : UnitSphere 3 ↦
      ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω), (s ^ 2) • f_vol (x - s • ω.1) := by
    ext ω
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hnorm : ‖(x - s • ω.1) - x‖ = s := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
        Real.norm_of_nonneg hs.1.le]
    dsimp only [f_vol]
    rw [smul_eq_mul, hnorm, radialDir_sub_smul_eq x ω hs.1]
    field_simp [hs.1.ne']
  have hg_vol_int : Integrable g_vol (sphereMeasure 3) := hg_vol_eq ▸ hvol_polar.1
  have hbdy_eq : (4 * Real.pi)⁻¹ * ∫ ω : UnitSphere 3, g_bdy ω ∂sphereMeasure 3 =
      boundaryMeanIntensity3D Ω κ Q x := by
    rw [boundaryMeanIntensity3D_apply, integral_sphere_neg_eq g_bdy]
    have hneg_cont : Continuous fun ω : UnitSphere 3 ↦ g_bdy ⟨-ω.1, by simp⟩ :=
      hg_bdy_cont.comp (Continuous.subtype_mk continuous_subtype_val.neg _)
    rw [integral_sphere_eq_integral_frontier_normalWeight hΩ hΩo hΩb hx hneg_cont]
    congr 1
    refine setIntegral_congr_fun measurableSet_frontier fun y hy ↦ ?_
    have hyx : y ≠ x := fun heq ↦ by have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx
    have hdir : (⟨-(radialDir x y).1, by simp⟩ : UnitSphere 3) = radialDir y x :=
      Subtype.ext (radialDir_neg_eq hyx).symm
    have hentry : backwardEntryPoint Ω x (radialDir y x) = y := by
      simpa using congrArg Subtype.val
        ((frontierHomeomorphSphere hΩ hΩo hΩb hx).left_inv ⟨y, hy⟩)
    dsimp only [g_bdy]
    rw [hdir, hentry]; ring
  have hvol_eq : (4 * Real.pi)⁻¹ * ∫ ω : UnitSphere 3, g_vol ω ∂sphereMeasure 3 =
      volumeMeanIntensity3D Ω κ S x := by
    rw [volumeMeanIntensity3D_apply, hvol_polar.2, hg_vol_eq]
  rw [meanIntensity3D_apply, charIntensity3D_def, integral_add hg_bdy_int hg_vol_int, mul_add,
    hbdy_eq, hvol_eq]

private lemma integrableOn_flux_of_integrableOn_mean
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩo : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin 3)} {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hS : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) *
      S y (radialDir y x)) Ω) :
    IntegrableOn (fun y ↦ (S y (radialDir y x) *
      (Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (3 : ℕ))) • (x - y)) Ω := by
  have haesm : AEStronglyMeasurable (fun y ↦ (S y (radialDir y x) *
      (Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (3 : ℕ))) • (x - y))
      (volume.restrict Ω) := by
    refine (hS.aestronglyMeasurable.smul
      ((continuous_id.sub (continuous_const (y := x))).norm.measurable.inv.aestronglyMeasurable.smul
        ((continuous_const (y := x)).sub continuous_id).aestronglyMeasurable)).congr ?_
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with y _
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      change (Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) *
        S y (radialDir y x)) • (‖y - x‖⁻¹ • (x - y)) = _
      rw [smul_smul]; congr 1; field_simp [hn.ne']
  refine hS.norm.mono' haesm ?_
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with y _
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    rw [norm_smul, norm_mul, norm_mul,
      Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (pow_nonneg (norm_nonneg _) _)),
      Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (pow_nonneg (norm_nonneg _) _)),
      norm_sub_rev, Real.norm_eq_abs]
    exact le_of_eq (by field_simp [hn.ne'])

/-- **Radiative flux decomposition** (eq. `\eqref{gen1}`): in absence of boundary reflection
(`R_ν = 0`), the radiative flux vector of the characteristic radiance field decomposes into the
boundary inflow flux `boundaryFlux3D` plus the volume source flux `volumeFlux3D`. -/
theorem fluxVector3D_charIntensity3D_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ContinuousOn κ (closure Ω))
    {Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hQ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
      (frontier Ω ×ˢ univ))
    {S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hS : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) *
      S y (radialDir y x)) Ω) :
    fluxVector3D (charIntensity3D Ω κ Q S x) =
      boundaryFlux3D Ω κ Q x + volumeFlux3D Ω κ S x := by
  let g_bdy : UnitSphere 3 → ℝ := fun ω ↦
    Q (backwardEntryPoint Ω x ω) ω * Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω))
  let g_vol : UnitSphere 3 → ℝ := fun ω ↦
    ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω),
      Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S (x - s • ω.1) ω
  let F_vol : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
    (S y (radialDir y x) * (Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (3 : ℕ))) • (x - y)
  have hg_bdy_cont : Continuous g_bdy := continuous_boundaryIntensity hΩ hΩo hΩb hx hκ hQ
  have hF_vol_int : IntegrableOn F_vol Ω := integrableOn_flux_of_integrableOn_mean hΩo hS
  have hvol_polar := integrable_and_integral_convex_sphere_Ioo hΩ hΩo hΩb hx hF_vol_int
  have hvec_vol_eq : (fun ω : UnitSphere 3 ↦ g_vol ω • ω.1) = fun ω : UnitSphere 3 ↦
      ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω), (s ^ 2) • F_vol (x - s • ω.1) := by
    funext ω
    have hpt : EqOn (fun s ↦ (Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) *
          S (x - s • ω.1) ω) • ω.1)
        (fun s ↦ (s ^ 2) • F_vol (x - s • ω.1)) (Ioo (0 : ℝ) (backwardExitTime Ω x ω)) := by
      intro s hs
      dsimp only [F_vol]
      rw [sub_sub_cancel_left, sub_sub_cancel, norm_neg, norm_smul, norm_eq_of_mem_sphere ω,
        mul_one, Real.norm_of_nonneg hs.1.le, radialDir_sub_smul_eq x ω hs.1,
        smul_smul, smul_smul]
      congr 1; field_simp [hs.1.ne']
    by_cases hg_int : IntegrableOn
        (fun s ↦ Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S (x - s • ω.1) ω)
        (Ioo (0 : ℝ) (backwardExitTime Ω x ω))
    · have hint : IntegrableOn (fun s ↦ (s ^ 2) • F_vol (x - s • ω.1))
          (Ioo (0 : ℝ) (backwardExitTime Ω x ω)) :=
        IntegrableOn.congr_fun (hg_int.smul_const ω.1) hpt measurableSet_Ioo
      refine ext_inner_right ℝ fun ξ ↦ ?_
      rw [real_inner_smul_left, ← integral_mul_const]
      conv_rhs => rw [real_inner_comm]
      rw [← integral_inner hint]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hpt_s := hpt hs
      dsimp only at hpt_s
      rw [← hpt_s, inner_smul_right, real_inner_comm]
    · have hnot_int : ¬ IntegrableOn (fun s ↦ (s ^ 2) • F_vol (x - s • ω.1))
          (Ioo (0 : ℝ) (backwardExitTime Ω x ω)) := by
        intro hint
        refine hg_int (hint.norm.mono'
          ((hint.aestronglyMeasurable.inner (aestronglyMeasurable_const (b := ω.1))).congr ?_) ?_)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hpt_s := hpt hs
          dsimp only at hpt_s
          rw [← hpt_s, real_inner_smul_left, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere ω, one_pow, mul_one]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hpt_s := hpt hs
          dsimp only at hpt_s
          rw [← hpt_s, norm_smul, norm_eq_of_mem_sphere ω, mul_one]
      have hg0 : g_vol ω = 0 := integral_undef hg_int
      rw [hg0, zero_smul, integral_undef hnot_int]
  have hbdy_vec_int : Integrable (fun ω : UnitSphere 3 ↦ g_bdy ω • ω.1) (sphereMeasure 3) :=
    (hg_bdy_cont.smul continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvol_vec_int : Integrable (fun ω : UnitSphere 3 ↦ g_vol ω • ω.1) (sphereMeasure 3) :=
    hvec_vol_eq ▸ hvol_polar.1
  have hbdy_eq : (4 * Real.pi)⁻¹ • ∫ ω : UnitSphere 3, g_bdy ω • ω.1 ∂sphereMeasure 3 =
      boundaryFlux3D Ω κ Q x := by
    rw [boundaryFlux3D_apply]; congr 1
    refine ext_inner_right ℝ fun ξ ↦ ?_
    have h_inner_sph : ⟪∫ ω : UnitSphere 3, g_bdy ω • ω.1 ∂sphereMeasure 3, ξ⟫_ℝ =
        ∫ ω : UnitSphere 3, g_bdy ω * ⟪ω.1, ξ⟫_ℝ ∂sphereMeasure 3 := by
      rw [real_inner_comm, ← integral_inner hbdy_vec_int]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [inner_smul_right, real_inner_comm])
    rw [h_inner_sph, integral_sphere_neg_eq (fun ω : UnitSphere 3 ↦ g_bdy ω * ⟪ω.1, ξ⟫_ℝ)]
    have hneg_cont : Continuous fun ω : UnitSphere 3 ↦
        g_bdy ⟨-ω.1, by simp⟩ * ⟪(-ω.1 : EuclideanSpace ℝ (Fin 3)), ξ⟫_ℝ :=
      (hg_bdy_cont.comp (Continuous.subtype_mk continuous_subtype_val.neg _)).mul
        (continuous_subtype_val.neg.inner continuous_const)
    rw [integral_sphere_eq_integral_frontier_normalWeight hΩ hΩo hΩb hx hneg_cont,
      real_inner_comm, ← integral_inner]
    · refine setIntegral_congr_fun measurableSet_frontier fun y hy ↦ ?_
      have hyx : y ≠ x := fun heq ↦ by have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx
      have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hdir : (⟨-(radialDir x y).1, by simp⟩ : UnitSphere 3) = radialDir y x :=
        Subtype.ext (radialDir_neg_eq hyx).symm
      have hentry : backwardEntryPoint Ω x (radialDir y x) = y := by
        simpa using congrArg Subtype.val
          ((frontierHomeomorphSphere hΩ hΩo hΩb hx).left_inv ⟨y, hy⟩)
      dsimp only [g_bdy]
      rw [hdir, hentry, inner_smul_right, real_inner_comm ξ, ← radialDir_neg_eq hyx,
        coe_radialDir_of_ne hyx.symm, norm_sub_rev, inner_smul_right]
      field_simp [hn.ne']
    · have hker_int : IntegrableOn (fun y ↦
          negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ)) (frontier Ω) μHE[2] := by
        have h1 := integral_sphere_eq_integral_frontier_normalWeight hΩ hΩo hΩb hx
          (g := fun _ ↦ (1 : ℝ)) continuous_const
        simp only [one_mul] at h1
        refine Integrable.of_integral_ne_zero ?_
        rw [← h1, integral_const, smul_eq_mul, mul_one, ← sphereArea_def, sphereArea_three]
        positivity
      have hfront_comp : IsCompact (frontier Ω) :=
        hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
      have hdir_cont : ContinuousOn (fun y ↦ radialDir y x) (frontier Ω) := by
        have hval : ContinuousOn (fun y ↦ (radialDir y x).1) (frontier Ω) :=
          (continuous_subtype_val.continuousOn.comp ((continuousOn_radialDir x).mono fun y hy ↦ by
            intro heq; have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx)
            (mapsTo_univ _ _)).neg.congr fun y hy ↦ radialDir_neg_eq fun heq ↦ by
              have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx
        rw [continuousOn_iff_continuous_domRestrict] at hval ⊢
        exact hval.subtype_mk _
      have hcoef_cont : ContinuousOn (fun y ↦
          Q y (radialDir y x) * Real.exp (-segmentOpticalDepth κ x y)) (frontier Ω) :=
        (hQ.comp (continuousOn_id.prodMk hdir_cont) fun y hy ↦ ⟨hy, trivial⟩).mul
          (Real.continuous_exp.comp_continuousOn ((continuousOn_segmentOpticalDepth hΩ hΩb
            (subset_closure hx) hκ).neg.mono frontier_subset_closure))
      obtain ⟨M, hM⟩ := hfront_comp.exists_bound_of_continuousOn hcoef_cont
      have haesm : AEStronglyMeasurable (fun y ↦
          (Q y (radialDir y x) *
            (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (4 : ℕ)) *
            Real.exp (-segmentOpticalDepth κ x y)) • (x - y))
          (μHE[2].restrict (frontier Ω)) := by
        have hsc_cont : ContinuousOn (fun y ↦
            (Q y (radialDir y x) * Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖) • (x - y))
            (frontier Ω) :=
          (hcoef_cont.div (continuous_id.sub continuous_const).norm.continuousOn fun y hy ↦
            norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
              dsimp only [id_eq] at heq
              have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx)).smul
            (continuous_const.sub continuous_id).continuousOn
        refine (hker_int.aestronglyMeasurable.smul
          (hsc_cont.aestronglyMeasurable measurableSet_frontier)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_frontier] with y hy
        have hyx : y ≠ x := fun heq ↦ by have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx
        have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        change (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ)) •
            ((Q y (radialDir y x) * Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖) • (x - y)) = _
        rw [smul_smul]; congr 1; field_simp [hn.ne']
      refine (hker_int.const_mul (max M 0)).mono' haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_frontier] with y hy
      have hyx : y ≠ x := fun heq ↦ by have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx
      have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
      rw [norm_smul, norm_mul, norm_mul,
        Real.norm_of_nonneg (div_nonneg (negPart_nonneg _) (by positivity)),
        Real.norm_of_nonneg (Real.exp_nonneg _), norm_sub_rev]
      have hMb : ‖Q y (radialDir y x) * Real.exp (-segmentOpticalDepth κ x y)‖ ≤ max M 0 :=
        (hM y hy).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] at hMb
      calc |Q y (radialDir y x)| *
              (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖x - y‖ ^ (4 : ℕ)) *
              Real.exp (-segmentOpticalDepth κ x y) * ‖x - y‖
          = (|Q y (radialDir y x)| * Real.exp (-segmentOpticalDepth κ x y)) *
              (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖x - y‖ ^ (3 : ℕ)) := by
            field_simp [hn.ne']
        _ ≤ max M 0 * (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖x - y‖ ^ (3 : ℕ)) :=
            mul_le_mul_of_nonneg_right hMb (div_nonneg (negPart_nonneg _) (by positivity))
  have hvol_eq : (4 * Real.pi)⁻¹ • ∫ ω : UnitSphere 3, g_vol ω • ω.1 ∂sphereMeasure 3 =
      volumeFlux3D Ω κ S x := by
    rw [volumeFlux3D_apply, hvol_polar.2, hvec_vol_eq]
  rw [fluxVector3D_apply, charIntensity3D_def]
  have hadd_fn : (fun ω : UnitSphere 3 ↦ (g_bdy ω + g_vol ω) • ω.1) =
      fun ω ↦ g_bdy ω • ω.1 + g_vol ω • ω.1 := funext fun ω ↦ add_smul _ _ _
  rw [hadd_fn, integral_add hbdy_vec_int hvol_vec_int, smul_add, hbdy_eq, hvol_eq]

/-! ### 3. 3D Source-Iteration Step and Unit-Ball Witness -/

/-- Spatially and spectrally varying 3D radiative transfer source term `\mathcal{S}_\nu(y, \omega)`
evaluated at fields `(J, K, T)` via `rteSource3D` and `planckFun`. -/
def iterSource3D (h c k : ℝ)
    (κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : ℝ :=
  rteSource3D (κ ν y) (a ν y) (β ν y) (planckFun h c k ν (T y)) (J ν y) (K ν y) ω

/-- Unfolding lemma for `iterSource3D`. -/
theorem iterSource3D_def :
    iterSource3D = fun h c k κ a β J K T ν y ω ↦
      rteSource3D (κ ν y) (a ν y) (β ν y) (planckFun h c k ν (T y)) (J ν y) (K ν y) ω := (rfl)

/-- Pointwise evaluation lemma for `iterSource3D`. -/
theorem iterSource3D_apply (h c k : ℝ)
    (κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    iterSource3D h c k κ a β J K T ν y ω =
      rteSource3D (κ ν y) (a ν y) (β ν y) (planckFun h c k ν (T y)) (J ν y) (K ν y) ω := (rfl)

/-- Updated 3D mean intensity `J'_\nu(x) = S^E_\nu(x) + \mathcal{J}[\mathcal{S}_\nu](x)` in Step 3
of the source-iteration algorithm. -/
def iter3DMeanIntensity (Ω : Set (EuclideanSpace ℝ (Fin 3))) (h c k : ℝ)
    (κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  boundaryMeanIntensity3D Ω (κ ν) (Q ν) x +
    volumeMeanIntensity3D Ω (κ ν) (iterSource3D h c k κ a β J K T ν) x

/-- Unfolding lemma for `iter3DMeanIntensity`. -/
theorem iter3DMeanIntensity_def :
    iter3DMeanIntensity = fun Ω h c k κ a β Q J K T ν x ↦
      boundaryMeanIntensity3D Ω (κ ν) (Q ν) x +
        volumeMeanIntensity3D Ω (κ ν) (iterSource3D h c k κ a β J K T ν) x := (rfl)

/-- Pointwise evaluation lemma for `iter3DMeanIntensity`. -/
theorem iter3DMeanIntensity_apply (Ω : Set (EuclideanSpace ℝ (Fin 3))) (h c k : ℝ)
    (κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    iter3DMeanIntensity Ω h c k κ a β Q J K T ν x =
      boundaryMeanIntensity3D Ω (κ ν) (Q ν) x +
        volumeMeanIntensity3D Ω (κ ν) (iterSource3D h c k κ a β J K T ν) x := (rfl)

/-- Updated 3D radiative flux vector `\mathbf{K}'_\nu(x) = \mathbf{K}^E_\nu(x) +
\mathcal{K}[\mathcal{S}_\nu](x)` in Step 3 of the source-iteration algorithm. -/
def iter3DFluxVector (Ω : Set (EuclideanSpace ℝ (Fin 3))) (h c k : ℝ)
    (κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  boundaryFlux3D Ω (κ ν) (Q ν) x +
    volumeFlux3D Ω (κ ν) (iterSource3D h c k κ a β J K T ν) x

/-- Unfolding lemma for `iter3DFluxVector`. -/
theorem iter3DFluxVector_def :
    iter3DFluxVector = fun Ω h c k κ a β Q J K T ν x ↦
      boundaryFlux3D Ω (κ ν) (Q ν) x +
        volumeFlux3D Ω (κ ν) (iterSource3D h c k κ a β J K T ν) x := (rfl)

/-- Pointwise evaluation lemma for `iter3DFluxVector`. -/
theorem iter3DFluxVector_apply (Ω : Set (EuclideanSpace ℝ (Fin 3))) (h c k : ℝ)
    (κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    iter3DFluxVector Ω h c k κ a β Q J K T ν x =
      boundaryFlux3D Ω (κ ν) (Q ν) x +
        volumeFlux3D Ω (κ ν) (iterSource3D h c k κ a β J K T ν) x := (rfl)

/-- One complete step `(J, K, T) ↦ (J', K', T')` of the 3D anisotropic source-iteration algorithm
(Section 3.2), updating `J'` and `K'` via the boundary-plus-volume integral operators and `T'`
via the radiative equilibrium condition. -/
def iter3DFields (Ω : Set (EuclideanSpace ℝ (Fin 3))) (h c k : ℝ)
    (κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (fields : (ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) ×
      (ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 3) → ℝ)) :
    (ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) ×
      (ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 3) → ℝ) :=
  let J' := iter3DMeanIntensity Ω h c k κ a β Q fields.1 fields.2.1 fields.2.2
  let K' := iter3DFluxVector Ω h c k κ a β Q fields.1 fields.2.1 fields.2.2
  let T' := fun x ↦ Classical.epsilon fun t : ℝ ↦
    0 < t ∧
      ∫ ν in Ioi (0 : ℝ), κ ν x * (1 - a ν x) * planckFun h c k ν t =
        ∫ ν in Ioi (0 : ℝ), κ ν x * (1 - a ν x) * J' ν x
  (J', K', T')

/-- Unfolding lemma for `iter3DFields`. -/
theorem iter3DFields_def :
    iter3DFields = fun Ω h c k κ a β Q fields ↦
      let J' := iter3DMeanIntensity Ω h c k κ a β Q fields.1 fields.2.1 fields.2.2
      let K' := iter3DFluxVector Ω h c k κ a β Q fields.1 fields.2.1 fields.2.2
      let T' := fun x ↦ Classical.epsilon fun t : ℝ ↦
        0 < t ∧
          ∫ ν in Ioi (0 : ℝ), κ ν x * (1 - a ν x) * planckFun h c k ν t =
            ∫ ν in Ioi (0 : ℝ), κ ν x * (1 - a ν x) * J' ν x
      (J', K', T') := (rfl)

/-- `iter3DMeanIntensity` equals the spherical mean intensity of the characteristic solution
`charIntensity3D` by Proposition 1 (`meanIntensity3D_charIntensity3D_eq`). -/
theorem iter3DMeanIntensity_eq_meanIntensity3D
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (h c k ν : ℝ) {κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hκ : ContinuousOn (κ ν) (closure Ω))
    (hQ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q ν p.1 p.2)
      (frontier Ω ×ˢ univ))
    (hS : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
      iterSource3D h c k κ a β J K T ν y (radialDir y x)) Ω) :
    iter3DMeanIntensity Ω h c k κ a β Q J K T ν x =
      meanIntensity3D
        (charIntensity3D Ω (κ ν) (Q ν) (iterSource3D h c k κ a β J K T ν) x) := by
  rw [iter3DMeanIntensity_apply,
    meanIntensity3D_charIntensity3D_eq hΩ hΩo hΩb hx hκ hQ hS]

/-- `iter3DFluxVector` equals the spherical radiative flux of the characteristic solution
`charIntensity3D` by `fluxVector3D_charIntensity3D_eq`. -/
theorem iter3DFluxVector_eq_fluxVector3D
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (h c k ν : ℝ) {κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hκ : ContinuousOn (κ ν) (closure Ω))
    (hQ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q ν p.1 p.2)
      (frontier Ω ×ˢ univ))
    (hS : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
      iterSource3D h c k κ a β J K T ν y (radialDir y x)) Ω) :
    iter3DFluxVector Ω h c k κ a β Q J K T ν x =
      fluxVector3D
        (charIntensity3D Ω (κ ν) (Q ν) (iterSource3D h c k κ a β J K T ν) x) := by
  rw [iter3DFluxVector_apply,
    fluxVector3D_charIntensity3D_eq hΩ hΩo hΩb hx hκ hQ hS]

/-- Monotonicity and invariant-cone preservation of one 3D source-iteration step
`(J, K, T) ↦ (J', K', T')` for `β ∈ [0, 1]` and `a ∈ [0, 1]`: if `0 < T₁ ≤ T₂` and
`‖K₂ - K₁‖ ≤ J₂ - J₁` on `Ω`, then `J₁' ≤ J₂'` and `‖K₂' - K₁'‖ ≤ J₂' - J₁'`. -/
theorem iter3DFields_mono
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩo : IsOpen Ω) (x : EuclideanSpace ℝ (Fin 3))
    {h c k ν : ℝ} (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν)
    {κ a β : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (Q : ℝ → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    {J₁ J₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {K₁ K₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {T₁ T₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hκ_nn : ∀ y ∈ Ω, 0 ≤ κ ν y)
    (ha₀ : ∀ y ∈ Ω, 0 ≤ a ν y) (ha₁ : ∀ y ∈ Ω, a ν y ≤ 1)
    (hβ₀ : ∀ y ∈ Ω, 0 ≤ β ν y) (hβ₁ : ∀ y ∈ Ω, β ν y ≤ 1)
    (hT₁_pos : ∀ y ∈ Ω, 0 < T₁ y) (hT_le : ∀ y ∈ Ω, T₁ y ≤ T₂ y)
    (hJK_le : ∀ y ∈ Ω, ‖K₂ ν y - K₁ ν y‖ ≤ J₂ ν y - J₁ ν y)
    (hS₁ : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
      iterSource3D h c k κ a β J₁ K₁ T₁ ν y (radialDir y x)) Ω)
    (hS₂ : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
      iterSource3D h c k κ a β J₂ K₂ T₂ ν y (radialDir y x)) Ω) :
    let F₁ := iter3DFields Ω h c k κ a β Q (J₁, K₁, T₁)
    let F₂ := iter3DFields Ω h c k κ a β Q (J₂, K₂, T₂)
    F₁.1 ν x ≤ F₂.1 ν x ∧ ‖F₂.2.1 ν x - F₁.2.1 ν x‖ ≤ F₂.1 ν x - F₁.1 ν x := by
  intro F₁ F₂
  let S₁ := iterSource3D h c k κ a β J₁ K₁ T₁ ν
  let S₂ := iterSource3D h c k κ a β J₂ K₂ T₂ ν
  have hS_le : ∀ y ∈ Ω, ∀ ω : UnitSphere 3, S₁ y ω ≤ S₂ y ω := by
    intro y hy ω
    dsimp only [S₁, S₂]
    rw [iterSource3D_apply, iterSource3D_apply, rteSource3D_apply, rteSource3D_apply]
    have hscat : J₁ ν y + β ν y * ⟪ω.1, K₁ ν y⟫_ℝ ≤ J₂ ν y + β ν y * ⟪ω.1, K₂ ν y⟫_ℝ := by
      have hinner : ⟪ω.1, K₁ ν y - K₂ ν y⟫_ℝ ≤ ‖K₂ ν y - K₁ ν y‖ := by
        calc ⟪ω.1, K₁ ν y - K₂ ν y⟫_ℝ ≤ ‖ω.1‖ * ‖K₁ ν y - K₂ ν y‖ := real_inner_le_norm _ _
          _ = ‖K₂ ν y - K₁ ν y‖ := by
            rw [mem_sphere_zero_iff_norm.mp ω.2, one_mul, norm_sub_rev]
      have hβ_mul : β ν y * ⟪ω.1, K₁ ν y - K₂ ν y⟫_ℝ ≤ J₂ ν y - J₁ ν y :=
        (mul_le_mul_of_nonneg_left (hinner.trans (hJK_le y hy)) (hβ₀ y hy)).trans
          (mul_le_of_le_one_left (le_trans (norm_nonneg _) (hJK_le y hy)) (hβ₁ y hy))
      rw [inner_sub_right] at hβ_mul
      linarith
    exact add_le_add
      (mul_le_mul_of_nonneg_left (planckFun_mono_temp hh hc hk hν (hT₁_pos y hy) (hT_le y hy))
        (mul_nonneg (hκ_nn y hy) (sub_nonneg.mpr (ha₁ y hy))))
      (mul_le_mul_of_nonneg_left hscat (mul_nonneg (hκ_nn y hy) (ha₀ y hy)))
  have hJ_diff : F₂.1 ν x - F₁.1 ν x = (4 * Real.pi)⁻¹ *
      ∫ y in Ω, Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
        (S₂ y (radialDir y x) - S₁ y (radialDir y x)) := by
    dsimp only [F₁, F₂, iter3DFields, iter3DMeanIntensity, volumeMeanIntensity3D]
    have hsub : (∫ y in Ω, Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
          S₂ y (radialDir y x)) -
        (∫ y in Ω, Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
          S₁ y (radialDir y x)) =
        ∫ y in Ω, Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
          (S₂ y (radialDir y x) - S₁ y (radialDir y x)) := by
      rw [← integral_sub hS₂ hS₁]
      exact setIntegral_congr_fun hΩo.measurableSet fun y _ ↦ by ring
    change (boundaryMeanIntensity3D Ω (κ ν) (Q ν) x + (4 * Real.pi)⁻¹ *
          ∫ y in Ω, Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
            S₂ y (radialDir y x)) -
        (boundaryMeanIntensity3D Ω (κ ν) (Q ν) x + (4 * Real.pi)⁻¹ *
          ∫ y in Ω, Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
            S₁ y (radialDir y x)) = _
    rw [add_sub_add_left_eq_sub, ← mul_sub, hsub]
  have hJ_le : F₁.1 ν x ≤ F₂.1 ν x := by
    rw [← sub_nonneg, hJ_diff]
    refine mul_nonneg (by positivity) (setIntegral_nonneg hΩo.measurableSet fun y hy ↦ ?_)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hS_le y hy _))
  refine ⟨hJ_le, ?_⟩
  have hF₁_int := integrableOn_flux_of_integrableOn_mean hΩo hS₁
  have hF₂_int := integrableOn_flux_of_integrableOn_mean hΩo hS₂
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
    ((S₂ y (radialDir y x) - S₁ y (radialDir y x)) *
      (Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (3 : ℕ))) • (x - y)
  have hg_int : IntegrableOn g Ω := by
    refine (hF₂_int.sub hF₁_int).congr_fun (fun y _ ↦ ?_) hΩo.measurableSet
    dsimp only [Pi.sub_apply, g, S₁, S₂]
    rw [← sub_smul]; congr 1; ring
  have hSdiff_int : IntegrableOn (fun y ↦
      Real.exp (-segmentOpticalDepth (κ ν) x y) / ‖y - x‖ ^ (2 : ℕ) *
        (S₂ y (radialDir y x) - S₁ y (radialDir y x))) Ω := by
    refine (hS₂.sub hS₁).congr_fun (fun y _ ↦ ?_) hΩo.measurableSet
    dsimp only [Pi.sub_apply, S₁, S₂]; ring
  have hK_diff : F₂.2.1 ν x - F₁.2.1 ν x = (4 * Real.pi)⁻¹ • ∫ y in Ω, g y := by
    dsimp only [F₁, F₂, iter3DFields, iter3DFluxVector, volumeFlux3D, g]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← integral_sub hF₂_int hF₁_int]
    congr 1
    refine setIntegral_congr_fun hΩo.measurableSet fun y _ ↦ ?_
    dsimp only [Pi.sub_apply, S₁, S₂]
    rw [← sub_smul]; congr 1; ring
  rw [hK_diff, hJ_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hg_int.norm hSdiff_int hΩo.measurableSet fun y hy ↦ ?_)) (by positivity)
  rcases eq_or_ne y x with rfl | hyx
  · simp [g]
  · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have hSdiff : 0 ≤ S₂ y (radialDir y x) - S₁ y (radialDir y x) := sub_nonneg.mpr (hS_le y hy _)
    dsimp only [g]
    rw [norm_smul, norm_sub_rev, Real.norm_of_nonneg (mul_nonneg hSdiff (by positivity))]
    field_simp [hn.ne']
    exact le_rfl

/-- Exact characteristic radiance at the center `x = 0` of the unit ball `B(0, 1) ⊆ ℝ³` with
vacuum boundary `Q = 0`, constant extinction `κ₀ ≠ 0`, and constant isotropic source `S₀`:
`I(0, ω) = (S₀ / κ₀) (1 - e^{-κ₀})`. -/
theorem charIntensity3D_ball_zero_const {κ₀ : ℝ} (hκ : κ₀ ≠ 0) (S₀ : ℝ) (ω : UnitSphere 3) :
    charIntensity3D (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (fun _ ↦ κ₀) (fun _ _ ↦ 0) (fun _ _ ↦ S₀) 0 ω =
      (S₀ / κ₀) * (1 - Real.exp (-κ₀)) := by
  rw [charIntensity3D_apply, zero_mul, zero_add, backwardExitTime_ball_zero ω,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ s in (0 : ℝ)..1,
      Real.exp (-segmentOpticalDepth (fun _ ↦ κ₀) 0 (0 - s • ω.1)) * S₀ =
      S₀ * ∫ s in (0 : ℝ)..1, Real.exp (-κ₀ * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [segmentOpticalDepth_sub_smul _ 0 ω hs.1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm s κ₀, neg_mul, mul_comm]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -κ₀⁻¹ * Real.exp (-κ₀ * t)) (Real.exp (-κ₀ * s)) s := by
    intro s _
    have hlin : HasDerivAt (fun t : ℝ ↦ -κ₀ * t) (-κ₀) s := by
      simpa using (hasDerivAt_id s).const_mul (-κ₀)
    refine (hlin.exp.const_mul (-κ₀⁻¹)).congr_deriv ?_
    calc (-κ₀⁻¹) * (Real.exp (-κ₀ * s) * (-κ₀))
      _ = (κ₀⁻¹ * κ₀) * Real.exp (-κ₀ * s) := by ring
      _ = Real.exp (-κ₀ * s) := by rw [inv_mul_cancel₀ hκ, one_mul]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [hκ]; ring

/-- Concrete intended-domain witness verifying `charIntensity3D`, `meanIntensity3D`,
`fluxVector3D`, and the boundary-plus-volume operators on the open unit ball `B(0, 1) ⊆ ℝ³`
with `κ₀ > 0`, `Q = 0`, and constant isotropic source `S₀ ≥ 0`. -/
theorem ball_zero_one_integralFormulation_witness {κ₀ S₀ : ℝ} (hκ : 0 < κ₀) (hS : 0 ≤ S₀) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let I₀ : UnitSphere 3 → ℝ :=
      charIntensity3D Ω (fun _ ↦ κ₀) (fun _ _ ↦ 0) (fun _ _ ↦ S₀) 0
    (∀ ω : UnitSphere 3, I₀ ω = (S₀ / κ₀) * (1 - Real.exp (-κ₀))) ∧
      (∀ ω : UnitSphere 3, 0 ≤ I₀ ω) ∧
      meanIntensity3D I₀ = (S₀ / κ₀) * (1 - Real.exp (-κ₀)) ∧
      fluxVector3D I₀ = 0 ∧
      boundaryMeanIntensity3D Ω (fun _ ↦ κ₀) (fun _ _ ↦ 0) 0 +
        volumeMeanIntensity3D Ω (fun _ ↦ κ₀) (fun _ _ ↦ S₀) 0 =
        (S₀ / κ₀) * (1 - Real.exp (-κ₀)) ∧
      boundaryFlux3D Ω (fun _ ↦ κ₀) (fun _ _ ↦ 0) 0 +
        volumeFlux3D Ω (fun _ ↦ κ₀) (fun _ _ ↦ S₀) 0 = 0 := by
  intro Ω I₀
  have hI₀ : I₀ = fun _ : UnitSphere 3 ↦ (S₀ / κ₀) * (1 - Real.exp (-κ₀)) :=
    funext (charIntensity3D_ball_zero_const hκ.ne' S₀)
  have hnonneg : ∀ ω : UnitSphere 3, 0 ≤ I₀ ω := fun ω ↦
    charIntensity3D_nonneg le_rfl fun _ _ ↦ hS
  have hS_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-segmentOpticalDepth (fun _ ↦ κ₀) 0 y) / ‖y - 0‖ ^ (2 : ℕ) * S₀) Ω := by
    have hnorm_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - 0‖ ^ (-2 : ℝ))
        (Metric.ball 0 1) := by
      rw [TauCeti.integrableOn_fun_norm_sub_addHaar (f := fun r : ℝ ↦ r ^ (-2 : ℝ))]
      have hcongr : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
          (r ^ (-2 : ℝ))) (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) := by
        intro r hr
        dsimp only
        rw [finrank_euclideanSpace_fin, smul_eq_mul,
          ← Real.rpow_natCast r (3 - 1), ← Real.rpow_add hr.1]
        norm_num
      exact (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1)).congr_fun
        hcongr.symm measurableSet_Ioo
    have hpunct : (Ω \ {(0 : EuclideanSpace ℝ (Fin 3))}) =ᵐ[volume] Ω := by
      rw [ae_eq_set]
      refine ⟨by simp, measure_mono_null (fun y hy ↦ ?_)
        (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))⟩
      by_contra hy0
      exact hy.2 ⟨hy.1, hy0⟩
    have haesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-segmentOpticalDepth (fun _ ↦ κ₀) 0 y) / ‖y - 0‖ ^ (2 : ℕ) * S₀)
        (volume.restrict Ω) := by
      rw [← Measure.restrict_congr_set hpunct]
      refine (((Real.continuous_exp.comp_continuousOn
        ((continuousOn_segmentOpticalDepth (convex_ball 0 1) isBounded_ball
          (subset_closure (mem_ball_self zero_lt_one)) continuousOn_const).neg.mono
          (Set.sdiff_subset.trans subset_closure))).div
        ((continuous_id.sub continuous_const).norm.pow 2).continuousOn fun y hy ↦
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.2))).mul
        continuousOn_const).aestronglyMeasurable
        (measurableSet_ball.diff (measurableSet_singleton _))
    refine (hnorm_int.const_mul S₀).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y _
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · have hn : 0 < ‖y - 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
      have htau_nn : 0 ≤ segmentOpticalDepth (fun _ ↦ κ₀) 0 y := by
        rw [segmentOpticalDepth_def]
        exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hκ.le
      have hexp_le : Real.exp (-segmentOpticalDepth (fun _ ↦ κ₀) 0 y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (by positivity)),
        Real.norm_of_nonneg hS, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hS
      rw [div_le_iff₀ (pow_pos hn 2)]
      calc Real.exp (-segmentOpticalDepth (fun _ ↦ κ₀) 0 y) ≤ 1 := hexp_le
        _ = ‖y - 0‖ ^ (-2 : ℝ) * ‖y - 0‖ ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast ‖y - 0‖ 2, ← Real.rpow_add hn]; norm_num
  refine ⟨fun ω ↦ congrFun hI₀ ω, hnonneg, ?_, ?_, ?_, ?_⟩
  · rw [hI₀, meanIntensity3D_const]
  · rw [hI₀, fluxVector3D_const]
  · dsimp only [I₀] at hI₀
    rw [← meanIntensity3D_charIntensity3D_eq (convex_ball 0 1) isOpen_ball isBounded_ball
      (mem_ball_self zero_lt_one) continuousOn_const continuousOn_const hS_int, hI₀,
      meanIntensity3D_const]
  · dsimp only [I₀] at hI₀
    rw [← fluxVector3D_charIntensity3D_eq (convex_ball 0 1) isOpen_ball isBounded_ball
      (mem_ball_self zero_lt_one) continuousOn_const continuousOn_const hS_int, hI₀,
      fluxVector3D_const]

end Papers.arxiv_2306_05833
