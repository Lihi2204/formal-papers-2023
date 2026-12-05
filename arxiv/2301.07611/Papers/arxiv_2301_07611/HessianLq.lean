module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2301_07611.CampanatoCaccioppoli
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2301_07611.DeGiorgiTools
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local $C^{1,1-3/q}$ Regularity for Constant-Coefficient Equations with $L^q_{\mathrm{loc}}$ Data

Proves interior $C^{1, 1 - 3/q}$ regularity
(`exists_contDiffOn_one_locally_holder_gradient_of_div_memLp` and its continuous-input form) for
local $H^1$ weak solutions of constant-coefficient uniformly elliptic equations
$-\nabla\cdot(A\nabla u) = g$ with $g \in L^q_{\mathrm{loc}}$, $q > 3$, via harmonic/elliptic
replacement on balls, the Poincaré inequality on $H^1_0(B_r)$, constant-coefficient Campanato
gradient decay (`TauCeti.PDE.setIntegral_norm_gradient_sub_setAverage_sq_le_add_of_frozen`),
and the inhomogeneous decay iteration lemma (`technical_lemma_inhom_DG`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti.MeasureTheory
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup

private lemma measureReal_ball_pos_lq (z : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball z r) :=
  ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne

private lemma elliptic_replacement_lq_ball_err {q : ℝ} (hq : 3 < q)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (hA : IsUniformlyElliptic (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (fun _ ↦ A) lam Lam)
    {z : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (u : TauCeti.W1p volume (⟨Metric.ball z r, Metric.isOpen_ball⟩ : Opens _) 2)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_q : MemLp g (ENNReal.ofReal q) (volume.restrict (Metric.ball z r)))
    (hu : ∀ v : TauCeti.W1p0 volume (⟨Metric.ball z r, Metric.isOpen_ball⟩ : Opens _) 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 u
          (v : TauCeti.W1p volume (⟨Metric.ball z r, Metric.isOpen_ball⟩ : Opens _) 2) =
        ∫ x in Metric.ball z r,
          g x * TauCeti.W1p.value
            (v : TauCeti.W1p volume (⟨Metric.ball z r, Metric.isOpen_ball⟩ : Opens _) 2) x) :
    ∃ w : TauCeti.W1p volume (⟨Metric.ball z r, Metric.isOpen_ball⟩ : Opens _) 2,
      (∀ v : TauCeti.W1p0 volume (⟨Metric.ball z r, Metric.isOpen_ball⟩ : Opens _) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 w
          (v : TauCeti.W1p volume (⟨Metric.ball z r, Metric.isOpen_ball⟩ : Opens _) 2) = 0) ∧
      ∫ x in Metric.ball z r, ‖TauCeti.W1p.gradient u x - TauCeti.W1p.gradient w x‖ ^ 2 ≤
        (4 / lam ^ 2) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 - 2 / q) *
          (eLpNorm g (ENNReal.ofReal q) (volume.restrict (Metric.ball z r))).toReal ^ 2 *
          r ^ (5 - 6 / q) := by
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball z r, Metric.isOpen_ball⟩
  have hA_on : TauCeti.PDE.UniformlyEllipticOn (B : Set _) (fun _ ↦ A) lam Lam :=
    (hA.mono_set (V := (B : Set _)) fun _ _ ↦ Set.mem_univ _).toUniformlyEllipticOn
      ⟨z, Metric.mem_ball_self hr⟩
  obtain ⟨w, ⟨hwu, hw⟩, -⟩ :=
    hA_on.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
      aestronglyMeasurable_const (b := 0) (c := 0) aestronglyMeasurable_const
      aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) (gamma := 0)
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (z := z) (R := r) subset_rfl
      (by simpa only [zero_mul] using hA.pos_theta) 0 u
  have hw0 : ∀ v : TauCeti.W1p0 volume B 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 w (v : TauCeti.W1p volume B 2) = 0 :=
    fun v ↦ (hw v).trans rfl
  have huw : u - w ∈ TauCeti.w1p0Submodule volume B 2 := by
    rw [← neg_sub w u]
    exact (TauCeti.w1p0Submodule volume B 2).neg_mem hwu
  let d : TauCeti.W1p volume B 2 := u - w
  let d0 : TauCeti.W1p0 volume B 2 := ⟨d, huw⟩
  have hvol0 : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    measureReal_ball_pos_lq (0 : EuclideanSpace ℝ (Fin 3)) one_pos
  have h2q : (2 : ℝ) ≤ q := by linarith
  have hel := Measure.eLpNorm_ball_le_mul_rpow volume (f := g) (p₀ := 2) (p := q)
    (x₀ := z) (R := r) two_pos h2q hg_q.aestronglyMeasurable
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, finrank_euclideanSpace_fin] at hel
  have hg2 : MemLp g 2 (volume.restrict (Metric.ball z r)) := by
    rw [memLp_iff]
    exact hel.trans_lt (ENNReal.mul_lt_top hg_q.eLpNorm_lt_top ENNReal.ofReal_lt_top)
  let N_2 : ℝ := (eLpNorm g 2 (volume.restrict (Metric.ball z r))).toReal
  let N_q : ℝ := (eLpNorm g (ENNReal.ofReal q) (volume.restrict (Metric.ball z r))).toReal
  have he2_real : N_2 ≤
      N_q * (r ^ 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ^
        (1 / 2 - 1 / q) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hg_q.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top) hel
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand A
      ((0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x)
      ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) ⊤ (volume.restrict (B : Set _)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
      hA_on.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ hx η ξ ↦ hA_on.upper_bound hx η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hcoer : lam * ‖TauCeti.W1p.gradient d‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 d (d0 : TauCeti.W1p volume B 2) :=
    hA_on.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
      (b := 0) (c := 0) (gamma := 0) aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) d
  have henergy : TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 d (d0 : TauCeti.W1p volume B 2) =
      ∫ x in Metric.ball z r, g x * TauCeti.W1p.value d x := by
    have hsub := TauCeti.PDE.energyFormH1_sub_left (a := fun _ ↦ A) (b := 0) (c := 0) hcoeff u
      (d0 : TauCeti.W1p volume B 2) w
    change TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 (u - w) _ = _ at hsub
    rw [hsub, hu d0, hw0 d0, sub_zero]
  have hrhs_le : ∫ x in Metric.ball z r, g x * TauCeti.W1p.value d x ≤
      N_2 * (2 * r * ‖TauCeti.W1p.gradient d‖) := by
    have heq : ∫ x in Metric.ball z r, g x * TauCeti.W1p.value d x =
        ⟪hg2.toLp g, TauCeti.W1p.value d⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (hg2.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hcs : ⟪hg2.toLp g, TauCeti.W1p.value d⟫_ℝ ≤ ‖hg2.toLp g‖ * ‖TauCeti.W1p.value d‖ :=
      real_inner_le_norm _ _
    have hpoin : ‖TauCeti.W1p.value d‖ ≤ 2 * r * ‖TauCeti.W1p.gradient d‖ :=
      TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball (Omega := B)
        (c := z) (R := r) subset_rfl huw
    have hn2 : ‖hg2.toLp g‖ = N_2 := Lp.norm_toLp g hg2
    rw [heq, ← hn2]
    exact hcs.trans (mul_le_mul_of_nonneg_left hpoin (norm_nonneg _))
  have hlam : 0 < lam := hA.pos_theta
  have hgrad_le : ‖TauCeti.W1p.gradient d‖ ≤ (2 / lam) * r * N_2 := by
    rcases (norm_nonneg (TauCeti.W1p.gradient d)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
    · have h1 : lam * ‖TauCeti.W1p.gradient d‖ ^ 2 ≤ (2 * r * N_2) * ‖TauCeti.W1p.gradient d‖ :=
        (hcoer.trans henergy.le).trans (hrhs_le.trans_eq (by ring))
      rw [sq, ← mul_assoc] at h1
      have h2 : lam * ‖TauCeti.W1p.gradient d‖ ≤ 2 * r * N_2 := le_of_mul_le_mul_right h1 hpos
      exact (le_div_iff₀' hlam).2 h2 |>.trans_eq (by ring)
  have hint_eq : ∫ x in Metric.ball z r, ‖TauCeti.W1p.gradient u x - TauCeti.W1p.gradient w x‖ ^ 2 =
      ‖TauCeti.W1p.gradient d‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    have hgd : TauCeti.W1p.gradient d = TauCeti.W1p.gradient u - TauCeti.W1p.gradient w :=
      TauCeti.W1p.gradient_sub u w
    filter_upwards [hgd ▸ Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient w)] with
      x hx
    rw [hx, Pi.sub_apply]
  refine ⟨w, hw0, ?_⟩
  rw [hint_eq]
  calc ‖TauCeti.W1p.gradient d‖ ^ 2
      ≤ ((2 / lam) * r * N_2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
    _ ≤ ((2 / lam) * r * (N_q *
          (r ^ 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ^
            (1 / 2 - 1 / q))) ^ 2 := by gcongr
    _ = (4 / lam ^ 2) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 - 2 / q) *
          N_q ^ 2 * r ^ (5 - 6 / q) := by
        have hpow : ((r ^ 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ^
            (1 / 2 - 1 / q)) ^ 2 =
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 - 2 / q) *
              r ^ (3 - 6 / q) := by
          rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
            show (1 / 2 - 1 / q) * 2 = 1 - 2 / q by ring,
            Real.mul_rpow (by positivity) hvol0.le, ← Real.rpow_natCast r 3, Nat.cast_ofNat,
            ← Real.rpow_mul hr.le, show (3 : ℝ) * (1 - 2 / q) = 3 - 6 / q by ring, mul_comm]
        have hrpow_add : r ^ 2 * r ^ (3 - 6 / q) = r ^ (5 - 6 / q) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr, Nat.cast_ofNat]
          congr 1; ring
        rw [mul_pow, mul_pow, mul_pow, div_pow, hpow]
        calc 2 ^ 2 / lam ^ 2 * r ^ 2 * (N_q ^ 2 *
              (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 - 2 / q) *
                r ^ (3 - 6 / q)))
            = (4 / lam ^ 2) *
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 - 2 / q) *
                N_q ^ 2 * (r ^ 2 * r ^ (3 - 6 / q)) := by ring
          _ = (4 / lam ^ 2) *
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 - 2 / q) *
                N_q ^ 2 * r ^ (5 - 6 / q) := by rw [hrpow_add]

end

private lemma integrableOn_closedBall_grad_lq {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (u : TauCeti.W1p volume Omega 2) {z : EuclideanSpace ℝ (Fin 3)} {R t : ℝ}
    (hball : Metric.ball z R ⊆ (Omega : Set _)) (ht : t ≤ R) :
    IntegrableOn (TauCeti.W1p.gradient u) (Metric.closedBall z t) := by
  rcases ht.lt_or_eq with ht | rfl
  · exact MemLp.integrableOn_of_subset (Lp.memLp (TauCeti.W1p.gradient u)) one_le_two
      ((Metric.closedBall_subset_ball ht).trans hball) measure_closedBall_lt_top.ne
  · exact (MemLp.integrableOn_of_subset (Lp.memLp (TauCeti.W1p.gradient u)) one_le_two
      hball measure_ball_lt_top.ne).congr_set_ae (volume.addHaar_closedBall_ae_eq_ball z t)

private lemma sq_setAverage_closedBall_grad_sub_mul_le {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (u : TauCeti.W1p volume Omega 2) {z : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hball : Metric.ball z t ⊆ (Omega : Set _)) (ht : 0 < t) :
    (⨍ y in Metric.closedBall z t,
        ‖TauCeti.W1p.gradient u y - ⨍ w in Metric.closedBall z t, TauCeti.W1p.gradient u w‖) ^ 2 *
        volume.real (Metric.ball z t) ≤
      ∫ x in Metric.ball z t,
        ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z t, TauCeti.W1p.gradient u y‖ ^ 2 := by
  rw [Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball z t)]
  have hpos := measureReal_ball_pos_lq z ht
  have hint := MemLp.integrableOn_of_subset (Lp.memLp (TauCeti.W1p.gradient u)) one_le_two
    hball measure_ball_lt_top.ne
  have hJ := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq (measure_ball_pos volume z ht).ne'
    measure_ball_lt_top.ne (hint.sub (integrableOn_const measure_ball_lt_top.ne))
    (MemLp.integrableOn_norm_sub_sq_of_subset (Lp.memLp (TauCeti.W1p.gradient u)) hball
      measure_ball_lt_top.ne (⨍ y in Metric.ball z t, TauCeti.W1p.gradient u y))
  have hav : ⨍ x in Metric.ball z t,
        ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z t, TauCeti.W1p.gradient u y‖ ^ 2 =
      (volume.real (Metric.ball z t))⁻¹ *
        ∫ x in Metric.ball z t,
          ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z t, TauCeti.W1p.gradient u y‖ ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
  simp only [Pi.sub_apply] at hJ
  rw [hav] at hJ
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hJ hpos.le
    _ = _ := by field_simp

private lemma sq_norm_setAverage_closedBall_grad_mul_le {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (u : TauCeti.W1p volume Omega 2) {z : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hball : Metric.ball z t ⊆ (Omega : Set _)) :
    ‖⨍ y in Metric.closedBall z t, TauCeti.W1p.gradient u y‖ ^ 2 *
        volume.real (Metric.ball z t) ≤
      ∫ x in Metric.ball z t, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  rw [Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball z t)]
  have h := TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
    measure_ball_lt_top.ne
    (MemLp.integrableOn_of_subset (Lp.memLp (TauCeti.W1p.gradient u)) one_le_two hball
      measure_ball_lt_top.ne)
    (MemLp.integrableOn_norm_sub_sq_of_subset (Lp.memLp (TauCeti.W1p.gradient u)) hball
      measure_ball_lt_top.ne 0)
  simp only [sub_zero] at h
  rw [h, mul_comm]
  exact le_add_of_nonneg_left (setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity)

private lemma holderOnWith_grad_ball_of_div_memLp {q : ℝ} (hq : 3 < q)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (hA : IsUniformlyElliptic (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (fun _ ↦ A) lam Lam)
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {u : TauCeti.W1p volume Omega 2}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ∀ v : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 u (v : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set _), g x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 < R)
    (hballR : Metric.ball x₀ R ⊆ (Omega : Set _))
    (hg_q : MemLp g (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ R))) :
    ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (1 - 3 / q))
      (preciseRepresentative volume
        (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
      (Metric.ball x₀ (R / 2)) := by
  let α : ℝ := 1 - 3 / q
  have hα_pos : 0 < α := sub_pos.2 ((div_lt_one (by linarith)).2 hq)
  let β : ℝ := 5 - 6 / q
  let γ : ℝ := 5
  let δ : ℝ := (β + γ) / 2
  have hβ_eq : β = 3 + 2 * α := by dsimp only [β, α]; ring
  have hβγ : β < γ := by
    dsimp only [β, γ]
    have : 0 < 6 / q := div_pos (by norm_num) (by linarith)
    linarith
  have hδγ : δ < γ := by dsimp only [δ]; linarith
  have hβδ : β < δ := by dsimp only [δ]; linarith
  have hlam : 0 < lam := hA.pos_theta
  have hLam : 0 < Lam := hA.pos_Lambda
  have hAl : ∀ ξ : EuclideanSpace ℝ (Fin 3), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ := fun ξ ↦ by
    simpa [Matrix.toQuadraticForm'_apply] using
      hA.lower_bound (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 3))) ξ
  have hAu : ∀ ξ : EuclideanSpace ℝ (Fin 3), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun ξ ↦ by
    simpa [Matrix.toQuadraticForm'_apply] using
      (le_abs_self _).trans ((hA.upper_bound 0 ξ ξ).trans_eq (by ring))
  let D : ℝ := 2 ^ (3 * (2 + 1) + 10) * ((2 + 1 : ℕ) + 1) ^ 2 * √(Lam / lam) ^ (2 + 1 + 2)
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨C_iter, hC_iter, hiter⟩ := technical_lemma_inhom_DG (A := 4 * D) (β := β) (γ := γ)
    (δ := δ) (by positivity) hβγ hδγ
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hvol0 : 0 < vol0 := measureReal_ball_pos_lq (0 : EuclideanSpace ℝ (Fin 3)) one_pos
  let N_q : ℝ := (eLpNorm g (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ R))).toReal
  let B_const : ℝ := (4 * D + 2) * ((4 / lam ^ 2) * vol0 ^ (1 - 2 / q) * N_q ^ 2)
  have hB0 : 0 ≤ B_const := by positivity
  let R₀ : ℝ := R / 2
  have hR₀ : 0 < R₀ := half_pos hR
  have hstep (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ Metric.ball x₀ R₀)
      (ρ r : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrR : r ≤ R₀) :
      ∫ x in Metric.ball z ρ,
          ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z ρ, TauCeti.W1p.gradient u y‖ ^ 2 ≤
        (4 * D) * (ρ / r) ^ γ *
            (∫ x in Metric.ball z r,
              ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z r, TauCeti.W1p.gradient u y‖ ^ 2) +
          B_const * r ^ β := by
    have hr : 0 < r := hρ.trans_le hρr
    have hball_zr : Metric.ball z r ⊆ Metric.ball x₀ R := fun y hy ↦ by
      have hz' : dist z x₀ < R / 2 := hz
      have hr' : r ≤ R / 2 := hrR
      rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y z x₀]
    have hball_zO : Metric.ball z r ⊆ (Omega : Set _) := hball_zr.trans hballR
    let Br : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball z r, Metric.isOpen_ball⟩
    have hBrO : Br ≤ Omega := hball_zO
    let uBr : TauCeti.W1p volume Br 2 := TauCeti.W1p.restrictL hBrO u
    have huBr : ∀ v : TauCeti.W1p0 volume Br 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 uBr (v : TauCeti.W1p volume Br 2) =
          ∫ x in Metric.ball z r, g x * TauCeti.W1p.value (v : TauCeti.W1p volume Br 2) x :=
      fun v ↦ TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral hBrO hu v
    have hgr : MemLp g (ENNReal.ofReal q) (volume.restrict (Metric.ball z r)) :=
      hg_q.mono_measure (Measure.restrict_mono hball_zr le_rfl)
    obtain ⟨w, hw0, hw_err⟩ := elliptic_replacement_lq_ball_err hq hA hr uBr hgr huBr
    have hdec := TauCeti.PDE.setIntegral_norm_gradient_sub_setAverage_sq_le_add_of_frozen
      (n := 2) (A := A) (u := u) (lam := lam) (Lam := Lam) hlam hAl hAu hw0 hball_zO hρ hρr
    have heq_err : ∫ x in Metric.ball z r,
          ‖TauCeti.W1p.gradient u x - TauCeti.W1p.gradient w x‖ ^ 2 =
        ∫ x in Metric.ball z r, ‖TauCeti.W1p.gradient uBr x - TauCeti.W1p.gradient w x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae hBrO u] with x hx
      rw [hx]
    have hN_le : (eLpNorm g (ENNReal.ofReal q) (volume.restrict (Metric.ball z r))).toReal ≤ N_q :=
      ENNReal.toReal_mono hg_q.eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono hball_zr le_rfl))
    have h_err_bd : ∫ x in Metric.ball z r,
          ‖TauCeti.W1p.gradient u x - TauCeti.W1p.gradient w x‖ ^ 2 ≤
        (4 / lam ^ 2) * vol0 ^ (1 - 2 / q) * N_q ^ 2 * r ^ β := by
      rw [heq_err]
      refine hw_err.trans ?_
      change (4 / lam ^ 2) * vol0 ^ (1 - 2 / q) *
          (eLpNorm g (ENNReal.ofReal q) (volume.restrict (Metric.ball z r))).toReal ^ 2 * r ^ β ≤ _
      gcongr
    refine hdec.trans ?_
    have hI_nn : 0 ≤ ∫ x in Metric.ball z r,
        ‖TauCeti.W1p.gradient u x - TauCeti.W1p.gradient w x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hpow_nat : (ρ / r) ^ (2 + 1 + 2) = (ρ / r) ^ γ := by
      dsimp only [γ]; norm_cast
    calc 4 * D * (ρ / r) ^ (2 + 1 + 2) *
          (∫ x in Metric.ball z r,
            ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z r, TauCeti.W1p.gradient u y‖ ^ 2) +
          (4 * D + 2) *
            ∫ x in Metric.ball z r, ‖TauCeti.W1p.gradient u x - TauCeti.W1p.gradient w x‖ ^ 2
        ≤ (4 * D) * (ρ / r) ^ γ *
            (∫ x in Metric.ball z r,
              ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z r, TauCeti.W1p.gradient u y‖ ^ 2) +
            (4 * D + 2) * ((4 / lam ^ 2) * vol0 ^ (1 - 2 / q) * N_q ^ 2 * r ^ β) := by
          rw [hpow_nat]
          gcongr
      _ = (4 * D) * (ρ / r) ^ γ *
            (∫ x in Metric.ball z r,
              ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z r, TauCeti.W1p.gradient u y‖ ^ 2) +
            B_const * r ^ β := by
          dsimp only [B_const]; ring
  let V : ℝ := ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient u x‖ ^ 2
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  let M_osc_sq : ℝ := C_iter * (V / R₀ ^ β + B_const)
  have hM_osc_nn : 0 ≤ M_osc_sq := by positivity
  let M_osc : ℝ := √(M_osc_sq / vol0)
  have hosc (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ Metric.ball x₀ R₀) (t : ℝ)
      (ht : 0 < t) (htR : t ≤ R₀) :
      ⨍ y in Metric.closedBall z t,
          ‖TauCeti.W1p.gradient u y - ⨍ w in Metric.closedBall z t, TauCeti.W1p.gradient u w‖ ≤
        M_osc * t ^ α := by
    let φ : ℝ → ℝ := fun s ↦ ∫ x in Metric.ball z s,
      ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z s, TauCeti.W1p.gradient u y‖ ^ 2
    have hball_zR : Metric.ball z R₀ ⊆ Metric.ball x₀ R := fun y hy ↦ by
      have hy' : dist y z < R / 2 := hy
      have hz' : dist z x₀ < R / 2 := hz
      rw [Metric.mem_ball]; linarith [dist_triangle y z x₀]
    have hball_zR₀ : Metric.ball z R₀ ⊆ (Omega : Set _) := hball_zR.trans hballR
    have hmono : MonotoneOn φ (Set.Ioc 0 R₀) := fun a _ b hb hab ↦ by
      have ha_ball : Metric.ball z a ⊆ Metric.ball z b := Metric.ball_subset_ball hab
      have hb_Om : Metric.ball z b ⊆ (Omega : Set _) :=
        (Metric.ball_subset_ball hb.2).trans hball_zR₀
      have hmin : ∫ x in Metric.ball z a,
            ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z a, TauCeti.W1p.gradient u y‖ ^ 2 ≤
          ∫ x in Metric.ball z a,
            ‖TauCeti.W1p.gradient u x - ⨍ y in Metric.ball z b, TauCeti.W1p.gradient u y‖ ^ 2 := by
        rw [TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
          measure_ball_lt_top.ne
          (MemLp.integrableOn_of_subset (Lp.memLp (TauCeti.W1p.gradient u)) one_le_two
            (ha_ball.trans hb_Om) measure_ball_lt_top.ne)
          (MemLp.integrableOn_norm_sub_sq_of_subset (Lp.memLp (TauCeti.W1p.gradient u))
            (ha_ball.trans hb_Om) measure_ball_lt_top.ne
            (⨍ y in Metric.ball z b, TauCeti.W1p.gradient u y))]
        exact le_add_of_nonneg_right (by positivity)
      refine hmin.trans (setIntegral_mono_set
        (MemLp.integrableOn_norm_sub_sq_of_subset (Lp.memLp (TauCeti.W1p.gradient u))
          hb_Om measure_ball_lt_top.ne _)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ha_ball.eventuallySubset)
    have hnn : ∀ s ∈ Set.Ioc (0 : ℝ) R₀, 0 ≤ φ s := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hit := hiter (φ := φ) (R₀ := R₀) (B := B_const) hB0 hmono hnn
      (fun ρ' r' h1 h2 h3 ↦ hstep z hz ρ' r' h1 h2 h3) t R₀ ht htR le_rfl
    have hInt_V : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2)
        (Metric.ball x₀ R) volume :=
      ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure
        (Measure.restrict_mono hballR le_rfl)).norm.integrable_sq
    have hφR_le : φ R₀ ≤ V := by
      have hmin0 : φ R₀ ≤ ∫ x in Metric.ball z R₀, ‖TauCeti.W1p.gradient u x - 0‖ ^ 2 := by
        dsimp only [φ]
        rw [TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
          measure_ball_lt_top.ne
          (MemLp.integrableOn_of_subset (Lp.memLp (TauCeti.W1p.gradient u)) one_le_two
            hball_zR₀ measure_ball_lt_top.ne)
          (MemLp.integrableOn_norm_sub_sq_of_subset (Lp.memLp (TauCeti.W1p.gradient u))
            hball_zR₀ measure_ball_lt_top.ne 0)]
        exact le_add_of_nonneg_right (by positivity)
      simp only [sub_zero] at hmin0
      exact hmin0.trans (setIntegral_mono_set hInt_V
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hball_zR.eventuallySubset)
    have ht_pow : (t / R₀) ^ δ ≤ (t / R₀) ^ β :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos ht hR₀) ((div_le_one hR₀).2 htR) hβδ.le
    have hψt : φ t ≤ M_osc_sq * t ^ β := by
      calc φ t ≤ C_iter * ((t / R₀) ^ δ * φ R₀ + B_const * t ^ β) := hit
        _ ≤ C_iter * ((t / R₀) ^ β * V + B_const * t ^ β) := by gcongr
        _ = C_iter * (V / R₀ ^ β + B_const) * t ^ β := by
            rw [Real.div_rpow ht.le hR₀.le]; ring
        _ = M_osc_sq * t ^ β := rfl
    have hball_zt : Metric.ball z t ⊆ (Omega : Set _) :=
      (Metric.ball_subset_ball htR).trans hball_zR₀
    have hj := (sq_setAverage_closedBall_grad_sub_mul_le u hball_zt ht).trans hψt
    rw [Measure.addHaar_real_ball_of_pos _ z ht, finrank_euclideanSpace_fin,
      mul_comm _ vol0] at hj
    have hpow_split : t ^ β = t ^ (3 : ℕ) * (t ^ α) ^ 2 := by
      rw [hβ_eq, ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht.le, Nat.cast_ofNat,
        ← Real.rpow_natCast t 3, Nat.cast_ofNat, ← Real.rpow_add ht]
      congr 1; ring
    rw [hpow_split] at hj
    have hdiv : (⨍ y in Metric.closedBall z t,
        ‖TauCeti.W1p.gradient u y -
          ⨍ w in Metric.closedBall z t, TauCeti.W1p.gradient u w‖) ^ 2 ≤
        M_osc_sq / vol0 * (t ^ α) ^ 2 := by
      have hj' : (⨍ y in Metric.closedBall z t,
          ‖TauCeti.W1p.gradient u y -
            ⨍ w in Metric.closedBall z t, TauCeti.W1p.gradient u w‖) ^ 2 * vol0 *
          t ^ (3 : ℕ) ≤ M_osc_sq * (t ^ α) ^ 2 * t ^ (3 : ℕ) :=
        calc _ = (⨍ y in Metric.closedBall z t,
              ‖TauCeti.W1p.gradient u y -
                ⨍ w in Metric.closedBall z t, TauCeti.W1p.gradient u w‖) ^ 2 *
                (vol0 * t ^ (3 : ℕ)) := by ring
          _ ≤ M_osc_sq * (t ^ (3 : ℕ) * (t ^ α) ^ 2) := hj
          _ = M_osc_sq * (t ^ α) ^ 2 * t ^ (3 : ℕ) := by ring
      have hdiv' : (⨍ y in Metric.closedBall z t,
          ‖TauCeti.W1p.gradient u y -
            ⨍ w in Metric.closedBall z t, TauCeti.W1p.gradient u w‖) ^ 2 * vol0 ≤
          M_osc_sq * (t ^ α) ^ 2 :=
        le_of_mul_le_mul_right hj' (pow_pos ht 3)
      exact ((le_div_iff₀ hvol0).2 hdiv').trans_eq (div_mul_eq_mul_div _ _ _).symm
    rw [← Real.sqrt_sq (average_nonneg fun _ ↦ norm_nonneg _),
      ← Real.sqrt_sq (Real.rpow_nonneg ht.le α), ← Real.sqrt_mul' _ (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hdiv
  let B_avg : ℝ := √(V / (vol0 * R₀ ^ 3))
  have havg (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ Metric.ball x₀ R₀) :
      ‖⨍ y in Metric.closedBall z R₀, TauCeti.W1p.gradient u y‖ ≤ B_avg := by
    have hball_zR : Metric.ball z R₀ ⊆ Metric.ball x₀ R := fun y hy ↦ by
      have hy' : dist y z < R / 2 := hy
      have hz' : dist z x₀ < R / 2 := hz
      rw [Metric.mem_ball]; linarith [dist_triangle y z x₀]
    have hball_zO : Metric.ball z R₀ ⊆ (Omega : Set _) := hball_zR.trans hballR
    have hInt_V : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2)
        (Metric.ball x₀ R) volume :=
      ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure
        (Measure.restrict_mono hballR le_rfl)).norm.integrable_sq
    have h1 := (sq_norm_setAverage_closedBall_grad_mul_le u hball_zO).trans
      (setIntegral_mono_set hInt_V (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hball_zR.eventuallySubset)
    rw [Measure.addHaar_real_ball_of_pos _ z hR₀, finrank_euclideanSpace_fin] at h1
    have hsq : ‖⨍ y in Metric.closedBall z R₀, TauCeti.W1p.gradient u y‖ ^ 2 ≤
        V / (vol0 * R₀ ^ 3) := by
      rw [mul_comm (R₀ ^ 3) vol0] at h1
      exact (le_div_iff₀ (by positivity)).2 h1
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hcamp := holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
    (α := Real.toNNReal α) (M := M_osc) (B := B_avg) (ρ := R₀)
    (Real.toNNReal_pos.2 hα_pos) hR₀
    (fun z hz ↦
      have hball_zR : Metric.ball z R₀ ⊆ Metric.ball x₀ R := fun y hy ↦ by
        have hy' : dist y z < R / 2 := hy
        have hz' : dist z x₀ < R / 2 := hz
        rw [Metric.mem_ball]; linarith [dist_triangle y z x₀]
      integrableOn_closedBall_grad_lq u (hball_zR.trans hballR) le_rfl)
    (fun z hz t ht htR ↦ by
      simpa only [Real.coe_toNNReal α hα_pos.le] using hosc z hz t ht htR)
    havg
  exact ⟨_, hcamp⟩

/-- **Local $C^{1, 1 - 3/q}$ regularity for constant-coefficient elliptic equations**: if
`A` is a constant uniformly elliptic `3 × 3` matrix, `q > 3`, `g ∈ L^q_loc(Ω)`, and
`u ∈ H¹(Ω)` solves `-∇ · (A ∇u) = g` weakly against `H¹₀(Ω)`, then `u` agrees almost
everywhere on `Ω` with a `C¹(Ω)` function `u₁` whose classical gradient equals `∇u` a.e.
on `Ω` and is locally `(1 - 3 / q)`-Hölder continuous on `Ω`. -/
theorem exists_contDiffOn_one_locally_holder_gradient_of_div_memLp {q : ℝ} (hq : 3 < q)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (hA : IsUniformlyElliptic (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (fun _ ↦ A) lam Lam)
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {u : TauCeti.W1p volume Omega 2}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_loc : ∀ x ∈ Omega, ∃ R > 0, Metric.ball x R ⊆ (Omega : Set _) ∧
      MemLp g (ENNReal.ofReal q) (volume.restrict (Metric.ball x R)))
    (hu : ∀ v : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 u (v : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set _), g x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) :
    ∃ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiffOn ℝ 1 u₁ Omega ∧
      TauCeti.W1p.value u =ᵐ[volume.restrict (Omega : Set _)] u₁ ∧
      (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
          volume.restrict (Omega : Set _)] gradient u₁ ∧
      ∀ x ∈ Omega, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal (1 - 3 / q)) (gradient u₁) T := by
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    preciseRepresentative volume
      (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  have hα_pos : 0 < 1 - 3 / q := sub_pos.2 ((div_lt_one (by linarith)).2 hq)
  have hG_hol : ∀ x ∈ Omega, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) G T := by
    intro x hx
    obtain ⟨R, hR, hballR, hg_q⟩ := hg_loc x hx
    obtain ⟨K, hK⟩ := holderOnWith_grad_ball_of_div_memLp hq hA hu hR hballR hg_q
    refine ⟨Metric.ball x (R / 2) ∩ (Omega : Set _),
      Filter.inter_mem (Metric.ball_mem_nhds x (half_pos hR)) (Omega.isOpen.mem_nhds hx), K,
      hK.mono inter_subset_left⟩
  have hG_cont : ContinuousOn G Omega := by
    intro x hx
    obtain ⟨T, hT, K, hK⟩ := hG_hol x hx
    exact ((hK.continuousOn (Real.toNNReal_pos.2 hα_pos)).continuousAt hT).continuousWithinAt
  have hdG : (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
      volume.restrict (Omega : Set _)] G :=
    ae_eq_restrict_preciseRepresentative Omega.isOpen (TauCeti.W1p.locallyIntegrableOn_gradient u)
  have hweak : TauCeti.HasWeakFDerivOn volume Omega (TauCeti.W1p.value u)
      (fun x ↦ innerSL ℝ (G x)) :=
    (TauCeti.W1p.hasWeakFDerivOn u).congr_ae_deriv (hdG.fun_comp (innerSL ℝ))
  obtain ⟨u₁, hu₁_cd, hu₁_ae, hu₁_fderiv⟩ :=
    hweak.exists_contDiffOn_one_ae_eq ((innerSL ℝ).continuous.comp_continuousOn hG_cont)
  have hgrad_eq : ∀ x ∈ Omega, gradient u₁ x = G x := fun x hx ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, (hu₁_fderiv x hx).fderiv, innerSL_apply_apply]
  refine ⟨u₁, hu₁_cd, hu₁_ae, ?_, fun x hx ↦ ?_⟩
  · filter_upwards [hdG, ae_restrict_mem Omega.isOpen.measurableSet] with x hxG hxO
    exact hxG.trans (hgrad_eq x hxO).symm
  · obtain ⟨T, hT, K, hK⟩ := hG_hol x hx
    refine ⟨T ∩ (Omega : Set _), Filter.inter_mem hT (Omega.isOpen.mem_nhds hx), K,
      HolderOnWith.of_dist_le fun a ha b hb ↦ by
        rw [hgrad_eq a ha.2, hgrad_eq b hb.2]
        exact hK.dist_le ha.1 hb.1⟩

/-- When a weak solution `u ∈ H¹(Ω)` already agrees a.e. on open `Ω` with a continuous function
`u₀`, `u₀` itself is `C¹(Ω)` with `∇u₀` locally `(1 - 3 / q)`-Hölder on `Ω`. -/
theorem contDiffOn_one_locally_holder_gradient_of_continuousOn {q : ℝ} (hq : 3 < q)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (hA : IsUniformlyElliptic (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (fun _ ↦ A) lam Lam)
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {u : TauCeti.W1p volume Omega 2}
    {g u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀_cont : ContinuousOn u₀ Omega)
    (hu₀_ae : TauCeti.W1p.value u =ᵐ[volume.restrict (Omega : Set _)] u₀)
    (hg_loc : ∀ x ∈ Omega, ∃ R > 0, Metric.ball x R ⊆ (Omega : Set _) ∧
      MemLp g (ENNReal.ofReal q) (volume.restrict (Metric.ball x R)))
    (hu : ∀ v : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 u (v : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set _), g x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) :
    ContDiffOn ℝ 1 u₀ Omega ∧
      ∀ x ∈ Omega, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal (1 - 3 / q)) (gradient u₀) T := by
  obtain ⟨u₁, hu₁_cd, hu₁_ae, -, hu₁_hol⟩ :=
    exists_contDiffOn_one_locally_holder_gradient_of_div_memLp hq hA hg_loc hu
  have heq : Set.EqOn u₀ u₁ Omega :=
    Measure.eqOn_open_of_ae_eq (hu₀_ae.symm.trans hu₁_ae) Omega.isOpen hu₀_cont
      hu₁_cd.continuousOn
  refine ⟨hu₁_cd.congr heq, fun x hx ↦ ?_⟩
  obtain ⟨T, hT, K, hK⟩ := hu₁_hol x hx
  have hgrad_eq : ∀ y ∈ (Omega : Set _), gradient u₀ y = gradient u₁ y := fun y hy ↦ by
    have hev : u₀ =ᶠ[𝓝 y] u₁ :=
      Filter.eventually_of_mem (Omega.isOpen.mem_nhds hy) fun z hz ↦ heq hz
    simp only [gradient, hev.fderiv_eq]
  refine ⟨T ∩ (Omega : Set _), Filter.inter_mem hT (Omega.isOpen.mem_nhds hx), K,
    HolderOnWith.of_dist_le fun a ha b hb ↦ by
      rw [hgrad_eq a ha.2, hgrad_eq b hb.2]
      exact hK.dist_le ha.1 hb.1⟩

end Papers.arxiv_2301_07611
