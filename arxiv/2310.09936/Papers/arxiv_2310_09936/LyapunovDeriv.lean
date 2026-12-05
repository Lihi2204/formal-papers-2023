module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import Papers.arxiv_2310_09936.FlowExtension
public import Papers.arxiv_2310_09936.YFlowBounds
public import Papers.arxiv_2310_09936.LyapunovNorm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Differentiation of the Smooth $L^{2m}$ Lyapunov Norm `lyapJ`

This module proves differentiation of `lyapJ` along the extended nonlinear flow `yFlow`, for
Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence involving
contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`).

## Main declarations

* `Papers.arxiv_2310_09936.lyapJ_nonlinear_hasDerivAt`: differentiation of `lyapJ` along
  `yFlow`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

private lemma hasDerivAt_lyap_G {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (δ : ℝ) (m : ℕ) {q q' : ℝ → Vec n}
    (hq_deriv : ∀ u : ℝ, HasDerivAt q (q' u) u) (u v : ℝ) :
    HasDerivAt
      (fun x ↦ Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v 0 (q x)‖ ^ (2 * m))
      (2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2) *
        inner ℝ (phiExt A α ε v 0 (q u)) (phiExt A α ε v 0 (q' u))) u := by
  have hz : HasDerivAt (fun x ↦ phiExt A α ε v 0 (q x)) (phiExt A α ε v 0 (q' u)) u :=
    (phiExt A α ε v 0).hasFDerivAt.comp_hasDerivAt u (hq_deriv u)
  have hnsq := hz.norm_sq.pow m
  have hpow2 : (‖phiExt A α ε v 0 (q u)‖ ^ 2) ^ (m - 1) =
      ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2) := by rw [← pow_mul]; congr 1; omega
  have hnsq' : HasDerivAt (fun x ↦ ‖phiExt A α ε v 0 (q x)‖ ^ (2 * m))
      ((m : ℝ) * ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2) *
        (2 * inner ℝ (phiExt A α ε v 0 (q u)) (phiExt A α ε v 0 (q' u)))) u := by
    convert hnsq.congr_deriv (by rw [hpow2]) using 1
    funext x; rw [Pi.pow_apply, ← pow_mul]
  exact (hnsq'.const_mul (Real.exp ((2 * (m : ℝ)) * δ * v))).congr_deriv (by ring)

private lemma hasDerivAt_lyap_err {G G' : ℝ → ℝ → ℝ}
    (hG'_cont : Continuous (fun p : ℝ × ℝ ↦ G' p.1 p.2))
    (hG_deriv : ∀ u v : ℝ, HasDerivAt (fun x ↦ G x v) (G' u v) u) (s : ℝ) :
    HasDerivAt (fun u ↦ ∫ v in s..u, (G u v - G s v)) 0 s := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG'_cont.continuousOn (s := Icc (s - 1) (s + 1) ×ˢ Icc (s - 1) (s + 1)))
  let L : ℝ := max L₀ 0
  have hG_lip : ∀ u ∈ Icc (s - 1) (s + 1), ∀ v ∈ Icc (s - 1) (s + 1),
      ‖G u v - G s v‖ ≤ L * ‖u - s‖ := fun u hu v hv ↦
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hG_deriv x v).hasDerivWithinAt)
      (fun x hx ↦ (hL₀ (x, v) ⟨hx, hv⟩).trans (le_max_left _ _))
      (convex_Icc (s - 1) (s + 1)) ⟨by linarith, by linarith⟩ hu
  have hslope_le : ∀ᶠ u in 𝓝[≠] s,
      ‖slope (fun u ↦ ∫ v in s..u, (G u v - G s v)) s u‖ ≤ L * |u - s| := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds s zero_lt_one)] with u hu
    have hu_Icc : u ∈ Icc (s - 1) (s + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu; exact ⟨by linarith, by linarith⟩
    have hint_bound : ‖∫ v in s..u, (G u v - G s v)‖ ≤ (L * |u - s|) * |u - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun _ hv ↦ by
        simpa [Real.norm_eq_abs] using hG_lip u hu_Icc _
          (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hu_Icc (Set.Ioc_subset_Icc_self hv))
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs]
    have hint0 : ∫ v in s..s, (G s v - G s v) = 0 := intervalIntegral.integral_same
    rw [hint0, sub_zero]
    by_cases hus : u - s = 0
    · simp [hus]
    · have : 0 < |u - s| := abs_pos.mpr hus
      calc |u - s|⁻¹ * ‖∫ v in s..u, (G u v - G s v)‖
          ≤ |u - s|⁻¹ * ((L * |u - s|) * |u - s|) :=
            mul_le_mul_of_nonneg_left hint_bound (by positivity)
        _ = L * |u - s| := by field_simp
  have hzero : Tendsto (fun u : ℝ ↦ L * |u - s|) (𝓝[≠] s) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ L * |u - s|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    have h0 : L * |s - s| = 0 := by simp
    exact h0 ▸ (hc.continuousAt (x := s)).tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  exact squeeze_zero_norm' hslope_le hzero

private lemma hasDerivAt_lyap_param {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) {q q' : ℝ → Vec n}
    (hq_cont : Continuous q) (hq'_cont : Continuous q')
    (hq_deriv : ∀ u : ℝ, HasDerivAt q (q' u) u) (s : ℝ) :
    HasDerivAt (fun u ↦ ∫ v in Ioi s, Real.exp ((2 * (m : ℝ)) * δ * v) *
        ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m))
      (∫ v in Ioi s, 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) *
        ‖phiExt A α ε v 0 (q s)‖ ^ (2 * m - 2) *
        inner ℝ (phiExt A α ε v 0 (q s)) (phiExt A α ε v 0 (q' s))) s := by
  have hK_ext : 0 ≤ K_ext := k_ext_nonneg_of_bound hphi
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have ha_neg : -(2 * (m : ℝ) * (α - δ)) < 0 := by have := sub_pos.mpr hδα; nlinarith
  let G : ℝ → ℝ → ℝ := fun u v ↦
    Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m)
  let G' : ℝ → ℝ → ℝ := fun u v ↦
    2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2) *
      inner ℝ (phiExt A α ε v 0 (q u)) (phiExt A α ε v 0 (q' u))
  have hphi_q_s : ∀ u v : ℝ,
      phiExt A α ε v 0 (q u) = phiExt A α ε v s (phiExt A α ε s 0 (q u)) := fun u v ↦ by
    simpa [ContinuousLinearMap.comp_apply] using
      (congr_arg (fun L : LinOp n ↦ L (q u)) (phiExt_comp (α := α) hA hε v s 0)).symm
  have hphi_q'_s : ∀ u v : ℝ,
      phiExt A α ε v 0 (q' u) = phiExt A α ε v s (phiExt A α ε s 0 (q' u)) := fun u v ↦ by
    simpa [ContinuousLinearMap.comp_apply] using
      (congr_arg (fun L : LinOp n ↦ L (q' u)) (phiExt_comp (α := α) hA hε v s 0)).symm
  have hG_int : IntegrableOn (G s) (Ioi s) := by
    refine integrableOn_Ioi_shift_left (t := s) ?_
    have hshift : (fun w : ℝ ↦ G s (s + w)) = fun w : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * s) *
        (Real.exp ((2 * (m : ℝ)) * δ * w) *
          ‖phiExt A α ε (s + w) s (phiExt A α ε s 0 (q s))‖ ^ (2 * m)) := by
      ext w; dsimp [G]; rw [hphi_q_s s (s + w), show Real.exp ((2 * (m : ℝ)) * δ * (s + w)) =
        Real.exp ((2 * (m : ℝ)) * δ * s) * Real.exp ((2 * (m : ℝ)) * δ * w) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    rw [hshift]; exact (lyapJ_integrableOn hA hε hphi hδα hm s _).const_mul _
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((phiExt A α ε s 0).continuous.comp hq_cont).norm.continuousOn
    (s := Icc (s - 1) (s + 1))
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((phiExt A α ε s 0).continuous.comp hq'_cont).norm.continuousOn
    (s := Icc (s - 1) (s + 1))
  let C₁ : ℝ := max B₁ 0; let C₂ : ℝ := max B₂ 0
  have hC₁ : ∀ u ∈ Icc (s - 1) (s + 1), ‖phiExt A α ε s 0 (q u)‖ ≤ C₁ := fun u hu ↦
    le_trans (by simpa [Function.comp_apply] using hB₁ u hu) (le_max_left B₁ 0)
  have hC₂ : ∀ u ∈ Icc (s - 1) (s + 1), ‖phiExt A α ε s 0 (q' u)‖ ≤ C₂ := fun u hu ↦
    le_trans (by simpa [Function.comp_apply] using hB₂ u hu) (le_max_left B₂ 0)
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _; have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  let C_dom : ℝ := 2 * (m : ℝ) * K_ext ^ (2 * m) * Real.exp (2 * (m : ℝ) * α * s) *
    C₁ ^ (2 * m - 1) * C₂
  let bound : ℝ → ℝ := fun v ↦ C_dom * Real.exp (-(2 * (m : ℝ) * (α - δ)) * v)
  have h_bound : ∀ᵐ v ∂(volume.restrict (Ioi s)), ∀ u ∈ Metric.ball s 1, ‖G' u v‖ ≤ bound v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun v (hv : s < v) u hu ↦ ?_
    have hu_Icc : u ∈ Icc (s - 1) (s + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu; exact ⟨by linarith, by linarith⟩
    have hzq : ‖phiExt A α ε v 0 (q u)‖ ≤ (K_ext * Real.exp (-α * (v - s))) * C₁ := by
      rw [hphi_q_s u v]; exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hphi v s hv.le) (hC₁ u hu_Icc) (norm_nonneg _) (by positivity))
    have hzq' : ‖phiExt A α ε v 0 (q' u)‖ ≤ (K_ext * Real.exp (-α * (v - s))) * C₂ := by
      rw [hphi_q'_s u v]; exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hphi v s hv.le) (hC₂ u hu_Icc) (norm_nonneg _) (by positivity))
    have hpow_uv : ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2) * ‖phiExt A α ε v 0 (q u)‖ =
        ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 1) := by
      rw [← pow_succ]; congr 1; omega
    have hG'_norm : ‖G' u v‖ ≤ 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) *
        (‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 1) * ‖phiExt A α ε v 0 (q' u)‖) := by
      calc ‖G' u v‖
          = 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) *
              ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2) *
              |inner ℝ (phiExt A α ε v 0 (q u)) (phiExt A α ε v 0 (q' u))| := by
            dsimp [G']
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg hm_pos.le,
              abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (pow_nonneg (norm_nonneg (phiExt A α ε v 0 (q u))) _)]
        _ ≤ 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) *
              ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2) *
              (‖phiExt A α ε v 0 (q u)‖ * ‖phiExt A α ε v 0 (q' u)‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) *
              (‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 1) * ‖phiExt A α ε v 0 (q' u)‖) := by
            rw [mul_assoc (2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v)),
              ← mul_assoc (‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2)), hpow_uv]
    have hpow_comb : (K_ext * Real.exp (-α * (v - s))) ^ (2 * m - 1) *
        (K_ext * Real.exp (-α * (v - s))) =
        K_ext ^ (2 * m) * Real.exp (2 * (m : ℝ) * α * s) * Real.exp (-(2 * (m : ℝ) * α * v)) := by
      rw [pow_sub_one_mul_self (by omega : 1 ≤ 2 * m), mul_pow, ← Real.exp_nat_mul]
      rw [show Real.exp ((2 * m : ℕ) * (-α * (v - s))) =
          Real.exp (2 * (m : ℝ) * α * s) * Real.exp (-(2 * (m : ℝ) * α * v)) by
        rw [← Real.exp_add]; congr 1; push_cast; ring]; ring
    calc ‖G' u v‖ ≤ 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) *
          (((K_ext * Real.exp (-α * (v - s))) * C₁) ^ (2 * m - 1) *
            ((K_ext * Real.exp (-α * (v - s))) * C₂)) :=
          hG'_norm.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzq _) hzq' (norm_nonneg _)
              (by positivity)) (by positivity))
      _ = C_dom * (Real.exp ((2 * (m : ℝ)) * δ * v) * Real.exp (-(2 * (m : ℝ) * α * v))) := by
          rw [mul_pow]; calc _ = 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) *
            ((K_ext * Real.exp (-α * (v - s))) ^ (2 * m - 1) *
              (K_ext * Real.exp (-α * (v - s)))) * C₁ ^ (2 * m - 1) * C₂ := by ring
            _ = _ := by rw [hpow_comb]; dsimp [C_dom]; ring
      _ = bound v := by dsimp [bound]; rw [← Real.exp_add]; congr 2; ring
  have hG_cont : ∀ u : ℝ, Continuous (G u) := fun u ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((((continuous_phiExt (α := α) hA hε).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const).norm.pow (2 * m))
  have hG'_cont : Continuous (G' s) := by
    have h1 : Continuous (fun v : ℝ ↦ phiExt A α ε v 0 (q s)) :=
      ((continuous_phiExt (α := α) hA hε).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const
    have h2 : Continuous (fun v : ℝ ↦ phiExt A α ε v 0 (q' s)) :=
      ((continuous_phiExt (α := α) hA hε).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul (h1.norm.pow (2 * m - 2))).mul (h1.inner h2)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun u ↦ (hG_cont u).aestronglyMeasurable) hG_int
    hG'_cont.aestronglyMeasurable h_bound ((integrableOn_exp_mul_Ioi ha_neg s).const_mul C_dom)
    (ae_of_all _ fun v u _ ↦ hasDerivAt_lyap_G δ m hq_deriv u v)).2

/-- Differentiation of `lyapJ` along the extended nonlinear flow `u ↦ yFlow A f α ε u t η`. -/
theorem lyapJ_nonlinear_hasDerivAt {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε δ γ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (s t : ℝ) (η : Vec n) :
    HasDerivAt (fun u ↦ lyapJ A α ε δ m u (yFlow A f α ε u t η))
      (-(2 * (m : ℝ)) * δ * lyapJ A α ε δ m s (yFlow A f α ε s t η) -
        ‖yFlow A f α ε s t η‖ ^ (2 * m) +
        (2 * (m : ℝ)) * ∫ u in Ioi (0 : ℝ),
          Real.exp ((2 * (m : ℝ)) * δ * u) *
            ‖phiExt A α ε (s + u) s (yFlow A f α ε s t η)‖ ^ (2 * m - 2) *
            inner ℝ (phiExt A α ε (s + u) s (yFlow A f α ε s t η))
              (phiExt A α ε (s + u) s (extF f ε s (yFlow A f α ε s t η)))) s := by
  obtain ⟨hf_cont, _, _⟩ := (satisfiesP2_iff f γ).mp hP2
  let y : ℝ → Vec n := fun u ↦ yFlow A f α ε u t η
  let q : ℝ → Vec n := fun u ↦ phiExt A α ε 0 u (y u)
  let q' : ℝ → Vec n := fun u ↦ phiExt A α ε 0 u (extF f ε u (y u))
  have hy_cont : Continuous y :=
    (continuous_yFlow hA hP2 hε).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hq_deriv : ∀ u : ℝ, HasDerivAt q (q' u) u := fun u ↦
    (hasDerivAt_phiExt_apply_fun hA hε (hasDerivAt_yFlow hA hP2 hε u t η)).congr_deriv (by
      simp [q', y, add_sub_cancel_left])
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun u ↦ (hq_deriv u).continuousAt
  have hq'_cont : Continuous q' :=
    ((continuous_phiExt (α := α) hA hε).comp (continuous_const.prodMk continuous_id)).clm_apply
      ((continuous_extF hf_cont.continuousOn hε).comp (continuous_id.prodMk hy_cont))
  let G : ℝ → ℝ → ℝ := fun u v ↦
    Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m)
  let G' : ℝ → ℝ → ℝ := fun u v ↦
    2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v 0 (q u)‖ ^ (2 * m - 2) *
      inner ℝ (phiExt A α ε v 0 (q u)) (phiExt A α ε v 0 (q' u))
  have hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      ((((continuous_phiExt (α := α) hA hε).comp (continuous_snd.prodMk continuous_const)).clm_apply
        (hq_cont.comp continuous_fst)).norm.pow (2 * m))
  have hG'_cont : Continuous (fun p : ℝ × ℝ ↦ G' p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ phiExt A α ε p.2 0 (q p.1)) :=
      ((continuous_phiExt (α := α) hA hε).comp (continuous_snd.prodMk continuous_const)).clm_apply
        (hq_cont.comp continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ ↦ phiExt A α ε p.2 0 (q' p.1)) :=
      ((continuous_phiExt (α := α) hA hε).comp (continuous_snd.prodMk continuous_const)).clm_apply
        (hq'_cont.comp continuous_fst)
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_snd))).mul (h1.norm.pow (2 * m - 2))).mul (h1.inner h2)
  have hG_int_s : ∀ u : ℝ, IntegrableOn (G u) (Ioi s) := fun u ↦ by
    refine integrableOn_Ioi_shift_left (t := s) ?_
    have hshift : (fun w : ℝ ↦ G u (s + w)) = fun w : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * s) *
        (Real.exp ((2 * (m : ℝ)) * δ * w) *
          ‖phiExt A α ε (s + w) s (phiExt A α ε s 0 (q u))‖ ^ (2 * m)) := by
      ext w
      have hcomp : phiExt A α ε (s + w) 0 (q u) =
          phiExt A α ε (s + w) s (phiExt A α ε s 0 (q u)) := by
        simpa [ContinuousLinearMap.comp_apply] using
          (congr_arg (fun L : LinOp n ↦ L (q u)) (phiExt_comp (α := α) hA hε (s + w) s 0)).symm
      dsimp [G]; rw [hcomp, show Real.exp ((2 * (m : ℝ)) * δ * (s + w)) =
        Real.exp ((2 * (m : ℝ)) * δ * s) * Real.exp ((2 * (m : ℝ)) * δ * w) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    rw [hshift]; exact (lyapJ_integrableOn hA hε hphi hδα hm s _).const_mul _
  have hG_int_u : ∀ u : ℝ, IntegrableOn (G u) (Ioi u) := fun u ↦ by
    refine integrableOn_Ioi_shift_left (t := u) ?_
    have hshift : (fun w : ℝ ↦ G u (u + w)) = fun w : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * u) *
        (Real.exp ((2 * (m : ℝ)) * δ * w) * ‖phiExt A α ε (u + w) u (y u)‖ ^ (2 * m)) := by
      ext w
      have hcomp : phiExt A α ε (u + w) 0 (phiExt A α ε 0 u (y u)) =
          phiExt A α ε (u + w) u (y u) := by
        simpa [ContinuousLinearMap.comp_apply] using
          (congr_arg (fun L : LinOp n ↦ L (y u)) (phiExt_comp (α := α) hA hε (u + w) 0 u))
      dsimp [G, q]; rw [hcomp, show Real.exp ((2 * (m : ℝ)) * δ * (u + w)) =
        Real.exp ((2 * (m : ℝ)) * δ * u) * Real.exp ((2 * (m : ℝ)) * δ * w) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    rw [hshift]; exact (lyapJ_integrableOn hA hε hphi hδα hm u (y u)).const_mul _
  have hsplit : ∀ u : ℝ, ∫ v in Ioi u, G u v =
      (∫ v in Ioi s, G u v) - (∫ v in s..u, G s v) - ∫ v in s..u, (G u v - G s v) := fun u ↦ by
    have hi_sub := intervalIntegral.integral_Ioi_sub_Ioi' (hG_int_s u) (hG_int_u u)
    have hcu : Continuous (G u) := hG_cont.comp (continuous_const.prodMk continuous_id)
    have hcs : Continuous (G s) := hG_cont.comp (continuous_const.prodMk continuous_id)
    have hci1 : IntervalIntegrable (G u) volume s u := hcu.intervalIntegrable s u
    have hci2 : IntervalIntegrable (G s) volume s u := hcs.intervalIntegrable s u
    have hi_s : (∫ v in s..u, G u v) = (∫ v in s..u, G s v) + ∫ v in s..u, (G u v - G s v) := by
      rw [intervalIntegral.integral_sub hci1 hci2]; ring
    linarith
  have htail_deriv : HasDerivAt (fun u ↦ ∫ v in Ioi u, G u v)
      ((∫ v in Ioi s, G' s v) - G s s) s := by
    rw [show (fun u ↦ ∫ v in Ioi u, G u v) = _ from funext hsplit]
    have h1 : HasDerivAt (fun u ↦ ∫ v in Ioi s, G u v) (∫ v in Ioi s, G' s v) s :=
      hasDerivAt_lyap_param hA hε hphi hδα hm hq_cont hq'_cont hq_deriv s
    have hGs : Continuous (G s) := hG_cont.comp (continuous_const.prodMk continuous_id)
    have h2 : HasDerivAt (fun u ↦ ∫ v in s..u, G s v) (G s s) s :=
      intervalIntegral.integral_hasDerivAt_right (hGs.intervalIntegrable s s)
        (hGs.stronglyMeasurableAtFilter _ _) hGs.continuousAt
    have h3 : HasDerivAt (fun u ↦ ∫ v in s..u, (G u v - G s v)) 0 s :=
      hasDerivAt_lyap_err hG'_cont (hasDerivAt_lyap_G δ m hq_deriv) s
    exact ((h1.sub h2).sub h3).congr_deriv (sub_zero _)
  have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (-(2 * (m : ℝ)) * δ * u))
      (-(2 * (m : ℝ)) * δ * Real.exp (-(2 * (m : ℝ)) * δ * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(2 * (m : ℝ)) * δ)).exp
  rw [show (fun u ↦ lyapJ A α ε δ m u (yFlow A f α ε u t η)) =
      fun u ↦ Real.exp (-(2 * (m : ℝ)) * δ * u) * ∫ v in Ioi u, G u v from
    funext fun u ↦ lyapJ_eq_tail_Ioi hA hε δ m u (y u)]
  refine (hexp_deriv.mul htail_deriv).congr_deriv ?_
  have h1 : Real.exp (-(2 * (m : ℝ)) * δ * s) * Real.exp ((2 * (m : ℝ)) * δ * s) = 1 := by
    rw [← Real.exp_add]; simp
  have hGss : Real.exp (-(2 * (m : ℝ)) * δ * s) * G s s = ‖y s‖ ^ (2 * m) := by
    have hcomp : phiExt A α ε s 0 (phiExt A α ε 0 s (y s)) = y s := by
      have h := congr_arg (fun L : LinOp n ↦ L (y s)) (phiExt_comp (α := α) hA hε s 0 s)
      rw [phiExt_self hA hε s] at h; simpa [ContinuousLinearMap.comp_apply] using h
    dsimp [G, q]; rw [hcomp, ← mul_assoc, h1, one_mul]
  have hJ_s : Real.exp (-(2 * (m : ℝ)) * δ * s) * ∫ v in Ioi s, G s v =
      lyapJ A α ε δ m s (y s) := (lyapJ_eq_tail_Ioi hA hε δ m s (y s)).symm
  have hshift_int : Real.exp (-(2 * (m : ℝ)) * δ * s) * (∫ v in Ioi s, G' s v) =
      (2 * (m : ℝ)) * ∫ u in Ioi (0 : ℝ),
        Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (s + u) s (y s)‖ ^ (2 * m - 2) *
          inner ℝ (phiExt A α ε (s + u) s (y s)) (phiExt A α ε (s + u) s (extF f ε s (y s))) := by
    rw [setIntegral_Ioi_shift_left, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hc1 : phiExt A α ε (s + u) 0 (q s) = phiExt A α ε (s + u) s (y s) := by
      simpa [ContinuousLinearMap.comp_apply, q] using
        congr_arg (fun L : LinOp n ↦ L (y s)) (phiExt_comp (α := α) hA hε (s + u) 0 s)
    have hc2 : phiExt A α ε (s + u) 0 (q' s) = phiExt A α ε (s + u) s (extF f ε s (y s)) := by
      simpa [ContinuousLinearMap.comp_apply, q'] using
        congr_arg (fun L : LinOp n ↦ L (extF f ε s (y s))) (phiExt_comp (α := α) hA hε (s + u) 0 s)
    have hexp : Real.exp (-(2 * (m : ℝ)) * δ * s) * Real.exp ((2 * (m : ℝ)) * δ * (s + u)) =
        Real.exp ((2 * (m : ℝ)) * δ * u) := by rw [← Real.exp_add]; congr 1; ring
    dsimp [G']; rw [hc1, hc2]
    calc Real.exp (-(2 * (m : ℝ)) * δ * s) * (2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * (s + u)) *
          ‖phiExt A α ε (s + u) s (y s)‖ ^ (2 * m - 2) *
          inner ℝ (phiExt A α ε (s + u) s (y s)) (phiExt A α ε (s + u) s (extF f ε s (y s))))
        = 2 * (m : ℝ) * (Real.exp (-(2 * (m : ℝ)) * δ * s) *
          Real.exp ((2 * (m : ℝ)) * δ * (s + u))) * ‖phiExt A α ε (s + u) s (y s)‖ ^ (2 * m - 2) *
          inner ℝ (phiExt A α ε (s + u) s (y s)) (phiExt A α ε (s + u) s (extF f ε s (y s))) := by
          ring
      _ = 2 * (m : ℝ) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
          ‖phiExt A α ε (s + u) s (y s)‖ ^ (2 * m - 2) *
          inner ℝ (phiExt A α ε (s + u) s (y s)) (phiExt A α ε (s + u) s (extF f ε s (y s)))) := by
          rw [hexp]; ring
  calc (-(2 * (m : ℝ)) * δ * Real.exp (-(2 * (m : ℝ)) * δ * s)) * (∫ v in Ioi s, G s v) +
        Real.exp (-(2 * (m : ℝ)) * δ * s) * ((∫ v in Ioi s, G' s v) - G s s)
      = -(2 * (m : ℝ)) * δ * (Real.exp (-(2 * (m : ℝ)) * δ * s) * ∫ v in Ioi s, G s v) -
          Real.exp (-(2 * (m : ℝ)) * δ * s) * G s s +
          Real.exp (-(2 * (m : ℝ)) * δ * s) * ∫ v in Ioi s, G' s v := by ring
    _ = -(2 * (m : ℝ)) * δ * lyapJ A α ε δ m s (y s) - ‖y s‖ ^ (2 * m) +
          (2 * (m : ℝ)) * ∫ u in Ioi (0 : ℝ), Real.exp ((2 * (m : ℝ)) * δ * u) *
            ‖phiExt A α ε (s + u) s (y s)‖ ^ (2 * m - 2) *
            inner ℝ (phiExt A α ε (s + u) s (y s))
              (phiExt A α ε (s + u) s (extF f ε s (y s))) := by
        rw [hJ_s, hGss, hshift_int]

end Papers.arxiv_2310_09936

end
