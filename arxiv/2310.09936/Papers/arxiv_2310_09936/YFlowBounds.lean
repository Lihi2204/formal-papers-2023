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
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Whole-Line Exponential Bounds for `yFlow` and Parameter Selection

This module proves parameter-choice lemmas and whole-line exponential estimates for the extended
nonlinear flow `yFlow` from `FlowExtension.lean`, for Álvaro Castañeda and Fernanda Torres,
*A nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`).

## Main declarations

* `Papers.arxiv_2310_09936.exists_eps_phiExt_small` and
  `Papers.arxiv_2310_09936.exists_even_lyap_order`: parameter selection lemmas.
* `Papers.arxiv_2310_09936.hasDerivAt_phiExt_apply_fun` and
  `Papers.arxiv_2310_09936.yFlow_variation_of_constants`: variation of constants along `yFlow`.
* `Papers.arxiv_2310_09936.yFlow_sub_norm_le_exp_forward`,
  `Papers.arxiv_2310_09936.yFlow_zero`,
  `Papers.arxiv_2310_09936.yFlow_norm_le_exp_forward`,
  `Papers.arxiv_2310_09936.yFlow_norm_ge_exp_backward`, and
  `Papers.arxiv_2310_09936.yFlow_deriv_norm_le`: whole-line exponential bounds for `yFlow`.
-/

public section

open MeasureTheory Set

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Parameter Choice Lemmas -/

/-- Existence of `ε > 0` preserving `K * exp ((max M α + α) * ε) * γ < α`. -/
theorem exists_eps_phiExt_small {K α γ : ℝ} (M : ℝ)
    (hK : 0 < K) (hα : 0 < α) (hγ : 0 ≤ γ) (hsmall : K * γ < α) :
    ∃ ε : ℝ, 0 < ε ∧ K * Real.exp ((max M α + α) * ε) * γ < α := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · exact ⟨1, zero_lt_one, by simpa using hα⟩
  · have hKγ_pos : 0 < K * γ := mul_pos hK hγ_pos
    have hlog_pos : 0 < Real.log (α / (K * γ)) := Real.log_pos ((one_lt_div hKγ_pos).mpr hsmall)
    have hden_pos : 0 < max M α + α := by linarith [le_max_right M α]
    let ε : ℝ := Real.log (α / (K * γ)) / (2 * (max M α + α))
    have hmul : (max M α + α) * ε = Real.log (α / (K * γ)) / 2 := by dsimp [ε]; field_simp
    have hexp_lt : Real.exp ((max M α + α) * ε) < α / (K * γ) := by
      rw [hmul]
      exact (Real.exp_lt_exp.mpr (half_lt_self hlog_pos)).trans_eq
        (Real.exp_log (div_pos hα hKγ_pos))
    refine ⟨ε, by positivity, ?_⟩
    calc K * Real.exp ((max M α + α) * ε) * γ
        = (K * γ) * Real.exp ((max M α + α) * ε) := by ring
      _ < (K * γ) * (α / (K * γ)) := mul_lt_mul_of_pos_left hexp_lt hKγ_pos
      _ = α := mul_div_cancel₀ α hKγ_pos.ne'

/-- Selection of `m ≥ 1` for `δ = (K_ext * γ₀ + α) / 2` making
`δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * m))` strictly positive. -/
theorem exists_even_lyap_order {K_ext α γ₀ : ℝ} (M : ℝ)
    (hK : 1 ≤ K_ext) (_hα : 0 < α) (hγ₀ : 0 < γ₀) (hsmall : K_ext * γ₀ < α) :
    let δ := (K_ext * γ₀ + α) / 2
    K_ext * γ₀ < δ ∧ δ < α ∧ δ < max M α ∧
      ∃ m : ℕ, 1 ≤ m ∧
        K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))) < δ := by
  intro δ
  have hKγδ : K_ext * γ₀ < δ := by dsimp [δ]; linarith
  have hδα : δ < α := by dsimp [δ]; linarith
  refine ⟨hKγδ, hδα, hδα.trans_le (le_max_right M α), ?_⟩
  have hKγ_pos : 0 < K_ext * γ₀ := mul_pos (zero_lt_one.trans_le hK) hγ₀
  have hδ_pos : 0 < δ := hKγ_pos.trans hKγδ
  have hαδ_pos : 0 < α - δ := sub_pos.mpr hδα
  let R : ℝ := (max M α - δ) / (α - δ)
  have hR_ge1 : 1 ≤ R := (one_le_div hαδ_pos).mpr (by linarith [le_max_right M α])
  have hlog_pos : 0 < Real.log (δ / (K_ext * γ₀)) :=
    Real.log_pos ((one_lt_div hKγ_pos).mpr hKγδ)
  obtain ⟨m0, hm0⟩ := exists_nat_gt (Real.log R / (2 * Real.log (δ / (K_ext * γ₀))))
  let m : ℕ := max m0 1
  have hm1 : 1 ≤ m := le_max_right m0 1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hdiv_lt : Real.log R / (2 * (m : ℝ)) < Real.log (δ / (K_ext * γ₀)) := by
    rw [div_lt_iff₀ (by positivity)]
    have hm_gt : Real.log R / (2 * Real.log (δ / (K_ext * γ₀))) < (m : ℝ) :=
      lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 1)
    linarith [(div_lt_iff₀ (by positivity)).mp hm_gt]
  have hrpow_lt : R ^ (1 / (2 * (m : ℝ))) < δ / (K_ext * γ₀) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hR_ge1), mul_one_div]
    exact (Real.exp_lt_exp.mpr hdiv_lt).trans_eq (Real.exp_log (div_pos hδ_pos hKγ_pos))
  refine ⟨m, hm1, ?_⟩
  exact (mul_lt_mul_of_pos_left hrpow_lt hKγ_pos).trans_eq (mul_div_cancel₀ δ hKγ_pos.ne')

/-! ### 2. Whole-Line Exponential Bounds for `yFlow` -/

/-- Derivative of `σ ↦ phiExt A α ε s σ (y σ)` along a differentiable curve `y`. -/
theorem hasDerivAt_phiExt_apply_fun {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    {y : ℝ → Vec n} {y' : Vec n} {s u : ℝ} (hy : HasDerivAt y y' u) :
    HasDerivAt (fun σ ↦ phiExt A α ε s σ (y σ))
      (phiExt A α ε s u (y' - extA A α ε u (y u))) u := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hrepr_fn : ∀ v : Vec n, v = ∑ i : Fin n, (v i) • b i := fun v ↦ by
    simpa [b, EuclideanSpace.inner_single_left] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v).symm
  have hsum : (fun σ ↦ phiExt A α ε s σ (y σ)) =
      fun σ ↦ ∑ i : Fin n, (y σ i) • phiExt A α ε s σ (b i) := by
    funext σ; conv_lhs => rw [hrepr_fn (y σ), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (phiExt A α ε s σ).map_smul (y σ i) (b i)
  rw [hsum]
  have hterm : ∀ i : Fin n, HasDerivAt (fun σ ↦ (y σ i) • phiExt A α ε s σ (b i))
      ((y' i) • phiExt A α ε s u (b i) +
        (y u i) • (-(phiExt A α ε s u (extA A α ε u (b i))))) u := fun i ↦
    (((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt u hy).smul
      (hasDerivAt_phiExt_right (α := α) hA hε s u (b i))).congr_deriv (add_comm _ _)
  have hsum_deriv : HasDerivAt (fun σ ↦ ∑ i : Fin n, (y σ i) • phiExt A α ε s σ (b i))
      (∑ i : Fin n, ((y' i) • phiExt A α ε s u (b i) +
        (y u i) • (-(phiExt A α ε s u (extA A α ε u (b i)))))) u := by
    convert HasDerivAt.sum fun i _ ↦ hterm i using 1
    funext σ; simp
  refine hsum_deriv.congr_deriv ?_
  have hs1 : (∑ i : Fin n, (y' i) • phiExt A α ε s u (b i)) = phiExt A α ε s u y' := by
    conv_rhs => rw [hrepr_fn y', map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  have hs2 : (∑ i : Fin n, (y u i) • (-(phiExt A α ε s u (extA A α ε u (b i))))) =
      -(phiExt A α ε s u (extA A α ε u (y u))) := by
    conv_rhs => rw [hrepr_fn (y u), map_sum, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_smul, smul_neg]
  rw [Finset.sum_add_distrib, hs1, hs2, map_sub, sub_eq_add_neg]

/-- Whole-line variation-of-constants formula for `yFlow`. -/
theorem yFlow_variation_of_constants {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε γ : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ)
    (hε : 0 < ε) (s t : ℝ) (η : Vec n) :
    yFlow A f α ε s t η =
      phiExt A α ε s t η +
        ∫ u in t..s, phiExt A α ε s u (extF f ε u (yFlow A f α ε u t η)) := by
  have hderiv : ∀ u ∈ uIcc t s,
      HasDerivAt (fun σ ↦ phiExt A α ε s σ (yFlow A f α ε σ t η))
        (phiExt A α ε s u (extF f ε u (yFlow A f α ε u t η))) u := fun u _ ↦
    (hasDerivAt_phiExt_apply_fun hA hε (hasDerivAt_yFlow hA hP2 hε u t η)).congr_deriv (by
      simp [add_sub_cancel_left])
  have hc_phi : Continuous (fun u : ℝ ↦ phiExt A α ε s u) :=
    (continuous_phiExt (α := α) hA hε).comp (continuous_const.prodMk continuous_id)
  have hc_y : Continuous (fun u : ℝ ↦ yFlow A f α ε u t η) :=
    (continuous_yFlow hA hP2 hε).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hc_f : Continuous (fun u : ℝ ↦ extF f ε u (yFlow A f α ε u t η)) :=
    (continuous_extF ((satisfiesP2_iff f γ).mp hP2).1.continuousOn hε).comp
      (continuous_id.prodMk hc_y)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc_phi.clm_apply hc_f).intervalIntegrable t s)
  rw [phiExt_self hA hε s, ContinuousLinearMap.id_apply, yFlow_self] at hftc
  exact eq_add_of_sub_eq' hftc.symm

theorem k_ext_nonneg_of_bound {n : ℕ} {A : ℝ → LinOp n} {α ε K_ext : ℝ}
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r))) :
    0 ≤ K_ext := by
  have h0 := hphi 0 0 le_rfl
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg _).trans h0

/-- Whole-line forward exponential Lipschitz bound for `yFlow`. -/
theorem yFlow_sub_norm_le_exp_forward {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε γ K_ext : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ)
    (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    {s t : ℝ} (hts : t ≤ s) (η₁ η₂ : Vec n) :
    ‖yFlow A f α ε s t η₁ - yFlow A f α ε s t η₂‖ ≤
      K_ext * ‖η₁ - η₂‖ * Real.exp (-(α - K_ext * γ) * (s - t)) := by
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hK_ext : 0 ≤ K_ext := k_ext_nonneg_of_bound hphi
  have hcont_y : ∀ v : Vec n, Continuous (fun u : ℝ ↦ yFlow A f α ε u t v) := fun v ↦
    (continuous_yFlow hA hP2 hε).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  set Δ : ℝ → Vec n := fun u ↦ yFlow A f α ε u t η₁ - yFlow A f α ε u t η₂
  set w : ℝ → ℝ := fun u ↦ Real.exp (α * u) * ‖Δ u‖
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hcont_y η₁).sub (hcont_y η₂)).norm
  have hcont_phi : ∀ u : ℝ, Continuous (fun r : ℝ ↦ phiExt A α ε u r) := fun u ↦
    (continuous_phiExt (α := α) hA hε).comp (continuous_const.prodMk continuous_id)
  have hcont_f : ∀ v : Vec n, Continuous (fun r : ℝ ↦ extF f ε r (yFlow A f α ε r t v)) :=
    fun v ↦ (continuous_extF hf_cont.continuousOn hε).comp (continuous_id.prodMk (hcont_y v))
  have hint_ineq : ∀ u : ℝ, t ≤ u →
      w u ≤ K_ext * Real.exp (α * t) * ‖η₁ - η₂‖ + K_ext * γ * ∫ r in t..u, w r := by
    intro u htu
    have hi1 : IntervalIntegrable
        (fun r ↦ phiExt A α ε u r (extF f ε r (yFlow A f α ε r t η₁))) volume t u :=
      ((hcont_phi u).clm_apply (hcont_f η₁)).intervalIntegrable t u
    have hi2 : IntervalIntegrable
        (fun r ↦ phiExt A α ε u r (extF f ε r (yFlow A f α ε r t η₂))) volume t u :=
      ((hcont_phi u).clm_apply (hcont_f η₂)).intervalIntegrable t u
    have hsub : Δ u = phiExt A α ε u t (η₁ - η₂) + ∫ r in t..u, phiExt A α ε u r
        (extF f ε r (yFlow A f α ε r t η₁) - extF f ε r (yFlow A f α ε r t η₂)) := by
      rw [show Δ u = yFlow A f α ε u t η₁ - yFlow A f α ε u t η₂ from rfl,
        yFlow_variation_of_constants hA hP2 hε u t η₁,
        yFlow_variation_of_constants hA hP2 hε u t η₂, map_sub]
      rw [add_sub_add_comm, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1; exact intervalIntegral.integral_congr fun r _ ↦ (map_sub _ _ _).symm
    have hterm1 : ‖phiExt A α ε u t (η₁ - η₂)‖ ≤ K_ext * Real.exp (-α * (u - t)) * ‖η₁ - η₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hphi u t htu) (norm_nonneg _))
    have hterm2 : ‖∫ r in t..u, phiExt A α ε u r
          (extF f ε r (yFlow A f α ε r t η₁) - extF f ε r (yFlow A f α ε r t η₂))‖ ≤
        K_ext * γ * Real.exp (-α * u) * ∫ r in t..u, w r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le htu (ae_of_all _ fun r hr ↦ ?_)
        ((continuous_const.mul hw_cont).intervalIntegrable t u)
      calc ‖phiExt A α ε u r
            (extF f ε r (yFlow A f α ε r t η₁) - extF f ε r (yFlow A f α ε r t η₂))‖
          ≤ ‖phiExt A α ε u r‖ *
            ‖extF f ε r (yFlow A f α ε r t η₁) - extF f ε r (yFlow A f α ε r t η₂)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K_ext * Real.exp (-α * (u - r))) * (γ * ‖Δ r‖) :=
            mul_le_mul (hphi u r hr.2) (norm_extF_sub_le hγ hf_lip ε r _ _)
              (norm_nonneg _) (by positivity)
        _ = K_ext * γ * Real.exp (-α * u) * w r := by
            have hexp : Real.exp (-α * (u - r)) = Real.exp (-α * u) * Real.exp (α * r) := by
              rw [← Real.exp_add]; congr 1; ring
            dsimp [w]; rw [hexp]; ring
    have hnorm : ‖Δ u‖ ≤ K_ext * Real.exp (-α * (u - t)) * ‖η₁ - η₂‖ +
        K_ext * γ * Real.exp (-α * u) * ∫ r in t..u, w r := by
      rw [hsub]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have h1 : Real.exp (α * u) * Real.exp (-α * (u - t)) = Real.exp (α * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (α * u) * Real.exp (-α * u) = 1 := by rw [← Real.exp_add]; simp
    calc w u ≤ Real.exp (α * u) * (K_ext * Real.exp (-α * (u - t)) * ‖η₁ - η₂‖ +
          K_ext * γ * Real.exp (-α * u) * ∫ r in t..u, w r) :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ = K_ext * (Real.exp (α * u) * Real.exp (-α * (u - t))) * ‖η₁ - η₂‖ +
          K_ext * γ * (Real.exp (α * u) * Real.exp (-α * u)) * ∫ r in t..u, w r := by ring
      _ = K_ext * Real.exp (α * t) * ‖η₁ - η₂‖ + K_ext * γ * ∫ r in t..u, w r := by
          rw [h1, h2, mul_one]
  set C₀ : ℝ := K_ext * Real.exp (α * t) * ‖η₁ - η₂‖
  set F : ℝ → ℝ := fun u ↦ C₀ + K_ext * γ * ∫ r in t..u, w r
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (K_ext * γ * w u) u := fun u ↦
    ((intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable t u)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt).const_mul
      (K_ext * γ)).const_add C₀
  have hF_nonneg : ∀ u : ℝ, t ≤ u → 0 ≤ F u := fun u htu ↦
    le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hint_ineq u htu)
  have hF_gr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := C₀)
    (fun u _ ↦ (hF_deriv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hF_deriv u).hasDerivWithinAt)
    ((Real.norm_of_nonneg (hF_nonneg t le_rfl)).trans (by simp [F])).le
    (fun u hu ↦ by
      have hw0 : 0 ≤ K_ext * γ * w u :=
        mul_nonneg (mul_nonneg hK_ext hγ) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      rw [add_zero, Real.norm_of_nonneg hw0, Real.norm_of_nonneg (hF_nonneg u hu.1)]
      exact mul_le_mul_of_nonneg_left (hint_ineq u hu.1) (mul_nonneg hK_ext hγ)) s ⟨hts, le_rfl⟩
  rw [Real.norm_of_nonneg (hF_nonneg s hts), gronwallBound_ε0] at hF_gr
  have hws : w s ≤ C₀ * Real.exp (K_ext * γ * (s - t)) := (hint_ineq s hts).trans hF_gr
  have hcancel : Real.exp (-α * s) * w s = ‖Δ s‖ := by
    dsimp [w]; rw [← mul_assoc, ← Real.exp_add]; simp
  have hexp : Real.exp (-α * s) * Real.exp (α * t) * Real.exp (K_ext * γ * (s - t)) =
      Real.exp (-(α - K_ext * γ) * (s - t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc ‖Δ s‖ = Real.exp (-α * s) * w s := hcancel.symm
    _ ≤ Real.exp (-α * s) * (C₀ * Real.exp (K_ext * γ * (s - t))) :=
        mul_le_mul_of_nonneg_left hws (Real.exp_pos _).le
    _ = K_ext * ‖η₁ - η₂‖ *
        (Real.exp (-α * s) * Real.exp (α * t) * Real.exp (K_ext * γ * (s - t))) := by
        dsimp [C₀]; ring
    _ = K_ext * ‖η₁ - η₂‖ * Real.exp (-(α - K_ext * γ) * (s - t)) := by rw [hexp]

/-- When `f(t, 0) = 0` on `ℝ⁺`, the zero curve is invariant under `yFlow`. -/
theorem yFlow_zero {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n} {α ε γ : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f u 0 = 0) (hε : 0 < ε) (s t : ℝ) :
    yFlow A f α ε s t 0 = 0 := by
  have hcont : Continuous (fun u : ℝ ↦ yFlow A f α ε u t (0 : Vec n)) :=
    (continuous_yFlow hA hP2 hε).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  let a := min s t; let b := max s t
  have hAF_cont : Continuous (Function.uncurry (fun r y ↦ extA A α ε r y + extF f ε r y)) :=
    ((continuous_extA hA α hε).comp continuous_fst).clm_apply continuous_snd |>.add
      (continuous_extF hf_cont.continuousOn hε)
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_extA hA α hε).continuousOn (s := Icc a b)
  have hlip : ∀ τ ∈ Icc a b, ∀ y₁ y₂ : Vec n,
      ‖(extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂)‖ ≤
        (max K0 0 + γ) * ‖y₁ - y₂‖ := fun τ hτ y₁ y₂ ↦ by
    rw [show (extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂) =
        extA A α ε τ (y₁ - y₂) + (extF f ε τ y₁ - extF f ε τ y₂) by simp only [map_sub]; abel]
    have hA_lip : ‖extA A α ε τ (y₁ - y₂)‖ ≤ max K0 0 * ‖y₁ - y₂‖ :=
      (ContinuousLinearMap.le_opNorm (extA A α ε τ) (y₁ - y₂)).trans
        (mul_le_mul_of_nonneg_right ((hK0 τ hτ).trans (le_max_left K0 0)) (norm_nonneg _))
    exact (norm_add_le _ _).trans
      ((add_le_add hA_lip (norm_extF_sub_le hγ hf_lip ε τ y₁ y₂)).trans_eq (by ring))
  have hs_mem : s ∈ Icc a b := ⟨min_le_left s t, le_max_left s t⟩
  have ht_mem : t ∈ Icc a b := ⟨min_le_right s t, le_max_right s t⟩
  have h1 := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := (0 : Vec n))
    (γ := fun u ↦ yFlow A f α ε u t 0) ht_mem hAF_cont.continuousOn hlip hcont.continuousOn
    (yFlow_self A f α ε t 0) (fun r _ ↦ hasDerivAt_yFlow hA hP2 hε r t 0) hs_mem
  have h2 := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := (0 : Vec n))
    (γ := fun _ : ℝ ↦ (0 : Vec n)) ht_mem hAF_cont.continuousOn hlip continuousOn_const rfl
    (fun r _ ↦ by simp only [map_zero, extF_zero hf0, add_zero]; exact hasDerivAt_const r 0)
    hs_mem
  exact h1.trans h2.symm

/-- Whole-line forward exponential norm upper bound for `yFlow` when `f(t, 0) = 0`. -/
theorem yFlow_norm_le_exp_forward {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε γ K_ext : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f u 0 = 0) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    {s t : ℝ} (hts : t ≤ s) (η : Vec n) :
    ‖yFlow A f α ε s t η‖ ≤ K_ext * ‖η‖ * Real.exp (-(α - K_ext * γ) * (s - t)) := by
  have h := yFlow_sub_norm_le_exp_forward hA hP2 hε hphi hts η 0
  rwa [yFlow_zero hA hP2 hf0 hε s t, sub_zero, sub_zero] at h

/-- Whole-line backward exponential norm lower bound for `yFlow` when `f(t, 0) = 0`. -/
theorem yFlow_norm_ge_exp_backward {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε γ K_ext : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f u 0 = 0) (hε : 0 < ε) (hK_ext : 0 < K_ext)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    {s t : ℝ} (hst : s ≤ t) (η : Vec n) :
    (1 / K_ext) * ‖η‖ * Real.exp ((α - K_ext * γ) * (t - s)) ≤ ‖yFlow A f α ε s t η‖ := by
  have hup := yFlow_norm_le_exp_forward hA hP2 hf0 hε hphi hst (yFlow A f α ε s t η)
  rw [yFlow_comp hA hP2 hε t s t η, yFlow_self] at hup
  have hKexp_pos : 0 < K_ext * Real.exp (-(α - K_ext * γ) * (t - s)) :=
    mul_pos hK_ext (Real.exp_pos _)
  have hrew : (1 / K_ext) * ‖η‖ * Real.exp ((α - K_ext * γ) * (t - s)) =
      ‖η‖ / (K_ext * Real.exp (-(α - K_ext * γ) * (t - s))) := by
    rw [show (α - K_ext * γ) * (t - s) = -(-(α - K_ext * γ) * (t - s)) by ring, Real.exp_neg]
    field_simp
  rw [hrew, div_le_iff₀ hKexp_pos]
  linarith

/-- Vector-field norm bound along `yFlow` when `f(t, 0) = 0`. -/
theorem yFlow_deriv_norm_le {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {M α ε γ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f γ)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f u 0 = 0) (hα : 0 ≤ α) (t s : ℝ) (η : Vec n) :
    ‖extA A α ε t (yFlow A f α ε t s η) + extF f ε t (yFlow A f α ε t s η)‖ ≤
      (max M α + γ) * ‖yFlow A f α ε t s η‖ := by
  obtain ⟨_, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  set y := yFlow A f α ε t s η
  have h1 : ‖extA A α ε t y‖ ≤ max M α * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_extA_le (fun _ hu ↦ hA.norm_le hu) hα t) (norm_nonneg y))
  have h2 : ‖extF f ε t y‖ ≤ γ * ‖y‖ := by
    simpa [extF_zero hf0] using norm_extF_sub_le hγ hf_lip ε t y 0
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end Papers.arxiv_2310_09936

end
