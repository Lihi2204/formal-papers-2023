module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.AdaptiveMoments
public import Papers.arxiv_2310_02968.Misspecified

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sharp Counterexamples for Adaptive Rates Below Half Regularity

Explicit standard-Lean-axioms counterexamples showing that the literal $\alpha > 0$,
$\tilde\alpha > 0$ adaptive minimax upper bounds of Theorem 4 (`bodytext.tex:183-190`) and
Theorem 8 (`bodytext.tex:288-295`) in `arXiv:2310.02968v3` fail whenever $\alpha < 1/2$ (for both
Theorems 4 and 8) or $\tilde\alpha < 1/2$ (for Theorem 8), because the search grids
$\hat k, \hat k_2 \le \lfloor \sqrt{nm} \rfloor$ and $\hat k_1^{(1)} \le \lfloor \sqrt{n} \rfloor$
truncate strictly below the oracle thresholds $k_2^* \asymp (nm)^{1/(1+2\alpha)}$ and
$k_1^* \asymp n^{1/(1+2\tilde\alpha)}$.

## Source correspondence
From `bodytext.tex`:
- Theorem 4 (`bodytext.tex:183-190`): population adaptive estimator `adaptEstG` refutation for
  `0 < α < 1 / 2`.
- Theorem 8 (`bodytext.tex:288-295`): subject-specific adaptive estimator `adaptEstF` refutations
  for `0 < α < 1 / 2` and `0 < αtilde < 1 / 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Asymptotic, Hilbert-basis, Gaussian, and universe-lifting helpers -/

private lemma eventually_const_mul_pow_le_mul_exp_rpow {c c_m q A₀ : ℝ}
    (hc : 0 < c) (hc_m : 0 < c_m) (hq : 0 < q) (hA₀ : 0 ≤ A₀) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, A₀ * (n : ℝ) ^ p ≤ c_m * Real.exp (c * (n : ℝ) ^ q) := by
  let K : ℕ := Nat.floor ((p : ℝ) / q) + 1
  have hpq : (p : ℝ) < (K : ℝ) * q :=
    (div_lt_iff₀ hq).mp (by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _)
  let Δ : ℝ := (K : ℝ) * q - (p : ℝ)
  have hΔ : 0 < Δ := sub_pos.mpr hpq
  let C : ℝ := A₀ * (K.factorial : ℝ) / (c_m * c ^ K)
  have hKfac : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hden : 0 < c_m * c ^ K := by positivity
  refine Filter.eventually_atTop.mpr ⟨max 1 (Nat.ceil (C ^ (1 / Δ)) + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge : C ^ (1 / Δ) ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (C ^ (1 / Δ)) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    linarith [Nat.le_ceil (C ^ (1 / Δ))]
  have hnΔ : C ≤ (n : ℝ) ^ Δ := by
    have hpow := Real.rpow_le_rpow (by positivity) hn_ge hΔ.le
    rwa [← Real.rpow_mul (by positivity : 0 ≤ C), one_div_mul_cancel hΔ.ne', Real.rpow_one] at hpow
  have hexp_ge : (c * (n : ℝ) ^ q) ^ K / (K.factorial : ℝ) ≤ Real.exp (c * (n : ℝ) ^ q) :=
    Real.pow_div_factorial_le_exp (c * (n : ℝ) ^ q) (by positivity) K
  have hpow_eq : (c * (n : ℝ) ^ q) ^ K = c ^ K * (n : ℝ) ^ ((K : ℝ) * q) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ q) K, ← Real.rpow_mul hn_pos.le, mul_comm q]
  have hsplit : (n : ℝ) ^ ((K : ℝ) * q) = (n : ℝ) ^ (p : ℝ) * (n : ℝ) ^ Δ := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp [Δ]; ring
  calc A₀ * (n : ℝ) ^ p
      = (c_m * c ^ K / (K.factorial : ℝ)) * (C * (n : ℝ) ^ (p : ℝ)) := by
          rw [Real.rpow_natCast]; dsimp [C]; field_simp [hden.ne', hKfac.ne']
    _ ≤ (c_m * c ^ K / (K.factorial : ℝ)) * ((n : ℝ) ^ Δ * (n : ℝ) ^ (p : ℝ)) := by gcongr
    _ = c_m * ((c ^ K * (n : ℝ) ^ ((K : ℝ) * q)) / (K.factorial : ℝ)) := by rw [hsplit]; ring
    _ = c_m * ((c * (n : ℝ) ^ q) ^ K / (K.factorial : ℝ)) := by rw [hpow_eq]
    _ ≤ c_m * Real.exp (c * (n : ℝ) ^ q) := mul_le_mul_of_nonneg_left hexp_ge hc_m.le

private lemma eventually_rpow_le_const_mul_rpow {e₁ e₂ C : ℝ} (he : e₁ < e₂) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-e₂) ≤ C * (n : ℝ) ^ (-e₁) := by
  let Δ : ℝ := e₂ - e₁
  have hΔ : 0 < Δ := sub_pos.mpr he
  refine Filter.eventually_atTop.mpr ⟨max 1 (Nat.ceil ((C⁻¹) ^ (1 / Δ)) + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge : (C⁻¹) ^ (1 / Δ) ≤ (n : ℝ) := by
    have h1 : (Nat.ceil ((C⁻¹) ^ (1 / Δ)) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    linarith [Nat.le_ceil ((C⁻¹) ^ (1 / Δ))]
  have hnΔ : C⁻¹ ≤ (n : ℝ) ^ Δ := by
    have hpow := Real.rpow_le_rpow (by positivity) hn_ge hΔ.le
    rwa [← Real.rpow_mul (inv_nonneg.mpr hC.le), one_div_mul_cancel hΔ.ne', Real.rpow_one] at hpow
  have hneg : (n : ℝ) ^ (-Δ) ≤ C := by
    rw [Real.rpow_neg hn_pos.le]; simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hC) hnΔ
  have hsplit : (n : ℝ) ^ (-e₂) = (n : ℝ) ^ (-Δ) * (n : ℝ) ^ (-e₁) := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp [Δ]; ring
  rw [hsplit]; exact mul_le_mul_of_nonneg_right hneg (by positivity)

private lemma sq_inner_basis_le_norm_sq (ψ : HilbertBasis ℕ ℝ L2Unit) (u : L2Unit) (k : ℕ) :
    ⟪u, ψ k⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hcs := abs_real_inner_le_norm u (ψ k)
  rw [ψ.orthonormal.1 k, mul_one] at hcs
  calc ⟪u, ψ k⟫_ℝ ^ 2 = |⟪u, ψ k⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2

private lemma finset_sum_sq_inner_basis_le_norm_sq (ψ : HilbertBasis ℕ ℝ L2Unit)
    (u : L2Unit) (s : Finset ℕ) :
    (∑ k ∈ s, ⟪u, ψ k⟫_ℝ ^ 2) ≤ ‖u‖ ^ 2 := by
  have hsumm : Summable (fun k : ℕ ↦ ⟪u, ψ k⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm u (ψ _), ← sq] using ψ.summable_inner_mul_inner u u
  have hparseval : (∑' k : ℕ, ⟪u, ψ k⟫_ℝ ^ 2) = ‖u‖ ^ 2 := by
    have hp := ψ.tsum_inner_mul_inner u u
    rw [real_inner_self_eq_norm_sq u] at hp
    rw [← hp]; exact tsum_congr fun k ↦ by rw [real_inner_comm, ← sq]
  rw [← hparseval]; exact hsumm.sum_le_tsum s fun _ _ ↦ sq_nonneg _

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s' hi₀ ih =>
      obtain ⟨hsum_int, hsum_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have h0 : Integrable (f i₀) P := hf i₀ (Finset.mem_insert_self i₀ s')
      have hstep : (fun ω ↦ ∑ i ∈ insert i₀ s', f i ω) = fun ω ↦ f i₀ ω + ∑ i ∈ s', f i ω := by
        funext ω; exact Finset.sum_insert hi₀
      rw [hstep, Finset.sum_insert hi₀]
      exact ⟨h0.add hsum_int, by rw [integral_add h0 hsum_int, hsum_eq]⟩

private lemma false_of_rpow_contradiction {c₀ D x y z : ℝ} (hc₀ : 0 < c₀) (hD : 0 < D)
    (hz : 0 < z) (hlo : c₀ * z ≤ D * (x + y))
    (hx : x ≤ (c₀ / (4 * D)) * z) (hy : y ≤ (c₀ / (4 * D)) * z) : False := by
  have h : c₀ * z ≤ (c₀ / 2) * z := by
    calc c₀ * z ≤ D * (x + y) := hlo
      _ ≤ D * ((c₀ / (4 * D)) * z + (c₀ / (4 * D)) * z) :=
          mul_le_mul_of_nonneg_left (add_le_add hx hy) hD.le
      _ = (c₀ / 2) * z := by field_simp [hD.ne']; ring
  nlinarith

private lemma integrable_and_integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable X P ∧ Integrable (fun ω ↦ X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (v : ℝ) + μ ^ 2 := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
    (memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) := by
    have h := (memLp_id_gaussianReal' (μ := μ) (v := v) 2 (by simp)).integrable_norm_pow
      two_ne_zero
    simpa [Real.norm_eq_abs, sq_abs] using h
  refine ⟨hX.integrable_fun_comp hid, hX.integrable_fun_comp hsq, ?_⟩
  rw [show (fun ω ↦ X ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X from rfl,
    hX.integral_comp hsq.aestronglyMeasurable, integral_sq_gaussianReal]

private lemma wienerIntegralL2_comp_mp_ae {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    {proj : Ω₁ → Ω₂} (hmp : MeasurePreserving proj P₁ P₂)
    (hB₂ : IsPreBrownianReal B₂ P₂)
    (hB₁ : IsPreBrownianReal (fun t ω₁ ↦ B₂ t (proj ω₁)) P₁)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    (hB₁.wienerIntegralL2 T f : Ω₁ → ℝ) =ᵐ[P₁] fun ω₁ ↦ hB₂.wienerIntegralL2 T f (proj ω₁) := by
  let C : Lp ℝ 2 P₂ →L[ℝ] Lp ℝ 2 P₁ :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ) proj hmp).toContinuousLinearMap
  let L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P₁ :=
    C.comp (hB₂.wienerIntegralL2 T).toContinuousLinearMap
  have hC_ae : ∀ g : Lp ℝ 2 P₂, (C g : Ω₁ → ℝ) =ᵐ[P₁] fun ω₁ ↦ g (proj ω₁) :=
    fun g ↦ Lp.coeFn_compMeasurePreserving g hmp
  have hL_eq : L = (hB₁.wienerIntegralL2 T).toContinuousLinearMap := by
    refine hB₁.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T L fun a b hab ↦ ?_
    apply Lp.ext_iff.mpr
    have hstep : L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
        C (hB₂.toL2 (min b T) - hB₂.toL2 (min a T)) := by
      dsimp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [hB₂.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hab 1, one_smul]
    rw [hstep]
    filter_upwards [hC_ae (hB₂.toL2 (min b T) - hB₂.toL2 (min a T)),
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub (hB₂.toL2 (min b T)) (hB₂.toL2 (min a T))),
      hmp.quasiMeasurePreserving.ae (hB₂.coeFn_toL2 (min b T)),
      hmp.quasiMeasurePreserving.ae (hB₂.coeFn_toL2 (min a T)),
      Lp.coeFn_sub (hB₁.toL2 (min b T)) (hB₁.toL2 (min a T)),
      hB₁.coeFn_toL2 (min b T), hB₁.coeFn_toL2 (min a T)] with ω₁ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁, h₂, Pi.sub_apply, h₃, h₄, h₅, Pi.sub_apply, h₆, h₇]
  have hfun := congr_arg (fun T_op : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P₁ ↦ T_op f) hL_eq.symm
  dsimp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hfun
  rw [hfun]; exact hC_ae (hB₂.wienerIntegralL2 T f)

private lemma iIndepFun_ulift_down {Ω₀ ι : Type*} {β : ι → Type*} [MeasurableSpace Ω₀]
    [∀ i, MeasurableSpace (β i)] {P₀ : Measure Ω₀} {X : ∀ i, Ω₀ → β i}
    (hX : iIndepFun X P₀) :
    iIndepFun (fun i (ω : ULift Ω₀) ↦ X i ω.down)
      (Measure.map MeasurableEquiv.ulift.symm P₀) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro s E hE
  let e : ULift Ω₀ ≃ᵐ Ω₀ := MeasurableEquiv.ulift
  have hpre : (⋂ i ∈ s, (fun ω : ULift Ω₀ ↦ X i ω.down) ⁻¹' E i) =
      e ⁻¹' (⋂ i ∈ s, X i ⁻¹' E i) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iInter]; exact Iff.rfl
  have hpre_i : ∀ i, (fun ω : ULift Ω₀ ↦ X i ω.down) ⁻¹' E i = e ⁻¹' (X i ⁻¹' E i) := fun _ ↦ rfl
  have hcancel : ∀ S : Set Ω₀, e.symm ⁻¹' (e ⁻¹' S) = S := fun S ↦ by ext ω₀; rfl
  rw [hpre, MeasurableEquiv.map_apply e.symm, hcancel]
  refine (hX s hE).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [hpre_i, MeasurableEquiv.map_apply e.symm, hcancel]

private def uliftTwoLevelFreqSetup {m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} (M₀ : TwoLevelFreqSetup m Ω₀ P₀) :
    TwoLevelFreqSetup m (ULift Ω₀) (Measure.map MeasurableEquiv.ulift.symm P₀) :=
  let e : ULift Ω₀ ≃ᵐ Ω₀ := MeasurableEquiv.ulift
  let P : Measure (ULift Ω₀) := Measure.map e.symm P₀
  have : IsProbabilityMeasure P₀ := M₀.isProbabilityMeasure
  have hprob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving e P P₀ :=
    ⟨e.measurable, by dsimp [P]; rw [Measure.map_map e.measurable e.symm.measurable]; simp⟩
  have hW : IsIndepBrownian (fun j t (ω : ULift Ω₀) ↦ M₀.W j t ω.down) P := by
    have hW₀ := M₀.hW
    rw [isIndepBrownian_iff] at hW₀ ⊢
    rcases hW₀ with ⟨hpre₀, hcont₀⟩
    rw [isIndepPreBrownian_iff] at hpre₀ ⊢
    rcases hpre₀ with ⟨_, hcoord₀, hind₀⟩
    exact ⟨⟨hprob, fun j ↦ ⟨fun I ↦ ((hcoord₀ j).hasLaw I).comp hmp.hasLaw⟩,
      iIndepFun_ulift_down (X := fun i ω₀ t ↦ M₀.W i t ω₀) hind₀⟩,
      fun j ↦ hmp.quasiMeasurePreserving.ae (hcont₀ j)⟩
  { ψ := M₀.ψ, tlam := M₀.tlam, αtilde := M₀.αtilde, d₁ := M₀.d₁, d₂ := M₀.d₂,
    hαtilde := M₀.hαtilde, htlam := M₀.htlam,
    W := fun j t ω ↦ M₀.W j t ω.down, hW := hW,
    ξ := fun j k ω ↦ M₀.ξ j k ω.down,
    hξ_law := fun j k ↦ (M₀.hξ_law j k).comp hmp.hasLaw,
    h_indep := (iIndepFun_ulift_down
      (X := Sum.elim (fun (p : Fin m × ℕ) ω₀ ↦ M₀.ξ p.1 p.2 ω₀)
        (fun (p : Fin m × ℕ) ω₀ ↦
          (M₀.hW.toIsIndepPreBrownian.coord p.1).wienerIntegralL2 1 (M₀.ψ p.2) ω₀))
      M₀.h_indep).congr (by
        rintro (p | p)
        · exact Filter.EventuallyEq.rfl
        · exact (wienerIntegralL2_comp_mp_ae hmp (M₀.hW.toIsIndepPreBrownian.coord p.1)
            (hW.toIsIndepPreBrownian.coord p.1) 1 (M₀.ψ p.2)).symm) }

private lemma exists_ulift_setup_with_params (m : ℕ) {αtilde d₁ d₂ : ℝ}
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) :
    ∃ M : TwoLevelFreqSetup m (ULift (CanonicalBayesSpace m))
      (Measure.map MeasurableEquiv.ulift.symm (canonicalBayesMeasure m)),
      M.αtilde = αtilde ∧ M.d₁ = d₁ ∧ M.d₂ = d₂ := by
  obtain ⟨ψ⟩ := nonempty_hilbertBasis_L2Unit
  let d₁_nn : ℝ≥0 := NNReal.mk d₁ hd₁.le
  let tlam : ℕ → ℝ≥0 := fun k ↦ d₁_nn * stdPolyDecay αtilde k
  have htlam : IsPolyDecay tlam αtilde d₁ d₂ := by
    rw [isPolyDecay_iff]; refine ⟨hd₁, hd₂, fun k ↦ ?_⟩
    have hcoe : (tlam k : ℝ) = d₁ * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) := by
      dsimp only [tlam, d₁_nn]; rw [NNReal.coe_mul, NNReal.coe_mk, coe_stdPolyDecay]
    rw [hcoe]; exact ⟨le_rfl, mul_le_mul_of_nonneg_right hd₂ (by positivity)⟩
  obtain ⟨M₀⟩ := exists_canonical_twoLevelFreqSetup m ψ hαtilde htlam
  exact ⟨uliftTwoLevelFreqSetup
    { ψ := M₀.ψ, tlam := tlam, αtilde := αtilde, d₁ := d₁, d₂ := d₂,
      hαtilde := hαtilde, htlam := htlam, W := M₀.W, hW := M₀.hW,
      ξ := M₀.ξ, hξ_law := M₀.hξ_law, h_indep := M₀.h_indep },
    rfl, rfl, rfl⟩

/-! ### 2. Counterexample to Theorem 4 when `0 < α < 1 / 2` -/

/-- Counterexample showing that the literal `α > 0` adaptive population rate bound of Theorem 4
(`bodytext.tex:183-190`) fails for every `0 < α < 1 / 2`: along `m = n` and the single mode
`k₀ = n = ⌊√(nm)⌋`, the truncated search grid `adaptThreshG ≤ ⌊√(nm)⌋` misses mode `n`,
forcing MSE `≳ n ^ (-2 * α)` while the claimed rate decays as `n⁻¹ + n ^ (-4 * α / (1 + 2 * α))`. -/
theorem refute_thm_adaptiveg_alpha_lt_half {α αtilde R d₁ d₂ τ c c_m A : ℝ}
    (hα : 0 < α) (hα_lt : α < 1 / 2) (hαtilde : 0 < αtilde) (hR : 0 < R)
    (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) (hc : 0 < c) (hc_m : 0 < c_m) (hA : max α αtilde < A) :
    ¬ ∃ D > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
          D * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  rintro ⟨D, hD_pos, hbad⟩
  have hA_pos : 0 < A := lt_of_lt_of_le hα ((le_max_left α αtilde).trans hA.le)
  have hq_pos : 0 < 1 / (1 + 2 * A) := by positivity
  let c₀ : ℝ := R ^ 2 * (2 : ℝ) ^ (-2 * α)
  have hc₀_pos : 0 < c₀ := by positivity
  have he1 : 2 * α < 1 := by linarith
  have he2 : 2 * α < (4 * α) / (1 + 2 * α) := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * α)]; nlinarith
  have hev_m : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) := by
    filter_upwards [eventually_const_mul_pow_le_mul_exp_rpow hc hc_m hq_pos zero_le_one 1] with n hn
    simpa only [one_mul, pow_one] using hn
  have hev1 := eventually_rpow_le_const_mul_rpow he1 (show 0 < c₀ / (4 * D) by positivity)
  have hev2 := eventually_rpow_le_const_mul_rpow he2 (show 0 < c₀ / (4 * D) by positivity)
  have hev_all := (Filter.eventually_ge_atTop (1 : ℕ)).and (hev_m.and (hev1.and hev2))
  obtain ⟨n, hn1, hm_exp, hrate1, hrate2⟩ := hev_all.exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨M, hαt_eq, hd₁_eq, hd₂_eq⟩ := exists_ulift_setup_with_params n hαtilde hd₁ hd₂
  let P := Measure.map MeasurableEquiv.ulift.symm (canonicalBayesMeasure n)
  have := M.isProbabilityMeasure
  let gStar : L2Unit := (R * ((n + 1 : ℝ) ^ (-α))) • M.ψ n
  have hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R := single_mode_sobolev_mem hR.le n
  have hhi := hbad M hαt_eq hd₁_eq hd₂_eq hn1 hn1 hm_exp gStar hgStar
  have hpt : ∀ ω, c₀ * (n : ℝ) ^ (-2 * α) ≤
      ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2 := by
    intro ω
    have hK_le : adaptThreshG M.ψ n τ (M.obsMatrix n gStar ω) ≤ n := by
      have hs := (adaptThreshG_spec hn1 hn1 M.ψ τ (M.obsMatrix n gStar ω)).2.1
      rwa [Nat.sqrt_eq n] at hs
    have hnotlt : ¬ (n < adaptThreshG M.ψ n τ (M.obsMatrix n gStar ω)) := not_lt.mpr hK_le
    have hinner_est : ⟪adaptEstG M.ψ n τ (M.obsMatrix n gStar ω), M.ψ n⟫_ℝ = 0 := by
      rw [adaptEstG_def, inner_threshEstG_basis, ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt]
    have hcoord : ⟪adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar, M.ψ n⟫_ℝ ^ 2 =
        R ^ 2 * ((n + 1 : ℝ) ^ (-2 * α)) := by
      rw [inner_sub_left, hinner_est, zero_sub, neg_sq]
      dsimp only [gStar]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, M.ψ.orthonormal.1 n, one_pow, mul_one,
        mul_pow, sq ((n + 1 : ℝ) ^ (-α)), ← Real.rpow_add (by positivity),
        show -α + -α = -2 * α by ring]
    have hn1_le : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      linarith
    have hpow_ge : (2 : ℝ) ^ (-2 * α) * (n : ℝ) ^ (-2 * α) ≤ (n + 1 : ℝ) ^ (-2 * α) := by
      rw [← Real.mul_rpow (by positivity) hn_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hn1_le (by linarith)
    calc c₀ * (n : ℝ) ^ (-2 * α)
        = R ^ 2 * ((2 : ℝ) ^ (-2 * α) * (n : ℝ) ^ (-2 * α)) := by dsimp [c₀]; ring
      _ ≤ R ^ 2 * ((n + 1 : ℝ) ^ (-2 * α)) := mul_le_mul_of_nonneg_left hpow_ge (sq_nonneg R)
      _ = ⟪adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar, M.ψ n⟫_ℝ ^ 2 := hcoord.symm
      _ ≤ ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2 :=
          sq_inner_basis_le_norm_sq M.ψ _ n
  have hlo : c₀ * (n : ℝ) ^ (-2 * α) ≤
      ∫ ω, ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P := by
    have hmono := integral_mono (integrable_const _) (integrable_adaptEstG_sub M hn1 hn1 τ gStar).1
      hpt
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  have hterm1 : (n : ℝ)⁻¹ ≤ (c₀ / (4 * D)) * (n : ℝ) ^ (-2 * α) := by
    rw [← Real.rpow_neg_one (n : ℝ)]; simpa only [neg_mul] using hrate1
  have hterm2 : ((n * n : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      (c₀ / (4 * D)) * (n : ℝ) ^ (-2 * α) := by
    have hcast : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
      rw [Nat.cast_mul, ← sq, ← Real.rpow_natCast]; norm_num
    rw [hcast, ← Real.rpow_mul hn_pos.le,
      show (2 : ℝ) * (-(2 * α) / (1 + 2 * α)) = -((4 * α) / (1 + 2 * α)) by ring]
    simpa only [neg_mul] using hrate2
  exact false_of_rpow_contradiction hc₀_pos hD_pos (by positivity) (hlo.trans hhi) hterm1 hterm2

/-! ### 3. Counterexamples to Theorem 8 when `0 < α < 1 / 2` or `0 < αtilde < 1 / 2` -/

/-- Counterexample showing that the literal `α > 0` adaptive subject-specific rate bound of
Theorem 8 (`bodytext.tex:288-295`) fails whenever `0 < α < 1 / 2` and `1 / 2 ≤ αtilde`: along
`m = 2` and the single mode `k₀ = ⌊√(2n)⌋`, both adaptive thresholds lie below `k₀`, forcing
MSE `≳ n ^ (-α)` while the claimed rate decays as `n ^ (-2αtilde/(1+2αtilde)) + (2n)^(-2α/(1+2α))`.
-/
theorem refute_thm_adaptivef_alpha_lt_half {α αtilde R d₁ d₂ τ₁ τ₂ c c_m A : ℝ}
    (hα : 0 < α) (hα_lt : α < 1 / 2) (hαtilde : 1 / 2 ≤ αtilde) (hR : 0 < R)
    (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) (hc : 0 < c) (hc_m : 0 < c_m) (hA : max α αtilde < A) :
    ¬ ∃ D > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
          D * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  rintro ⟨D, hD_pos, hbad⟩
  have hαtilde_pos : 0 < αtilde := by linarith
  have hA_pos : 0 < A := lt_of_lt_of_le hα ((le_max_left α αtilde).trans hA.le)
  have hq_pos : 0 < 1 / (1 + 2 * A) := by positivity
  let c₀ : ℝ := R ^ 2 * (3 : ℝ) ^ (-2 * α)
  have hc₀_pos : 0 < c₀ := by positivity
  have he1 : α < (2 * αtilde) / (1 + 2 * αtilde) := by
    have hhalf : (1 / 2 : ℝ) ≤ (2 * αtilde) / (1 + 2 * αtilde) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * αtilde)]; linarith
    linarith
  have he2 : α < (2 * α) / (1 + 2 * α) := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * α)]; nlinarith
  have hev_m : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) := by
    filter_upwards [eventually_const_mul_pow_le_mul_exp_rpow hc hc_m hq_pos (by norm_num : (0 : ℝ) ≤
      2) 0] with n hn
    simpa only [pow_zero, mul_one] using hn
  have hev1 := eventually_rpow_le_const_mul_rpow he1 (show 0 < c₀ / (4 * D) by positivity)
  have hev2 := eventually_rpow_le_const_mul_rpow he2 (show 0 < c₀ / (4 * D) by positivity)
  have hev_all := (Filter.eventually_ge_atTop (1 : ℕ)).and (hev_m.and (hev1.and hev2))
  obtain ⟨n, hn1, hm_exp, hrate1, hrate2⟩ := hev_all.exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨M, hαt_eq, hd₁_eq, hd₂_eq⟩ := exists_ulift_setup_with_params 2 hαtilde_pos hd₁ hd₂
  let P := Measure.map MeasurableEquiv.ulift.symm (canonicalBayesMeasure 2)
  have := M.isProbabilityMeasure
  let k₀ : ℕ := Nat.sqrt (n * 2)
  let gStar : L2Unit := (R * ((k₀ + 1 : ℝ) ^ (-α))) • M.ψ k₀
  have hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R := single_mode_sobolev_mem hR.le k₀
  have hhi := hbad M hαt_eq hd₁_eq hd₂_eq (le_refl 2) hn1 (by simpa using hm_exp) gStar hgStar
  have hpt : ∀ ω, ⟪M.subjOneFunc gStar ω, M.ψ k₀⟫_ℝ ^ 2 ≤
      ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 := by
    intro ω
    have hk1_le : adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω) ≤ k₀ :=
      (adaptThreshF1_spec hn1 M.ψ τ₁ _).2.1.trans (Nat.sqrt_le_sqrt (by omega))
    have hk2_le : adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω) ≤ k₀ :=
      (adaptThreshF2_spec (by omega : 1 ≤ 2) hn1 M.ψ τ₂ _).2.1
    have hnot1 : ¬ (k₀ < adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω)) := not_lt.mpr hk1_le
    have hnot2 : ¬ (k₀ < max (adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω))
        (adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω))) := not_lt.mpr (max_le hk1_le hk2_le)
    have hinner_est : ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω), M.ψ k₀⟫_ℝ = 0 := by
      rw [adaptEstF_def, inner_doubleThreshEstF_basis,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
    have hsq_eq : ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω,
        M.ψ k₀⟫_ℝ ^ 2 = ⟪M.subjOneFunc gStar ω, M.ψ k₀⟫_ℝ ^ 2 := by
      rw [inner_sub_left, hinner_est, zero_sub, neg_sq]
    rw [← hsq_eq]
    exact sq_inner_basis_le_norm_sq M.ψ _ k₀
  let j₀ : Fin 2 := ⟨0, by omega⟩
  have hae_subj : (fun ω ↦ ⟪M.subjOneFunc gStar ω, M.ψ k₀⟫_ℝ) =ᵐ[P]
      fun ω ↦ ⟪gStar, M.ψ k₀⟫_ℝ + √(M.tlam k₀ : ℝ) * M.ξ j₀ k₀ ω := by
    filter_upwards [karhunenLoeve_inner_basis_ae M.ψ gStar M.summable_tlam
      (M.hξ_law j₀) k₀] with ω hω
    rw [M.subjOneFunc_eq_of_pos (by omega : 0 < 2), M.subjFunc_def]
    exact hω
  have hlaw_subj : HasLaw (fun ω ↦ ⟪M.subjOneFunc gStar ω, M.ψ k₀⟫_ℝ)
      (gaussianReal (0 + ⟪gStar, M.ψ k₀⟫_ℝ)
        (NNReal.mk (√(M.tlam k₀ : ℝ) ^ 2) (sq_nonneg _) * 1)) P := by
    have h1 := gaussianReal_const_mul (M.hξ_law j₀ k₀) √(M.tlam k₀ : ℝ)
    have h2 := gaussianReal_const_add h1 ⟪gStar, M.ψ k₀⟫_ℝ
    have hm_eq : √(M.tlam k₀ : ℝ) * 0 + ⟪gStar, M.ψ k₀⟫_ℝ = 0 + ⟪gStar, M.ψ k₀⟫_ℝ := by ring
    rw [hm_eq] at h2
    exact h2.congr hae_subj
  obtain ⟨_, hint_subj, hval_subj⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal hlaw_subj
  have hinner_g : ⟪gStar, M.ψ k₀⟫_ℝ ^ 2 = R ^ 2 * ((k₀ + 1 : ℝ) ^ (-2 * α)) := by
    dsimp only [gStar]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, M.ψ.orthonormal.1 k₀, one_pow, mul_one,
      mul_pow, sq ((k₀ + 1 : ℝ) ^ (-α)), ← Real.rpow_add (by positivity),
      show -α + -α = -2 * α by ring]
  have hk₀_le : (k₀ + 1 : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq_le : (k₀ : ℝ) ≤ √((n * 2 : ℕ) : ℝ) := nat_sqrt_le_real_sqrt (n * 2)
    have hsqrt2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hn_half_ge : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num)
    have hprod : √((n * 2 : ℕ) : ℝ) = √(2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul hn_pos.le, Real.sqrt_eq_rpow, mul_comm]
    rw [hprod] at hsq_le; nlinarith
  have hpow_ge : (3 : ℝ) ^ (-2 * α) * (n : ℝ) ^ (-α) ≤ (k₀ + 1 : ℝ) ^ (-2 * α) := by
    have hstep := Real.rpow_le_rpow_of_nonpos (by positivity) hk₀_le (by linarith : -2 * α ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
      show (1 / 2 : ℝ) * (-2 * α) = -α by ring] at hstep
    exact hstep
  have hlo : c₀ * (n : ℝ) ^ (-α) ≤
      ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P := by
    have hmono := integral_mono hint_subj
      (integrable_adaptEstF_sub M (le_refl 2) hn1 τ₁ τ₂ gStar).1 hpt
    have hval_ge : ⟪gStar, M.ψ k₀⟫_ℝ ^ 2 ≤ ∫ ω, ⟪M.subjOneFunc gStar ω, M.ψ k₀⟫_ℝ ^ 2 ∂P := by
      rw [hval_subj, zero_add]
      linarith [NNReal.coe_nonneg (NNReal.mk (√(M.tlam k₀ : ℝ) ^ 2) (sq_nonneg _) * 1)]
    calc c₀ * (n : ℝ) ^ (-α)
        = R ^ 2 * ((3 : ℝ) ^ (-2 * α) * (n : ℝ) ^ (-α)) := by dsimp [c₀]; ring
      _ ≤ R ^ 2 * ((k₀ + 1 : ℝ) ^ (-2 * α)) := mul_le_mul_of_nonneg_left hpow_ge (sq_nonneg R)
      _ = ⟪gStar, M.ψ k₀⟫_ℝ ^ 2 := hinner_g.symm
      _ ≤ ∫ ω, ⟪M.subjOneFunc gStar ω, M.ψ k₀⟫_ℝ ^ 2 ∂P := hval_ge
      _ ≤ _ := hmono
  have hterm1 : (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
      (c₀ / (4 * D)) * (n : ℝ) ^ (-α) := by simpa only [neg_div] using hrate1
  have hterm2 : ((n * 2 : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      (c₀ / (4 * D)) * (n : ℝ) ^ (-α) := by
    have hle : ((n * 2 : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        (n : ℝ) ^ (-(2 * α) / (1 + 2 * α)) :=
      Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_mul_of_pos_right n (by omega))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    exact hle.trans (by simpa only [neg_div] using hrate2)
  exact false_of_rpow_contradiction hc₀_pos hD_pos (by positivity) (hlo.trans hhi) hterm1 hterm2

private def zeroFirst {m : ℕ} (Y : Fin m → ℕ → ℝ) : Fin m → ℕ → ℝ :=
  fun j k ↦ if j.1 = 0 then 0 else Y j k

private lemma otherSubjMean_zeroFirst {m : ℕ} (Y : Fin m → ℕ → ℝ) (k : ℕ) :
    otherSubjMean (zeroFirst Y) k = otherSubjMean Y k := by
  rw [otherSubjMean_def, otherSubjMean_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [zeroFirst]
  split_ifs <;> rfl

private lemma adaptThreshF2_zeroFirst {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ψ : HilbertBasis ℕ ℝ L2Unit) (τ₂ : ℝ) (Y : Fin m → ℕ → ℝ) :
    adaptThreshF2 ψ n τ₂ (zeroFirst Y) = adaptThreshF2 ψ n τ₂ Y := by
  have hnorm_eq : ∀ k ℓ, 1 ≤ k → k ≤ ℓ →
      ‖doubleThreshEstF ψ 1 k (zeroFirst Y) - doubleThreshEstF ψ 1 ℓ (zeroFirst Y)‖ ^ 2 =
        ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 := by
    intro k ℓ hk hkℓ
    rw [norm_doubleThreshEstF_one_sub_sq ψ hk hkℓ, norm_doubleThreshEstF_one_sub_sq ψ hk hkℓ]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [otherSubjMean_zeroFirst]
  have hsY := adaptThreshF2_spec hm hn ψ τ₂ Y
  have hsZ := adaptThreshF2_spec hm hn ψ τ₂ (zeroFirst Y)
  have hle1 : adaptThreshF2 ψ n τ₂ (zeroFirst Y) ≤ adaptThreshF2 ψ n τ₂ Y :=
    hsZ.2.2.2 _ hsY.1 hsY.2.1 fun ℓ hlt hle ↦ by
      rw [hnorm_eq _ _ hsY.1 hlt.le]; exact hsY.2.2.1 ℓ hlt hle
  have hle2 : adaptThreshF2 ψ n τ₂ Y ≤ adaptThreshF2 ψ n τ₂ (zeroFirst Y) :=
    hsY.2.2.2 _ hsZ.1 hsZ.2.1 fun ℓ hlt hle ↦ by
      rw [← hnorm_eq _ _ hsZ.1 hlt.le]; exact hsZ.2.2.1 ℓ hlt hle
  exact le_antisymm hle1 hle2

private lemma indepFun_xi_zero_adaptEstF_tail_coord {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (τ₂ : ℝ) (k : ℕ) :
    IndepFun (M.ξ ⟨0, by omega⟩ k)
      (fun ω ↦ if k < adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n 0 ω) then
        otherSubjMean (M.obsMatrix n 0 ω) k else 0) P := by
  have := M.isProbabilityMeasure
  let j₀ : Fin m := ⟨0, by omega⟩
  let G : (Fin m → ℕ → ℝ) → ℝ :=
    fun Y ↦ if k < adaptThreshF2 M.ψ n τ₂ Y then otherSubjMean Y k else 0
  have hG_meas : Measurable G := by
    have hset : MeasurableSet {Y : Fin m → ℕ → ℝ | k < adaptThreshF2 M.ψ n τ₂ Y} :=
      measurableSet_lt measurable_const (measurable_adaptThreshF2 M.ψ n τ₂)
    exact Measurable.ite hset (measurable_otherSubjMean k) measurable_const
  have hG_zero : ∀ Y : Fin m → ℕ → ℝ, G (zeroFirst Y) = G Y := fun Y ↦ by
    dsimp only [G]
    rw [adaptThreshF2_zeroFirst (by omega : 1 ≤ m) hn M.ψ τ₂ Y, otherSubjMean_zeroFirst]
  let U : (Fin m × ℕ) ⊕ (Fin m × ℕ) → Ω → ℝ :=
    Sum.elim (fun p ω ↦ M.ξ p.1 p.2 ω)
      (fun p ω ↦ (M.hW.toIsIndepPreBrownian.coord p.1).wienerIntegralL2 1 (M.ψ p.2) ω)
  have hU_law : ∀ a, HasLaw (U a) (gaussianReal 0 1) P := by
    rintro (p | p)
    · exact M.hξ_law p.1 p.2
    · simpa only [U, Sum.elim_inr, ← M.wienerCoord_def] using M.wienerCoord_hasLaw p.1 p.2
  let U' : (Fin m × ℕ) ⊕ (Fin m × ℕ) → Ω → ℝ := fun a ↦ (hU_law a).aemeasurable.mk (U a)
  have hU'_meas : ∀ a, Measurable (U' a) := fun a ↦ (hU_law a).aemeasurable.measurable_mk
  have hU'_ae : ∀ a, U a =ᵐ[P] U' a := fun a ↦ (hU_law a).aemeasurable.ae_eq_mk
  have hind' : iIndepFun U' P := M.h_indep.congr hU'_ae
  let S₀ : Set ((Fin m × ℕ) ⊕ (Fin m × ℕ)) := {Sum.inl (j₀, k)}
  let S₁ : Set ((Fin m × ℕ) ⊕ (Fin m × ℕ)) := {a | a ≠ Sum.inl (j₀, k)}
  have hdisj : Disjoint S₀ S₁ := by
    rw [Set.disjoint_singleton_left]; simp [S₁]
  have hind_blk := indep_blockSigma_of_disjoint hind' hU'_meas hdisj
  let Y' : Ω → Fin m → ℕ → ℝ := fun ω j i ↦
    if j.1 = 0 then 0
    else √(M.tlam i : ℝ) * U' (Sum.inl (j, i)) ω +
      ((n : ℝ) ^ (-(1 / 2 : ℝ))) * U' (Sum.inr (j, i)) ω
  have hY'_meas : Measurable[blockSigma U' S₁] Y' := by
    refine @Measurable.of_eval _ _ _ (blockSigma U' S₁) _ _ fun j ↦
      @Measurable.of_eval _ _ _ (blockSigma U' S₁) _ _ fun i ↦ ?_
    by_cases hj : j.1 = 0
    · have hconst : (fun ω ↦ Y' ω j i) = fun _ ↦ (0 : ℝ) := by funext ω; simp [Y', hj]
      rw [hconst]; exact measurable_const
    · have hin1 : Sum.inl (j, i) ∈ S₁ := fun heq ↦
        hj (congrArg Fin.val (Prod.mk.inj (Sum.inl.inj heq)).1)
      have hm1 : Measurable[blockSigma U' S₁] (U' (Sum.inl (j, i))) :=
        measurable_blockSigma_of_mem hin1
      have hm2 : Measurable[blockSigma U' S₁] (U' (Sum.inr (j, i))) :=
        measurable_blockSigma_of_mem Sum.inr_ne_inl
      have heq : (fun ω ↦ Y' ω j i) = fun ω ↦
          √(M.tlam i : ℝ) * U' (Sum.inl (j, i)) ω +
            ((n : ℝ) ^ (-(1 / 2 : ℝ))) * U' (Sum.inr (j, i)) ω := by funext ω; simp [Y', hj]
      rw [heq]; exact (measurable_const.mul hm1).add (measurable_const.mul hm2)
  have hGY'_meas : Measurable[blockSigma U' S₁] (fun ω ↦ G (Y' ω)) := hG_meas.comp hY'_meas
  have hξ'_meas : Measurable[blockSigma U' S₀] (U' (Sum.inl (j₀, k))) :=
    measurable_blockSigma_of_mem (Set.mem_singleton _)
  have hind_prim : IndepFun (U' (Sum.inl (j₀, k))) (fun ω ↦ G (Y' ω)) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    rw [Indep_iff] at hind_blk
    exact hind_blk _ _ (hξ'_meas hA) (hGY'_meas hB)
  have hGY_ae : (fun ω ↦ G (Y' ω)) =ᵐ[P] fun ω ↦ G (M.obsMatrix n 0 ω) := by
    filter_upwards [M.obsMatrix_ae_eq n 0, ae_all_iff.mpr hU'_ae] with ω hobs hUω
    have hmat : Y' ω = zeroFirst (M.obsMatrix n 0 ω) := by
      ext j i; dsimp only [Y', zeroFirst]; split_ifs with hj
      · rfl
      · rw [hobs j i, inner_zero_left, zero_add, M.wienerCoord_def,
          ← hUω (Sum.inl (j, i)), ← hUω (Sum.inr (j, i))]; rfl
    rw [hmat, hG_zero]
  exact hind_prim.congr (hU'_ae (Sum.inl (j₀, k))).symm hGY_ae

private lemma integral_sq_adaptEstF_zero_coord_ge_tlam {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (τ₁ τ₂ : ℝ) {k : ℕ} (hk : Nat.sqrt n ≤ k) :
    Integrable (fun ω ↦ ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω,
      M.ψ k⟫_ℝ ^ 2) P ∧
    (M.tlam k : ℝ) ≤ ∫ ω, ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω,
      M.ψ k⟫_ℝ ^ 2 ∂P := by
  have := M.isProbabilityMeasure
  let j₀ : Fin m := ⟨0, by omega⟩
  let A : Ω → ℝ := fun ω ↦
    if k < adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n 0 ω) then
      otherSubjMean (M.obsMatrix n 0 ω) k else 0
  let B : Ω → ℝ := fun ω ↦ √(M.tlam k : ℝ) * M.ξ j₀ k ω
  have hA_eq : ∀ ω, ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω), M.ψ k⟫_ℝ = A ω := by
    intro ω
    have hk1_le : adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n 0 ω) ≤ k :=
      (adaptThreshF1_spec hn M.ψ τ₁ _).2.1.trans hk
    have hnot1 : ¬ (k < adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n 0 ω)) := not_lt.mpr hk1_le
    rw [adaptEstF_def, inner_doubleThreshEstF_basis,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot1]
    have hiff : (k < max (adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n 0 ω))
        (adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n 0 ω))) ↔
        k < adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n 0 ω) := by simp [lt_max_iff, hnot1]
    simp only [A, hiff]
  have hB_ae : (fun ω ↦ ⟪M.subjOneFunc 0 ω, M.ψ k⟫_ℝ) =ᵐ[P] B := by
    filter_upwards [karhunenLoeve_inner_basis_ae M.ψ 0 M.summable_tlam
      (M.hξ_law j₀) k] with ω hω
    rw [M.subjOneFunc_eq_of_pos (by omega : 0 < m), M.subjFunc_def, hω, inner_zero_left, zero_add]
  have hdiff_ae : (fun ω ↦ ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω,
      M.ψ k⟫_ℝ ^ 2) =ᵐ[P] fun ω ↦ (A ω - B ω) ^ 2 := by
    filter_upwards [hB_ae] with ω hω; rw [inner_sub_left, hA_eq ω, hω]
  have hG_meas : Measurable (fun Y : Fin m → ℕ → ℝ ↦
      if k < adaptThreshF2 M.ψ n τ₂ Y then otherSubjMean Y k else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_adaptThreshF2 M.ψ n τ₂))
      (measurable_otherSubjMean k) measurable_const
  have hA_meas : AEStronglyMeasurable A P :=
    (hG_meas.comp_aemeasurable (M.aemeasurable_obsMatrix n 0)).aestronglyMeasurable
  obtain ⟨hother_int, hother_sq, _⟩ :=
    integrable_and_integral_sq_of_hasLaw_gaussianReal (otherSubjMean_hasLaw M hm hn 0 k)
  have hA_int : Integrable A P := by
    refine Integrable.mono' hother_int.norm hA_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [A]; split_ifs
    · exact le_rfl
    · simp
  have hA2_int : Integrable (fun ω ↦ A ω ^ 2) P := by
    refine Integrable.mono' hother_sq (hA_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [A]; split_ifs
    · exact le_rfl
    · simp [sq_nonneg]
  obtain ⟨hB_int, hB2_int, hB2_val⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal
    (gaussianReal_const_mul (M.hξ_law j₀ k) √(M.tlam k : ℝ))
  have hAB_int : Integrable (fun ω ↦ A ω * B ω) P := by
    refine Integrable.mono' ((hA2_int.add hB2_int).const_mul (1 / 2 : ℝ))
      (hA_meas.mul hB_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    rcases le_or_gt 0 (A ω * B ω) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (A ω - B ω)]
    · rw [abs_of_neg h]; nlinarith [sq_nonneg (A ω + B ω)]
  have h12_int : Integrable (fun ω ↦ A ω ^ 2 - 2 * (A ω * B ω)) P :=
    hA2_int.sub (hAB_int.const_mul 2)
  have hsub2_int : Integrable (fun ω ↦ (A ω - B ω) ^ 2) P := by
    have heq : (fun ω ↦ (A ω - B ω) ^ 2) = fun ω ↦ (A ω ^ 2 - 2 * (A ω * B ω)) + B ω ^ 2 := by
      funext ω; ring
    rw [heq]; exact h12_int.add hB2_int
  refine ⟨hsub2_int.congr hdiff_ae.symm, ?_⟩
  rw [integral_congr_ae hdiff_ae]
  have hind_AB : IndepFun A B P :=
    ((indepFun_xi_zero_adaptEstF_tail_coord M hm hn τ₂ k).comp
      (measurable_const.mul measurable_id) measurable_id).symm
  have hB_zero : ∫ ω, B ω ∂P = 0 := by
    change ∫ ω, √(M.tlam k : ℝ) * M.ξ j₀ k ω ∂P = 0
    rw [integral_const_mul, (M.hξ_law j₀ k).integral_eq, integral_id_gaussianReal, mul_zero]
  have hAB_zero : ∫ ω, A ω * B ω ∂P = 0 := by
    change ∫ ω, (A * B) ω ∂P = 0
    rw [hind_AB.integral_mul_eq_mul_integral
      hA_int.aestronglyMeasurable hB_int.aestronglyMeasurable, hB_zero, mul_zero]
  have hB2_eq : ∫ ω, B ω ^ 2 ∂P = (M.tlam k : ℝ) := by
    rw [hB2_val]; simp [Real.sq_sqrt (M.tlam k).coe_nonneg]
  have hexpand : ∫ ω, (A ω - B ω) ^ 2 ∂P =
      (∫ ω, A ω ^ 2 ∂P) - 2 * (∫ ω, A ω * B ω ∂P) + ∫ ω, B ω ^ 2 ∂P := by
    have heq : (fun ω ↦ (A ω - B ω) ^ 2) = fun ω ↦ (A ω ^ 2 - 2 * (A ω * B ω)) + B ω ^ 2 := by
      funext ω; ring
    rw [heq, integral_add h12_int hB2_int, integral_sub hA2_int (hAB_int.const_mul 2),
      integral_const_mul]
  rw [hexpand, hAB_zero, hB2_eq]
  have hA2_nn : 0 ≤ ∫ ω, A ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Counterexample showing that the literal `αtilde > 0` adaptive subject-specific rate bound of
Theorem 8 (`bodytext.tex:288-295`) fails for every `0 < αtilde < 1 / 2`: taking `gStar = 0` and
`m = n ^ p` with `p > αtilde * (1 + 2 * α) / (2 * α)`, modes `k ∈ [⌊√n⌋, 2⌊√n⌋)` are independent
of the first subject's innovation `ξ^{(1)}_k`, giving MSE
`≳ ∑_{k ∈ [⌊√n⌋, 2⌊√n⌋)} tlam k ≳ n ^ (-αtilde)` while the claimed rate decays strictly faster. -/
theorem refute_thm_adaptivef_alphaTilde_lt_half {α αtilde R d₁ d₂ τ₁ τ₂ c c_m A : ℝ}
    (hα : 0 < α) (hαtilde : 0 < αtilde) (hαtilde_lt : αtilde < 1 / 2) (_hR : 0 ≤ R)
    (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) (hc : 0 < c) (hc_m : 0 < c_m) (hA : max α αtilde < A) :
    ¬ ∃ D > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
          D * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  rintro ⟨D, hD_pos, hbad⟩
  have hA_pos : 0 < A := lt_of_lt_of_le hα ((le_max_left α αtilde).trans hA.le)
  have hq_pos : 0 < 1 / (1 + 2 * A) := by positivity
  let p : ℕ := Nat.floor (αtilde * (1 + 2 * α) / (2 * α)) + 1
  have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  have hp_gt : αtilde * (1 + 2 * α) / (2 * α) < (p : ℝ) := by
    dsimp [p]; push_cast; exact Nat.lt_floor_add_one _
  let c₀ : ℝ := (d₁ / 2) * (3 : ℝ) ^ (-1 - 2 * αtilde)
  have hc₀_pos : 0 < c₀ := by positivity
  have he1 : αtilde < (2 * αtilde) / (1 + 2 * αtilde) := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * αtilde)]; nlinarith
  have he2 : αtilde < ((p : ℝ) + 1) * ((2 * α) / (1 + 2 * α)) := by
    have h12a : 0 < 1 + 2 * α := by linarith
    have hmul : αtilde * (1 + 2 * α) < (p : ℝ) * (2 * α) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * α)).mp hp_gt
    rw [mul_div_assoc', lt_div_iff₀ h12a]; nlinarith
  have hev_m : ∀ᶠ n : ℕ in atTop,
      ((n ^ p : ℕ) : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) := by
    filter_upwards [eventually_const_mul_pow_le_mul_exp_rpow hc hc_m hq_pos zero_le_one p] with n hn
    simpa only [one_mul, Nat.cast_pow] using hn
  have hev1 := eventually_rpow_le_const_mul_rpow he1 (show 0 < c₀ / (4 * D) by positivity)
  have hev2 := eventually_rpow_le_const_mul_rpow he2 (show 0 < c₀ / (4 * D) by positivity)
  have hev_all := (Filter.eventually_ge_atTop (2 : ℕ)).and (hev_m.and (hev1.and hev2))
  obtain ⟨n, hn2, hm_exp, hrate1, hrate2⟩ := hev_all.exists
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let m : ℕ := n ^ p
  have hm2 : 2 ≤ m := hn2.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hn1 hp1)
  obtain ⟨M, hαt_eq, hd₁_eq, hd₂_eq⟩ := exists_ulift_setup_with_params m hαtilde hd₁ hd₂
  let P := Measure.map MeasurableEquiv.ulift.symm (canonicalBayesMeasure m)
  have := M.isProbabilityMeasure
  have hzero_mem : (0 : L2Unit) ∈ M.ψ.sobolevEllipsoid α R := M.ψ.zero_mem_sobolevEllipsoid α R
  have hhi := hbad M hαt_eq hd₁_eq hd₂_eq hm2 hn1 hm_exp 0 hzero_mem
  let N₁ : ℕ := Nat.sqrt n
  have hN1_ge1 : 1 ≤ N₁ := by simpa using Nat.sqrt_le_sqrt hn1
  let s : Finset ℕ := Finset.Ico N₁ (2 * N₁)
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum s
    (f := fun k ω ↦ ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω, M.ψ k⟫_ℝ ^ 2)
    fun k hk ↦ (integral_sq_adaptEstF_zero_coord_ge_tlam M hm2 hn1 τ₁ τ₂ (Finset.mem_Ico.mp hk).1).1
  have hsum_ge : (∑ k ∈ s, (M.tlam k : ℝ)) ≤
      ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω‖ ^ 2 ∂P := by
    calc (∑ k ∈ s, (M.tlam k : ℝ))
        ≤ ∑ k ∈ s, ∫ ω, ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω,
            M.ψ k⟫_ℝ ^ 2 ∂P :=
          Finset.sum_le_sum fun k hk ↦
            (integral_sq_adaptEstF_zero_coord_ge_tlam M hm2 hn1 τ₁ τ₂ (Finset.mem_Ico.mp hk).1).2
      _ = ∫ ω, (∑ k ∈ s, ⟪adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω,
            M.ψ k⟫_ℝ ^ 2) ∂P := hsum_eq.symm
      _ ≤ ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω‖ ^ 2 ∂P :=
          integral_mono hsum_int (integrable_adaptEstF_sub M hm2 hn1 τ₁ τ₂ 0).1
            fun ω ↦ finset_sum_sq_inner_basis_le_norm_sq M.ψ _ s
  have hN1_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (N₁ : ℝ) := by
    have hlt := real_sqrt_lt_nat_sqrt_succ n
    rw [Real.sqrt_eq_rpow] at hlt
    have h1 : (1 : ℝ) ≤ (N₁ : ℝ) := Nat.one_le_cast.mpr hN1_ge1
    linarith
  have hN1_hi : (N₁ : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact nat_sqrt_le_real_sqrt n
  have htlam_term : ∀ k ∈ s,
      d₁ * (3 : ℝ) ^ (-1 - 2 * αtilde) * (n : ℝ) ^ (-(1 / 2 : ℝ) - αtilde) ≤ (M.tlam k : ℝ) := by
    intro k hk
    have hk_lt : k < 2 * N₁ := (Finset.mem_Ico.mp hk).2
    have hk1_le : (k + 1 : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hk1 : (k + 1 : ℝ) ≤ 2 * (N₁ : ℝ) := by exact_mod_cast hk_lt
      have hN1_nn : (0 : ℝ) ≤ (N₁ : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hk1_le
      (by linarith : -1 - 2 * αtilde ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
      show (1 / 2 : ℝ) * (-1 - 2 * αtilde) = -(1 / 2 : ℝ) - αtilde by ring] at hpow
    have hdec := ((isPolyDecay_iff _ _ _ _).mp M.htlam).2.2 k
    rw [hαt_eq, hd₁_eq] at hdec
    calc d₁ * (3 : ℝ) ^ (-1 - 2 * αtilde) * (n : ℝ) ^ (-(1 / 2 : ℝ) - αtilde)
        = d₁ * ((3 : ℝ) ^ (-1 - 2 * αtilde) * (n : ℝ) ^ (-(1 / 2 : ℝ) - αtilde)) := by ring
      _ ≤ d₁ * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) := mul_le_mul_of_nonneg_left hpow hd₁.le
      _ ≤ (M.tlam k : ℝ) := hdec.1
  have hlo : c₀ * (n : ℝ) ^ (-αtilde) ≤
      ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω‖ ^ 2 ∂P := by
    have hcard : (s.card : ℝ) = (N₁ : ℝ) := by
      dsimp only [s]; rw [Nat.card_Ico, show 2 * N₁ - N₁ = N₁ by omega]
    have hadd : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - αtilde) =
        (n : ℝ) ^ (-αtilde) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc c₀ * (n : ℝ) ^ (-αtilde)
        = ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) *
            (d₁ * (3 : ℝ) ^ (-1 - 2 * αtilde) * (n : ℝ) ^ (-(1 / 2 : ℝ) - αtilde)) := by
          dsimp [c₀]; rw [← hadd]; ring
      _ ≤ (N₁ : ℝ) * (d₁ * (3 : ℝ) ^ (-1 - 2 * αtilde) * (n : ℝ) ^ (-(1 / 2 : ℝ) - αtilde)) :=
          mul_le_mul_of_nonneg_right hN1_lo (by positivity)
      _ = ∑ _k ∈ s, (d₁ * (3 : ℝ) ^ (-1 - 2 * αtilde) * (n : ℝ) ^ (-(1 / 2 : ℝ) - αtilde)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ k ∈ s, (M.tlam k : ℝ) := Finset.sum_le_sum htlam_term
      _ ≤ _ := hsum_ge
  have hterm1 : (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
      (c₀ / (4 * D)) * (n : ℝ) ^ (-αtilde) := by simpa only [neg_div] using hrate1
  have hterm2 : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      (c₀ / (4 * D)) * (n : ℝ) ^ (-αtilde) := by
    have hcast : ((n * m : ℕ) : ℝ) = (n : ℝ) ^ ((p : ℝ) + 1) := by
      have hnm : n * m = n ^ (p + 1) := by dsimp [m]; ring
      rw [hnm, Nat.cast_pow, ← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [hcast, ← Real.rpow_mul hn_pos.le,
      show ((p : ℝ) + 1) * (-(2 * α) / (1 + 2 * α)) =
        -(((p : ℝ) + 1) * ((2 * α) / (1 + 2 * α))) by ring]
    exact hrate2
  exact false_of_rpow_contradiction hc₀_pos hD_pos (by positivity) (hlo.trans hhi) hterm1 hterm2

/-- Combined counterexample showing that the literal `α > 0, αtilde > 0` adaptive subject-specific
rate bound of Theorem 8 (`bodytext.tex:288-295`) fails whenever `α < 1 / 2 ∨ αtilde < 1 / 2`. -/
theorem refute_thm_adaptivef_of_lt_half {α αtilde R d₁ d₂ τ₁ τ₂ c c_m A : ℝ}
    (hα : 0 < α) (hαtilde : 0 < αtilde) (hlt : α < 1 / 2 ∨ αtilde < 1 / 2) (hR : 0 < R)
    (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) (hc : 0 < c) (hc_m : 0 < c_m) (hA : max α αtilde < A) :
    ¬ ∃ D > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
          D * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  by_cases hαtilde_lt : αtilde < 1 / 2
  · exact refute_thm_adaptivef_alphaTilde_lt_half hα hαtilde hαtilde_lt hR.le hd₁ hd₂ hc hc_m hA
  · exact refute_thm_adaptivef_alpha_lt_half hα (hlt.resolve_right hαtilde_lt)
      (not_lt.mp hαtilde_lt) hR hd₁ hd₂ hc hc_m hA

end Papers.arxiv_2310_02968
