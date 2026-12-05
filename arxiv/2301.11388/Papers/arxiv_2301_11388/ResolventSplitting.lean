module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2301_11388.SchrodingerResolvent
public import Papers.arxiv_2301_11388.TraceAndFredholmCore

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Krein Resolvent Splitting and Trace-Norm Decay on the Negative Real Axis

Establishes the negative-axis resolvent splitting
`R_V^{\mathcal{A}}(-t) - R_0^{\mathcal{A}}(-t) = (R_V^D(-t) - R_0^D(-t)) + R_1(t)`
and proves the `O(t^{-3/2})` trace-norm decay bound on the rank-two Krein perturbation difference
`R_1(t) = K_V^{\mathcal{A}}(i\sqrt{t}) - K_0^{\mathcal{A}}(i\sqrt{t})` (Appendix A, Lemma A.2)
directly from `IsL1Potential V₁`, `IsL1Potential V₂`, and `a d - b c = -1` under standard Lean
axioms.
-/

public section

open Complex Filter MeasureTheory Set Topology InnerProductSpace
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2301_11388

/-! ### Explicit Rank-Two Representation of `kreinRankTwoOp` -/

private lemma isL1Potential_zero : IsL1Potential (0 : ℝ → ℝ) :=
  isL1Potential_iff.mpr integrableOn_zero

private lemma memLp_halfLineJost_conj {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) : MemLp (fun x ↦ starRingEnd ℂ (halfLineJost V ζ x)) 2 halfLineMeasure :=
  (memLp_halfLineJost hV hζ).mono (Complex.continuous_conj.comp_aestronglyMeasurable
    (memLp_halfLineJost hV hζ).aestronglyMeasurable) (ae_of_all _ fun _ ↦ by simp)

private noncomputable def myJostLp {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    HalfLineL2 := (memLp_halfLineJost hV hζ).toLp (halfLineJost V ζ)

private noncomputable def myJostStarLp {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    HalfLineL2 :=
  (memLp_halfLineJost_conj hV hζ).toLp (fun x ↦ starRingEnd ℂ (halfLineJost V ζ x))

private lemma inner_myJostStarLp_eq {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im)
    (f : HalfLineL2) :
    inner ℂ (myJostStarLp hV hζ) f = ∫ y in Ioi (0 : ℝ), halfLineJost V ζ y * (f : ℝ → ℂ) y := by
  rw [myJostStarLp, MeasureTheory.L2.inner_def]; set g : ℝ → ℂ := (f : ℝ → ℂ)
  refine (integral_congr_ae ((memLp_halfLineJost_conj hV hζ).coeFn_toLp.mono fun y hy ↦ by
    dsimp only; rw [hy]
    simp only [RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]) :
    ∫ y, inner ℂ _ (g y) ∂halfLineMeasure = ∫ y, halfLineJost V ζ y * g y ∂halfLineMeasure).trans
    (by rw [halfLineMeasure_def])

private noncomputable def emb1 (v : HalfLineL2) : TwoEdgeL2 := WithLp.toLp 2 (v, (0 : HalfLineL2))
private noncomputable def emb2 (v : HalfLineL2) : TwoEdgeL2 := WithLp.toLp 2 ((0 : HalfLineL2), v)
private lemma emb1_sub (u v : HalfLineL2) : emb1 (u - v) = emb1 u - emb1 v :=
  WithLp.ofLp_injective 2 (by simp [emb1])
private lemma emb2_sub (u v : HalfLineL2) : emb2 (u - v) = emb2 u - emb2 v :=
  WithLp.ofLp_injective 2 (by simp [emb2])
private lemma norm_emb1 (v : HalfLineL2) : ‖emb1 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp [emb1]
private lemma norm_emb2 (v : HalfLineL2) : ‖emb2 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp [emb2]

private noncomputable def explicitRankTwoOp (M : Matrix (Fin 2) (Fin 2) ℂ)
    {V₁ V₂ : ℝ → ℝ} {ζ : ℂ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hζ : 0 < ζ.im) :
    TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  M 0 0 • rankOne ℂ (emb1 (myJostLp hV₁ hζ)) (emb1 (myJostStarLp hV₁ hζ)) +
  M 0 1 • rankOne ℂ (emb1 (myJostLp hV₁ hζ)) (emb2 (myJostStarLp hV₂ hζ)) +
  M 1 0 • rankOne ℂ (emb2 (myJostLp hV₂ hζ)) (emb1 (myJostStarLp hV₁ hζ)) +
  M 1 1 • rankOne ℂ (emb2 (myJostLp hV₂ hζ)) (emb2 (myJostStarLp hV₂ hζ))

private lemma decoupledDirichletResOp_fst_snd {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hζ : 0 < ζ.im)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) (f : TwoEdgeL2) :
    (WithLp.ofLp (decoupledDirichletResOp V₁ V₂ ζ f)).1 = dirichletResOp V₁ ζ (WithLp.ofLp f).1 ∧
    (WithLp.ofLp (decoupledDirichletResOp V₁ V₂ ζ f)).2 =
      dirichletResOp V₂ ζ (WithLp.ofLp f).2 := by
  have hmem := (LinearPMap.isResolventAt_iff_forall_mem_graph.mp
    (isResolventAt_schrodingerOpD hV₁ hV₂ hζ hw₁ hw₂).1).1 (-f)
  simp only [neg_apply, map_neg, neg_neg, sub_neg_eq_add] at hmem
  rcases (mem_schrodingerOpD_graph_iff hV₁ hV₂).mp hmem with ⟨_, _, _, _, h1, h2, hb1, hb2⟩
  have hcomp : ∀ {V : ℝ → ℝ} (hV : IsL1Potential V) (hw : halfLineJost V ζ 0 ≠ 0)
      {u₀ f₀ : HalfLineL2} {ψ ψ' : ℝ → ℂ},
      HalfLineDomProp V u₀ (ζ ^ 2 • u₀ + f₀) ψ ψ' → ψ 0 = 0 → u₀ = dirichletResOp V ζ f₀ := by
    intro V hV hw u₀ f₀ ψ ψ' hdom hb
    have hd := dirichletResOp_maps_to_dom hV hζ hw f₀
    have hdiff := hdom.add (hd.1.smul (-1 : ℂ))
      (fun _ _ ha hb' ↦ integrableOn_V_mul_continuousOn hV (halfLineDomProp_iff.mp hdom).1 ha hb')
      (fun _ _ ha hb' ↦ integrableOn_V_mul_continuousOn hV
        ((halfLineDomProp_iff.mp hd.1).1.const_smul (-1 : ℂ)) ha hb')
    rw [show (ζ ^ 2 • u₀ + f₀) + (-1 : ℂ) • (ζ ^ 2 • dirichletResOp V ζ f₀ + f₀) =
        ζ ^ 2 • (u₀ + (-1 : ℂ) • dirichletResOp V ζ f₀) by
      simp only [smul_add, neg_one_smul, smul_neg]; abel] at hdiff
    obtain ⟨c, hc_eq, hc0, _⟩ := eq_smul_jostToLp_of_mem_ker hV hζ hdiff
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb, hd.2, mul_zero, add_zero] at hc0
    rw [(mul_eq_zero.mp hc0.symm).resolve_right hw, zero_smul, neg_one_smul,
      add_neg_eq_zero] at hc_eq; exact hc_eq
  exact ⟨hcomp hV₁ hw₁ (by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add,
      Prod.smul_fst] using h1) hb1,
    hcomp hV₂ hw₂ (by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add,
      Prod.smul_snd] using h2) hb2⟩

private lemma kreinRankTwoOp_eq_explicit (ϕ : ℝ) {a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hdet : a * d - b * c = -1) (hζ : 0 < ζ.im)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0)
    (hN : charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
      (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ≠ 0) :
    kreinRankTwoOp ϕ a b c d V₁ V₂ ζ =
      explicitRankTwoOp (kreinCoeffMatrix ϕ a b c d (halfLineJost V₁ ζ 0)
        (halfLineJostDeriv V₁ ζ 0) (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0))
        hV₁ hV₂ hζ := by
  set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
  set M := kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂'
  set S := decoupledDirichletResOp V₁ V₂ ζ + explicitRankTwoOp M hV₁ hV₂ hζ
  have hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0 := fun h0 ↦ hN (by
    rw [← charFuncL_mul_eq_charNumN hw₁ hw₂, h0, zero_mul, zero_mul])
  have hmem : ∀ f : TwoEdgeL2, (S f, ζ ^ 2 • S f + f) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph := by
    intro f; rw [mem_schrodingerOpA_graph_iff hV₁ hV₂]
    set f₁ := (WithLp.ofLp f).1; set f₂ := (WithLp.ofLp f).2
    set I₁ := ∫ y in Ioi (0 : ℝ), halfLineJost V₁ ζ y * (f₁ : ℝ → ℂ) y
    set I₂ := ∫ y in Ioi (0 : ℝ), halfLineJost V₂ ζ y * (f₂ : ℝ → ℂ) y
    set k₁ : ℂ := M 0 0 * I₁ + M 0 1 * I₂; set k₂ : ℂ := M 1 0 * I₁ + M 1 1 * I₂
    have hD := decoupledDirichletResOp_fst_snd hV₁ hV₂ hζ hw₁ hw₂ f
    have hSf1 : (WithLp.ofLp (S f)).1 = dirichletResOp V₁ ζ f₁ + k₁ • myJostLp hV₁ hζ := by
      simp only [S, explicitRankTwoOp, emb1, emb2, add_apply, smul_apply, rankOne_apply,
        WithLp.prod_inner_apply, inner_zero_left, add_zero, zero_add, WithLp.ofLp_add,
        WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, smul_zero, hD.1,
        inner_myJostStarLp_eq hV₁ hζ, inner_myJostStarLp_eq hV₂ hζ, smul_smul, k₁, f₁, f₂, I₁, I₂]
      rw [add_smul]
    have hSf2 : (WithLp.ofLp (S f)).2 = dirichletResOp V₂ ζ f₂ + k₂ • myJostLp hV₂ hζ := by
      simp only [S, explicitRankTwoOp, emb1, emb2, add_apply, smul_apply, rankOne_apply,
        WithLp.prod_inner_apply, inner_zero_left, add_zero, zero_add, WithLp.ofLp_add,
        WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, smul_zero, hD.2,
        inner_myJostStarLp_eq hV₁ hζ, inner_myJostStarLp_eq hV₂ hζ, smul_smul, k₂, f₁, f₂, I₁, I₂]
      rw [add_smul]
    have hdAdd : ∀ {V : ℝ → ℝ} (hV : IsL1Potential V) (hw : halfLineJost V ζ 0 ≠ 0)
        (g : HalfLineL2) (k : ℂ), HalfLineDomProp V (dirichletResOp V ζ g + k • myJostLp hV hζ)
          (ζ ^ 2 • (dirichletResOp V ζ g + k • myJostLp hV hζ) + g)
          (dirichletIntegral (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) (g : ℝ → ℂ) +
            k • halfLineJost V ζ)
          (dirichletIntegralDeriv (halfLineJost V ζ) (halfLineJostDeriv V ζ) (halfLineReg V ζ)
            (halfLineRegDeriv V ζ) (halfLineJost V ζ 0) (g : ℝ → ℂ) + k • halfLineJostDeriv V ζ) :=
      fun hV hw g k ↦ by
        simpa only [myJostLp, smul_add, smul_comm (ζ ^ 2) k, add_right_comm] using
          (dirichletResOp_maps_to_dom hV hζ hw g).1.add ((halfLineJost_domProp hV hζ).smul k)
            (fun _ _ ha hb ↦ integrableOn_V_mul_continuousOn hV
              (halfLineDomProp_iff.mp (dirichletResOp_maps_to_dom hV hζ hw g).1).1 ha hb)
            (fun _ _ ha hb ↦ integrableOn_V_mul_continuousOn hV
              ((continuousOn_halfLineJost hV hζ).const_smul k) ha hb)
    exact ⟨_, _, _, _,
      by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, hSf1, f₁] using
        hdAdd hV₁ hw₁ f₁ k₁,
      by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, hSf2, f₂] using
        hdAdd hV₂ hw₂ f₂ k₂,
      by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kreinIntegral_def,
        kreinIntegralDeriv_def, dirichletIntegral_def, dirichletIntegralDeriv_def,
        intervalIntegral.integral_same, mul_zero, zero_add, ite_true, ite_false,
        show ((1 : Fin 2) = 0) ↔ False by decide, halfLineReg_zero, halfLineRegDeriv_zero,
        one_mul, mul_comm (halfLineJost _ _ 0), mul_comm (halfLineJostDeriv _ _ 0),
        M, k₁, k₂, I₁, I₂, w₁, w₁', w₂, w₂'] using
        kreinIntegral_satisfies_pointInteractionBC (ϕ := ϕ) (a := a) (b := b) (c := c) (d := d)
          (halfLineReg_zero V₁ ζ) (halfLineRegDeriv_zero V₁ ζ) rfl rfl (halfLineReg_zero V₂ ζ)
          (halfLineRegDeriv_zero V₂ ζ) rfl rfl hw₁ hw₂ hL (f₁ : ℝ → ℂ) (f₂ : ℝ → ℂ)⟩
  have hresS : LinearPMap.IsResolventAt (schrodingerOpA ϕ a b c d V₁ V₂) (ζ ^ 2) (-S) := by
    have hmem' : ∀ y : TwoEdgeL2,
        ((-S) y, ζ ^ 2 • (-S) y - y) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph := fun y ↦ by
      simpa only [neg_apply, map_neg, smul_neg, sub_eq_add_neg] using hmem (-y)
    refine LinearPMap.isResolventAt_iff_forall_mem_graph.mpr ⟨hmem', fun p hp ↦ ?_⟩
    by_contra hne
    exact hN ((isEigenvalue_schrodingerOpA_iff hV₁ hV₂ hdet hζ).mp
      ⟨(-S) (ζ ^ 2 • p.1 - p.2) - p.1, sub_ne_zero.mpr hne, by
        convert (schrodingerOpA ϕ a b c d V₁ V₂).graph.sub_mem (hmem' (ζ ^ 2 • p.1 - p.2)) hp
          using 1
        ext1; · rfl
        · simp only [Prod.snd_sub, smul_sub]; abel⟩)
  have heq : kreinResOp ϕ a b c d V₁ V₂ ζ = S := neg_injective
    ((LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_schrodingerOpA_of_krein (ϕ := ϕ) hV₁ hV₂ hdet hζ hw₁ hw₂ hN).1).symm.trans
      (LinearPMap.resolvent_eq_of_isResolventAt hresS))
  rw [kreinResOp_def] at heq; exact add_left_cancel heq

/-! ### `L^2` Norm Bounds for Jost Functions on `ζ = i κ` -/

private lemma norm_toLp_le_of_exp_bound {f : ℝ → ℂ} (hf : MemLp f 2 halfLineMeasure)
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hbd : ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C * Real.exp (-κ * x)) :
    ‖hf.toLp f‖ ≤ C / Real.sqrt (2 * κ) := by
  have hint_sq : IntegrableOn (fun x : ℝ ↦ ‖f x‖ ^ 2) (Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, ← halfLineMeasure_def]
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hnorm_sq : ‖hf.toLp f‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2 := by
    have hin : inner ℂ (hf.toLp f) (hf.toLp f) = ((∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : inner ℂ (hf.toLp f) (hf.toLp f) =
          ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂halfLineMeasure := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only; rw [hx, inner_self_eq_norm_sq_to_K]; simp
      rw [h1, halfLineMeasure_def, ← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm hint_sq]; rfl
    have hre := congrArg Complex.re hin
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_re] at hre; exact hre
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hnorm_sq, div_pow, Real.sq_sqrt (by positivity)]
  refine (setIntegral_mono_on hint_sq
    ((integrableOn_exp_mul_Ioi (by linarith only [hκ] : -(2 * κ) < 0) 0).const_mul (C ^ 2))
    measurableSet_Ioi fun x hx ↦ (pow_le_pow_left₀ (norm_nonneg _) (hbd x hx.le) 2).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith only [hκ] : -(2 * κ) < 0) 0,
    mul_zero, Real.exp_zero]
  have h2κ : (2 * κ : ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp [h2κ])

private lemma norm_myJostLp_neg_axis_le {V : ℝ → ℝ} (hV : IsL1Potential V) {κ : ℝ} (hκ : 1 ≤ κ) :
    let ζ : ℂ := I * (κ : ℂ); let hζ : 0 < ζ.im := by simp [ζ]; linarith only [hκ]
    ‖myJostLp hV hζ‖ ≤ Real.exp (tailL1 V 0) / Real.sqrt (2 * κ) ∧
    ‖myJostStarLp hV hζ‖ ≤ Real.exp (tailL1 V 0) / Real.sqrt (2 * κ) := by
  intro ζ hζ; have hκ0 : 0 < κ := by linarith only [hκ]
  have hbd : ∀ x : ℝ, 0 ≤ x → ‖halfLineJost V ζ x‖ ≤ Real.exp (tailL1 V 0) * Real.exp (-κ * x) :=
    fun x hx ↦ (norm_halfLineJost_le hV hζ hx).trans <| by
      rw [show ζ.im = κ by simp [ζ], show ‖ζ‖ = κ by simp [ζ, abs_of_pos hκ0], mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        ((div_le_self (tailL1_nonneg V x) hκ).trans (tailL1_antitone hV le_rfl hx)))
        (Real.exp_nonneg _)
  exact ⟨norm_toLp_le_of_exp_bound (memLp_halfLineJost hV hζ) (Real.exp_nonneg _) hκ0 hbd,
    norm_toLp_le_of_exp_bound (memLp_halfLineJost_conj hV hζ) (Real.exp_nonneg _) hκ0
      fun x hx ↦ by simpa using hbd x hx⟩

private lemma norm_myJostLp_sub_free_neg_axis_le {V : ℝ → ℝ} (hV : IsL1Potential V)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    let ζ : ℂ := I * (κ : ℂ); let hζ : 0 < ζ.im := by simp [ζ]; linarith only [hκ]
    ‖myJostLp hV hζ - myJostLp isL1Potential_zero hζ‖ ≤
      (tailL1 V 0 * Real.exp (tailL1 V 0) / κ) / Real.sqrt (2 * κ) ∧
    ‖myJostStarLp hV hζ - myJostStarLp isL1Potential_zero hζ‖ ≤
      (tailL1 V 0 * Real.exp (tailL1 V 0) / κ) / Real.sqrt (2 * κ) := by
  intro ζ hζ; have hκ0 : 0 < κ := by linarith only [hκ]
  have hC0 : 0 ≤ tailL1 V 0 * Real.exp (tailL1 V 0) / κ := by
    have := tailL1_nonneg V 0; positivity
  have hbd : ∀ x : ℝ, 0 ≤ x →
      ‖halfLineJost V ζ x - halfLineJost 0 ζ x‖ ≤
        (tailL1 V 0 * Real.exp (tailL1 V 0) / κ) * Real.exp (-κ * x) := fun x hx ↦ by
    rw [halfLineJost_zero_pot]; refine (norm_halfLineJost_sub_free_le hV hζ hx).trans ?_
    rw [show ζ.im = κ by simp [ζ], show ‖ζ‖ = κ by simp [ζ, abs_of_pos hκ0]]
    have ht := tailL1_antitone hV le_rfl hx
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (div_le_div_of_nonneg_right ht hκ0.le)
      (Real.exp_le_exp.mpr ((div_le_self (tailL1_nonneg V x) hκ).trans ht))
      (Real.exp_nonneg _) (div_nonneg (tailL1_nonneg V 0) hκ0.le)).trans_eq (by ring))
      (Real.exp_nonneg _)
  exact ⟨by rw [myJostLp, myJostLp, ← MemLp.toLp_sub]
            exact norm_toLp_le_of_exp_bound _ hC0 hκ0 hbd,
    by rw [myJostStarLp, myJostStarLp, ← MemLp.toLp_sub]
       exact norm_toLp_le_of_exp_bound _ hC0 hκ0 fun x hx ↦ by
         simp only [Pi.sub_apply]; rw [← map_sub, Complex.norm_conj]; exact hbd x hx⟩

/-! ### Negative-Axis Asymptotics for the Krein Coefficient Matrix -/

private lemma I_mul_I_mul_ofReal (κ : ℝ) : I * (I * (κ : ℂ)) = -(κ : ℂ) := by
  calc I * (I * (κ : ℂ)) = I ^ 2 * (κ : ℂ) := by ring
    _ = -(κ : ℂ) := by rw [Complex.I_sq]; ring

private lemma freeDenom_neg_axis (a b c d κ : ℝ) :
    freeDenom a b c d (I * (κ : ℂ)) =
      (b : ℂ) * (κ : ℂ) ^ 2 + ((d : ℂ) - (a : ℂ)) * (κ : ℂ) - (c : ℂ) := by
  rw [freeDenom_def, mul_assoc, I_mul_I_mul_ofReal, show (I * (κ : ℂ)) ^ 2 = -(κ : ℂ) ^ 2 by
    calc (I * (κ : ℂ)) ^ 2 = I ^ 2 * (κ : ℂ) ^ 2 := by ring
      _ = -(κ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring]; ring

private lemma norm_exp_neg_I_mul_ofReal (ϕ : ℝ) : ‖exp (-I * (ϕ : ℂ))‖ = 1 := by
  rw [show -I * (ϕ : ℂ) = I * ((-ϕ : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal]

private lemma norm_bounds_of_sub_le {x y : ℂ} {e : ℝ} (h : ‖x - y‖ ≤ e) :
    ‖y‖ - e ≤ ‖x‖ ∧ ‖x‖ ≤ ‖y‖ + e := by
  have h1 := norm_sub_norm_le y x; rw [norm_sub_rev] at h1
  exact ⟨by linarith only [h1, h], by linarith only [norm_sub_norm_le x y, h]⟩

private lemma nm2 {x y : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖x * y‖ ≤ R ^ 2 := by
  rw [norm_mul, sq]; exact mul_le_mul hx hy (norm_nonneg _) (le_trans (norm_nonneg _) hx)

private lemma nm3 {x y z : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖x * y * z‖ ≤ R ^ 3 := by
  rw [norm_mul, pow_succ]; exact mul_le_mul (nm2 hx hy) hz (norm_nonneg _) (sq_nonneg R)

private lemma nm4 {x y z w : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hw : ‖w‖ ≤ R) : ‖x * y * z * w‖ ≤ R ^ 4 := by
  rw [norm_mul, pow_succ]
  exact mul_le_mul (nm3 hx hy hz) hw (norm_nonneg _) (pow_nonneg (le_trans (norm_nonneg _) hx) 3)

private lemma norm_poly_deg1_le {c₁ c₀ : ℂ} {B κ : ℝ} (hκ : 1 ≤ κ) (hB : ‖c₁‖ + ‖c₀‖ ≤ B) :
    ‖c₁ * (κ : ℂ) + c₀‖ ≤ B * κ := by
  have hκ0 : 0 ≤ κ := by linarith only [hκ]
  calc ‖c₁ * (κ : ℂ) + c₀‖ ≤ ‖c₁ * (κ : ℂ)‖ + ‖c₀‖ := norm_add_le _ _
    _ = ‖c₁‖ * κ + ‖c₀‖ * 1 := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0, mul_one]
    _ ≤ ‖c₁‖ * κ + ‖c₀‖ * κ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hκ (norm_nonneg _))
    _ = (‖c₁‖ + ‖c₀‖) * κ := by ring
    _ ≤ B * κ := mul_le_mul_of_nonneg_right hB hκ0

private lemma norm_poly_deg2_le {c₂ c₁ c₀ : ℂ} {B κ : ℝ} (hκ : 1 ≤ κ)
    (hB : ‖c₂‖ + ‖c₁‖ + ‖c₀‖ ≤ B) : ‖c₂ * (κ : ℂ) ^ 2 + c₁ * (κ : ℂ) + c₀‖ ≤ B * κ ^ 2 := by
  have hκ0 : 0 ≤ κ := by linarith only [hκ]
  have h12 : κ ≤ κ ^ 2 := by simpa using pow_le_pow_right₀ hκ (by decide : 1 ≤ 2)
  calc ‖c₂ * (κ : ℂ) ^ 2 + c₁ * (κ : ℂ) + c₀‖
      ≤ ‖c₂ * (κ : ℂ) ^ 2‖ + ‖c₁ * (κ : ℂ)‖ + ‖c₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖c₂‖ * κ ^ 2 + ‖c₁‖ * κ + ‖c₀‖ * 1 := by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0,
          mul_one]
    _ ≤ ‖c₂‖ * κ ^ 2 + ‖c₁‖ * κ ^ 2 + ‖c₀‖ * κ ^ 2 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h12 (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left (le_trans hκ h12) (norm_nonneg _))
    _ = (‖c₂‖ + ‖c₁‖ + ‖c₀‖) * κ ^ 2 := by ring
    _ ≤ B * κ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg κ)

private noncomputable def freeM (ϕ a b c d κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ζ : ℂ := I * (κ : ℂ)
  kreinCoeffMatrix ϕ a b c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
    (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)

private lemma freeM_entries (ϕ a b c d κ : ℝ) :
    let F := freeDenom a b c d (I * (κ : ℂ))
    freeM ϕ a b c d κ 0 0 = -(((a : ℂ) - (b : ℂ) * (κ : ℂ)) / F) ∧
    freeM ϕ a b c d κ 0 1 = ((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ)) / F ∧
    freeM ϕ a b c d κ 1 0 = -(exp (-I * (ϕ : ℂ)) / F) ∧
    freeM ϕ a b c d κ 1 1 = -((-(b : ℂ) * (κ : ℂ) - (d : ℂ)) / F) := by
  intro F; set ζ : ℂ := I * (κ : ℂ)
  have hL : charFuncL a b c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
      (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0) = F := by
    rw [halfLineJost_zero_pot, halfLineJostDeriv_zero_pot, freeCharFuncL_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [freeM, kreinCoeffMatrix_zero_zero, hL]
    simp only [halfLineJost_zero_pot, halfLineJostDeriv_zero_pot, freeJost_zero, freeJostDeriv_zero,
      I_mul_I_mul_ofReal, div_one, one_pow, mul_one]; ring
  · rw [freeM, kreinCoeffMatrix_zero_one, hL]
    simp only [halfLineJost_zero_pot, freeJost_zero, mul_one]
  · rw [freeM, kreinCoeffMatrix_one_zero, hL]
    simp only [halfLineJost_zero_pot, freeJost_zero, mul_one]
  · rw [freeM, kreinCoeffMatrix_one_one, hL]
    simp only [halfLineJost_zero_pot, halfLineJostDeriv_zero_pot, freeJost_zero, freeJostDeriv_zero,
      I_mul_I_mul_ofReal, div_one, one_pow, mul_one]; ring

private structure JostBdry (w₁ w₁' w₂ w₂' δ₁ δ₂ : ℂ) (κ A : ℝ) : Prop where
  hw₁_ne : w₁ ≠ 0
  hw₂_ne : w₂ ≠ 0
  hw₁_sq_lb : 1 / 4 ≤ ‖w₁ ^ 2‖
  hw₂_sq_lb : 1 / 4 ≤ ‖w₂ ^ 2‖
  hw₁₂_lb : 1 / 4 ≤ ‖w₁ * w₂‖
  hη₁ : ‖w₁ ^ 2 - 1‖ ≤ 3 * A / κ
  hη₂ : ‖w₂ ^ 2 - 1‖ ≤ 3 * A / κ
  hη₁₂ : ‖w₁ * w₂ - 1‖ ≤ 3 * A / κ
  hr₁ : w₁' / w₁ = -(κ : ℂ) + δ₁
  hr₂ : w₂' / w₂ = -(κ : ℂ) + δ₂
  hδ₁ : ‖δ₁‖ ≤ 2 * A
  hδ₂ : ‖δ₂‖ ≤ 2 * A

private lemma jostBdry_of_ge {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂)
    {κ : ℝ} (hκ1 : 1 ≤ κ)
    (h2A : 2 * max (tailL1 V₁ 0 * Real.exp (tailL1 V₁ 0))
        (tailL1 V₂ 0 * Real.exp (tailL1 V₂ 0)) < κ) :
    let ζ : ℂ := I * (κ : ℂ)
    let w₁ := halfLineJost V₁ ζ 0; let w₁' := halfLineJostDeriv V₁ ζ 0
    let w₂ := halfLineJost V₂ ζ 0; let w₂' := halfLineJostDeriv V₂ ζ 0
    JostBdry w₁ w₁' w₂ w₂' (w₁' / w₁ + (κ : ℂ)) (w₂' / w₂ + (κ : ℂ)) κ
      (max (tailL1 V₁ 0 * Real.exp (tailL1 V₁ 0)) (tailL1 V₂ 0 * Real.exp (tailL1 V₂ 0))) := by
  intro ζ w₁ w₁' w₂ w₂'
  set A := max (tailL1 V₁ 0 * Real.exp (tailL1 V₁ 0)) (tailL1 V₂ 0 * Real.exp (tailL1 V₂ 0))
  have hA : 0 ≤ A := le_trans (by have := tailL1_nonneg V₁ 0; positivity) (le_max_left _ _)
  have hκ0 : 0 < κ := by linarith only [hκ1]
  have hζ : 0 < ζ.im := by simp [ζ, hκ0]
  have hnorm_ζ : ‖ζ‖ = κ := by simp [ζ, abs_of_pos hκ0]
  have hone : ∀ {V : ℝ → ℝ} (hV : IsL1Potential V), tailL1 V 0 * Real.exp (tailL1 V 0) ≤ A →
      ‖halfLineJost V ζ 0 - 1‖ ≤ A / κ ∧ 1 / 2 ≤ ‖halfLineJost V ζ 0‖ ∧
      ‖halfLineJost V ζ 0‖ ≤ 3 / 2 ∧ halfLineJost V ζ 0 ≠ 0 ∧
      ‖halfLineJostDeriv V ζ 0 / halfLineJost V ζ 0 + (κ : ℂ)‖ ≤ 2 * A ∧
      ‖halfLineJost V ζ 0 ^ 2 - 1‖ ≤ 3 * A / κ := fun {V} hV hVA ↦ by
    have hexp := Real.exp_le_exp.mpr (div_le_self (tailL1_nonneg V 0) hκ1)
    have hsub : ‖halfLineJost V ζ 0 - 1‖ ≤ A / κ := by
      have h := norm_halfLineJost_sub_free_le hV hζ le_rfl
      rw [freeJost_zero, hnorm_ζ, mul_zero, Real.exp_zero, mul_one] at h
      exact (h.trans (mul_le_mul_of_nonneg_left hexp (div_nonneg (tailL1_nonneg V 0) hκ0.le))).trans
        ((le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hVA hκ0.le))
    have hder : ‖halfLineJostDeriv V ζ 0 + (κ : ℂ) * halfLineJost V ζ 0‖ ≤ A := by
      have h := norm_halfLineJostDeriv_sub_free_le hV hζ le_rfl
      rw [I_mul_I_mul_ofReal, neg_mul, sub_neg_eq_add, hnorm_ζ, mul_zero, Real.exp_zero,
        mul_one] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hexp (tailL1_nonneg V 0)).trans hVA)
    have hAκ : A / κ ≤ 1 / 2 := by rw [div_le_iff₀ hκ0]; linarith only [h2A]
    have ⟨hlb', hub'⟩ := norm_bounds_of_sub_le hsub; rw [norm_one] at hlb' hub'
    have hlb : 1 / 2 ≤ ‖halfLineJost V ζ 0‖ := by linarith only [hlb', hAκ]
    have hub : ‖halfLineJost V ζ 0‖ ≤ 3 / 2 := by linarith only [hub', hAκ]
    have hne : halfLineJost V ζ 0 ≠ 0 := norm_pos_iff.mp (by linarith only [hlb])
    refine ⟨hsub, hlb, hub, hne, ?_, ?_⟩
    · rw [show halfLineJostDeriv V ζ 0 / halfLineJost V ζ 0 + (κ : ℂ) =
          (halfLineJostDeriv V ζ 0 + (κ : ℂ) * halfLineJost V ζ 0) / halfLineJost V ζ 0 by
        field_simp [hne], norm_div]
      exact (div_le_div₀ hA hder (by norm_num) hlb).trans_eq (by ring)
    · rw [show halfLineJost V ζ 0 ^ 2 - 1 = (halfLineJost V ζ 0 - 1) * (halfLineJost V ζ 0 + 1)
        by ring, norm_mul]
      have hadd : ‖halfLineJost V ζ 0 + 1‖ ≤ 3 :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith only [hub])
      exact (mul_le_mul hsub hadd (norm_nonneg _) (div_nonneg hA hκ0.le)).trans_eq (by ring)
  obtain ⟨hs1, hlb1, _, hne1, hδ1, hη1⟩ := hone hV₁ (le_max_left _ _)
  obtain ⟨hs2, hlb2, hub2, hne2, hδ2, hη2⟩ := hone hV₂ (le_max_right _ _)
  refine ⟨hne1, hne2,
    by rw [norm_pow]; exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) ^ 2).trans_le (by gcongr),
    by rw [norm_pow]; exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) ^ 2).trans_le (by gcongr),
    by rw [norm_mul]; exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) * (1 / 2)).trans_le (by gcongr),
    hη1, hη2, ?_, by ring, by ring, hδ1, hδ2⟩
  rw [show w₁ * w₂ - 1 = (w₁ - 1) * w₂ + (w₂ - 1) by ring]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul]
  exact (add_le_add (mul_le_mul hs1 (by linarith only [hub2] : ‖w₂‖ ≤ 2) (norm_nonneg _)
    (div_nonneg hA hκ0.le)) hs2).trans_eq (by ring)

private lemma diag_poly_R_bound {a b c d : ℝ} {δ₁ δ₂ : ℂ} {R κ : ℝ} (hR1 : 1 ≤ R) (hκ : 1 ≤ κ)
    (ha : ‖(a : ℂ)‖ ≤ R) (hb : ‖(b : ℂ)‖ ≤ R) (hc : ‖(c : ℂ)‖ ≤ R) (hd : ‖(d : ℂ)‖ ≤ R)
    (hδ₁ : ‖δ₁‖ ≤ R) (hδ₂ : ‖δ₂‖ ≤ R) :
    let L : ℂ := (b : ℂ) * (κ : ℂ) ^ 2 +
      (((d : ℂ) - (a : ℂ)) - (b : ℂ) * (δ₁ + δ₂)) * (κ : ℂ) +
      ((a : ℂ) * δ₁ - (d : ℂ) * δ₂ + (b : ℂ) * δ₁ * δ₂ - (c : ℂ))
    let F : ℂ := (b : ℂ) * (κ : ℂ) ^ 2 + ((d : ℂ) - (a : ℂ)) * (κ : ℂ) - (c : ℂ)
    ‖((a : ℂ) - (b : ℂ) * (κ : ℂ)) * L - ((a : ℂ) + (b : ℂ) * (-(κ : ℂ) + δ₂)) * F‖ ≤
      8 * R ^ 4 * κ ^ 2 := by
  intro L F; have hR34 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by decide)
  rw [show ((a : ℂ) - (b : ℂ) * (κ : ℂ)) * L - ((a : ℂ) + (b : ℂ) * (-(κ : ℂ) + δ₂)) * F =
      ((b : ℂ) * (b : ℂ) * δ₁) * (κ : ℂ) ^ 2 +
      (-(2 : ℂ) * ((a : ℂ) * (b : ℂ) * δ₁) - (b : ℂ) * (b : ℂ) * δ₁ * δ₂) * (κ : ℂ) +
      ((a : ℂ) * (a : ℂ) * δ₁ - (a : ℂ) * (d : ℂ) * δ₂ + (a : ℂ) * (b : ℂ) * δ₁ * δ₂ +
        (b : ℂ) * (c : ℂ) * δ₂) by simp only [L, F]; ring]
  refine norm_poly_deg2_le hκ ?_
  have h1 : ‖-(2 : ℂ) * ((a : ℂ) * (b : ℂ) * δ₁) - (b : ℂ) * (b : ℂ) * δ₁ * δ₂‖ ≤ 3 * R ^ 4 := by
    have ht := norm_sub_le (-(2 : ℂ) * ((a : ℂ) * (b : ℂ) * δ₁)) ((b : ℂ) * (b : ℂ) * δ₁ * δ₂)
    rw [norm_mul, norm_neg, Complex.norm_ofNat] at ht
    linarith only [ht, nm3 ha hb hδ₁, nm4 hb hb hδ₁ hδ₂, hR34]
  have h0 : ‖(a : ℂ) * (a : ℂ) * δ₁ - (a : ℂ) * (d : ℂ) * δ₂ + (a : ℂ) * (b : ℂ) * δ₁ * δ₂ +
      (b : ℂ) * (c : ℂ) * δ₂‖ ≤ 4 * R ^ 4 :=
    by linarith only [norm_add_le ((a : ℂ) * (a : ℂ) * δ₁ - (a : ℂ) * (d : ℂ) * δ₂ +
      (a : ℂ) * (b : ℂ) * δ₁ * δ₂) ((b : ℂ) * (c : ℂ) * δ₂),
      norm_add_le ((a : ℂ) * (a : ℂ) * δ₁ - (a : ℂ) * (d : ℂ) * δ₂) ((a : ℂ) * (b : ℂ) * δ₁ * δ₂),
      norm_sub_le ((a : ℂ) * (a : ℂ) * δ₁) ((a : ℂ) * (d : ℂ) * δ₂),
      nm3 ha ha hδ₁, nm3 ha hd hδ₂, nm4 ha hb hδ₁ hδ₂, nm3 hb hc hδ₂, hR34]
  linarith only [nm3 hb hb hδ₁, hR34, h1, h0]

private lemma charNumN_ne_of_L_F_ne {a b c d : ℝ} {w₁ w₁' w₂ w₂' ζ : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0)
    (hF : freeDenom a b c d ζ ≠ 0) :
    charNumN a b c d w₁ w₁' w₂ w₂' ≠ 0 ∧
    charNumN a b c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
      (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0) ≠ 0 := by
  have hw0 : halfLineJost 0 ζ 0 ≠ 0 := by
    rw [halfLineJost_zero_pot, freeJost_zero]; exact one_ne_zero
  exact ⟨by rw [← charFuncL_mul_eq_charNumN hw₁ hw₂]; exact mul_ne_zero (mul_ne_zero hL hw₁) hw₂,
    by rw [← charFuncL_mul_eq_charNumN hw0 hw0, halfLineJost_zero_pot, halfLineJostDeriv_zero_pot,
         freeCharFuncL_eq, freeJost_zero, mul_one, mul_one]; exact hF⟩

private lemma krein_b_ne_zero_at (ϕ : ℝ) {a b c d : ℝ} (hb : b ≠ 0) {w₁ w₁' w₂ w₂' : ℂ}
    {κ A R : ℝ} (hR1 : 1 ≤ R) (hκ1 : 1 ≤ κ)
    (haR : ‖(a : ℂ)‖ ≤ R) (hbR : ‖(b : ℂ)‖ ≤ R) (hcR : ‖(c : ℂ)‖ ≤ R) (hdR : ‖(d : ℂ)‖ ≤ R)
    (h2AR : 2 * A ≤ R) (h2CL : 16 * R ^ 3 / |b| < κ)
    (hB : JostBdry w₁ w₁' w₂ w₂' (w₁' / w₁ + (κ : ℂ)) (w₂' / w₂ + (κ : ℂ)) κ A) :
    let ζ : ℂ := I * (κ : ℂ)
    charNumN a b c d w₁ w₁' w₂ w₂' ≠ 0 ∧
    charNumN a b c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
      (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0) ≠ 0 ∧
    (∀ j l : Fin 2, ‖freeM ϕ a b c d κ j l‖ ≤ (4 * R ^ 2 / |b| + 1) / κ) ∧
    (∀ j l : Fin 2, ‖kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' j l - freeM ϕ a b c d κ j l‖ ≤
      (16 * (64 * R ^ 6) / |b| ^ 2 + 1) / κ ^ 2) := by
  intro ζ; have hR0 : 0 ≤ R := by linarith only [hR1]
  have hκ0 : 0 < κ := by linarith only [hκ1]
  have hbpos : 0 < |b| := abs_pos.mpr hb
  have hR12 : R ≤ R ^ 2 := by simpa using pow_le_pow_right₀ hR1 (by decide : 1 ≤ 2)
  have hR23 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by decide)
  have hκ12 : κ ≤ κ ^ 2 := by simpa using pow_le_pow_right₀ hκ1 (by decide : 1 ≤ 2)
  set δ₁ : ℂ := w₁' / w₁ + (κ : ℂ); set δ₂ : ℂ := w₂' / w₂ + (κ : ℂ)
  have hδ₁ : ‖δ₁‖ ≤ R := hB.hδ₁.trans h2AR; have hδ₂ : ‖δ₂‖ ≤ R := hB.hδ₂.trans h2AR
  set L := charFuncL a b c d w₁ w₁' w₂ w₂'; set F := freeDenom a b c d ζ
  have hF_eq : F = (b : ℂ) * (κ : ℂ) ^ 2 + ((d : ℂ) - (a : ℂ)) * (κ : ℂ) - (c : ℂ) :=
    freeDenom_neg_axis a b c d κ
  have hL_eq : L = (b : ℂ) * (κ : ℂ) ^ 2 + (((d : ℂ) - (a : ℂ)) - (b : ℂ) * (δ₁ + δ₂)) * (κ : ℂ) +
      ((a : ℂ) * δ₁ - (d : ℂ) * δ₂ + (b : ℂ) * δ₁ * δ₂ - (c : ℂ)) := by
    dsimp only [L]; rw [charFuncL_def, mul_div_mul_comm, hB.hr₁, hB.hr₂]; ring
  have hCL_κ : 8 * R ^ 3 * κ ≤ (|b| / 2) * κ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hbpos).mp h2CL).le hκ0.le,
      show (|b| / 2) * κ ^ 2 = κ * |b| * κ / 2 by ring,
      show 8 * R ^ 3 * κ = 16 * R ^ 3 * κ / 2 by ring]
  have hbκ2 : ‖(b : ℂ) * (κ : ℂ) ^ 2‖ = |b| * κ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hκ0]
  have hbd : ‖(b : ℂ) * (δ₁ + δ₂)‖ ≤ 2 * R ^ 2 := by
    rw [norm_mul]
    exact (mul_le_mul hbR ((norm_add_le _ _).trans (by linarith only [hδ₁, hδ₂] :
      ‖δ₁‖ + ‖δ₂‖ ≤ 2 * R)) (norm_nonneg _) hR0).trans_eq (by ring)
  have hL_quad : ‖(a : ℂ) * δ₁ - (d : ℂ) * δ₂ + (b : ℂ) * δ₁ * δ₂‖ ≤ 3 * R ^ 3 := by
    linarith only [norm_add_le ((a : ℂ) * δ₁ - (d : ℂ) * δ₂) ((b : ℂ) * δ₁ * δ₂),
      norm_sub_le ((a : ℂ) * δ₁) ((d : ℂ) * δ₂), nm2 haR hδ₁, nm2 hdR hδ₂, nm3 hbR hδ₁ hδ₂, hR23]
  have hF_lb : (|b| / 2) * κ ^ 2 ≤ ‖F‖ := by
    have hsub : ‖F - (b : ℂ) * (κ : ℂ) ^ 2‖ ≤ 8 * R ^ 3 * κ := by
      rw [show F - (b : ℂ) * (κ : ℂ) ^ 2 = ((d : ℂ) - (a : ℂ)) * (κ : ℂ) + (-(c : ℂ)) by
        rw [hF_eq]; ring]
      exact norm_poly_deg1_le hκ1 (by
        rw [norm_neg]; linarith only [norm_sub_le (d : ℂ) (a : ℂ), haR, hcR, hdR, hR0, hR12, hR23])
    have h1 := (norm_bounds_of_sub_le hsub).1; rw [hbκ2] at h1; linarith only [h1, hCL_κ]
  have hL_sub : ‖L - (b : ℂ) * (κ : ℂ) ^ 2‖ ≤ 8 * R ^ 3 * κ := by
    rw [show L - (b : ℂ) * (κ : ℂ) ^ 2 = (((d : ℂ) - (a : ℂ)) - (b : ℂ) * (δ₁ + δ₂)) * (κ : ℂ) +
      ((a : ℂ) * δ₁ - (d : ℂ) * δ₂ + (b : ℂ) * δ₁ * δ₂ - (c : ℂ)) by rw [hL_eq]; ring]
    exact norm_poly_deg1_le hκ1 (by
      linarith only [norm_sub_le ((d : ℂ) - (a : ℂ)) ((b : ℂ) * (δ₁ + δ₂)),
        norm_sub_le (d : ℂ) (a : ℂ),
        norm_sub_le ((a : ℂ) * δ₁ - (d : ℂ) * δ₂ + (b : ℂ) * δ₁ * δ₂) (c : ℂ),
        haR, hcR, hdR, hbd, hL_quad, hR12, hR23])
  have ⟨hL_lb', hL_ub'⟩ := norm_bounds_of_sub_le hL_sub; rw [hbκ2] at hL_lb' hL_ub'
  have hL_lb : (|b| / 2) * κ ^ 2 ≤ ‖L‖ := by linarith only [hL_lb', hCL_κ]
  have hL_ub : ‖L‖ ≤ 9 * R ^ 3 * κ ^ 2 := by
    have hbR3 : |b| ≤ R ^ 3 :=
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hbR : |b| ≤ R).trans (hR12.trans hR23)
    linarith only [hL_ub', mul_le_mul_of_nonneg_right hbR3 (sq_nonneg κ),
      mul_le_mul_of_nonneg_left hκ12 (by positivity : 0 ≤ 8 * R ^ 3)]
  have hF_ne : F ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hF_lb)
  have hL_ne : L ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hL_lb)
  have hdiv0 : ∀ x : ℂ, ‖x‖ ≤ 2 * R ^ 2 * κ → ‖x / F‖ ≤ (4 * R ^ 2 / |b| + 1) / κ := fun x hx ↦ by
    rw [norm_div]
    exact ((div_le_div₀ (by positivity) hx (by positivity) hF_lb).trans_eq
      (by field_simp [hbpos.ne', hκ0.ne']; ring)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hκ0.le)
  have hdiv1 : ∀ (num Q : ℂ), 1 / 4 ≤ ‖Q‖ → ‖num‖ ≤ 64 * R ^ 6 * κ ^ 2 →
      ‖num / (L * Q * F)‖ ≤ (16 * (64 * R ^ 6) / |b| ^ 2 + 1) / κ ^ 2 := fun num Q hQ hnum ↦ by
    have hden_lb : (|b| ^ 2 / 16) * κ ^ 4 ≤ ‖L * Q * F‖ := by
      rw [norm_mul, norm_mul]
      exact (le_of_eq (by ring)).trans (mul_le_mul (mul_le_mul hL_lb hQ (by norm_num)
        (norm_nonneg _)) hF_lb (by positivity) (by positivity))
    rw [norm_div]
    exact ((div_le_div₀ (by positivity) hnum (by positivity) hden_lb).trans_eq
      (by field_simp [hbpos.ne', hκ0.ne'])).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg κ))
  have h3AR : 3 * A ≤ 3 * R := by linarith only [h2AR, hR0]
  have hoff : ∀ α : ℂ, ‖α‖ ≤ 2 * R ^ 2 →
      ‖α / (L * w₁ * w₂) - α / F‖ ≤ (16 * (64 * R ^ 6) / |b| ^ 2 + 1) / κ ^ 2 := fun α hα ↦ by
    rw [show α / (L * w₁ * w₂) - α / F = (α * ((F - L) - L * (w₁ * w₂ - 1))) / (L * (w₁ * w₂) * F)
      by field_simp [hL_ne, hB.hw₁_ne, hB.hw₂_ne, hF_ne]; ring]
    refine hdiv1 _ _ hB.hw₁₂_lb ?_
    have hFL : ‖F - L‖ ≤ 5 * R ^ 3 * κ := by
      rw [show F - L = ((b : ℂ) * (δ₁ + δ₂)) * (κ : ℂ) +
        (-((a : ℂ) * δ₁ - (d : ℂ) * δ₂ + (b : ℂ) * δ₁ * δ₂)) by rw [hF_eq, hL_eq]; ring]
      exact norm_poly_deg1_le hκ1 (by rw [norm_neg]; linarith only [hbd, hL_quad, hR23])
    have hLη : ‖L * (w₁ * w₂ - 1)‖ ≤ 27 * R ^ 4 * κ := by
      rw [norm_mul]
      exact (mul_le_mul hL_ub (hB.hη₁₂.trans (div_le_div_of_nonneg_right h3AR hκ0.le))
        (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hκ0.ne']; ring)
    have hsub_le : ‖(F - L) - L * (w₁ * w₂ - 1)‖ ≤ 32 * R ^ 4 * κ := by
      have hR34 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by decide)
      linarith only [norm_sub_le (F - L) (L * (w₁ * w₂ - 1)), hFL, hLη,
        mul_le_mul_of_nonneg_right (by linarith only [hR34] : 5 * R ^ 3 ≤ 5 * R ^ 4) hκ0.le]
    rw [norm_mul]
    exact ((mul_le_mul hα hsub_le (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hκ12 (by positivity))
  have hdiag_aux : ∀ (x : ℝ) (w num₁ : ℂ), ‖(x : ℂ)‖ ≤ R → 1 / 4 ≤ ‖w ^ 2‖ →
      ‖w ^ 2 - 1‖ ≤ 3 * A / κ → ‖num₁‖ ≤ 8 * R ^ 4 * κ ^ 2 →
      ‖(num₁ + ((x : ℂ) - (b : ℂ) * (κ : ℂ)) * L * (w ^ 2 - 1)) / (L * w ^ 2 * F)‖ ≤
        (16 * (64 * R ^ 6) / |b| ^ 2 + 1) / κ ^ 2 := fun x w num₁ hx hws hη hnum₁ ↦ by
    refine hdiv1 _ _ hws ((norm_add_le _ _).trans ?_)
    have hxb : ‖(x : ℂ) - (b : ℂ) * (κ : ℂ)‖ ≤ 2 * R * κ := by
      rw [show (x : ℂ) - (b : ℂ) * (κ : ℂ) = (-(b : ℂ)) * (κ : ℂ) + (x : ℂ) by ring]
      exact norm_poly_deg1_le hκ1 (by rw [norm_neg]; linarith only [hbR, hx])
    have h2 : ‖((x : ℂ) - (b : ℂ) * (κ : ℂ)) * L * (w ^ 2 - 1)‖ ≤ 54 * R ^ 5 * κ ^ 2 := by
      rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul hxb hL_ub (norm_nonneg _) (by positivity))
        (hη.trans (div_le_div_of_nonneg_right h3AR hκ0.le)) (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp [hκ0.ne']; ring)
    have h46 : R ^ 4 ≤ R ^ 6 := pow_le_pow_right₀ hR1 (by decide)
    have h56 : R ^ 5 ≤ R ^ 6 := pow_le_pow_right₀ hR1 (by decide)
    linarith only [hnum₁, h2, mul_le_mul_of_nonneg_right (by linarith only [h46] :
      8 * R ^ 4 ≤ 8 * R ^ 6) (sq_nonneg κ), mul_le_mul_of_nonneg_right (by linarith only [h56] :
      54 * R ^ 5 ≤ 54 * R ^ 6) (sq_nonneg κ), (by positivity : 0 ≤ 2 * R ^ 6 * κ ^ 2)]
  have hdet_bd : ‖(a : ℂ) * d - b * c‖ ≤ 2 * R ^ 2 := by
    linarith only [norm_sub_le ((a : ℂ) * d) ((b : ℂ) * c), nm2 haR hdR, nm2 hbR hcR]
  have ⟨hM00, hM01, hM10, hM11⟩ := freeM_entries ϕ a b c d κ
  have ⟨hN_ne, hN0_ne⟩ := charNumN_ne_of_L_F_ne hB.hw₁_ne hB.hw₂_ne hL_ne hF_ne
  refine ⟨hN_ne, hN0_ne, ?_, ?_⟩
  · intro j l; fin_cases j <;> fin_cases l
    · rw [Fin.zero_eta, hM00, norm_neg]; refine hdiv0 _ ?_
      rw [show (a : ℂ) - (b : ℂ) * (κ : ℂ) = (-(b : ℂ)) * (κ : ℂ) + (a : ℂ) by ring]
      exact norm_poly_deg1_le hκ1 (by rw [norm_neg]; linarith only [hbR, haR, hR12])
    · rw [Fin.zero_eta, Fin.mk_one, hM01]; refine hdiv0 _ ?_
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact hdet_bd.trans (le_mul_of_one_le_right (by positivity) hκ1)
    · rw [Fin.mk_one, Fin.zero_eta, hM10, norm_neg]; refine hdiv0 _ ?_
      rw [norm_exp_neg_I_mul_ofReal]
      exact (le_trans hR1 hR12).trans ((by linarith only [hR0, hR12] : R ^ 2 ≤ 2 * R ^ 2).trans
        (le_mul_of_one_le_right (by positivity) hκ1))
    · rw [Fin.mk_one, hM11, norm_neg]; refine hdiv0 _ ?_
      rw [show -(b : ℂ) * (κ : ℂ) - (d : ℂ) = (-(b : ℂ)) * (κ : ℂ) + (-(d : ℂ)) by ring]
      exact norm_poly_deg1_le hκ1 (by rw [norm_neg, norm_neg]; linarith only [hbR, hdR, hR12])
  · intro j l; fin_cases j <;> fin_cases l
    · rw [Fin.zero_eta, kreinCoeffMatrix_zero_zero, hM00,
        show -(((a : ℂ) + (b : ℂ) * (w₂' / w₂)) / (L * w₁ ^ 2)) -
          -(((a : ℂ) - (b : ℂ) * (κ : ℂ)) / F) =
          (((a : ℂ) - (b : ℂ) * (κ : ℂ)) * L - ((a : ℂ) + (b : ℂ) * (w₂' / w₂)) * F +
            ((a : ℂ) - (b : ℂ) * (κ : ℂ)) * L * (w₁ ^ 2 - 1)) / (L * w₁ ^ 2 * F) by
          field_simp [hL_ne, hB.hw₁_ne, hF_ne]; ring]
      refine hdiag_aux a w₁ _ haR hB.hw₁_sq_lb hB.hη₁ ?_
      rw [hL_eq, hF_eq, hB.hr₂]; exact diag_poly_R_bound hR1 hκ1 haR hbR hcR hdR hδ₁ hδ₂
    · rw [Fin.zero_eta, Fin.mk_one, kreinCoeffMatrix_zero_one, hM01]
      exact hoff _ (by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hdet_bd)
    · rw [Fin.mk_one, Fin.zero_eta, kreinCoeffMatrix_one_zero, hM10, ← neg_div, ← neg_div]
      exact hoff _ (by rw [norm_neg, norm_exp_neg_I_mul_ofReal]; linarith only [hR1, hR12])
    · rw [Fin.mk_one, kreinCoeffMatrix_one_one, hM11,
        show -(((b : ℂ) * (w₁' / w₁) - (d : ℂ)) / (L * w₂ ^ 2)) -
          -((-(b : ℂ) * (κ : ℂ) - (d : ℂ)) / F) =
          (((((-d : ℝ) : ℂ) - (b : ℂ) * (κ : ℂ)) * L -
              (((-d : ℝ) : ℂ) + (b : ℂ) * (w₁' / w₁)) * F) +
            (((-d : ℝ) : ℂ) - (b : ℂ) * (κ : ℂ)) * L * (w₂ ^ 2 - 1)) / (L * w₂ ^ 2 * F) by
          push_cast; field_simp [hL_ne, hB.hw₂_ne, hF_ne]; ring]
      refine hdiag_aux (-d) w₂ _ (by simpa using hdR) hB.hw₂_sq_lb hB.hη₂ ?_
      simpa only [show (((-d : ℝ) : ℂ) - (b : ℂ) * (κ : ℂ)) * L -
          (((-d : ℝ) : ℂ) + (b : ℂ) * (w₁' / w₁)) * F =
          (((-d : ℝ) : ℂ) - (b : ℂ) * (κ : ℂ)) * ((b : ℂ) * (κ : ℂ) ^ 2 +
            ((((-a : ℝ) : ℂ) - ((-d : ℝ) : ℂ)) - (b : ℂ) * (δ₂ + δ₁)) * (κ : ℂ) +
            (((-d : ℝ) : ℂ) * δ₂ - ((-a : ℝ) : ℂ) * δ₁ + (b : ℂ) * δ₂ * δ₁ - (c : ℂ))) -
          (((-d : ℝ) : ℂ) + (b : ℂ) * (-(κ : ℂ) + δ₁)) *
            ((b : ℂ) * (κ : ℂ) ^ 2 + (((-a : ℝ) : ℂ) - ((-d : ℝ) : ℂ)) * (κ : ℂ) - (c : ℂ)) by
        rw [hL_eq, hF_eq, hB.hr₁]; push_cast; ring] using
        diag_poly_R_bound (a := -d) (b := b) (c := c) (d := -a) (δ₁ := δ₂) (δ₂ := δ₁)
          hR1 hκ1 (by simpa using hdR) hbR hcR (by simpa using haR) hδ₂ hδ₁

private lemma krein_b_eq_zero_at (ϕ : ℝ) {a c d : ℝ} (had : a * d = -1) {w₁ w₁' w₂ w₂' : ℂ}
    {κ A R : ℝ} (hR1 : 1 ≤ R) (hκ1 : 1 ≤ κ)
    (haR : ‖(a : ℂ)‖ ≤ R) (hcR : ‖(c : ℂ)‖ ≤ R) (hdR : ‖(d : ℂ)‖ ≤ R)
    (h2AR : 2 * A ≤ R) (h2CL : 6 * R ^ 2 / |d - a| < κ)
    (hB : JostBdry w₁ w₁' w₂ w₂' (w₁' / w₁ + (κ : ℂ)) (w₂' / w₂ + (κ : ℂ)) κ A) :
    let ζ : ℂ := I * (κ : ℂ)
    charNumN a 0 c d w₁ w₁' w₂ w₂' ≠ 0 ∧
    charNumN a 0 c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
      (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0) ≠ 0 ∧
    (∀ j l : Fin 2, ‖freeM ϕ a 0 c d κ j l‖ ≤ (2 * R / |d - a| + 1) / κ) ∧
    (∀ j l : Fin 2, ‖kreinCoeffMatrix ϕ a 0 c d w₁ w₁' w₂ w₂' j l - freeM ϕ a 0 c d κ j l‖ ≤
      (16 * (17 * R ^ 4) / |d - a| ^ 2 + 1) / κ ^ 2) := by
  intro ζ
  have hdapos : 0 < |d - a| := abs_pos.mpr fun h0 ↦ by
    have hda : d = a := sub_eq_zero.mp h0; rw [hda] at had; nlinarith only [had, sq_nonneg a]
  have hR0 : 0 ≤ R := by linarith only [hR1]
  have hκ0 : 0 < κ := by linarith only [hκ1]
  have hR12 : R ≤ R ^ 2 := by simpa using pow_le_pow_right₀ hR1 (by decide : 1 ≤ 2)
  have hR23 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by decide)
  set δ₁ : ℂ := w₁' / w₁ + (κ : ℂ); set δ₂ : ℂ := w₂' / w₂ + (κ : ℂ)
  have hδ₁ : ‖δ₁‖ ≤ R := hB.hδ₁.trans h2AR; have hδ₂ : ‖δ₂‖ ≤ R := hB.hδ₂.trans h2AR
  set L := charFuncL a 0 c d w₁ w₁' w₂ w₂'; set F := freeDenom a 0 c d ζ
  have hF_eq : F = ((d : ℂ) - (a : ℂ)) * (κ : ℂ) - (c : ℂ) := by
    simpa using freeDenom_neg_axis a 0 c d κ
  have hL_eq : L = ((d : ℂ) - (a : ℂ)) * (κ : ℂ) + ((a : ℂ) * δ₁ - (d : ℂ) * δ₂ - (c : ℂ)) := by
    dsimp only [L]; rw [charFuncL_def, hB.hr₁, hB.hr₂]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]; ring
  have hCL_le : 3 * R ^ 2 ≤ (|d - a| / 2) * κ := by
    linarith only [(div_lt_iff₀ hdapos).mp h2CL, show (|d - a| / 2) * κ = κ * |d - a| / 2 by ring]
  have hdaκ : ‖((d : ℂ) - (a : ℂ)) * (κ : ℂ)‖ = |d - a| * κ := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hκ0]
  have haδ : ‖(a : ℂ) * δ₁ - (d : ℂ) * δ₂‖ ≤ 2 * R ^ 2 := by
    linarith only [norm_sub_le ((a : ℂ) * δ₁) ((d : ℂ) * δ₂), nm2 haR hδ₁, nm2 hdR hδ₂]
  have hF_lb : (|d - a| / 2) * κ ≤ ‖F‖ := by
    have hFc : ‖F - ((d : ℂ) - (a : ℂ)) * (κ : ℂ)‖ ≤ R := by
      rw [show F - ((d : ℂ) - (a : ℂ)) * (κ : ℂ) = -(c : ℂ) by rw [hF_eq]; ring, norm_neg]
      exact hcR
    have h1 := (norm_bounds_of_sub_le hFc).1; rw [hdaκ] at h1; linarith only [h1, hR12, hR0, hCL_le]
  have hFL : ‖F - L‖ ≤ 2 * R ^ 2 := by
    rw [show F - L = -((a : ℂ) * δ₁ - (d : ℂ) * δ₂) by rw [hF_eq, hL_eq]; ring, norm_neg]
    exact haδ
  have hL_sub : ‖L - ((d : ℂ) - (a : ℂ)) * (κ : ℂ)‖ ≤ 3 * R ^ 2 := by
    rw [show L - ((d : ℂ) - (a : ℂ)) * (κ : ℂ) = ((a : ℂ) * δ₁ - (d : ℂ) * δ₂) - (c : ℂ) by
      rw [hL_eq]; ring]
    linarith only [norm_sub_le ((a : ℂ) * δ₁ - (d : ℂ) * δ₂) (c : ℂ), haδ, hcR, hR12]
  have ⟨hL_lb', hL_ub'⟩ := norm_bounds_of_sub_le hL_sub; rw [hdaκ] at hL_lb' hL_ub'
  have hL_lb : (|d - a| / 2) * κ ≤ ‖L‖ := by linarith only [hL_lb', hCL_le]
  have hL_ub : ‖L‖ ≤ 5 * R ^ 2 * κ := by
    have hdaR : |d - a| ≤ 2 * R := by
      have := norm_sub_le (d : ℂ) (a : ℂ)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
      linarith only [this, hdR, haR]
    linarith only [hL_ub',
      mul_le_mul_of_nonneg_right (hdaR.trans (by linarith only [hR12] : 2 * R ≤ 2 * R ^ 2)) hκ0.le,
      le_mul_of_one_le_right (by positivity : 0 ≤ 3 * R ^ 2) hκ1]
  have hF_ne : F ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hF_lb)
  have hL_ne : L ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hL_lb)
  have hdiv0 : ∀ x : ℂ, ‖x‖ ≤ R → ‖x / F‖ ≤ (2 * R / |d - a| + 1) / κ := fun x hx ↦ by
    rw [norm_div]
    exact ((div_le_div₀ hR0 hx (by positivity) hF_lb).trans_eq
      (by field_simp [hdapos.ne', hκ0.ne'])).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hκ0.le)
  have hdiff_gen : ∀ (α Q : ℂ), ‖α‖ ≤ R → 1 / 4 ≤ ‖Q‖ → ‖Q - 1‖ ≤ 3 * A / κ →
      ‖α / (L * Q) - α / F‖ ≤ (16 * (17 * R ^ 4) / |d - a| ^ 2 + 1) / κ ^ 2 :=
    fun α Q hα hQ hQsub ↦ by
      have hQ_ne : Q ≠ 0 := norm_pos_iff.mp (by linarith only [hQ])
      rw [show α / (L * Q) - α / F = (α * ((F - L) - L * (Q - 1))) / (L * Q * F) by
        have hLQ := mul_ne_zero hL_ne hQ_ne; field_simp [hLQ, hF_ne]; ring, norm_div, norm_mul]
      have hLη : ‖L * (Q - 1)‖ ≤ 15 * R ^ 3 := by
        rw [norm_mul]
        exact (mul_le_mul hL_ub (hQsub.trans (div_le_div_of_nonneg_right
          (by linarith only [h2AR, hR0] : 3 * A ≤ 3 * R) hκ0.le)) (norm_nonneg _)
          (by positivity)).trans_eq (by field_simp [hκ0.ne']; ring)
      have hnum : ‖α‖ * ‖(F - L) - L * (Q - 1)‖ ≤ 17 * R ^ 4 :=
        (mul_le_mul hα (by linarith only [norm_sub_le (F - L) (L * (Q - 1)), hFL, hLη, hR23] :
          ‖(F - L) - L * (Q - 1)‖ ≤ 17 * R ^ 3)
          (norm_nonneg _) hR0).trans_eq (by ring)
      have hden : (|d - a| ^ 2 / 16) * κ ^ 2 ≤ ‖L * Q * F‖ := by
        rw [norm_mul, norm_mul]
        exact (le_of_eq (by ring)).trans (mul_le_mul (mul_le_mul hL_lb hQ (by norm_num)
          (norm_nonneg _)) hF_lb (by positivity) (by positivity))
      exact ((div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
        (by field_simp [hdapos.ne', hκ0.ne'])).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg κ))
  have hα01 : ‖((a : ℂ) * d - (0 : ℝ) * c) * exp (I * (ϕ : ℂ))‖ ≤ R := by
    rw [Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
      show (a : ℂ) * d = ((a * d : ℝ) : ℂ) by push_cast; ring, had, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_one]; exact hR1
  have ⟨hM00, hM01, hM10, hM11⟩ := freeM_entries ϕ a 0 c d κ
  have ⟨hN_ne, hN0_ne⟩ := charNumN_ne_of_L_F_ne hB.hw₁_ne hB.hw₂_ne hL_ne hF_ne
  refine ⟨hN_ne, hN0_ne, ?_, ?_⟩
  · intro j l; fin_cases j <;> fin_cases l
    · rw [Fin.zero_eta, hM00, Complex.ofReal_zero, zero_mul, sub_zero, norm_neg]
      exact hdiv0 _ haR
    · rw [Fin.zero_eta, Fin.mk_one, hM01]; exact hdiv0 _ hα01
    · rw [Fin.mk_one, Fin.zero_eta, hM10, norm_neg]
      exact hdiv0 _ (by rw [norm_exp_neg_I_mul_ofReal]; exact hR1)
    · rw [Fin.mk_one, hM11, Complex.ofReal_zero, neg_zero, zero_mul, zero_sub, neg_div, neg_neg]
      exact hdiv0 _ hdR
  · intro j l; fin_cases j <;> fin_cases l
    · simp only [Fin.zero_eta, kreinCoeffMatrix_zero_zero, hM00, Complex.ofReal_zero, zero_mul,
        add_zero, sub_zero, ← neg_div]
      exact hdiff_gen (-(a : ℂ)) (w₁ ^ 2) (by rw [norm_neg]; exact haR) hB.hw₁_sq_lb hB.hη₁
    · rw [Fin.zero_eta, Fin.mk_one, kreinCoeffMatrix_zero_one, hM01, mul_assoc L w₁ w₂]
      exact hdiff_gen _ (w₁ * w₂) hα01 hB.hw₁₂_lb hB.hη₁₂
    · rw [Fin.mk_one, Fin.zero_eta, kreinCoeffMatrix_one_zero, hM10, mul_assoc L w₁ w₂,
        ← neg_div, ← neg_div]
      exact hdiff_gen (-exp (-I * (ϕ : ℂ))) (w₁ * w₂)
        (by rw [norm_neg, norm_exp_neg_I_mul_ofReal]; exact hR1) hB.hw₁₂_lb hB.hη₁₂
    · simp only [Fin.mk_one, kreinCoeffMatrix_one_one, hM11, Complex.ofReal_zero, neg_zero,
        zero_mul, zero_sub, neg_div, neg_neg]
      exact hdiff_gen (d : ℂ) (w₂ ^ 2) hdR hB.hw₂_sq_lb hB.hη₂

private lemma kreinCoeffMatrix_neg_axis_bounds (ϕ : ℝ) {a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) :
    ∃ K ≥ 1, ∃ C₀ > 0, ∃ C₁ > 0, ∀ κ : ℝ, K ≤ κ →
      let ζ : ℂ := I * (κ : ℂ)
      let w₁ := halfLineJost V₁ ζ 0; let w₁' := halfLineJostDeriv V₁ ζ 0
      let w₂ := halfLineJost V₂ ζ 0; let w₂' := halfLineJostDeriv V₂ ζ 0
      w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ charNumN a b c d w₁ w₁' w₂ w₂' ≠ 0 ∧
      charNumN a b c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
        (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0) ≠ 0 ∧
      (∀ j l : Fin 2, ‖freeM ϕ a b c d κ j l‖ ≤ C₀ / κ) ∧
      (∀ j l : Fin 2, ‖kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' j l - freeM ϕ a b c d κ j l‖ ≤
        C₁ / κ ^ 2) := by
  set A := max (tailL1 V₁ 0 * Real.exp (tailL1 V₁ 0)) (tailL1 V₂ 0 * Real.exp (tailL1 V₂ 0))
  set R : ℝ := max (max (max 1 |a|) (max |b| |c|)) (max |d| (2 * A))
  have hR1 : 1 ≤ R := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have haR : ‖(a : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hbR : ‖(b : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hcR : ‖(c : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hdR : ‖(d : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_of_le_right (le_max_left _ _)
  have h2AR : 2 * A ≤ R := le_max_of_le_right (le_max_right _ _)
  by_cases hb : b = 0
  · subst hb
    refine ⟨max (R + 1) (6 * R ^ 2 / |d - a| + 1),
      le_trans (by linarith only [hR1]) (le_max_left _ _), 2 * R / |d - a| + 1, by positivity,
      16 * (17 * R ^ 4) / |d - a| ^ 2 + 1, by positivity, fun κ hκ ↦ ?_⟩
    have hκ1 : 1 ≤ κ := le_trans (le_trans (by linarith only [hR1]) (le_max_left _ _)) hκ
    have hB := jostBdry_of_ge hV₁ hV₂ hκ1
      (lt_of_le_of_lt h2AR (lt_of_lt_of_le (lt_add_one R) (le_trans (le_max_left _ _) hκ)))
    exact ⟨hB.hw₁_ne, hB.hw₂_ne, krein_b_eq_zero_at ϕ (by linarith only [hdet]) hR1 hκ1
      haR hcR hdR h2AR (lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hκ)) hB⟩
  · refine ⟨max (R + 1) (16 * R ^ 3 / |b| + 1),
      le_trans (by linarith only [hR1]) (le_max_left _ _), 4 * R ^ 2 / |b| + 1, by positivity,
      16 * (64 * R ^ 6) / |b| ^ 2 + 1, by positivity, fun κ hκ ↦ ?_⟩
    have hκ1 : 1 ≤ κ := le_trans (le_trans (by linarith only [hR1]) (le_max_left _ _)) hκ
    have hB := jostBdry_of_ge hV₁ hV₂ hκ1
      (lt_of_le_of_lt h2AR (lt_of_lt_of_le (lt_add_one R) (le_trans (le_max_left _ _) hκ)))
    exact ⟨hB.hw₁_ne, hB.hw₂_ne, krein_b_ne_zero_at ϕ hb hR1 hκ1
      haR hbR hcR hdR h2AR (lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hκ)) hB⟩

/-! ### Nuclear-Norm Helpers and Main Theorems -/

private lemma nuclearENorm_add_toReal {X Y : TwoEdgeL2 →L[ℂ] TwoEdgeL2}
    (hX : X.nuclearENorm < ⊤) (hY : Y.nuclearENorm < ⊤) :
    (X + Y).nuclearENorm < ⊤ ∧
    (X + Y).nuclearENorm.toReal ≤ X.nuclearENorm.toReal + Y.nuclearENorm.toReal := by
  refine ⟨(ContinuousLinearMap.nuclearENorm_add_le X Y).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hX, hY⟩), ?_⟩
  rw [← ENNReal.toReal_add hX.ne hY.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX.ne, hY.ne⟩)
    (ContinuousLinearMap.nuclearENorm_add_le X Y)

private lemma sub_add4 {G : Type*} [AddCommGroup G] (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : G) :
    (a₁ + a₂ + a₃ + a₄) - (b₁ + b₂ + b₃ + b₄) =
      ((a₁ - b₁) + (a₂ - b₂)) + ((a₃ - b₃) + (a₄ - b₄)) := by abel

private lemma nuclearENorm_smul_rankOne_sub_le (c c₀ : ℂ) (v v₀ u u₀ : TwoEdgeL2) :
    (c • rankOne ℂ v u - c₀ • rankOne ℂ v₀ u₀).nuclearENorm < ⊤ ∧
    ((c • rankOne ℂ v u - c₀ • rankOne ℂ v₀ u₀).nuclearENorm).toReal ≤
      ‖c - c₀‖ * ‖v‖ * ‖u‖ + ‖c₀‖ * ‖v - v₀‖ * ‖u‖ + ‖c₀‖ * ‖v₀‖ * ‖u - u₀‖ := by
  set T₁ := (c - c₀) • rankOne ℂ v u; set T₂ := c₀ • rankOne ℂ (v - v₀) u
  set T₃ := c₀ • rankOne ℂ v₀ (u - u₀)
  have hsplit : c • rankOne ℂ v u - c₀ • rankOne ℂ v₀ u₀ = T₁ + T₂ + T₃ := by
    ext x; simp only [T₁, T₂, T₃, sub_apply, add_apply, smul_apply, rankOne_apply, inner_sub_left,
      smul_sub, sub_smul]; abel
  have hterm : ∀ (s : ℂ) (a b : TwoEdgeL2), (s • rankOne ℂ a b).nuclearENorm < ⊤ ∧
      ((s • rankOne ℂ a b).nuclearENorm).toReal = ‖s‖ * ‖a‖ * ‖b‖ := fun s a b ↦ by
    have heq : (s • rankOne ℂ a b).nuclearENorm = ‖s‖ₑ * (‖a‖ₑ * ‖b‖ₑ) := by
      rw [ContinuousLinearMap.nuclearENorm_smul, nuclearENorm_rankOne_eq]
    refine ⟨by rw [heq]; exact ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top eNorm_lt_top
      eNorm_lt_top), ?_⟩
    rw [heq, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (norm_nonneg _), mul_assoc]
  have h1 := hterm (c - c₀) v u; have h2 := hterm c₀ (v - v₀) u; have h3 := hterm c₀ v₀ (u - u₀)
  have h12 := nuclearENorm_add_toReal h1.1 h2.1; have h123 := nuclearENorm_add_toReal h12.1 h3.1
  rw [hsplit]; exact ⟨h123.1, by linarith only [h123.2, h12.2, h1.2, h2.2, h3.2]⟩

/-- For sufficiently large `t > 0`, `-t` lies in the resolvent sets of both `H_V^{\mathcal{A}}`
and `H_0^{\mathcal{A}}`, and their resolvent difference splits into the decoupled Dirichlet
difference plus the rank-two Krein correction difference. -/
theorem resolventA_sub_freeResolventA_eq_neg_axis (ϕ : ℝ) {a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) :
    ∀ᶠ t in atTop,
      let ζ : ℂ := I * (Real.sqrt t : ℂ)
      (-(t : ℂ)) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ∧
      (-(t : ℂ)) ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet ∧
      resolventA ϕ a b c d V₁ V₂ (-(t : ℂ)) - freeResolventA ϕ a b c d (-(t : ℂ)) =
        (decoupledDirichletResOp V₁ V₂ ζ - decoupledDirichletResOp 0 0 ζ) +
        (kreinRankTwoOp ϕ a b c d V₁ V₂ ζ - kreinRankTwoOp ϕ a b c d 0 0 ζ) := by
  obtain ⟨K, hK1, _, _, _, _, hK⟩ := kreinCoeffMatrix_neg_axis_bounds ϕ hdet hV₁ hV₂
  filter_upwards [eventually_ge_atTop (K ^ 2)] with t ht
  intro ζ; have hK0 : 0 ≤ K := by linarith only [hK1]
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hκ : K ≤ Real.sqrt t := by rw [← Real.sqrt_sq hK0]; exact Real.sqrt_le_sqrt ht
  have hζ : 0 < ζ.im := by simp [ζ, ht_pos]
  have hζ2 : ζ ^ 2 = -(t : ℂ) := by
    simp only [ζ, mul_pow, Complex.I_sq]; rw [← Complex.ofReal_pow, Real.sq_sqrt ht_pos.le]; ring
  obtain ⟨hw₁, hw₂, hN, hN0, _, _⟩ := hK (Real.sqrt t) hκ
  have hV := isResolventAt_schrodingerOpA_of_krein (ϕ := ϕ) hV₁ hV₂ hdet hζ hw₁ hw₂ hN
  have hw0 : halfLineJost 0 ζ 0 ≠ 0 := by
    rw [halfLineJost_zero_pot, freeJost_zero]; exact one_ne_zero
  have h0 := isResolventAt_schrodingerOpA_of_krein (ϕ := ϕ) isL1Potential_zero isL1Potential_zero
    hdet hζ hw0 hw0 hN0
  rw [hζ2] at hV h0
  exact ⟨hV.2.1, by rw [freeSchrodingerOpA_def]; exact h0.2.1,
    by rw [freeResolventA_def, hV.2.2, h0.2.2, kreinResOp_def, kreinResOp_def]; abel⟩

/-- Trace-norm decay `O(t^{-3/2})` on the negative real axis for the rank-two Krein difference
`(R_V^{\mathcal{A}}(-t) - R_V^D(-t)) - (R_0^{\mathcal{A}}(-t) - R_0^D(-t))`. -/
theorem kreinRankTwoOp_sub_free_nuclearENorm_neg_axis (ϕ : ℝ) {a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) :
    ∃ C > 0, ∀ᶠ t in atTop,
      let ζ : ℂ := I * (Real.sqrt t : ℂ)
      (kreinRankTwoOp ϕ a b c d V₁ V₂ ζ - kreinRankTwoOp ϕ a b c d 0 0 ζ).nuclearENorm < ⊤ ∧
      ((kreinRankTwoOp ϕ a b c d V₁ V₂ ζ - kreinRankTwoOp ϕ a b c d 0 0 ζ).nuclearENorm).toReal ≤
        C * t ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, hK1, C₀, hC₀, C₁, hC₁, hK⟩ := kreinCoeffMatrix_neg_axis_bounds ϕ hdet hV₁ hV₂
  set E := max (Real.exp (tailL1 V₁ 0)) (Real.exp (tailL1 V₂ 0))
  have hE1 : 1 ≤ E := le_trans (Real.one_le_exp (tailL1_nonneg V₁ 0)) (le_max_left _ _)
  set A := max (tailL1 V₁ 0 * Real.exp (tailL1 V₁ 0)) (tailL1 V₂ 0 * Real.exp (tailL1 V₂ 0))
  have hA0 : 0 ≤ A := le_trans (by have := tailL1_nonneg V₁ 0; positivity) (le_max_left _ _)
  set C : ℝ := 2 * (C₁ * E ^ 2 + 2 * C₀ * A * E)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (K ^ 2)] with t ht
  intro ζ; set κ := Real.sqrt t; have hK0 : 0 ≤ K := by linarith only [hK1]
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hκ : K ≤ κ := by rw [← Real.sqrt_sq hK0]; exact Real.sqrt_le_sqrt ht
  have hκ1 : 1 ≤ κ := le_trans hK1 hκ; have hκ0 : 0 < κ := by linarith only [hκ1]
  have hζ : 0 < ζ.im := by simp [ζ, ht_pos]
  obtain ⟨hw₁, hw₂, hN, hN0, hM0_bd, hM_diff⟩ := hK κ hκ
  have hw0 : halfLineJost 0 ζ 0 ≠ 0 := by
    rw [halfLineJost_zero_pot, freeJost_zero]; exact one_ne_zero
  rw [kreinRankTwoOp_eq_explicit ϕ hV₁ hV₂ hdet hζ hw₁ hw₂ hN,
    kreinRankTwoOp_eq_explicit ϕ isL1Potential_zero isL1Potential_zero hdet hζ hw0 hw0 hN0]
  set M := kreinCoeffMatrix ϕ a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
    (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)
  have hlp : ∀ {V : ℝ → ℝ} (hV : IsL1Potential V), Real.exp (tailL1 V 0) ≤ E →
      tailL1 V 0 * Real.exp (tailL1 V 0) ≤ A →
      ‖myJostLp hV hζ‖ ≤ E / Real.sqrt (2 * κ) ∧ ‖myJostStarLp hV hζ‖ ≤ E / Real.sqrt (2 * κ) ∧
      ‖myJostLp hV hζ - myJostLp isL1Potential_zero hζ‖ ≤ (A / κ) / Real.sqrt (2 * κ) ∧
      ‖myJostStarLp hV hζ - myJostStarLp isL1Potential_zero hζ‖ ≤ (A / κ) / Real.sqrt (2 * κ) :=
    fun hV hVE hVA ↦ ⟨(norm_myJostLp_neg_axis_le hV hκ1).1.trans
        (div_le_div_of_nonneg_right hVE (by positivity)),
      (norm_myJostLp_neg_axis_le hV hκ1).2.trans (div_le_div_of_nonneg_right hVE (by positivity)),
      (norm_myJostLp_sub_free_neg_axis_le hV hκ1).1.trans (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hVA hκ0.le) (by positivity)),
      (norm_myJostLp_sub_free_neg_axis_le hV hκ1).2.trans (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hVA hκ0.le) (by positivity))⟩
  have hlp1 := hlp hV₁ (le_max_left _ _) (le_max_left _ _)
  have hlp2 := hlp hV₂ (le_max_right _ _) (le_max_right _ _)
  have hlp0 : ‖myJostLp isL1Potential_zero hζ‖ ≤ E / Real.sqrt (2 * κ) :=
    (norm_myJostLp_neg_axis_le isL1Potential_zero hκ1).1.trans
      (by rw [show Real.exp (tailL1 (0 : ℝ → ℝ) 0) = 1 by simp [tailL1_def]]
          exact div_le_div_of_nonneg_right hE1 (by positivity))
  have hsq : Real.sqrt (2 * κ) * Real.sqrt (2 * κ) = 2 * κ := Real.mul_self_sqrt (by positivity)
  have hterm : ∀ (j l : Fin 2) (v v0 u u0 : TwoEdgeL2),
      ‖v‖ ≤ E / Real.sqrt (2 * κ) → ‖v0‖ ≤ E / Real.sqrt (2 * κ) → ‖u‖ ≤ E / Real.sqrt (2 * κ) →
      ‖v - v0‖ ≤ (A / κ) / Real.sqrt (2 * κ) → ‖u - u0‖ ≤ (A / κ) / Real.sqrt (2 * κ) →
      (M j l • rankOne ℂ v u - freeM ϕ a b c d κ j l • rankOne ℂ v0 u0).nuclearENorm < ⊤ ∧
      ((M j l • rankOne ℂ v u - freeM ϕ a b c d κ j l • rankOne ℂ v0 u0).nuclearENorm).toReal ≤
        (C₁ * E ^ 2 + 2 * C₀ * A * E) / (2 * κ ^ 3) := fun j l v v0 u u0 hv hv0 hu hdv hdu ↦ by
    obtain ⟨hlt, hle⟩ := nuclearENorm_smul_rankOne_sub_le (M j l) (freeM ϕ a b c d κ j l) v v0 u u0
    refine ⟨hlt, hle.trans ?_⟩
    have hm3 : ∀ {x y z X Y Z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ X → 0 ≤ Y →
        x ≤ X → y ≤ Y / Real.sqrt (2 * κ) → z ≤ Z / Real.sqrt (2 * κ) →
        x * y * z ≤ X * Y * Z / (2 * κ) := fun {_ _ _ X Y Z} hx hy hz hX hY h1 h2 h3 ↦
      (mul_le_mul (mul_le_mul h1 h2 hy hX) h3 hz (by positivity)).trans_eq (by
        rw [show X * (Y / Real.sqrt (2 * κ)) * (Z / Real.sqrt (2 * κ)) =
          X * Y * Z / (Real.sqrt (2 * κ) * Real.sqrt (2 * κ)) by ring, hsq])
    have ht1 : ‖M j l - freeM ϕ a b c d κ j l‖ * ‖v‖ * ‖u‖ ≤ C₁ * E ^ 2 / (2 * κ ^ 3) :=
      (hm3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by positivity) (by positivity)
        (hM_diff j l) hv hu).trans_eq (by ring)
    have ht2 : ‖freeM ϕ a b c d κ j l‖ * ‖v - v0‖ * ‖u‖ ≤ C₀ * A * E / (2 * κ ^ 3) :=
      (hm3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by positivity) (by positivity)
        (hM0_bd j l) hdv hu).trans_eq (by ring)
    have ht3 : ‖freeM ϕ a b c d κ j l‖ * ‖v0‖ * ‖u - u0‖ ≤ C₀ * A * E / (2 * κ ^ 3) :=
      (hm3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by positivity) (by positivity)
        (hM0_bd j l) hv0 hdu).trans_eq (by ring)
    exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)
  have h00 := hterm 0 0 _ _ _ _ (by rw [norm_emb1]; exact hlp1.1) (by rw [norm_emb1]; exact hlp0)
    (by rw [norm_emb1]; exact hlp1.2.1) (by rw [← emb1_sub, norm_emb1]; exact hlp1.2.2.1)
    (by rw [← emb1_sub, norm_emb1]; exact hlp1.2.2.2)
  have h01 := hterm 0 1 _ _ _ _ (by rw [norm_emb1]; exact hlp1.1) (by rw [norm_emb1]; exact hlp0)
    (by rw [norm_emb2]; exact hlp2.2.1) (by rw [← emb1_sub, norm_emb1]; exact hlp1.2.2.1)
    (by rw [← emb2_sub, norm_emb2]; exact hlp2.2.2.2)
  have h10 := hterm 1 0 _ _ _ _ (by rw [norm_emb2]; exact hlp2.1) (by rw [norm_emb2]; exact hlp0)
    (by rw [norm_emb1]; exact hlp1.2.1) (by rw [← emb2_sub, norm_emb2]; exact hlp2.2.2.1)
    (by rw [← emb1_sub, norm_emb1]; exact hlp1.2.2.2)
  have h11 := hterm 1 1 _ _ _ _ (by rw [norm_emb2]; exact hlp2.1) (by rw [norm_emb2]; exact hlp0)
    (by rw [norm_emb2]; exact hlp2.2.1) (by rw [← emb2_sub, norm_emb2]; exact hlp2.2.2.1)
    (by rw [← emb2_sub, norm_emb2]; exact hlp2.2.2.2)
  have hA1 := nuclearENorm_add_toReal h00.1 h01.1; have hA2 := nuclearENorm_add_toReal h10.1 h11.1
  have hA3 := nuclearENorm_add_toReal hA1.1 hA2.1
  rw [explicitRankTwoOp, explicitRankTwoOp, sub_add4]; refine ⟨hA3.1, ?_⟩
  have hrpow : (κ ^ 3)⁻¹ = t ^ (-(3 / 2 : ℝ)) := by
    simp only [κ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_neg ht_pos.le]; norm_num
  calc _ ≤ _ := hA3.2
    _ ≤ _ := add_le_add hA1.2 hA2.2
    _ ≤ 4 * ((C₁ * E ^ 2 + 2 * C₀ * A * E) / (2 * κ ^ 3)) := by
        linarith only [h00.2, h01.2, h10.2, h11.2]
    _ = C * (κ ^ 3)⁻¹ := by simp only [C]; ring
    _ = C * t ^ (-(3 / 2 : ℝ)) := by rw [hrpow]

end Papers.arxiv_2301_11388
