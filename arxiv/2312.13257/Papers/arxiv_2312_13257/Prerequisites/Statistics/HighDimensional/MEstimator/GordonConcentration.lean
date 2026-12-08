module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.ProductWeakLaw
public import PaperLib.Probability.GaussianComparison.MatrixSmallBall
public import PaperLib.Statistics.HighDimensional.MEstimator.MoreauGordonBridge
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Concentration for Gordon and Moreau--Gordon Empirical Processes

This module establishes product-measure weak laws, Fubini-lifted CGMT and Gordon comparison
inequalities, and high-probability upper and lower concentration bounds for the Moreau--Gordon
primal process on convex and annular domains, using standard Lean axioms:

1. **Product-measure WLLN and Gaussian sign invariance**:
   `ProbabilityTheory.measurePreserving_pi_prod`,
   `ProbabilityTheory.measureReal_pi_prod_abs_avg_sub_integral_gt_tendsto`, and
   `ProbabilityTheory.measurePreserving_pi_neg_gaussianReal`.
2. **Fubini-lifted CGMT and Gordon comparison**:
   `ProbabilityTheory.cgmt_moreauGordonPsi_gt_le` and
   `ProbabilityTheory.gordon_moreauGordonPsi_lt_le`.
3. **High-probability upper and off-solution lower concentration**:
   `ProbabilityTheory.moreauGordon_point_upper_tendsto`,
   `ProbabilityTheory.exists_norm_le_shiftedEmpiricalLoss_le_of_gordonPrimalVal_le`,
   `ProbabilityTheory.moreauGordon_compact_union_lower_tendsto`, and
   `ProbabilityTheory.shiftedEmpiricalLoss_compact_union_lower_tendsto`.

## Formalization notes

None.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter Topology

section ProductMeasureWLLN

private lemma measurePreserving_prod_interleave {A₁ A₂ B₁ B₂ : Type*} [MeasurableSpace A₁]
    [MeasurableSpace A₂] [MeasurableSpace B₁] [MeasurableSpace B₂]
    (μ₁ : Measure A₁) (μ₂ : Measure A₂) (ν₁ : Measure B₁) (ν₂ : Measure B₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    MeasurePreserving (fun p : (A₁ × A₂) × (B₁ × B₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) := by
  have hmp := (measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)).symm.comp <|
    ((MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₁ μ₂ ν₂)).comp <|
      ((MeasurePreserving.id μ₁).prod ((Measure.measurePreserving_swap (μ := μ₂)
        (ν := ν₁)).prod (MeasurePreserving.id ν₂))).comp
        (((MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc μ₂ ν₁ ν₂).symm).comp
          (measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂)))
  exact (show (⇑(MeasurableEquiv.prodAssoc (α := A₁) (β := B₁) (γ := A₂ × B₂)).symm ∘
      Prod.map id ⇑(MeasurableEquiv.prodAssoc (α := B₁) (β := A₂) (γ := B₂)) ∘
      Prod.map id (Prod.map Prod.swap id) ∘
      Prod.map id ⇑(MeasurableEquiv.prodAssoc (α := A₂) (β := B₁) (γ := B₂)).symm ∘
      ⇑(MeasurableEquiv.prodAssoc (α := A₁) (β := A₂) (γ := B₁ × B₂))) =
      fun p : (A₁ × A₂) × (B₁ × B₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)) by
    ext ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> rfl) ▸ hmp

private def piProdEquiv (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] (n : ℕ) :
    (Fin n → α × β) ≃ᵐ (Fin n → α) × (Fin n → β) where
  toFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2); invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := Measurable.of_eval fun i ↦
    (measurable_pi_apply i |>.comp measurable_fst).prodMk
      (measurable_pi_apply i |>.comp measurable_snd)

/-- Splitting a product measure on `Fin n → α × β` into the product of coordinate `Measure.pi`
measures preserves measure. -/
theorem measurePreserving_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → α × β) ↦ (fun i ↦ (x i).1, fun i ↦ (x i).2))
      (Measure.pi fun _ : Fin n ↦ μ.prod ν)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) := by
  suffices ∀ m : ℕ, MeasurePreserving (piProdEquiv α β m).symm
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))
      (Measure.pi fun _ : Fin m ↦ μ.prod ν) from (this n).symm
  intro m; induction m with
  | zero =>
    refine ⟨(piProdEquiv α β 0).symm.measurable, Eq.symm (Measure.pi_eq fun s hs ↦ ?_)⟩
    rw [Measure.map_apply (piProdEquiv α β 0).symm.measurable (MeasurableSet.univ_pi hs),
      show (piProdEquiv α β 0).symm ⁻¹' Set.univ.pi s = Set.univ by ext p; simp,
      measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    have hcomb := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ μ.prod ν) 0).symm.comp
      (((MeasurePreserving.id (μ.prod ν)).prod ih).comp
        ((measurePreserving_prod_interleave μ (Measure.pi fun _ : Fin m ↦ μ) ν
          (Measure.pi fun _ : Fin m ↦ ν)).comp
          ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).prod
            (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0))))
    exact (show (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) 0).symm ∘
        Prod.map id ⇑(piProdEquiv α β m).symm ∘ (fun p : (α × (Fin m → α)) ×
          (β × (Fin m → β)) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘ Prod.map
            ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0)
            ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0)) =
        ⇑(piProdEquiv α β (m + 1)).symm by
      funext ⟨p, q⟩ i; dsimp only [Function.comp_apply, Prod.map]
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      refine Fin.cases rfl (fun j ↦ ?_) i; simp [piProdEquiv, Fin.tail]) ▸ hcomb

private lemma measurableSet_avg_abs_sub_gt {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α × β → ℝ} (hf : Measurable f) (n : ℕ) (c ε : ℝ) :
    MeasurableSet {r : (Fin n → α) × (Fin n → β) |
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (r.1 i, r.2 i) - c|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hf.comp
      ((measurable_pi_apply i |>.comp measurable_fst).prodMk
        (measurable_pi_apply i |>.comp measurable_snd)))).sub measurable_const))

/-- Product-measure weak law of large numbers on `(Measure.pi μ).prod (Measure.pi ν)`. -/
theorem measureReal_pi_prod_abs_avg_sub_integral_gt_tendsto {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α × β → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f (μ.prod ν)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
        {p : (Fin n → α) × (Fin n → β) |
          ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (p.1 i, p.2 i) -
            ∫ y : α × β, f y ∂(μ.prod ν)|}) atTop (𝓝 0) := by
  refine (measureReal_pi_abs_avg_sub_integral_gt_tendsto (μ.prod ν) hf_meas hf_int hε).congr
    fun n ↦ ?_
  simp only [Measure.real_def]
  rw [← (measurePreserving_pi_prod μ ν n).measure_preimage
    (measurableSet_avg_abs_sub_gt hf_meas n _ ε).nullMeasurableSet]; rfl

/-- Negation on `Fin n → ℝ` preserves the i.i.d. standard Gaussian product measure. -/
theorem measurePreserving_pi_neg_gaussianReal (n : ℕ) :
    MeasurePreserving (fun v : Fin n → ℝ ↦ -v)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    have h := gaussianReal_neg (HasLaw.id (μ := gaussianReal 0 1))
    rw [show (-id : ℝ → ℝ) = fun x ↦ -x from rfl, neg_zero] at h; exact h.map_eq
  have hm := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
    (fun _ ↦ measurable_neg.aemeasurable)
  rw [show (fun v : Fin n → ℝ ↦ fun i ↦ (-v i)) = (fun v ↦ -v) from rfl, hneg] at hm
  exact ⟨measurable_neg, hm⟩

end ProductMeasureWLLN

section FubiniComparison

private lemma continuous_toLp_fin (n : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  rw [continuous_iff_continuousAt]; intro x; refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hcont : Continuous (fun y : Fin n → ℝ ↦ √(∑ i : Fin n, (y i - x i) ^ 2)) := by fun_prop
  refine ((hcont.tendsto x).eventually (by simpa using gt_mem_nhds hε)).mono fun y hy ↦ ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq]; simpa [Real.norm_eq_abs, sq_abs] using hy

private lemma prod_real_le_two_mul_of_fiber {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ₁ : Measure α} {μ₂ : Measure β} {ν : Measure γ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    (A : Set (α × γ)) (B : Set (β × γ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfiber : ∀ z : γ, μ₁.real ((fun x ↦ (x, z)) ⁻¹' A) ≤
      2 * μ₂.real ((fun y ↦ (y, z)) ⁻¹' B)) : (μ₁.prod ν).real A ≤ 2 * (μ₂.prod ν).real B := by
  have hle (z : γ) : μ₁ ((fun x ↦ (x, z)) ⁻¹' A) ≤ 2 * μ₂ ((fun y ↦ (y, z)) ⁻¹' B) := by
    have h1 := ENNReal.ofReal_le_ofReal (hfiber z)
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul
      (by norm_num), ENNReal.ofReal_ofNat, Measure.real_def, ENNReal.ofReal_toReal
      (measure_ne_top _ _)] at h1
  have hfin := ENNReal.toReal_mono (by finiteness) <| show (μ₁.prod ν) A ≤ 2 * (μ₂.prod ν) B by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hB,
      ← lintegral_const_mul' 2 _ (by norm_num)]; exact lintegral_mono hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hfin

private lemma continuous_gordonPrimal_aux {ρ₀ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ}
    {S_x : Set (EuclideanSpace ℝ (Fin p))} {S_y : Set (EuclideanSpace ℝ (Fin n))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty) (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ₀) :
    Continuous ((fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        gordonPrimalVal S_x S_y (moreauGordonPsi ρ₀ R_w q.2) q.1) ∘
      fun q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦ (q.1, WithLp.toLp 2 q.2)) ∧
    Continuous ((fun q : ((Fin n → ℝ) × (Fin p → ℝ)) × EuclideanSpace ℝ (Fin n) ↦
        gordonAuxVal S_x S_y (moreauGordonPsi ρ₀ R_w q.2) q.1.1 q.1.2) ∘
      fun q : ((Fin n → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ) ↦ (q.1, WithLp.toLp 2 q.2)) :=
  ⟨(continuous_gordonPrimalVal_moreauGordonPsi hSx hSx_ne hSy hSy_ne hn hRw hLip).comp
      (continuous_fst.prodMk ((continuous_toLp_fin n).comp continuous_snd)),
   (continuous_gordonAuxVal_moreauGordonPsi hSx hSx_ne hSy hSy_ne hn hRw hLip).comp
      (continuous_fst.prodMk ((continuous_toLp_fin n).comp continuous_snd))⟩

/-- Fubini-lifted CGMT upper-tail comparison for `moreauGordonPsi` over independent noise. -/
theorem cgmt_moreauGordonPsi_gt_le {ρ₀ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ}
    {S_x : Set (EuclideanSpace ℝ (Fin p))} {S_y : Set (EuclideanSpace ℝ (Fin n))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty) (hSx_conv : Convex ℝ S_x)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty) (hSy_conv : Convex ℝ S_y)
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ₀)
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde] (c : ℝ) :
    ((TauCeti.Probability.stdGaussianMatrix n p).prod (Measure.pi fun _ : Fin n ↦ F_tilde)).real
      {q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) |
        c < gordonPrimalVal S_x S_y (moreauGordonPsi ρ₀ R_w (WithLp.toLp 2 q.2)) q.1} ≤
    2 * (((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin n ↦ F_tilde)).real
      {q : ((Fin n → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ) |
        c < gordonAuxVal S_x S_y (moreauGordonPsi ρ₀ R_w (WithLp.toLp 2 q.2)) q.1.1 q.1.2} := by
  obtain ⟨hP, hA⟩ := continuous_gordonPrimal_aux hSx hSx_ne hSy hSy_ne hn hRw hLip
  refine prod_real_le_two_mul_of_fiber _ _ (measurableSet_Ioi.preimage hP.measurable)
    (measurableSet_Ioi.preimage hA.measurable) fun δ ↦ cgmt_measureReal_gt_le hSx hSx_ne hSy hSy_ne
    (continuousOn_moreauGordonPsi ρ₀ hRw (WithLp.toLp 2 δ) S_x S_y)
    (fun y _ ↦ convexOn_moreauGordonPsi ρ₀ R_w (WithLp.toLp 2 δ) hSx_conv y)
    (fun x _ ↦ concaveOn_moreauGordonPsi ρ₀ R_w (WithLp.toLp 2 δ) x hSy_conv) c

/-- Fubini-lifted Gordon lower-tail comparison for `moreauGordonPsi` over nonempty compact
(not necessarily convex) sets. -/
theorem gordon_moreauGordonPsi_lt_le {ρ₀ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ}
    {S_x : Set (EuclideanSpace ℝ (Fin p))} {S_y : Set (EuclideanSpace ℝ (Fin n))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty) (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ₀)
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde] (c : ℝ) :
    ((TauCeti.Probability.stdGaussianMatrix n p).prod (Measure.pi fun _ : Fin n ↦ F_tilde)).real
      {q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) |
        gordonPrimalVal S_x S_y (moreauGordonPsi ρ₀ R_w (WithLp.toLp 2 q.2)) q.1 < c} ≤
    2 * (((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin n ↦ F_tilde)).real
      {q : ((Fin n → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ) |
        gordonAuxVal S_x S_y (moreauGordonPsi ρ₀ R_w (WithLp.toLp 2 q.2)) q.1.1 q.1.2 < c} := by
  obtain ⟨hP, hA⟩ := continuous_gordonPrimal_aux hSx hSx_ne hSy hSy_ne hn hRw hLip
  refine prod_real_le_two_mul_of_fiber _ _ (measurableSet_Iio.preimage hP.measurable)
    (measurableSet_Iio.preimage hA.measurable) fun δ ↦ gordon_compact_measureReal_lt_le hSx hSx_ne
    hSy hSy_ne (continuousOn_moreauGordonPsi ρ₀ hRw (WithLp.toLp 2 δ) S_x S_y) c

end FubiniComparison

section ConcentrationHelpers

private lemma tendsto_p_atTop {p : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ)) : Tendsto p atTop atTop := by
  rw [tendsto_atTop_atTop]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hp.eventually (le_mem_nhds (by linarith : γ / 2 < γ))).and (eventually_ge_atTop 1))
  intro b; refine ⟨max N₀ (Nat.ceil (2 * (b : ℝ) / γ) + 1), fun n hn ↦ ?_⟩
  obtain ⟨hdiv, hn1⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  exact_mod_cast le_trans ((show (b : ℝ) = (γ / 2) * (2 * (b : ℝ) / γ) by field_simp).trans_le
    (mul_le_mul_of_nonneg_left (le_trans (Nat.le_ceil _) (by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn))) (by positivity)))
    ((mul_le_mul_of_nonneg_right hdiv hn_pos.le).trans_eq (div_mul_cancel₀ _ hn_pos.ne'))

private lemma tendsto_hp_norm_div_sqrt {p : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1).real
      {h_p : Fin (p n) → ℝ | ε < |‖WithLp.toLp 2 h_p‖ / √(n : ℝ) - √γ|}) atTop (𝓝 0) := by
  have hp_top := tendsto_p_atTop hγ0 hp
  have hsqrt_tend : Tendsto (fun n ↦ √((p n : ℝ) / (n : ℝ))) atTop (𝓝 √γ) :=
    (Real.continuous_sqrt.tendsto γ).comp hp
  have hsqγ_lt : √γ < 1 := by simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hγ0.le hγ1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((measureReal_pi_euclidean_norm_div_sqrt_abs_sub_one_gt_tendsto
      (lt_min (by norm_num) (by positivity) : 0 < min (1 / 2) (ε / 4))).comp hp_top)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [((eventually_ge_atTop 1).and (hp_top.eventually (eventually_ge_atTop 1))).and
    ((hsqrt_tend.eventually (Metric.closedBall_mem_nhds (√γ) (by positivity : 0 < ε / 2))).and
      (hsqrt_tend.eventually (eventually_le_nhds hsqγ_lt)))] with n
    ⟨⟨hn1, hpn1⟩, ⟨hsq_diff, hsq_le⟩⟩
  refine measureReal_mono fun h_p hh_p ↦ ?_; by_contra hnot
  simp only [Set.mem_ofPred_eq, not_lt] at hh_p hnot
  have hpn_pos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast hpn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdiv : ‖WithLp.toLp 2 h_p‖ / √(n : ℝ) =
      (‖WithLp.toLp 2 h_p‖ / √(p n : ℝ)) * √((p n : ℝ) / (n : ℝ)) := by
    rw [Real.sqrt_div hpn_pos.le]; have hs : √(p n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hpn_pos
    field_simp
  have htri : |‖WithLp.toLp 2 h_p‖ / √(n : ℝ) - √γ| ≤ |‖WithLp.toLp 2 h_p‖ / √(p n : ℝ) - 1| *
      √((p n : ℝ) / (n : ℝ)) + |√((p n : ℝ) / (n : ℝ)) - √γ| := by
    rw [hdiv, show (‖WithLp.toLp 2 h_p‖ / √(p n : ℝ)) * √((p n : ℝ) / (n : ℝ)) - √γ =
      (‖WithLp.toLp 2 h_p‖ / √(p n : ℝ) - 1) * √((p n : ℝ) / (n : ℝ)) +
        (√((p n : ℝ) / (n : ℝ)) - √γ) by ring_nf]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])
  linarith [show |√((p n : ℝ) / (n : ℝ)) - √γ| ≤ ε / 2 by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hsq_diff,
    mul_le_mul (le_trans hnot (min_le_right (1 / 2) (ε / 4))) hsq_le (Real.sqrt_nonneg _)
      (by positivity)]

private lemma tendsto_auxMeasure_neg_fst_snd {F_tilde : Measure ℝ} [IsProbabilityMeasure F_tilde]
    (p : ℕ → ℕ) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f ((gaussianReal 0 1).prod F_tilde)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin n ↦ F_tilde)).real
      {q | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (-q.1.1 i, q.2 i) -
        ∫ y : ℝ × ℝ, f y ∂((gaussianReal 0 1).prod F_tilde)|}) atTop (𝓝 0) := by
  refine (measureReal_pi_prod_abs_avg_sub_integral_gt_tendsto
    (gaussianReal 0 1) F_tilde hf_meas hf_int hε).congr fun n ↦ ?_
  let μ_g : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let μ_hp : Measure (Fin (p n) → ℝ) := Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1
  let μ_δ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F_tilde
  have hmp : MeasurePreserving
      (fun q : ((Fin n → ℝ) × (Fin (p n) → ℝ)) × (Fin n → ℝ) ↦ (-q.1.1, q.2))
      ((μ_g.prod μ_hp).prod μ_δ) (μ_g.prod μ_δ) :=
    ((measurePreserving_pi_neg_gaussianReal n).comp
      (measurePreserving_fst : MeasurePreserving Prod.fst (μ_g.prod μ_hp) μ_g)).prod
      (MeasurePreserving.id μ_δ)
  simp only [Measure.real_def]
  rw [← hmp.measure_preimage (measurableSet_avg_abs_sub_gt hf_meas n _ ε).nullMeasurableSet]; rfl

private lemma tendsto_auxMeasure_of_events {F_tilde : Measure ℝ} [IsProbabilityMeasure F_tilde]
    {p : ℕ → ℕ} {γ ε_hp : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ)) (hε : 0 < ε_hp)
    {S A B : ∀ n : ℕ, Set (((Fin n → ℝ) × (Fin (p n) → ℝ)) × (Fin n → ℝ))}
    (hsub : ∀ᶠ n in atTop, S n ⊆ A n ∪ B n ∪
      {q | 1 < |‖WithLp.toLp 2 q.1.1‖ / √(n : ℝ) - 1|} ∪
      {q | ε_hp < |‖WithLp.toLp 2 q.1.2‖ / √(n : ℝ) - √γ|})
    (hA : Tendsto (fun n ↦ (((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin n ↦ F_tilde)).real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin n ↦ F_tilde)).real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin n ↦ F_tilde)).real (S n)) atTop (𝓝 0) := by
  let M_n := fun n : ℕ ↦ ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1)).prod (Measure.pi fun _ : Fin n ↦ F_tilde)
  have hnorm {k : ℕ → ℕ}
      (proj : ∀ n, ((Fin n → ℝ) × (Fin (p n) → ℝ)) × (Fin n → ℝ) → Fin (k n) → ℝ)
      (hmp : ∀ n, MeasurePreserving (proj n) (M_n n)
        (Measure.pi fun _ : Fin (k n) ↦ gaussianReal 0 1))
      {c ε : ℝ} (ht : Tendsto (fun n ↦ (Measure.pi fun _ : Fin (k n) ↦ gaussianReal 0 1).real
        {v : Fin (k n) → ℝ | ε < |‖WithLp.toLp 2 v‖ / √(n : ℝ) - c|}) atTop (𝓝 0)) :
      Tendsto (fun n ↦ (M_n n).real {q | ε < |‖WithLp.toLp 2 (proj n q)‖ / √(n : ℝ) - c|})
        atTop (𝓝 0) := ht.congr fun n ↦ by
    have hset : MeasurableSet {v : Fin (k n) → ℝ | ε < |‖WithLp.toLp 2 v‖ / √(n : ℝ) - c|} :=
      measurableSet_lt measurable_const (Continuous.measurable <| continuous_abs.comp
        (((continuous_norm.comp (continuous_toLp_fin (k n))).div_const _).sub continuous_const))
    simp only [Measure.real_def]; rw [← (hmp n).measure_preimage hset.nullMeasurableSet]; rfl
  have hsum : Tendsto (fun n ↦ (M_n n).real (A n) + (M_n n).real (B n) +
      (M_n n).real {q | 1 < |‖WithLp.toLp 2 q.1.1‖ / √(n : ℝ) - 1|} +
      (M_n n).real {q | ε_hp < |‖WithLp.toLp 2 q.1.2‖ / √(n : ℝ) - √γ|}) atTop (𝓝 0) := by
    simpa using ((hA.add hB).add (hnorm (fun _ q ↦ q.1.1)
      (fun _ ↦ measurePreserving_fst.comp measurePreserving_fst)
      (measureReal_pi_euclidean_norm_div_sqrt_abs_sub_one_gt_tendsto zero_lt_one))).add
      (hnorm (fun _ q ↦ q.1.2) (fun _ ↦ measurePreserving_snd.comp measurePreserving_fst)
        (tendsto_hp_norm_div_sqrt hγ0 hγ1 hp hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hsub] with n hn
  linarith [measureReal_mono (μ := M_n n) hn,
    measureReal_union_le (μ := M_n n) (A n ∪ B n ∪ {q | 1 < |‖WithLp.toLp 2 q.1.1‖ / √(n : ℝ) - 1|})
      {q | ε_hp < |‖WithLp.toLp 2 q.1.2‖ / √(n : ℝ) - √γ|},
    measureReal_union_le (μ := M_n n) (A n ∪ B n) {q | 1 < |‖WithLp.toLp 2 q.1.1‖ / √(n : ℝ) - 1|},
    measureReal_union_le (μ := M_n n) (A n) (B n)]

private lemma norm_toEuclideanLin_le_mul_sqrt {n p : ℕ} {R R_w_c : ℝ}
    (G : Matrix (Fin n) (Fin p) ℝ) {h : EuclideanSpace ℝ (Fin p)}
    (hG : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * √(n : ℝ)) (hh : ‖h‖ ≤ R)
    (hRw : 3 * R ≤ R_w_c) : ‖G.toEuclideanLin h‖ ≤ R_w_c * √(n : ℝ) := by
  have h1 : ‖G.toEuclideanLin h‖ ≤ 3 * √(n : ℝ) * R :=
    (G.toEuclideanLin.toContinuousLinearMap.le_opNorm h).trans
      (mul_le_mul hG hh (norm_nonneg _) (by positivity))
  calc ‖G.toEuclideanLin h‖ ≤ 3 * √(n : ℝ) * R := h1
    _ = (3 * R) * √(n : ℝ) := by ring
    _ ≤ R_w_c * √(n : ℝ) := mul_le_mul_of_nonneg_right hRw (Real.sqrt_nonneg (n : ℝ))

end ConcentrationHelpers

section PointUpper

private lemma point_upper_aux_pointwise {ρ₀ : ℝ → ℝ} {n p : ℕ} {R R_w_c α κ₀ γ η I₁ : ℝ}
    (hn1 : 1 ≤ n) (hLip : LipschitzWith 1 ρ₀) (hconv : ConvexOn ℝ Set.univ ρ₀) (hγ0 : 0 < γ)
    (hα0 : 0 < α) (hαR : α ≤ R) (hκ0 : 0 < κ₀) (hRw_c_pos : 0 ≤ R_w_c)
    (hRw_ge : κ₀ + 2 * α ≤ R_w_c) (hη : 0 < η) (δ g : Fin n → ℝ) (h_p : Fin p → ℝ)
    (hT1 : |(n : ℝ)⁻¹ * ∑ i : Fin n,
        (moreauEnvelope ρ₀ κ₀ (α * (-g i) + δ i) - ρ₀ (δ i)) - I₁| ≤ η / 4)
    (hT2 : |(n : ℝ)⁻¹ * ∑ i : Fin n, (α * (-g i) + δ i -
        scalarProx (fun u ↦ κ₀ * ρ₀ u) (α * (-g i) + δ i)) ^ 2 - α ^ 2 * γ| ≤
      min (κ₀ * η / 2) ((η / 4) ^ 2))
    (hg_bd : |‖WithLp.toLp 2 g‖ / √(n : ℝ) - 1| ≤ 1)
    (hhp_bd : |‖WithLp.toLp 2 h_p‖ / √(n : ℝ) - √γ| ≤ min (√γ / 2) (η / (4 * α))) :
    gordonAuxVal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
      (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 δ)) g h_p ≤
      (I₁ - (2 * κ₀)⁻¹ * (α ^ 2 * γ)) + η := by
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hhp_pos : 0 < ‖WithLp.toLp 2 h_p‖ := (div_pos_iff_of_pos_right hsqn_pos).1 <|
    lt_of_lt_of_le (by positivity : (0 : ℝ) < √γ / 2)
      (by linarith [(abs_le.1 hhp_bd).1, min_le_left (√γ / 2) (η / (4 * α))])
  have hRw_bd : κ₀ + α * (‖WithLp.toLp 2 g‖ / √(n : ℝ)) ≤ (R_w_c * √(n : ℝ)) / √(n : ℝ) := by
    rw [mul_div_cancel_right₀ _ hsqn_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hg_bd).2] :
      ‖WithLp.toLp 2 g‖ / √(n : ℝ) ≤ 2) hα0.le]
  have hupper := moreauGordon_point_aux_upper hn1 (mul_nonneg hRw_c_pos hsqn_pos.le) hLip hconv
    hα0 hαR hκ0 (WithLp.toLp 2 δ) g h_p hhp_pos hRw_bd; dsimp only at hupper
  let S₁ := (n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ₀ κ₀ (α * (-g i) + δ i) - ρ₀ (δ i))
  let S₂ := (n : ℝ)⁻¹ * ∑ i : Fin n,
    (α * (-g i) + δ i - scalarProx (fun u ↦ κ₀ * ρ₀ u) (α * (-g i) + δ i)) ^ 2
  rw [show (n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ₀ κ₀ ((WithLp.toLp 2 δ).ofLp i - α * g i) -
      ρ₀ ((WithLp.toLp 2 δ).ofLp i)) = S₁ from
    congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [sub_eq_add_neg, add_comm, mul_neg]),
    show (n : ℝ)⁻¹ * ∑ i : Fin n, ((WithLp.toLp 2 δ).ofLp i - α * g i -
      scalarProx (fun u ↦ κ₀ * ρ₀ u) ((WithLp.toLp 2 δ).ofLp i - α * g i)) ^ 2 = S₂ from
    congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [sub_eq_add_neg, add_comm, mul_neg])]
    at hupper
  let δ₂ := min (κ₀ * η / 2) ((η / 4) ^ 2)
  have hterm2 : -(2 * κ₀)⁻¹ * S₂ ≤ -(2 * κ₀)⁻¹ * (α ^ 2 * γ) + η / 4 := by
    have hδ2_le : (2 * κ₀)⁻¹ * δ₂ ≤ η / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_left (κ₀ * η / 2) ((η / 4) ^ 2))
        (by positivity : 0 ≤ (2 * κ₀)⁻¹)).trans_eq (by field_simp; norm_num)
    linarith [mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hT2).1] : α ^ 2 * γ - δ₂ ≤ S₂)
      (by positivity : 0 ≤ (2 * κ₀)⁻¹), hδ2_le]
  have hsqrt_S2 : √S₂ ≤ α * √γ + η / 4 := by
    have hδ₂_nn : 0 ≤ δ₂ := le_min (by positivity) (by positivity)
    have hsqrt_sum : √(α ^ 2 * γ + δ₂) ≤ √(α ^ 2 * γ) + √δ₂ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc α ^ 2 * γ + δ₂
          = (√(α ^ 2 * γ)) ^ 2 + (√δ₂) ^ 2 := by
            rw [Real.sq_sqrt (mul_nonneg (sq_nonneg α) hγ0.le), Real.sq_sqrt hδ₂_nn]
        _ ≤ (√(α ^ 2 * γ) + √δ₂) ^ 2 := by
            linarith [mul_nonneg (Real.sqrt_nonneg (α ^ 2 * γ)) (Real.sqrt_nonneg δ₂)]
    refine (Real.sqrt_le_sqrt (by linarith [(abs_le.1 hT2).2])).trans <| hsqrt_sum.trans <| ?_
    rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα0.le]
    linarith [(Real.sqrt_le_sqrt (min_le_right (κ₀ * η / 2) ((η / 4) ^ 2))).trans_eq
      (Real.sqrt_sq (by positivity))]
  have hhp_val : α * √γ - η / 4 ≤ α * (‖WithLp.toLp 2 h_p‖ / √(n : ℝ)) := by
    have hhp_le : α * min (√γ / 2) (η / (4 * α)) ≤ η / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right (√γ / 2) (η / (4 * α))) hα0.le).trans_eq
        (by field_simp)
    nlinarith [(abs_le.1 hhp_bd).1, hhp_le]
  have hmax : max (√S₂ - α * (‖WithLp.toLp 2 h_p‖ / √(n : ℝ))) 0 ≤ η / 2 :=
    max_le (by linarith) (by positivity)
  exact hupper.trans (by linarith [(abs_le.1 hT1).2])

/-- High-probability CGMT upper bound for the Moreau--Gordon primal value on `closedBall 0 R`. -/
theorem moreauGordon_point_upper_tendsto {ρ₀ : ℝ → ℝ} {F_tilde : Measure ℝ}
    [IsProbabilityMeasure F_tilde] {p : ℕ → ℕ} {γ α κ₀ R R_w_c η : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    (hconv : ConvexOn ℝ Set.univ ρ₀) (hLip : LipschitzWith 1 ρ₀)
    (hρ0 : ρ₀ 0 = 0) (hpos : ∀ x : ℝ, x ≠ 0 → 0 < ρ₀ x)
    (hsol : IsMEstimatorSystemSol ρ₀ F_tilde γ α κ₀)
    (hαR : α ≤ R) (hRw : max (3 * R) (κ₀ + 4 * α + 1) ≤ R_w_c) (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          (Measure.pi fun _ : Fin n ↦ F_tilde)).real
        {q : Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ) |
          mEstimatorProfile ρ₀ F_tilde γ α + η <
            gordonPrimalVal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p n))) R)
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
              (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1})
      atTop (𝓝 0) := by
  have hmin : ∀ x : ℝ, x ≠ 0 → ρ₀ 0 < ρ₀ x := fun x hx ↦ by rw [hρ0]; exact hpos x hx
  obtain ⟨hα0, hκ0, hres_eq, _⟩ := isMEstimatorSystemSol_iff.1 hsol
  let β₀ := α / κ₀; have hβ0 : 0 < β₀ := div_pos hα0 hκ0
  have hβ_div : α / β₀ = κ₀ := by dsimp [β₀]; field_simp
  have hβ_eq : β₀ = mEstimatorSaddleBeta ρ₀ F_tilde γ α :=
    (mEstimatorSaddleBeta_spec hconv hLip hmin F_tilde hγ0 hγ1 hα0).2.2.2.1 β₀ hβ0
      (by rw [mEstimatorResSqInt_def]; simpa [hβ_div] using hres_eq.symm)
  let f₁ : ℝ × ℝ → ℝ := fun q ↦ moreauEnvelope ρ₀ κ₀ (α * q.1 + q.2) - ρ₀ q.2
  let f₂ : ℝ × ℝ → ℝ := fun q ↦
    (α * q.1 + q.2 - scalarProx (fun u ↦ κ₀ * ρ₀ u) (α * q.1 + q.2)) ^ 2
  have hf₁_meas : Measurable f₁ := by
    simpa [f₁, hβ_div] using (continuous_moreauEnvelope_sub hα0 hβ0 hconv).measurable
  have hf₁_int : Integrable f₁ ((gaussianReal 0 1).prod F_tilde) := by
    simpa [f₁, hβ_div] using
      (integrable_moreauEnvelope_sub (L := 1) (by norm_num) hα0 hβ0 hconv hLip F_tilde)
  have hf₂_cont : Continuous f₂ := ((lipschitzWith_id_sub_scalarProx
    (hconv.smul hκ0.le)).continuous.comp ((continuous_const.mul continuous_fst).add
      continuous_snd)).pow 2
  have hf₂_int : Integrable f₂ ((gaussianReal 0 1).prod F_tilde) :=
    integrable_sq_sub_scalarProx (L := 1) (by norm_num) hκ0.le hconv hLip F_tilde α
  let I₁ := ∫ q : ℝ × ℝ, f₁ q ∂((gaussianReal 0 1).prod F_tilde)
  let I₂ := ∫ q : ℝ × ℝ, f₂ q ∂((gaussianReal 0 1).prod F_tilde)
  have hprof : mEstimatorProfile ρ₀ F_tilde γ α = I₁ - (2 * κ₀)⁻¹ * (α ^ 2 * γ) := by
    rw [mEstimatorProfile_def, ← hβ_eq, mEstimatorSaddle_def,
      show (∫ p : ℝ × ℝ, (moreauEnvelope ρ₀ (α / β₀) (α * p.1 + p.2) - ρ₀ p.2)
        ∂((gaussianReal 0 1).prod F_tilde)) = I₁ by simp only [I₁, f₁, hβ_div],
      show α * β₀ * γ / 2 = (2 * κ₀)⁻¹ * (α ^ 2 * γ) by dsimp [β₀]; field_simp]
  have hRw_ge : κ₀ + 2 * α ≤ R_w_c := by linarith [le_trans (le_max_right _ _) hRw]
  have hRw_c_pos : 0 ≤ R_w_c := by linarith
  let M_n := fun n : ℕ ↦ ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1)).prod (Measure.pi fun _ : Fin n ↦ F_tilde)
  have haux : Tendsto (fun n : ℕ ↦ (M_n n).real
      {q | mEstimatorProfile ρ₀ F_tilde γ α + η <
        gordonAuxVal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p n))) R)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
          (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1.1 q.1.2})
      atTop (𝓝 0) := by
    refine tendsto_auxMeasure_of_events hγ0 hγ1 hp (ε_hp := min (√γ / 2) (η / (4 * α)))
      (lt_min (by positivity) (by positivity))
      (A := fun n ↦ {q | η / 4 < |(n : ℝ)⁻¹ * ∑ i : Fin n, f₁ (-q.1.1 i, q.2 i) - I₁|})
      (B := fun n ↦ {q | min (κ₀ * η / 2) ((η / 4) ^ 2) <
        |(n : ℝ)⁻¹ * ∑ i : Fin n, f₂ (-q.1.1 i, q.2 i) - I₂|})
      ?_ (tendsto_auxMeasure_neg_fst_snd p hf₁_meas hf₁_int (by positivity))
      (tendsto_auxMeasure_neg_fst_snd p hf₂_cont.measurable hf₂_int
        (lt_min (by positivity) (by positivity)))
    filter_upwards [eventually_ge_atTop 1] with n hn1 q hq; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hq hnot
    rcases hnot with ⟨⟨⟨hT1, hT2⟩, hg_bd⟩, hhp_bd⟩
    have hpt := point_upper_aux_pointwise hn1 hLip hconv hγ0 hα0 hαR hκ0 hRw_c_pos hRw_ge hη
      q.2 q.1.1 q.1.2 hT1 (hres_eq ▸ hT2) hg_bd hhp_bd
    rw [← hprof] at hpt; exact absurd hq (not_lt.2 hpt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using haux.const_mul 2) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  exact cgmt_moreauGordonPsi_gt_le (isCompact_closedBall _ _)
    ⟨0, Metric.mem_closedBall_self (le_trans hα0.le hαR)⟩ (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (convex_closedBall _ _) hn1 (mul_nonneg hRw_c_pos (Real.sqrt_nonneg _)) hLip F_tilde _

/-- Deterministic attainment corollary: on `‖G‖ ≤ 3 √n`, an upper bound on `gordonPrimalVal`
yields a point `x ∈ closedBall 0 R` achieving the same bound on `shiftedEmpiricalLoss`. -/
theorem exists_norm_le_shiftedEmpiricalLoss_le_of_gordonPrimalVal_le
    {ρ₀ : ℝ → ℝ} {n p : ℕ} {R R_w_c c : ℝ}
    (hn : 1 ≤ n) (hR : 0 ≤ R) (hLip : LipschitzWith 1 ρ₀) (hconv : ConvexOn ℝ Set.univ ρ₀)
    (δ : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ)
    (hG : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * √(n : ℝ)) (hRw : 3 * R ≤ R_w_c)
    (hle : gordonPrimalVal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
      (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) δ) G ≤ c) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R,
      shiftedEmpiricalLoss ρ₀ δ (G.toEuclideanLin x) ≤ c := by
  have hSx_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR⟩
  have hLip_w : LipschitzWith ⟨(√(n : ℝ))⁻¹, by positivity⟩ (shiftedEmpiricalLoss ρ₀ δ) :=
    lipschitzWith_iff_dist_le_mul.2 fun w₁ w₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact abs_shiftedEmpiricalLoss_sub_le hn hLip δ w₁ w₂
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_closedBall 0 R).exists_isMinOn hSx_ne
    (hLip_w.continuous.comp G.toEuclideanLin.toContinuousLinearMap.continuous).continuousOn
  refine ⟨x₀, hx₀_mem, le_trans ?_ hle⟩
  rw [gordonPrimalVal_def, gordonMinMax_def]; have : Nonempty _ := hSx_ne.to_subtype
  refine le_ciInf fun x ↦ ?_
  rw [iSup_gordonPrimalKernel_eq_shiftedEmpiricalLoss_of_norm_le hn
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hLip hconv δ G
    (norm_toEuclideanLin_le_mul_sqrt G hG
      (by rw [← dist_zero_right]; exact Metric.mem_closedBall.1 x.2) hRw)]
  exact hx₀_min x.2

end PointUpper

section CompactUnionLower

private lemma exists_interval_shell_cover {a b w : ℝ} (hab : a ≤ b) (hw : 0 < w) :
    ∃ (m : ℕ) (lo hi : Fin m → ℝ),
      (∀ k : Fin m, a ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ b ∧ hi k - lo k ≤ w) ∧
      (∀ r ∈ Set.Icc a b, ∃ k : Fin m, lo k ≤ r ∧ r ≤ hi k) := by
  let m : ℕ := Nat.floor ((b - a) / w) + 1; have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let step : ℝ := (b - a) / (m : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.2 hab) hm_real.le
  have hstep_le : step ≤ w := by
    rw [div_le_iff₀ hm_real]
    have hm_gt : (b - a) / w < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one ((b - a) / w)
    have := mul_lt_mul_of_pos_left hm_gt hw; rw [mul_div_cancel₀ _ hw.ne'] at this; linarith
  have hb_eq : a + (m : ℝ) * step = b := by dsimp [step]; field_simp; ring
  let lo : Fin m → ℝ := fun k ↦ a + (k : ℝ) * step
  let hi : Fin m → ℝ := fun k ↦ a + ((k : ℝ) + 1) * step
  refine ⟨m, lo, hi, fun k ↦ ⟨by dsimp [lo]; nlinarith [Nat.cast_nonneg (α := ℝ) k.1],
      by dsimp [lo, hi]; linarith, (add_le_add_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast k.isLt : ((k : ℝ) + 1) ≤ (m : ℝ)) hstep_nn) a).trans_eq hb_eq,
      by dsimp [lo, hi]; linarith⟩, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.2 with h_eq | hrb
  · refine ⟨⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩, (add_le_add_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ)) hstep_nn) a).trans_eq
        (hb_eq.trans h_eq.symm), by
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
      dsimp [hi]; rw [hm1, hb_eq, h_eq]⟩
  · have hstep_pos : 0 < step := div_pos (by linarith [hr.1]) hm_real
    have hdiv_nn : 0 ≤ (r - a) / step := div_nonneg (sub_nonneg.2 hr.1) hstep_pos.le
    have hfl_lt : Nat.floor ((r - a) / step) < m := Nat.cast_lt.1
      ((Nat.floor_le hdiv_nn).trans_lt ((div_lt_iff₀ hstep_pos).2 (by linarith [hb_eq])))
    refine ⟨⟨Nat.floor ((r - a) / step), hfl_lt⟩,
      by dsimp [lo]; linarith [(le_div_iff₀ hstep_pos).1 (Nat.floor_le hdiv_nn)],
      by dsimp [hi]; linarith [(div_lt_iff₀ hstep_pos).1 (Nat.lt_floor_add_one ((r - a) / step))]⟩

private lemma gordonPrimalVal_le_iSup_of_mem (ρ₀ : ℝ → ℝ) {n p : ℕ} {R_w : ℝ}
    (hRw : 0 ≤ R_w) (D : Set (EuclideanSpace ℝ (Fin p))) (G : Matrix (Fin n) (Fin p) ℝ)
    (δ : EuclideanSpace ℝ (Fin n)) {h : EuclideanSpace ℝ (Fin p)} (hh : h ∈ D) :
    gordonPrimalVal D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
        (moreauGordonPsi ρ₀ R_w δ) G ≤
      ⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹,
        gordonPrimalKernel (moreauGordonPsi ρ₀ R_w δ) G h y := by
  let S_y := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹
  have : Nonempty S_y := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  have : Nonempty D := ⟨⟨h, hh⟩⟩
  have hbdd : BddBelow (Set.range fun x : D ↦ ⨆ y : S_y,
      gordonPrimalKernel (moreauGordonPsi ρ₀ R_w δ) G x y) := by
    refine ⟨moreauGordonPsi (p := p) ρ₀ R_w δ 0 0, ?_⟩; rintro _ ⟨x, rfl⟩
    obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 (√(n : ℝ))⁻¹).image_of_continuousOn
      ((Continuous.inner continuous_id continuous_const).continuousOn.add
        ((continuousOn_moreauGordonPsi ρ₀ hRw δ {x.1} S_y).comp
          (continuousOn_const.prodMk continuousOn_id)
          fun y hy ↦ ⟨Set.mem_singleton x.1, hy⟩) :
        ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
          inner ℝ y (WithLp.toLp 2 (G.mulVec x.1.ofLp)) +
            Function.uncurry (moreauGordonPsi (p := p) ρ₀ R_w δ) (x.1, y)) S_y)).bddAbove
    have hle0 := le_ciSup ⟨M, Set.forall_mem_range.2 fun (y : S_y) ↦ hM ⟨y.1, y.2, rfl⟩⟩
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    exact (by rw [gordonPrimalKernel_zero_right, moreauGordonPsi_def, moreauGordonPsi_def] :
      gordonPrimalKernel (moreauGordonPsi ρ₀ R_w δ) G x 0 =
        moreauGordonPsi (p := p) ρ₀ R_w δ 0 0) ▸ hle0
  change gordonPrimalVal D S_y (moreauGordonPsi ρ₀ R_w δ) G ≤
    ⨆ y : S_y, gordonPrimalKernel (moreauGordonPsi ρ₀ R_w δ) G h y
  rw [gordonPrimalVal_def, gordonMinMax_def]; exact ciInf_le hbdd ⟨h, hh⟩

private lemma shell_aux_pointwise {ρ₀ : ℝ → ℝ} (F_tilde : Measure ℝ) {n p : ℕ}
    {R_w_c α γ η_gap r_lo r_hi β_k I_k : ℝ} (hn1 : 1 ≤ n) (hpn1 : 1 ≤ p)
    (hLip : LipschitzWith 1 ρ₀) (hconv : ConvexOn ℝ Set.univ ρ₀) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr_lo : 0 < r_lo) (hr_hi : r_lo ≤ r_hi) (hRw : 0 ≤ R_w_c) (hβk0 : 0 < β_k) (hη : 0 < η_gap)
    (hΔ : (r_hi - r_lo) / 2 ≤ η_gap / 12) (hprof_gap : mEstimatorProfile ρ₀ F_tilde γ α + η_gap ≤
      I_k - (r_lo + r_hi) / 2 * β_k * γ / 2) (δ g : Fin n → ℝ) (h_p : Fin p → ℝ)
    (hT1 : |(n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ₀ ((r_lo + r_hi) / 2 / β_k)
        ((r_lo + r_hi) / 2 * (-g i) + δ i) - ρ₀ (δ i)) - I_k| ≤ η_gap / 12)
    (hg_bd : |‖WithLp.toLp 2 g‖ / √(n : ℝ) - 1| ≤ 1)
    (hhp_bd : |‖WithLp.toLp 2 h_p‖ / √(n : ℝ) - √γ| ≤
      min 1 (η_gap / (18 * ((r_lo + r_hi) / 2) * β_k + 1))) :
    mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2 ≤
      gordonAuxVal {h : EuclideanSpace ℝ (Fin p) | r_lo ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi}
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
        (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 δ)) g h_p := by
  let r_k := (r_lo + r_hi) / 2
  have hrk_pos : 0 < r_k := by dsimp [r_k]; linarith
  let δ_hp := min 1 (η_gap / (18 * r_k * β_k + 1))
  have hδhp_nn : 0 ≤ δ_hp := le_min zero_le_one (div_nonneg hη.le (by positivity))
  have hlow := moreauGordon_shell_aux_lower hn1 (mul_nonneg hRw (Real.sqrt_nonneg (n : ℝ)))
    hLip hconv hβk0 hr_lo hr_hi
    ⟨WithLp.toLp 2 (Pi.single ⟨0, hpn1⟩ r_lo : Fin p → ℝ), by simp [abs_of_pos hr_lo],
      by simpa [abs_of_pos hr_lo] using hr_hi⟩ (WithLp.toLp 2 δ) g h_p
  dsimp only at hlow
  rw [show (n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ₀ (r_k / β_k)
      ((WithLp.toLp 2 δ).ofLp i - r_k * g i) - ρ₀ ((WithLp.toLp 2 δ).ofLp i)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ₀ (r_k / β_k) (r_k * (-g i) + δ i) - ρ₀ (δ i)) from
    congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [sub_eq_add_neg, add_comm, mul_neg])] at hlow
  have hsqγ_lt : √γ < 1 := by simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hγ0.le hγ1
  have hhp_sq : (‖WithLp.toLp 2 h_p‖ / √(n : ℝ)) ^ 2 - γ ≤ 3 * δ_hp := by
    have hid : (‖WithLp.toLp 2 h_p‖ / √(n : ℝ)) ^ 2 - γ = (‖WithLp.toLp 2 h_p‖ / √(n : ℝ) - √γ) *
        (‖WithLp.toLp 2 h_p‖ / √(n : ℝ) + √γ) := by nlinarith [Real.sq_sqrt hγ0.le]
    have hsum3 : ‖WithLp.toLp 2 h_p‖ / √(n : ℝ) + √γ ≤ 3 := by
      have hmin1 : min 1 (η_gap / (18 * r_k * β_k + 1)) ≤ 1 := min_le_left _ _
      linarith [(abs_le.1 hhp_bd).2, hsqγ_lt, hmin1]
    calc (‖WithLp.toLp 2 h_p‖ / √(n : ℝ)) ^ 2 - γ
        ≤ |‖WithLp.toLp 2 h_p‖ / √(n : ℝ) - √γ| * (‖WithLp.toLp 2 h_p‖ / √(n : ℝ) + √γ) := by
          rw [hid]; exact le_trans (le_abs_self _) (by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖WithLp.toLp 2 h_p‖ / √(n : ℝ) + √γ)])
      _ ≤ δ_hp * 3 := mul_le_mul hhp_bd hsum3 (by positivity) hδhp_nn
      _ = 3 * δ_hp := by ring
  have hterm2 : r_k * β_k / 2 * (‖WithLp.toLp 2 h_p‖ / √(n : ℝ)) ^ 2 ≤
      r_k * β_k * γ / 2 + η_gap / 12 := by
    have h2 : (r_k * β_k / 2) * (3 * δ_hp) ≤ η_gap / 12 := by
      calc (r_k * β_k / 2) * (3 * δ_hp)
          ≤ (r_k * β_k / 2) * (3 * (η_gap / (18 * r_k * β_k + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
              (div_nonneg (mul_nonneg hrk_pos.le hβk0.le) zero_le_two)
        _ = (18 * r_k * β_k) / (18 * r_k * β_k + 1) * (η_gap / 12) := by ring
        _ ≤ 1 * (η_gap / 12) := by
          gcongr; exact (div_le_one (by positivity)).2 (by linarith)
        _ = η_gap / 12 := one_mul _
    linarith [mul_le_mul_of_nonneg_left hhp_sq (div_nonneg (mul_nonneg hrk_pos.le hβk0.le)
      zero_le_two)]
  have hterm3 : (r_hi - r_lo) / 2 * ((‖WithLp.toLp 2 g‖ + ‖WithLp.toLp 2 h_p‖) / √(n : ℝ)) ≤
      η_gap / 3 := (mul_le_mul hΔ (by
    rw [add_div]; linarith [(abs_le.1 hg_bd).2, (abs_le.1 hhp_bd).2,
      min_le_left 1 (η_gap / (18 * r_k * β_k + 1))] :
    (‖WithLp.toLp 2 g‖ + ‖WithLp.toLp 2 h_p‖) / √(n : ℝ) ≤ 4) (by positivity)
    (by positivity)).trans_eq (by ring)
  dsimp only [r_k] at hterm2
  exact (by linarith [hprof_gap, (abs_le.1 hT1).1, hterm2, hterm3] :
    mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2 ≤ _).trans hlow

private lemma shell_tendsto_lower {ρ₀ : ℝ → ℝ} {F_tilde : Measure ℝ}
    [IsProbabilityMeasure F_tilde] {p : ℕ → ℕ} {γ α R_w_c η_gap r_lo r_hi : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    (hconv : ConvexOn ℝ Set.univ ρ₀) (hLip : LipschitzWith 1 ρ₀)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ₀ 0 < ρ₀ x) (hr_lo : 0 < r_lo) (hr_hi : r_lo ≤ r_hi)
    (hRw : 0 ≤ R_w_c) (hη : 0 < η_gap) (hΔ : (r_hi - r_lo) / 2 ≤ η_gap / 12)
    (hgap_mid : mEstimatorProfile ρ₀ F_tilde γ α + η_gap ≤
      mEstimatorProfile ρ₀ F_tilde γ ((r_lo + r_hi) / 2)) :
    Tendsto (fun n : ℕ ↦
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          (Measure.pi fun _ : Fin n ↦ F_tilde)).real
        {q : Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ) |
          gordonPrimalVal {h : EuclideanSpace ℝ (Fin (p n)) | r_lo ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi}
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
            (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1 <
            mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2}) atTop (𝓝 0) := by
  let r_k := (r_lo + r_hi) / 2; have hrk : 0 < r_k := by dsimp [r_k]; linarith
  let β_k := mEstimatorSaddleBeta ρ₀ F_tilde γ r_k
  have hβk0 : 0 < β_k := (mEstimatorSaddleBeta_spec hconv hLip hmin F_tilde hγ0 hγ1 hrk).1
  let f_k : ℝ × ℝ → ℝ := fun q ↦ moreauEnvelope ρ₀ (r_k / β_k) (r_k * q.1 + q.2) - ρ₀ q.2
  let I_k := ∫ q : ℝ × ℝ, f_k q ∂((gaussianReal 0 1).prod F_tilde)
  have hprof_gap : mEstimatorProfile ρ₀ F_tilde γ α + η_gap ≤ I_k - r_k * β_k * γ / 2 := by
    rw [← (by rw [mEstimatorProfile_def, mEstimatorSaddle_def] :
      mEstimatorProfile ρ₀ F_tilde γ r_k = I_k - r_k * β_k * γ / 2)]; exact hgap_mid
  let M_n := fun n : ℕ ↦ ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1)).prod (Measure.pi fun _ : Fin n ↦ F_tilde)
  have hp_top := tendsto_p_atTop hγ0 hp
  have haux : Tendsto (fun n : ℕ ↦ (M_n n).real
      {q | gordonAuxVal {h : EuclideanSpace ℝ (Fin (p n)) | r_lo ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi}
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
          (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1.1 q.1.2 <
          mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2}) atTop (𝓝 0) := by
    refine tendsto_auxMeasure_of_events hγ0 hγ1 hp
      (ε_hp := min 1 (η_gap / (18 * r_k * β_k + 1))) (lt_min zero_lt_one (by positivity))
      (A := fun n ↦ {q | η_gap / 12 < |(n : ℝ)⁻¹ * ∑ i : Fin n, f_k (-q.1.1 i, q.2 i) - I_k|})
      (B := fun _ ↦ ∅) ?_
      (tendsto_auxMeasure_neg_fst_snd p (continuous_moreauEnvelope_sub hrk hβk0 hconv).measurable
        (integrable_moreauEnvelope_sub (L := 1) (by norm_num) hrk hβk0 hconv hLip F_tilde)
        (by positivity)) (by simp)
    filter_upwards [(eventually_ge_atTop 1).and (hp_top.eventually (eventually_ge_atTop 1))]
      with n ⟨hn1, hpn1⟩ q hq; by_contra hnot
    simp only [Set.mem_union, Set.mem_empty_iff_false, or_false,
      Set.mem_ofPred_eq, not_or, not_lt] at hq hnot
    rcases hnot with ⟨⟨hT1, hg_bd⟩, hhp_bd⟩
    exact absurd hq (not_lt.2 (shell_aux_pointwise F_tilde hn1 hpn1 hLip hconv hγ0 hγ1 hr_lo
      hr_hi hRw hβk0 hη hΔ hprof_gap q.2 q.1.1 q.1.2 hT1 hg_bd hhp_bd))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using haux.const_mul 2) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(eventually_ge_atTop 1).and (hp_top.eventually (eventually_ge_atTop 1))]
    with n ⟨hn1, hpn1⟩
  exact gordon_moreauGordonPsi_lt_le (IsCompact.of_isClosed_subset (isCompact_closedBall 0 r_hi)
      (isClosed_Icc.preimage continuous_norm)
      fun h hh ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hh.2)
    ⟨WithLp.toLp 2 (Pi.single ⟨0, hpn1⟩ r_lo : Fin (p n) → ℝ), by simp [abs_of_pos hr_lo],
      by simpa [abs_of_pos hr_lo] using hr_hi⟩
    (isCompact_closedBall 0 (√(n : ℝ))⁻¹) ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hn1
    (mul_nonneg hRw (Real.sqrt_nonneg _)) hLip F_tilde _

/-- Finite shell cover on `[ε₀, α - δ'] ∪ [α + δ', R]` with deterministic Moreau--Gordon transfer
on `‖G‖ ≤ 3 √n` and high-probability concentration of every shell lower bound. -/
theorem moreauGordon_compact_union_lower_tendsto {ρ₀ : ℝ → ℝ} {F_tilde : Measure ℝ}
    [IsProbabilityMeasure F_tilde] {p : ℕ → ℕ} {γ α ε₀ δ' R R_w_c η_gap : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    (hconv : ConvexOn ℝ Set.univ ρ₀) (hLip : LipschitzWith 1 ρ₀)
    (hρ0 : ρ₀ 0 = 0) (hpos : ∀ x : ℝ, x ≠ 0 → 0 < ρ₀ x)
    (hε₀ : 0 < ε₀) (hlo : ε₀ ≤ α - δ') (hδ' : 0 < δ') (hhi : α + δ' ≤ R)
    (hRw : 3 * R ≤ R_w_c) (hη : 0 < η_gap)
    (hgap : ∀ r ∈ Set.Icc ε₀ (α - δ') ∪ Set.Icc (α + δ') R,
      mEstimatorProfile ρ₀ F_tilde γ α + η_gap ≤ mEstimatorProfile ρ₀ F_tilde γ r) :
    ∃ (m : ℕ) (r_lo r_hi : Fin m → ℝ),
      (∀ k : Fin m, 0 < r_lo k ∧ r_lo k ≤ r_hi k) ∧
      (∀ r ∈ Set.Icc ε₀ (α - δ') ∪ Set.Icc (α + δ') R, ∃ k : Fin m, r_lo k ≤ r ∧ r ≤ r_hi k) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (G : Matrix (Fin n) (Fin (p n)) ℝ) (δ : Fin n → ℝ),
        ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * √(n : ℝ) →
        (∀ k : Fin m, mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2 ≤
          gordonPrimalVal {h : EuclideanSpace ℝ (Fin (p n)) | r_lo k ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi k}
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
            (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 δ)) G) →
        ∀ h : EuclideanSpace ℝ (Fin (p n)),
          ‖h‖ ∈ Set.Icc ε₀ (α - δ') ∪ Set.Icc (α + δ') R →
          mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2 ≤
            shiftedEmpiricalLoss ρ₀ (WithLp.toLp 2 δ) (G.toEuclideanLin h)) ∧
      (∀ k : Fin m, Tendsto (fun n : ℕ ↦
        ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
            (Measure.pi fun _ : Fin n ↦ F_tilde)).real
          {q : Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ) |
            gordonPrimalVal {h : EuclideanSpace ℝ (Fin (p n)) | r_lo k ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi k}
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
              (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1 <
              mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2}) atTop (𝓝 0)) := by
  have hmin : ∀ x : ℝ, x ≠ 0 → ρ₀ 0 < ρ₀ x := fun x hx ↦ by rw [hρ0]; exact hpos x hx
  have hRw_nn : 0 ≤ R_w_c := by linarith
  obtain ⟨m₁, lo₁, hi₁, hbd₁, hcov₁⟩ :=
    exists_interval_shell_cover hlo (by positivity : 0 < η_gap / 6)
  obtain ⟨m₂, lo₂, hi₂, hbd₂, hcov₂⟩ :=
    exists_interval_shell_cover hhi (by positivity : 0 < η_gap / 6)
  let r_lo : Fin (m₁ + m₂) → ℝ := Fin.addCases lo₁ lo₂
  let r_hi : Fin (m₁ + m₂) → ℝ := Fin.addCases hi₁ hi₂
  have hmem : ∀ k : Fin (m₁ + m₂), 0 < r_lo k ∧ r_lo k ≤ r_hi k ∧ r_hi k ≤ R ∧
      (r_hi k - r_lo k) / 2 ≤ η_gap / 12 ∧
      (r_lo k + r_hi k) / 2 ∈ Set.Icc ε₀ (α - δ') ∪ Set.Icc (α + δ') R := by
    intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · obtain ⟨ha, hab, hb, _⟩ := hbd₁ i; simp only [r_lo, r_hi, Fin.addCases_left]
      exact ⟨lt_of_lt_of_le hε₀ ha, hab, le_trans hb (by linarith), by linarith,
        Or.inl ⟨by linarith, by linarith⟩⟩
    · obtain ⟨ha, hab, hb, _⟩ := hbd₂ j; simp only [r_lo, r_hi, Fin.addCases_right]
      exact ⟨lt_of_lt_of_le (by linarith) ha, hab, hb, by linarith,
        Or.inr ⟨by linarith, by linarith⟩⟩
  have hcov : ∀ r ∈ Set.Icc ε₀ (α - δ') ∪ Set.Icc (α + δ') R, ∃ k, r_lo k ≤ r ∧ r ≤ r_hi k := by
    rintro r (hr | hr)
    · obtain ⟨i, hi⟩ := hcov₁ r hr; exact ⟨Fin.castAdd m₂ i, by simpa [r_lo, r_hi] using hi⟩
    · obtain ⟨j, hj⟩ := hcov₂ r hr; exact ⟨Fin.natAdd m₁ j, by simpa [r_lo, r_hi] using hj⟩
  refine ⟨m₁ + m₂, r_lo, r_hi, fun k ↦ ⟨(hmem k).1, (hmem k).2.1⟩, hcov, ?_, fun k ↦ ?_⟩
  · intro n hn G δ hG hshells h hh; obtain ⟨k, hk_lo, hk_hi⟩ := hcov ‖h‖ hh
    have hGh := norm_toEuclideanLin_le_mul_sqrt G hG
      (by rcases hh with hr | hr <;> linarith [hr.2]) hRw
    have hle := gordonPrimalVal_le_iSup_of_mem ρ₀ (mul_nonneg hRw_nn (Real.sqrt_nonneg n))
      {h' : EuclideanSpace ℝ (Fin (p n)) | r_lo k ≤ ‖h'‖ ∧ ‖h'‖ ≤ r_hi k}
      G (WithLp.toLp 2 δ) (h := h) ⟨hk_lo, hk_hi⟩
    rw [iSup_gordonPrimalKernel_eq_shiftedEmpiricalLoss_of_norm_le hn
      (mul_nonneg hRw_nn (Real.sqrt_nonneg n)) hLip hconv (WithLp.toLp 2 δ) G hGh] at hle
    exact le_trans (hshells k) hle
  · obtain ⟨hr_lo, hr_hi, _, hΔ, hmid⟩ := hmem k
    exact shell_tendsto_lower hγ0 hγ1 hp hconv hLip hmin hr_lo hr_hi hRw_nn hη hΔ (hgap _ hmid)

private lemma continuous_opNorm_toEuclideanLin (n p : ℕ) :
    Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖) := by
  rw [continuous_iff_continuousAt]; intro G₀; refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  refine (((by fun_prop : Continuous fun G : Matrix (Fin n) (Fin p) ℝ ↦
      √(∑ i : Fin n, ∑ j : Fin p, (G i j - G₀ i j) ^ 2)).tendsto G₀).eventually
    (by simpa using gt_mem_nhds hε)).mono fun G hG ↦ ?_
  let S := ∑ i : Fin n, ∑ j : Fin p, (G i j - G₀ i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiff : ‖(G - G₀).toEuclideanLin.toContinuousLinearMap‖ ≤ √S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq : ‖(G - G₀).toEuclideanLin v‖ ^ 2 ≤ S * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (G - G₀) i j) (fun j ↦ v j)
    change ‖(G - G₀).toEuclideanLin v‖ ≤ √S * ‖v‖
    nlinarith [norm_nonneg ((G - G₀).toEuclideanLin v),
      mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v), mul_pow (√S) ‖v‖ 2, Real.sq_sqrt hS_nn]
  rw [Real.dist_eq]
  exact ((abs_norm_sub_norm_le _ _).trans_eq (congrArg norm (by
    ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] :
    G.toEuclideanLin.toContinuousLinearMap - G₀.toEuclideanLin.toContinuousLinearMap =
      (G - G₀).toEuclideanLin.toContinuousLinearMap))).trans_lt (hdiff.trans_lt hG)

private lemma tendsto_sum_fin {m : ℕ} (f : Fin m → ℕ → ℝ)
    (hf : ∀ k : Fin m, Tendsto (f k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k : Fin m, f k n) atTop (𝓝 0) := by
  induction m with
  | zero => simp
  | succ m ih => simp_rw [Fin.sum_univ_succ]; simpa using (hf 0).add (ih _ fun j ↦ hf j.succ)

private lemma measureReal_iUnion_fin_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (S : Fin m → Set Ω) :
    P.real (⋃ k : Fin m, S k) ≤ ∑ k : Fin m, P.real (S k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (⋃ k : Fin (m + 1), S k) = S 0 ∪ ⋃ j : Fin m, S j.succ by
      ext x; simp [Fin.exists_fin_succ], Fin.sum_univ_succ]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (ih fun j ↦ S j.succ))

/-- Unconditional high-probability lower concentration of `shiftedEmpiricalLoss` on the off-solution
compact union `Icc ε₀ (α - δ') ∪ Icc (α + δ') R`. -/
theorem shiftedEmpiricalLoss_compact_union_lower_tendsto {ρ₀ : ℝ → ℝ} {F_tilde : Measure ℝ}
    [IsProbabilityMeasure F_tilde] {p : ℕ → ℕ} {γ α ε₀ δ' R η_gap : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    (hconv : ConvexOn ℝ Set.univ ρ₀) (hLip : LipschitzWith 1 ρ₀)
    (hρ0 : ρ₀ 0 = 0) (hpos : ∀ x : ℝ, x ≠ 0 → 0 < ρ₀ x)
    (hε₀ : 0 < ε₀) (hlo : ε₀ ≤ α - δ') (hδ' : 0 < δ') (hhi : α + δ' ≤ R) (hη : 0 < η_gap)
    (hgap : ∀ r ∈ Set.Icc ε₀ (α - δ') ∪ Set.Icc (α + δ') R,
      mEstimatorProfile ρ₀ F_tilde γ α + η_gap ≤ mEstimatorProfile ρ₀ F_tilde γ r) :
    Tendsto (fun n : ℕ ↦
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          (Measure.pi fun _ : Fin n ↦ F_tilde)).real
        {q : Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ) |
          ∃ h : EuclideanSpace ℝ (Fin (p n)),
            ‖h‖ ∈ Set.Icc ε₀ (α - δ') ∪ Set.Icc (α + δ') R ∧
            shiftedEmpiricalLoss ρ₀ (WithLp.toLp 2 q.2) (q.1.toEuclideanLin h) <
              mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2}) atTop (𝓝 0) := by
  obtain ⟨m, r_lo, r_hi, _, _, hdet, htend⟩ := moreauGordon_compact_union_lower_tendsto
    hγ0 hγ1 hp hconv hLip hρ0 hpos hε₀ hlo hδ' hhi (le_refl (3 * R)) hη hgap
  let P_n := fun n ↦
    (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (Measure.pi fun _ : Fin n ↦ F_tilde)
  let B₀ : ∀ n : ℕ, Set (Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ)) := fun n ↦
    {q | 3 * √(n : ℝ) < ‖q.1.toEuclideanLin.toContinuousLinearMap‖}
  let Bk : Fin m → ∀ n : ℕ, Set (Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ)) := fun k n ↦
    {q | gordonPrimalVal {h : EuclideanSpace ℝ (Fin (p n)) | r_lo k ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi k}
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
      (moreauGordonPsi ρ₀ ((3 * R) * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1 <
      mEstimatorProfile ρ₀ F_tilde γ α + η_gap / 2}
  have hB₀ : Tendsto (fun n ↦ (P_n n).real (B₀ n)) atTop (𝓝 0) := by
    refine (opNorm_stdGaussianMatrix_gt_three_tendsto hγ1 hp).congr fun n ↦ ?_
    simp only [Measure.real_def]
    rw [← (measurePreserving_fst : MeasurePreserving
      (fun q : Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ) ↦ q.1) (P_n n) _).measure_preimage
      (measurableSet_lt measurable_const (continuous_opNorm_toEuclideanLin n (p n)).measurable
        : MeasurableSet {G : Matrix (Fin n) (Fin (p n)) ℝ |
          3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖}).nullMeasurableSet]; rfl
  have hsum : Tendsto (fun n ↦ (P_n n).real (B₀ n) + ∑ k : Fin m, (P_n n).real (Bk k n))
      atTop (𝓝 0) := by
    simpa using hB₀.add (tendsto_sum_fin (fun k n ↦ (P_n n).real (Bk k n)) htend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  refine (measureReal_mono fun q hq ↦ ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_iUnion_fin_le (P_n n) fun k ↦ Bk k n)))
  by_contra hnot; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_lt, B₀, Bk] at hq hnot
  obtain ⟨h, hh_mem, hh_lt⟩ := hq
  exact absurd hh_lt (not_lt.2 (hdet n hn1 q.1 q.2 hnot.1 hnot.2 h hh_mem))

end CompactUnionLower

end ProbabilityTheory
